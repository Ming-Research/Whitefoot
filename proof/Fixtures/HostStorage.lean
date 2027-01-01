import Fixtures.HostRequests
import Whitefoot.Prelude.ReaderCode
import Whitefoot.TargetLayout

/-! # Storage of the executed program

The external process cannot see the storage of the program Lean runs.
The heap a program holds [PRE-2] follows from the machine's state: each live
value with its type, each object not yet released and each waiting frame.
A move changes no total and a missed release stays in it. -/

namespace Kernel.HostReplay
open ReadProgram Prelude

/-- Choices an implementation makes, fixed for one execution. An entry of a
map or a key set takes `node` bytes beside its key. An insertion holds
`scratch` bytes per new key until it ends. A waiting frame takes a pool block
of `frame` bytes, and a returned frame's block is spare [PRE-2]. -/
structure StorageSetting where
  node : Nat := 16
  scratch : Nat := 8
  frame : Nat := 256
  deriving DecidableEq

/-- Keys with the same length and first bytes share a position. -/
def keyPosition (k : MapKey) : Fin (2^64) :=
  ⟨(k.take 8).foldl (fun h b => h * 257 + b.val + 1) k.length % 2^64, Nat.mod_lt _ (by decide)⟩

def StorageSetting.maps (s : StorageSetting) : MapInputs where
  position := keyPosition
  cost := fun _ fresh =>
    if fresh.isEmpty then {} else
    let kept := fresh.map fun k => s.node + k.length
    let temporary := s.scratch * fresh.length
    { required := temporary :: kept
      moves := .acquire temporary :: kept.map .acquire ++ [.free temporary] }

/-! ## Inputs counted by origin -/

structure Counted where
  origin : StrandId
  index : Nat
  value : Nat
  deriving DecidableEq

/-- Whole position groups up to the hint. A bounded scan also stops before
the group that would exceed its limit, except the first [PRE-1]. -/
def scanExtent (maps : MapInputs) (map : Owned) (cursor count : Nat) (limit : Option Nat)
    (ks : KeySet) : Except String Nat := do
  let some keys := mapKeys map | throw "unreadable map keys"
  let suffix := maps.orderedFrom cursor keys
  let mut step : List MapKey := []
  let mut rest := suffix
  for _ in suffix do
    let first :: _ := rest | break
    let p := maps.position first
    let group := rest.takeWhile fun k => maps.position k == p
    let next := step ++ group
    let fits := match limit with
      | none => true
      | some n => (maps.extend ks next).any (·.2 ≤ n)
    if !step.isEmpty && (count ≤ step.length || !fits) then return p.val
    step := next
    rest := rest.drop group.length
  return modulus

/-- The input a step of a supplied definition takes, from the operands the
call bound. None where the step takes no counted input. -/
def counted (c : LinkedSites) (maps : MapInputs) (setting : StorageSetting) (m : Machine SourcePt)
    (source : StepSource) : Except String (Option Counted) := do
  let .strand s := source | return none
  let some st := m.strand? s | return none
  if st.completed || !st.pending.isEmpty then return none
  let .run := st.mode | return none
  let f :: _ := st.frames | return none
  let some (i, true) := suppliedPoint? f.point | return none
  let some selected := (c.definitions[i]?).bind (·.selected) | return none
  let name := selected.fn.name
  unless ["key_set_new", "key_set_bytes", "map_scan", "map_scan_within"].contains name do return none
  let held := fun x => m.store.get? (Place.binding f.act x)
  let natural : String → Except String Nat := fun x => match held x with
    | some (.owned (.int 64 false n)) => pure n.toNat
    | _ => throw s!"{name}: missing {x}"
  let target : String → Except String Owned := fun x => match held x with
    | some (.ref p _) => match m.store.get? (st.reached p) with
      | some (.owned v) => pure v
      | _ => throw s!"{name}: {x} names no value"
    | _ => throw s!"{name}: missing {x}"
  let keys : Except String KeySet := do
    let some ks := KeySet.ofOwned (← target "keys") | throw s!"{name}: invalid key set"
    pure ks
  let value ← match name with
    | "key_set_new" => pure (setting.scratch * (← natural "capacity"))
    | "key_set_bytes" => pure (← keys).bytes
    | _ =>
      let limit ← if name == "map_scan_within" then some <$> natural "limit" else pure none
      scanExtent maps (← target "map") (← natural "cursor") (← natural "count") limit (← keys)
  return some ⟨st.origin, (m.counts st.origin).inputs, value⟩

def countedValue (xs : Array Counted) (o : StrandId) (k : Nat) : Held :=
  match xs.find? fun x => x.origin == o && x.index == k with
  | some x => .owned (.int 64 false x.value)
  | none => .owned .unit

/-! ## The holding -/

private def sizeOf (inv : Inventory) (t : Ty) : Except String (Nat × Nat) :=
  match layoutOf inv t with
  | some p => pure p
  | none => throw s!"no layout for {reprStr t}"

/-- The allocation of a cell, with the target's header words before runtime
elements. Capacity zero takes the shared static header [TYPE-12]. -/
def cellBytes (inv : Inventory) (tc : TypeCells Ty) (content : Ty) (v : Option Owned) :
    Except String Nat := do
  let word : Nat → Except String Nat := fun i => match v.bind (·.at? [i]) with
    | some (.int 64 false n) => pure n.toNat
    | _ => throw s!"missing extent of {reprStr content}"
  let elements : Nat → Ty → Except String Nat := fun header elem => do
    let p ← sizeOf inv elem
    let n ← word Layout.cap
    pure (if n == 0 then 0 else roundUp header p.2 + n * strideCeiling p)
  match content with
  | .named (.prelude "Array") [e] [] _ => elements 8 e
  | .named (.prelude "Slots") [e] [] _ => elements 16 e
  | .named (.prelude "Ring") [e] [] _ => elements 24 e
  | .named (.prelude "Paged") [e] [] _ =>
    let p ← sizeOf inv e
    let n ← word Layout.cap
    let page := tc.pageSize content
    if page == 0 then throw "unknown page length"
    pure (if n == 0 then 0 else 24 + 8 * ((n + page - 1) / page) + n * strideCeiling p)
  | .named (.prelude "Segments") [e] [] _ =>
    let p ← sizeOf inv e
    pure (segmentBlock 8 8 ⟨p.1, p.2, strideCeiling p⟩ (← word Layout.len) (← word Layout.cap))
  | t => pure (← sizeOf inv t).1

/-- The length of the key at a map's index, without its bytes. -/
def keyLength (i : Nat) : Nat := Nat.log2 (i * 255 + 1) / 8

#guard [[], [0], [255], [0,0], [255,255], [7,0,255]].all fun k =>
  keyLength (Sparse.index k) == k.length

private def occupied : Sparse → Nat → List Nat
  | .nil _, _ => []
  | .cell gap ps tail, base =>
    let rest := occupied tail (base + gap + 1)
    match ps with
    | .nil => rest
    | _ => (base + gap) :: rest

/-- The bytes a value's own allocations take, and the objects its handles
name with the types of their states. -/
def valueStorage (inv : Inventory) (tc : TypeCells Ty) (s : StorageSetting) :
    Nat → Ty → Owned → Except String (Nat × List (ObjId × Ty))
  | 0, _, _ => throw "unfinished storage walk"
  | n + 1, t, v => do
    match v with
    | .handle o =>
      let some (_, state) := tc.object t | throw s!"handle of type {reprStr t}"
      return (0, [(o, state)])
    | .agg _ _ parts =>
      if tc.keySet t then
        let some ks := KeySet.ofOwned v | throw "invalid key set"
        return (ks.bytes, [])
      let mut bytes := 0
      let mut objects := []
      if tc.cell t then
        let some content := boxContent t | throw s!"unknown cell {reprStr t}"
        bytes := ← cellBytes inv tc content (v.at? [0])
      let mut children : List (Ty × Owned) := []
      if let some elem := tc.elem t then
        let indices ← match v.at? [Layout.slots] with
          | some (.keyed cells) => pure (occupied cells 0)
          | some (.agg _ _ slots) => pure (slots.toList.zipIdx.filterMap fun (x, i) => x.map fun _ => i)
          | _ => throw "missing element slots"
        if tc.keyed t then
          let (size, _) ← sizeOf inv elem
          for i in indices do bytes := bytes + s.node + keyLength i + size
        children := indices.filterMap fun i => (v.at? (Layout.slotPath i)).map (elem, ·)
      else
        children := parts.toList.zipIdx.filterMap fun (x, i) => do return (← partTy tc t v i, ← x)
      for (ty, child) in children do
        let (more, found) ← valueStorage inv tc s n ty child
        bytes := bytes + more
        objects := objects ++ found
      return (bytes, objects)
    | _ => return (0, [])

mutual
private def owns : Owned → Bool
  | .handle _ | .keyed _ => true
  | .agg heap _ ps => heap || ownsPart ps
  | _ => false

private def ownsPart : Parts → Bool
  | .nil => false
  | .vacant ps => ownsPart ps
  | .full v ps => owns v || ownsPart ps
end

/-- The type of an owned binding, from the supplied signature or the body
the activation runs. Hidden operands of a source row have none. -/
def rootType (b : Built) (c : LinkedSites) (m : Machine SourcePt) (act : ActId) (key : String) :
    Option Ty := do
  let f ← (m.strands.flatMap (·.frames)).find? (·.act == act)
  match suppliedPoint? f.point with
  | some (i, _) =>
    let d ← c.definitions[i]?
    if key == resultName then d.fn.boundary.results.head?
    else (d.fn.boundary.params.find? (·.name == key)).map (·.type)
  | none =>
    let fn ← b.source.fn? f.point.fn
    let types ← b.types fn.name
    let x ← (key.splitOn "@").head?
    let (t, .own) ← types.binding (← bindingPosition fn x key) x | none
    return t

/-- Objects keep the type their creation gave, including while their last
handle is ending. New ones are in a typed binding after their first step. -/
def noteObjects (b : Built) (c : LinkedSites) (tc : TypeCells Ty) (s : StorageSetting)
    (m : Machine SourcePt) (known : List (ObjId × Ty)) : List (ObjId × Ty) :=
  if m.objects.all fun (o, _) => known.any (·.1 == o) then known else
  let found := m.store.roots.flatMap fun (r, h) =>
    match r, h with
    | .binding act x, .owned v =>
      if !owns v then [] else
      ((rootType b c m act x).bind fun t =>
        (valueStorage b.inv tc s (v.size + 1) t v).toOption.map (·.2)).getD []
    | _, _ => []
  found.foldl (fun xs x => if xs.any (·.1 == x.1) then xs else x :: xs) known

/-- PRE-2's count at one state. A value whose type is unknown fails the
reading instead of leaving its storage out. -/
def holding (b : Built) (c : LinkedSites) (tc : TypeCells Ty) (s : StorageSetting)
    (m : Machine SourcePt) (objects : List (ObjId × Ty)) : Except String Nat := do
  let mut bytes := 0
  for st in m.strands do
    for f in st.frames do
      if (b.callable? f.point.fn).any (·.waits) then bytes := bytes + s.frame
    if let some (.owned v) := st.result then
      if owns v then throw "storage in a result that is not joined"
  for (r, h) in m.store.roots do
    let .owned v := h | continue
    let (ty, own) ← match r with
      | .constant _ => continue
      | .binding act x =>
        if !owns v then continue
        let some t := rootType b c m act x | throw s!"storage of unknown type in {x}"
        pure (t, 0)
      | .state o | .word o | .frozen o =>
        let some t := objects.lookup o | throw "object of unknown type"
        let header := match r with | .frozen _ => 16 | _ => 64
        pure (t, header + (← sizeOf b.inv t).1)
    bytes := bytes + own + (← valueStorage b.inv tc s (v.size + 1) ty v).1
  return bytes

/-- Readings of the program's own memory. No reserve is kept beyond the
entries of a map, so releasing it frees nothing. -/
def storageReading (b : Built) (c : LinkedSites) (tc : TypeCells Ty) (s : StorageSetting)
    (m : Machine SourcePt) (objects : List (ObjId × Ty)) (fn : HostFn) :
    Except String (Option Nat) := do
  let some decl := b.callable? fn | throw "missing declaration"
  let .decl mod name := decl.inst.fn | return none
  unless mod.pkg == b.parts.raw.stdRoot && mod.path == ["process"] do return none
  match name with
  | "heap_in_use" => some <$> holding b c tc s m objects
  | "release_map_reserve" => return some 0
  | _ => return none

def readsStorage (b : Built) : Bool :=
  b.callables.any fun d => match d.inst.fn with
    | .decl mod "heap_in_use" => mod.pkg == b.parts.raw.stdRoot && mod.path == ["process"]
    | _ => false

end Kernel.HostReplay
