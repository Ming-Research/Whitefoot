module

/-!
# Values (EXEC-1)

The machine holds concrete values only, and no fact or proof. A value is a
tree: a scalar, a handle naming an object, or an aggregate node whose parts
it owns, each part holding a value or no value. No constructor holds a
reference or an address, so no aggregate holds a reference, a value moves by
copying its tree, and nothing a step computes can depend on where a value is
stored.

The library's declarations live in the namespace `Kernel`, apart from the
fragment reader's `Whitefoot`, so that one module may import both.
-/

@[expose] public section


namespace Kernel

/-- A strand's identity: the root context is `[]`, and the `k`-th strand a
strand `s` starts is `s ++ [k]`. The identity names where a strand comes from,
not when it started, so two interleavings of one program name its strands
alike [WAIT-2]. -/
abbrev StrandId := List Nat

/-- An object's identity: the strand whose step created it and how many
objects that strand created before it, so each creation gives an identity no
other object has, whatever the interleaving [EXEC-2]. -/
abbrev ObjId := StrandId × Nat

/-- An activation's identity: the strand it executes in and how many
activations that strand began before it, so each activation of a function has
new storage for its bindings [EXEC-2]. -/
abbrev ActId := StrandId × Nat

/-- A path from a root: the index of the part taken at each level. -/
abbrev Path := List Nat

/-- What an absent entry of a member's copy of a family of cells holds
[WAIT-2]: the accumulation identity of an operation, which the operation table
gives at integer types and `Bool` only [OP-17], or, for a mark, no value. It
holds no handle and owns no allocation. -/
inductive EntryFill where
  | hole
  | int (bits : Nat) (signed : Bool) (value : Int)
  | bool (b : Bool)
  deriving DecidableEq, Repr

/-- What the indices of a keyed component that no cell stores read as. `map`
is a map's: None in its slots, and each index's own number, where `numbers`
holds, in its lengths. `filled w` is a copy's: `Some` holding `w`, or `Some`
whose payload holds no value (`Sparse.absent`). No map of a program has a
`filled` default (`Sparse.fits`). -/
inductive EntryDefault where
  | map (numbers : Bool)
  | filled (w : EntryFill)
  deriving DecidableEq, Repr

/-- A map's default is written by its `Bool`. -/
instance : Coe Bool EntryDefault := ⟨EntryDefault.map⟩

mutual
-- spec EXEC-1 8839b646d2b318e4
-- spec EXEC-1 095cbe38de2d13e3
-- spec EXEC-1 91f0720c26467680
-- spec STOR-8 bd2ff8b943a038a2
-- spec STOR-8 67373b1a5b52bb89
/-- A value: the result of one evaluation, which never changes; a step that
changes a place puts a new value there. An integer carries its width and
signedness (the types are chapter 6's); `agg` is an aggregate node with its
tag, a struct's 0 or an enum's variant, and `heap` when it is an allocation
of the one heap, which the trusted base provides: no value names a store, an
allocator or an address, so where an allocation lies is not observable. There
is no reference constructor, so an aggregate holds no reference [TYPE-8].
Two values are equal exactly when their trees are, Lean's equality of
`Owned`: no constructor holds a storage identity, so equality compares
contents only. A row is a function of the values its accesses give (`Row` in
`Step.lean`), so equal operands give equal results. -/
inductive Owned where
  | int (bits : Nat) (signed : Bool) (value : Int)
  /-- A float of the format of `width` bits, 32 or 64, holding its IEEE 754
  encoding: the two zeros are distinct values, and the format's one NaN has
  one encoding (`isFloatValue`, which `HasType` asks of a float). -/
  | float (width : Nat) (bits : Nat)
  | unit
  | handle (o : ObjId)
  | agg (heap : Bool) (tag : Nat) (parts : Parts)
  /-- A part with a child at every index: the slots of a map, one for each
  key, including at capacity zero, or its lengths (`Layout.lengths`); or a
  member's copy of a family of cells. -/
  | keyed (entries : Sparse)

/-- The parts of an aggregate in order, each holding a value (`full`) or no
value (`vacant`). -/
inductive Parts where
  | nil
  | vacant (rest : Parts)
  | full (v : Owned) (rest : Parts)

/-- Finite support in increasing logical key order. A cell skips `gap` default
entries, stores one entry and leaves the following indices to its tail. This
makes keys distinct by construction. The stored parts are the payload of
Some, or the empty sequence for a consumed entry. The default needs no cell:
`numbers` at the end says what it is (`Sparse.absent`). -/
inductive Sparse where
  | nil (numbers : EntryDefault)
  | cell (gap : Nat) (payload : Parts) (tail : Sparse)
end

mutual
/-- Whether two values are the same tree, decided part by part. The deriving
handler gives no `DecidableEq` for a mutual pair, so the decision is written
out. The operation table uses `eqValue` on operands of an equality type. -/
def Owned.decEq : (a b : Owned) → Decidable (a = b)
  | .int k s v, .int k' s' v' =>
    if h : k = k' ∧ s = s' ∧ v = v' then
      isTrue (by obtain ⟨rfl, rfl, rfl⟩ := h; rfl)
    else isFalse (by intro e; cases e; exact h ⟨rfl, rfl, rfl⟩)
  | .float w x, .float w' x' =>
    if h : w = w' ∧ x = x' then
      isTrue (by obtain ⟨rfl, rfl⟩ := h; rfl)
    else isFalse (by intro e; cases e; exact h ⟨rfl, rfl⟩)
  | .unit, .unit => isTrue rfl
  | .handle o, .handle o' =>
    if h : o = o' then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .agg x t ps, .agg x' t' ps' =>
    match Parts.decEq ps ps' with
    | isTrue hp =>
      if h : x = x' ∧ t = t' then
        isTrue (by obtain ⟨rfl, rfl⟩ := h; rw [hp])
      else isFalse (by intro e; cases e; exact h ⟨rfl, rfl⟩)
    | isFalse hp => isFalse (by intro e; cases e; exact hp rfl)
  | .keyed a, .keyed b =>
    match Sparse.decEq a b with
    | isTrue h => isTrue (by rw [h])
    | isFalse h => isFalse (by intro e; cases e; exact h rfl)
  | .keyed _, .int .. | .keyed _, .float .. | .keyed _, .unit | .keyed _, .handle _ | .keyed _, .agg ..
  | .int .., .keyed _ | .float .., .keyed _ | .unit, .keyed _ | .handle _, .keyed _ | .agg .., .keyed _
  | .int .., .float .. | .int .., .unit | .int .., .handle _ | .int .., .agg ..
  | .float .., .int .. | .float .., .unit | .float .., .handle _ | .float .., .agg ..
  | .unit, .int .. | .unit, .float .. | .unit, .handle _ | .unit, .agg ..
  | .handle _, .int .. | .handle _, .float .. | .handle _, .unit | .handle _, .agg ..
  | .agg .., .int .. | .agg .., .float .. | .agg .., .unit | .agg .., .handle _ =>
    isFalse (by intro e; cases e)

/-- Whether two sequences of parts are the same, part by part. -/
def Parts.decEq : (a b : Parts) → Decidable (a = b)
  | .nil, .nil => isTrue rfl
  | .vacant r, .vacant r' =>
    match Parts.decEq r r' with
    | isTrue h => isTrue (by rw [h])
    | isFalse h => isFalse (by intro e; cases e; exact h rfl)
  | .full v r, .full v' r' =>
    match Owned.decEq v v', Parts.decEq r r' with
    | isTrue h₁, isTrue h₂ => isTrue (by rw [h₁, h₂])
    | isFalse h₁, _ => isFalse (by intro e; cases e; exact h₁ rfl)
    | _, isFalse h₂ => isFalse (by intro e; cases e; exact h₂ rfl)
  | .nil, .vacant _ | .nil, .full .. | .vacant _, .nil | .vacant _, .full ..
  | .full .., .nil | .full .., .vacant _ =>
    isFalse (by intro e; cases e)

def Sparse.decEq : (a b : Sparse) → Decidable (a = b)
  | .nil a, .nil b =>
    if h : a = b then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .cell i ps r, .cell j qs s =>
    match Parts.decEq ps qs, Sparse.decEq r s with
    | isTrue hp, isTrue hr =>
      if h : i = j then isTrue (by rw [hp, hr, h])
      else isFalse (by intro e; cases e; exact h rfl)
    | isFalse hp, _ => isFalse (by intro e; cases e; exact hp rfl)
    | _, isFalse hr => isFalse (by intro e; cases e; exact hr rfl)
  | .nil _, .cell .. | .cell .., .nil _ => isFalse (by intro e; cases e)
end

instance : DecidableEq Sparse := Sparse.decEq
instance : DecidableEq Owned := Owned.decEq
instance : DecidableEq Parts := Parts.decEq

namespace Parts

/-- Part `i`: `none` when there is no such part, `some none` when it holds
no value. -/
def get? : Parts → Nat → Option (Option Owned)
  | .nil, _ => none
  | .vacant _, 0 => some none
  | .full v _, 0 => some (some v)
  | .vacant r, n + 1 => get? r n
  | .full _ r, n + 1 => get? r n

/-- The parts with part `i` holding `w`, or `none` when there is no part `i`. -/
def set? : Parts → Nat → Option Owned → Option Parts
  | .nil, _, _ => none
  | .vacant r, 0, none => some (.vacant r)
  | .vacant r, 0, some v => some (.full v r)
  | .full _ r, 0, none => some (.vacant r)
  | .full _ r, 0, some v => some (.full v r)
  | .vacant r, n + 1, w => (set? r n w).map Parts.vacant
  | .full v r, n + 1, w => (set? r n w).map (Parts.full v)

/-- The number of parts. -/
def length : Parts → Nat
  | .nil => 0
  | .vacant r => length r + 1
  | .full _ r => length r + 1

/-- Parts from a list. -/
def ofList : List (Option Owned) → Parts
  | [] => .nil
  | none :: r => .vacant (ofList r)
  | some v :: r => .full v (ofList r)

/-- The parts as a list, the inverse of `ofList`. -/
def toList : Parts → List (Option Owned)
  | .nil => []
  | .vacant r => none :: toList r
  | .full v r => some v :: toList r

end Parts

namespace Sparse

/-- The logical index of a byte sequence. Neither capacity nor the scan
position participates in entry identity. -/
def index : List (Fin 256) → Nat
  | [] => 0
  | b :: bs => 1 + b.val + 256 * index bs

/-- The inverse of index. The quotient strictly decreases. -/
def bytes : Nat → List (Fin 256)
  | 0 => []
  | n + 1 => ⟨n % 256, Nat.mod_lt _ (by decide)⟩ :: bytes (n / 256)
termination_by n => n
decreasing_by omega

def find? : Sparse → Nat → Option Parts
  | .nil _, _ => none
  | .cell k ps tail, i =>
    if i < k then none else if i = k then some ps else tail.find? (i - (k + 1))

/-- What an index with no cell holds: `true` where it is its own number,
`false` where it is None, and a copy's default otherwise. -/
def numbers : Sparse → EntryDefault
  | .nil b => b
  | .cell _ _ tail => tail.numbers

end Sparse

/-- The default whose value is `v`, where a default can hold it. -/
def EntryFill.of : Owned → Option EntryFill
  | .int bits signed value => some (.int bits signed value)
  | .agg false 0 .nil => some (.bool false)
  | .agg false 1 .nil => some (.bool true)
  | _ => none

/-- The payload of the `Some` that a filled default reads as. -/
def EntryFill.parts : EntryFill → Parts
  | .hole => .vacant .nil
  | .int k s v => .full (.int k s v) .nil
  | .bool b => .full (.agg false (if b then 1 else 0) .nil) .nil

namespace Sparse

/-- The value at an index with no cell: the index as a `u64`, None, or `Some`
with a filled default's payload. -/
def absent (numbers : EntryDefault) (i : Nat) : Owned :=
  match numbers with
  | .map b => if b then .int 64 false i else .agg false 0 .nil
  | .filled w => .agg false 1 w.parts

/-- The value of an entry that stores a payload: `Some` with it. Under a filled
default that value is the absent entry's where the payload is the default's, so
that payload stands for None there, and no two entries that read alike are
stored differently. -/
def present (numbers : EntryDefault) (ps : Parts) : Owned :=
  match numbers with
  | .map _ => .agg false 1 ps
  | .filled w => if ps = w.parts then .agg false 0 .nil else .agg false 1 ps

/-- Absence, a genuine hole, or Some with its payload (possibly itself
partly moved). In a map's slots the first case is the value the program can
match. -/
def unpack (numbers : EntryDefault) (i : Nat) : Option Parts → Option Owned
  | none => some (absent numbers i)
  | some .nil => none
  | some ps => some (present numbers ps)

def get (s : Sparse) (i : Nat) := unpack s.numbers i (s.find? i)

/-- What an entry stores for `Some` with a nonempty payload: the payload, or
nothing where that is the default. -/
def stored (numbers : EntryDefault) (ps : Parts) : Option Parts :=
  match numbers with
  | .map _ => some ps
  | .filled w => if ps = w.parts then none else some ps

/-- What an entry stores for a value that is no `Some` with a payload: a map's
default nothing, and None under a filled default the default's payload
(`present`). It takes no other value. -/
def packOther (numbers : EntryDefault) (i : Nat) (v : Owned) : Option (Option Parts) :=
  match numbers with
  | .map b => if v = absent (.map b) i then some none else none
  | .filled w => if v = .agg false 0 .nil then some (some w.parts) else none

/-- Refuse attempts to put a value at an index that is neither its default
nor a payload of Some. -/
def pack (numbers : EntryDefault) (i : Nat) : Option Owned → Option (Option Parts)
  | none => some (some .nil)
  | some (.agg false 1 (.full v rest)) => some (stored numbers (.full v rest))
  | some (.agg false 1 (.vacant rest)) => some (stored numbers (.vacant rest))
  | some v => packOther numbers i v

/-- Removing a cell returns the entire distance to its successor. -/
def skip (n : Nat) : Sparse → Sparse
  | .nil b => .nil b
  | .cell k ps tail => .cell (n + k) ps tail

def put : Sparse → Nat → Option Parts → Sparse
  | .nil b, i, w => match w with
    | none => .nil b
    | some ps => .cell i ps (.nil b)
  | .cell k ps tail, i, w =>
    if i < k then
      match w with
      | none => .cell k ps tail
      | some qs => .cell i qs (.cell (k - (i + 1)) ps tail)
    else if i = k then
      match w with
      | none => skip (k + 1) tail
      | some qs => .cell k qs tail
    else .cell k ps (tail.put (i - (k + 1)) w)

def set? (s : Sparse) (i : Nat) (w : Option Owned) : Option Owned :=
  (pack s.numbers i w).map fun ps => .keyed (s.put i ps)

/-- Traverse the finite cells once, restoring absolute indices. -/
def cells : Sparse → Nat → List (Nat × Parts)
  | .nil _, _ => []
  | .cell gap ps rest, start =>
    (start + gap, ps) :: rest.cells (start + gap + 1)

/-- The keys of the stored entries, in order. -/
def keys : Sparse → List Nat
  | .nil _ => []
  | .cell gap _ tail => gap :: tail.keys.map (· + gap + 1)

end Sparse

/-- An order for the entries of a map, given the entries it holds: some
arrangement of them, each once. -/
structure EntryOrder where
  arrange : List (Nat × Parts) → List (Nat × Parts) := id
  perm : ∀ l, (arrange l).Perm l := by exact fun l => List.Perm.refl l

-- spec WIN-1 a625e3ddc04d3723
/-- The model's layout of a storage value: `len` is a runtime number stored
as the value's part 0, beside `cap` and `head`, and the slots are its part 3
[WIN-1]. Only the operations of the operation table change these words
[OP-10, OP-13], which part L5 models. -/
def Layout.len : Nat := 0

/-- The stored capacity: a window's `cap`, or `len` for a type with no window. -/
def Layout.cap : Nat := 1

/-- The stored `head`, zero for a type whose row gives no `head` [WIN-1]. -/
def Layout.head : Nat := 2

/-- The part that holds the slots, one part per slot. -/
def Layout.slots : Nat := 3

/-- The part of a map that holds every number at its own index, so that the
length of any selection of its entries lies at a place, where a read and a
reference find it [MSR-1]. No program writes it. -/
def Layout.lengths : Nat := 4

/-- The part after the slots that holds the boundaries of a run of segments,
one aggregate of words [OP-13]. No other storage has it. -/
def Layout.bounds : Nat := Layout.slots + 1

/-- Path of a physical slot in machine storage. -/
def Layout.slotPath (i : Nat) : Path := [Layout.slots, i]

/-- A `u64` holding n. -/
def u64V (n : Nat) : Owned := .int 64 false n

/-- A full array stores all its elements in order, starting at slot zero. -/
def Owned.arrayParts (n : Nat) (ps : Parts) : Owned :=
  .agg false 0 (.full (u64V n) (.full (u64V n) (.full (u64V 0) (.full (.agg false 0 ps) .nil))))

def Owned.fullArray (vs : List Owned) : Owned :=
  .arrayParts vs.length (Parts.ofList (vs.map some))

/-- The slot aggregate of a machine array, including the empty array. -/
def Owned.arraySlots : Owned → Option Parts
  | .agg false 0 (.full len (.full cap (.full head (.full (.agg false 0 ps) .nil)))) =>
    let n := u64V ps.length
    if len == n && cap == n && head == u64V 0 then some ps else none
  | _ => none

namespace Owned

/-- Capacity is a sizing request. A map has no length or head word. -/
def emptyMap (capacity : Nat) : Owned :=
  .agg true 0 (.full .unit (.full (.int 64 false capacity) (.full .unit
    (.full (.keyed (.nil false)) (.full (.keyed (.nil true)) .nil)))))

/-- The value `false` or `true` of the prelude's `Bool`, a variant with no
part. -/
def bool (b : Bool) : Owned := Owned.agg false (if b then 1 else 0) .nil

/-- Whether the value is `true` of the prelude's `Bool`. -/
def isTrue : Owned → Bool
  | .agg false 1 .nil => true
  | _ => false

/-- The value at a path under this value. -/
def at? : Owned → Path → Option Owned
  | v, [] => some v
  | .agg _ _ ps, i :: rest =>
    match ps.get? i with
    | some (some w) => at? w rest
    | _ => none
  | .keyed s, i :: rest =>
    match s.get i with
    | some w => at? w rest
    | none => none
  | _, _ :: _ => none

/-- The value with the place at a nonempty path holding `w`, or `none` when
the path names no part. It recurses structurally on the path, so the kernel
reduces it, as a proof about a run that writes a part of a value needs. -/
def setAt : Owned → Path → Option Owned → Option Owned
  | .agg h t ps, i :: rest, w =>
    if rest.isEmpty then (ps.set? i w).map (Owned.agg h t)
    else
      match ps.get? i with
      | some (some c) =>
        match setAt c rest w with
        | some c' => (ps.set? i (some c')).map (Owned.agg h t)
        | none => none
      | _ => none
  | .keyed s, i :: rest, w =>
    if rest.isEmpty then s.set? i w
    else
      match s.get i with
      | some c =>
        match setAt c rest w with
        | some c' => s.set? i (some c')
        | none => none
      | none => none
  | _, _, _ => none
termination_by structural _ path _ => path

end Owned

mutual
/-- The objects whose handles a value is or holds, in the order of a walk
that visits a node before its parts and parts in order. -/
def Owned.handles : Owned → List ObjId
  | .handle o => [o]
  | .agg _ _ ps => Parts.handles ps
  | .keyed s => Sparse.handles s
  | _ => []

/-- The handles held by parts, in order. -/
def Parts.handles : Parts → List ObjId
  | .nil => []
  | .vacant r => Parts.handles r
  | .full v r => Owned.handles v ++ Parts.handles r

def Sparse.handles : Sparse → List ObjId
  | .nil _ => []
  | .cell _ ps r => Parts.handles ps ++ Sparse.handles r
end

mutual
/-- The number of allocations of the heap a value owns. -/
def Owned.allocations : Owned → Nat
  | .agg heap _ ps => (if heap then 1 else 0) + Parts.allocations ps
  | .keyed s => Sparse.allocations s
  | _ => 0

/-- The allocations parts own. -/
def Parts.allocations : Parts → Nat
  | .nil => 0
  | .vacant r => Parts.allocations r
  | .full v r => Owned.allocations v + Parts.allocations r

def Sparse.allocations : Sparse → Nat
  | .nil _ => 0
  | .cell _ ps r => Parts.allocations ps + Sparse.allocations r
end

/-- Whether releasing a value does work beyond consuming its place: it owns
an allocation or is or holds a handle. -/
def Owned.releaseWork (v : Owned) : Bool :=
  !v.handles.isEmpty || v.allocations != 0

end Kernel
