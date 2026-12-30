import Fixtures.EntryArguments
import Whitefoot.Equality
import Whitefoot.TypeProof.Segments

/-!
# More starts of an entry with arguments (PROG-3)

Starts beside those of `EntryArguments.lean`. The values are judged over the
cells the type property table itself gives (`L3.actualCells`), against what
TYPE-12 and `HasType` say of a value of each type, not over the fixtures'
hand-written cells. Then runs whose start has several objects, a cycle, a
range reference or a handle its caller keeps, and starts no caller can make
[PROG-3, REF-2], each with a run that stops where the entry is one the
checker accepts.
-/

namespace OwnFixture.EntryStartTesting

open Kernel OwnFixture.EntryArguments

/-! ## Values over the table's own cells [TYPE-12] -/

section Values

local instance : DecidableEq Ty := Ty.decEq

def actual : TypeCells Ty := L3.actualCells (Inventory.of []) L3.segmentsLengths

/-- Whether the start's typing takes `v` as a value of `t`, where object 0 is
of kind `k` and holds a value of type `s`. -/
def valueWith (k : ObjKind) (s t : Ty) (v : Owned) : Bool :=
  startValue actual [⟨k, 1, .unit, fun _ => []⟩] (fun _ => s) t v

def value (t : Ty) (v : Owned) : Bool := valueWith .shared Ty.unit t v

def hosted (name : String) : Ty := .named (.host name) [] [] []

-- Scalars, by width, signedness and range.
#guard value (.int 8 true) (.int 8 true (-128)) && !value (.int 8 true) (.int 8 true 128)
#guard !value (.int 8 true) (.int 8 false 1) && !value .u64 (.int 64 false (-1))
#guard value (.float 32) (.float 32 0) && !value (.float 32) (.float 64 0)
#guard value .unit .unit && !value .u64 .unit
#guard value .bool (.bool true) && value .bool (.bool false) && !value .bool (.agg false 2 .nil)

-- An option's payload, and a cell's content and allocation.
#guard value (.option (.prelude "Box" [.u64])) (.agg false 1 (.full (boxed (u 1)) .nil))
#guard value (.prelude "Box" [.u64]) (boxed (u 1))
#guard !value (.prelude "Box" [.u64]) (boxed (.int 8 false 1))
#guard !value (.prelude "Box" [.u64]) (strct [u 1])
#guard value (.prelude "Box" [.prelude "Array" [.u64]]) (boxed (.fullArray [u 1, u 2, u 3]))

-- A fieldless opaque type of a host module has one value, the empty node
-- (`HasType.fieldless`), so an entry that takes `Args` has a start.
#guard ["std::text::Args", "std::text::HostString", "std::fs::ReadFile", "std::io::OutputStream",
  "std::net::TcpListener"].all fun name =>
    value (hosted name) (.agg false 0 .nil) && !value (hosted name) (.agg true 0 .nil) && !value (hosted name) .unit

-- Handles, each of the kind and the type its row gives.
#guard valueWith .shared .u64 (.prelude "Shared" [.u64]) aHandle
#guard valueWith .shared .u64 (.prelude "SharedRead" [.u64]) aHandle
#guard valueWith .frozen .u64 (.prelude "Frozen" [.u64]) aHandle
#guard valueWith .word (.prelude "DecisionState") (.prelude "DecisionCell") aHandle
#guard !valueWith .shared .u8 (.prelude "Shared" [.u64]) aHandle
#guard !valueWith .frozen .u64 (.prelude "Shared" [.u64]) aHandle
#guard !valueWith .shared .u64 (.prelude "Frozen" [.u64]) aHandle
#guard !valueWith .shared (.prelude "DecisionState") (.prelude "DecisionCell") aHandle

-- A map's entries and capacity, and a set of keys.
def mapWith (cap v : Owned) : Owned :=
  .agg true 0 (.full .unit (.full cap (.full .unit
    (.full (.keyed (.cell 3 (.full v .nil) (.nil false))) (.full (.keyed (.nil true)) .nil)))))
#guard value (.prelude "ConcurrentHashMap" [.u64]) (mapWith (u 0) (u 5))
#guard !value (.prelude "ConcurrentHashMap" [.u64]) (mapWith (u 0) (.int 8 false 5))
#guard !value (.prelude "ConcurrentHashMap" [.u64]) (mapWith (.int 8 false 0) (u 5))
#guard value (.prelude "KeySet") (Prelude.KeySet.owned { capacity := 4, bytes := 8, keys := [[1], []] })
#guard !value (.prelude "KeySet") (Prelude.KeySet.owned { capacity := 4, bytes := 8, keys := [[1], [1]] })

-- A storage whose length or capacity is no part of its type.
#guard value (.prelude "Array" [.u64]) (.fullArray [u 1]) && value (.prelude "Array" [.u64]) (.fullArray [u 1, u 2])
#guard value (.prelude "Slots" [.u64]) (storage 1 3 0 [some (u 5), none, none])
#guard value (.prelude "Ring" [.u64]) (storage 1 2 1 [none, some (u 5)])
#guard !value (.prelude "Ring" [.u64]) (storage 1 2 1 [some (u 5), none])

/-! A constant-capacity storage: `len` of `Array<T, N>` and `cap` of
`Slots<T, N>` and `Ring<T, N>` equal the const argument in every state
[TYPE-12, `len constant` and `cap constant`; `HasType.array`]. -/

def sized (shape : String) (n : Nat) : Ty := .prelude shape [.u64] [.lit n]

/-- The value of the array type, by the judgment of the types themselves. -/
example : HasType (Inventory.of []) (sized "Array" 2) (.fullArray [u 1, u 2]) :=
  HasType.array .u64 2 (.full (u 1) (.full (u 2) .nil))
    (.cons _ _ _ _ (.int _ _ _ (by decide)) (.cons _ _ _ _ (.int _ _ _ (by decide)) .nil))

#guard value (sized "Array" 2) (.fullArray [u 1, u 2])
#guard value (sized "Array" 0) (.fullArray [])
#guard value (sized "Slots" 2) (storage 1 2 0 [some (u 5), none])
#guard value (sized "Ring" 2) (storage 1 2 1 [none, some (u 5)])

-- An array of one or three elements is no `Array<u64, 2>`.
#guard !value (sized "Array" 2) (.fullArray [u 1])
#guard !value (sized "Array" 2) (.fullArray [u 1, u 2, u 3])
#guard !value (sized "Array" 0) (.fullArray [u 1])
-- A window of three slots is no `Slots<u64, 2>` and no `Ring<u64, 2>`.
#guard !value (sized "Slots" 2) (storage 1 3 0 [some (u 5), none, none])
#guard !value (sized "Ring" 2) (storage 1 3 0 [some (u 5), none, none])

-- The size is judged wherever a value holds the storage: in an enum's payload,
-- in a cell and in another storage's element.
#guard value (.option (sized "Array" 2)) (.agg false 1 (.full (.fullArray [u 1, u 2]) .nil))
#guard !value (.option (sized "Array" 2)) (.agg false 1 (.full (.fullArray [u 1]) .nil))
#guard value (.prelude "Box" [sized "Ring" 2]) (boxed (storage 1 2 1 [none, some (u 5)]))
#guard !value (.prelude "Box" [sized "Ring" 2]) (boxed (storage 1 3 1 [none, some (u 5), none]))
#guard value (.prelude "Array" [sized "Array" 1] [.lit 2]) (.fullArray [.fullArray [u 1], .fullArray [u 2]])
#guard !value (.prelude "Array" [sized "Array" 1] [.lit 2]) (.fullArray [.fullArray [u 1], .fullArray [u 2, u 3]])

/-! A program's own struct and enum (`HasType.struct_`, `HasType.enum_`): each
field is judged by its declared type, and the payload by the variant the tag
names. -/

def declared : Inventory := Inventory.of [
  ("Row", { fields := [{ name := "id", ty := .u64 }, { name := "cells", ty := sized "Array" 2 }] }),
  ("Choice", { kind := .enum, variants := [
    { name := "Plain" }, { name := "Row", fields := [{ name := "row", ty := .named (.program bundleModule "Row") [] [] [] }] }] })]

def own (name : String) (v : Owned) : Bool :=
  startValue (L3.actualCells declared L3.segmentsLengths) [] (fun _ => Ty.unit)
    (.named (.program bundleModule name) [] [] []) v

-- An enum may declare no variant, and then no value is of its type
-- (`HasType.enum_`): the empty node is a struct's without fields.
def noVariant : Inventory := Inventory.of [("Empty", { kind := .enum })]
#guard !startValue (L3.actualCells noVariant L3.segmentsLengths) [] (fun _ => Ty.unit)
  (.named (.program bundleModule "Empty") [] [] []) (.agg false 0 .nil)

/-- Whether an option's payload of type `name`, the empty node, is a value,
where `Empty` is an enum with no variants and `Fieldless` a struct with no
fields. -/
def emptyPayload (name : String) : Bool :=
  let inv := Inventory.of [("Empty", { kind := .enum }), ("Fieldless", {})]
  startValue (L3.actualCells inv L3.segmentsLengths) [] (fun _ => Ty.unit)
    (.option (.named (.program bundleModule name) [] [] [])) (.agg false 1 (.full (.agg false 0 .nil) .nil))

#guard emptyPayload "Fieldless" && !emptyPayload "Empty"

def aRow (cells : List Owned) : Owned := strct [u 7, .fullArray cells]

#guard own "Row" (aRow [u 1, u 2]) && !own "Row" (aRow [u 1]) && !own "Row" (strct [u 7])
#guard !own "Row" (strct [.int 8 false 7, .fullArray [u 1, u 2]]) && !own "Row" (.agg false 1 .nil)
#guard own "Choice" (.agg false 0 .nil) && own "Choice" (.agg false 1 (.full (aRow [u 1, u 2]) .nil))
#guard !own "Choice" (.agg false 1 .nil) && !own "Choice" (.agg false 2 .nil)
#guard !own "Choice" (.agg false 0 (.full (aRow [u 1, u 2]) .nil))
#guard !own "Choice" (.agg false 1 (.full (aRow [u 1]) .nil))

/-! A run of segments: its boundaries are one more than its segments, from 0
to the number of its elements [OP-13]. -/

def segments : Ty := .prelude "Segments" [.u64]

/-- Whether the machine selects segment `i` of `v`. -/
def selects (v : Owned) (i : Nat) : Bool :=
  let s : Place := .binding ([], 0) "s"
  (selStep actual (fun _ => i) { roots := [(s.root, .owned v)] } (.one s) (.segment segments 0)).isSome

/-- Whether the value is one of `Segments<u64>`, also in its cell. -/
def segmentsValue (v : Owned) : Bool :=
  value segments v && value (.prelude "Box" [segments]) (boxed v)

#guard segmentsValue (L3.segmentsMake [] (u 5))
#guard segmentsValue (L3.segmentsMake [2] (u 5)) && selects (L3.segmentsMake [2] (u 5)) 0
#guard segmentsValue (L3.segmentsMake [2, 0, 3] (u 5))
#guard segmentsValue (segmentRunOf 1 [0, 2] [u 5, u 6])

/-- Whether the fit refuses the value, and with it the start's typing, in its
cell too. -/
def refusedSegments (v : Owned) : Bool :=
  !fitsTy actual segments v && !value segments v && !value (.prelude "Box" [segments]) (boxed v)

-- Boundaries that end past the elements or before their end, and too few of
-- them: the count gives a segment that the machine does not select.
#guard refusedSegments (segmentRunOf 1 [0, 3] [u 5, u 6]) && !selects (segmentRunOf 1 [0, 3] [u 5, u 6]) 0
#guard refusedSegments (segmentRunOf 1 [0, 1] [u 5, u 6]) && !selects (segmentRunOf 1 [0, 1] [u 5, u 6]) 0
#guard refusedSegments (segmentRunOf 2 [0, 2] [u 5, u 6]) && !selects (segmentRunOf 2 [0, 2] [u 5, u 6]) 1
#guard refusedSegments (segmentRunOf 0 [] []) && refusedSegments (segmentRunOf 1 [0, 1, 2] [u 5, u 6])
-- Boundaries that do not start at 0, and ones that go back.
#guard refusedSegments (segmentRunOf 1 [1, 3] [u 5, u 6])
#guard refusedSegments (segmentRunOf 3 [0, 1, 0, 1] [u 5, u 6])

end Values

/-- `main(h: Shared<..>)` reads the state's element at offset 2. A checker
that knows the state's constant length admits it with no test. -/
def readsThird : Lowered :=
  { prog := [{
      params := [("h", "Shared<Slots<u64>>", .own)], locals := [("v", "Slots<u64>", .ref), ("x", "u64", .own)],
      nodes := [
        nd [.atomicBegin "v" (B "h") {}] [1],
        nd [.init "x" (.leaf (bare (via "v" [.index "Slots<u64>" 2]))), .scopeExit []] [2],
        nd [.atomicEnd "v"] [3],
        nd [.scopeExit [["v"]]] [4],
        nd [.scopeExit [["h", "x"]]] [5],
        nd [retStatus 0] []] }] }

-- So a state of another length than its type's stops the machine.
#guard exitOf (ran readsThird (oneState "Slots<u64>" (.fullArray [u 1, u 2, u 3]))) == some 0
#guard (ran readsThird (oneState "Slots<u64>" (.fullArray [u 1, u 2]))).ended.isNone

/-! ## Runs from starts with several objects and references -/

/-- `main(h: t)` releases its handle and returns. -/
def releases (t : T) : Lowered :=
  { prog := [{ params := [("h", t, .own)], nodes := [nd [.scopeExit [["h"]]] [1], nd [retStatus 0] []] }] }

-- The entry ends the last handle of an object whose state holds the last
-- handle of another: both objects end [EXEC-2, STOR-3].
def chain : EntryStart :=
  { args := [("h", .owned (.handle ([], 0)))],
    objects := [object "Ring<Shared>" 1 (storage 1 2 0 [some (.handle ([], 1)), none]), object "u64" 1 (u 5)] }
#guard formedCheck chain
#guard exitOf (ran (releases "Shared<Ring<Shared>>") chain) == some 0
#guard handlesOf (releases "Shared<Ring<Shared>>") chain == (true, [1, 1])
#guard (ran (releases "Shared<Ring<Shared>>") {}).ended.isNone
-- The handle in the state counts.
#guard !formedCheck { chain with objects := chain.objects.set 1 (object "u64" 2 (u 5)) }

-- An object whose state holds its own handle keeps that one [EXEC-2].
def cycle : EntryStart :=
  { args := [("h", .owned (.handle ([], 0)))],
    objects := [object "Link" 2 (.agg false 1 (.full (.handle ([], 0)) .nil))] }
#guard formedCheck cycle
#guard handlesOf (releases "Shared<Link>") cycle == (true, [1, 0])
#guard ((ran (releases "Shared<Link>") cycle).store.root? (.state ([], 0))).isSome

-- The entry ends one of two handles; its caller's keeps the object.
def oneKept : EntryStart := { oneHandle with caller := [("k", .handle ([], 0))], objects := [object "u64" 2 (u 5)] }
#guard formedCheck oneKept
#guard handlesOf releasesHandle oneKept == (true, [1, 0])
#guard oneKept.callerHandles (ran releasesHandle oneKept).store == [([], 0)]
#guard ((ran releasesHandle oneKept).store.root? (.state ([], 0))).isSome

/-- `main(r: &[u8])` returns the element of `r` at offset `i`. -/
def readsAt (i : Nat) : Lowered :=
  { prog := [{
      params := [("r", "Range<u8>", .ref)], locals := [("y", "u8", .own)], row := [rowReads "r"],
      nodes := [
        nd [.init "y" (.leaf (bare (via "r" [.index "Range<u8>" i])))] [1],
        nd [.ret [.agg false 0 [bare (B "y")]] none] []] }] }

/-- Slot `i` of the caller's binding `k`. -/
def slotOf (i : Nat) : Place := (lent "k").below [Layout.slots, i]

def passesRange (base : Place) (elems : List Place) : EntryStart :=
  { args := [("r", .range base.run elems), (entryName "r", .range base.run elems)],
    caller := [("k", storage 3 3 0 [some (.int 8 false 4), some (.int 8 false 6), some (.int 8 false 8)])] }

-- A range over the last two of three bytes: offset 1 is the last of them.
def lastTwo : EntryStart := passesRange (lent "k") [slotOf 1, slotOf 2]
#guard formedCheck lastTwo
#guard exitOf (ran (readsAt 0) lastTwo) == some 6
#guard exitOf (ran (readsAt 1) lastTwo) == some 8
#guard refValid (startWith (readsAt 0) lastTwo).trace (.binding ([], 1) "r")
#guard (ran (readsAt 0) {}).ended.isNone
-- The base of a range and each of its elements lie in the caller's storage.
#guard !formedCheck (passesRange ⟨.binding ([], 1) "k", []⟩ [slotOf 1])
#guard !formedCheck (passesRange (lent "k") [slotOf 1, ⟨.binding ([], 1) "k", [Layout.slots, 2]⟩])

/-! ## Starts no caller can make -/

section
variable {U : Type} [DecidableEq U]

/-- Whether the start passes argument `x` a value of type `t`. -/
def passedValue (tc : TypeCells U) (s : EntryStart) (objectTy : Nat → U) (x : String) (t : U) : Bool :=
  s.args.any fun a => a.1 == x &&
    match a.2 with
    | .owned v => startValue tc s.objects objectTy t v
    | _ => false

/-- The place of a value and those of its first parts. -/
def nearPaths : List Path := [] :: (List.range 4).map fun i => [i]

/-- Whether the value `v` of the caller's binding `x` holds a handle of `o`,
itself or as one of its parts, where no place of `written` covers it. -/
def keepsHandle (written : List Place) (o : ObjId) (x : String) (v : Owned) : Bool :=
  nearPaths.any fun path => decide (v.at? path = some (.handle o)) &&
    written.all fun w => !w.covers ⟨.binding ([], 0) x, path⟩

/-- Whether each frozen object that the argument `h` of parameter `x` reaches
is kept by a handle of the caller's bindings (`keepsHandle`). -/
def argKept (b : Body U) (s : EntryStart) (x : String) (h : Held) : Bool :=
  (h.targets.getD [] ++ h.support.places).all fun q =>
    match q.root with
    | .frozen o => s.caller.any fun y =>
      keepsHandle (if b.row.any (·.path.param == x) then startWrites b s else []) o y.1 y.2
    | _ => true

/-- `FrozenKept` for handles of the caller's bindings, decided. -/
def keptCheck (b : Body U) (s : EntryStart) : Bool :=
  b.params.all fun p => decide (p.2.2 = .own) || s.args.all fun a => a.1 != p.1 || argKept b s p.1 a.2

omit [DecidableEq U] in
theorem kept_of_check {b : Body U} {s : EntryStart} (check : keptCheck b s = true) : FrozenKept b s := by
  intro x t h param arg p reached o root
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp check (x, t, .ref) param) with own | here
  · exact nomatch (of_decide_eq_true own : BindMode.ref = BindMode.own)
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp here (x, h) arg) with other | here
  · simp at other
  have here : argKept b s x h = true := here
  unfold argKept at here
  have here := List.all_eq_true.mp here p (List.mem_append.mpr reached)
  rw [root] at here
  obtain ⟨⟨y, v⟩, mem, kept⟩ := List.any_eq_true.mp here
  unfold keepsHandle at kept
  obtain ⟨path, _, kept⟩ := List.any_eq_true.mp kept
  obtain ⟨handle, free⟩ := Bool.and_eq_true_iff.mp kept
  refine .caller mem (of_decide_eq_true handle) fun w written => ?_
  simpa using List.all_eq_true.mp free w written

/-- What `StartFormed` asks of a start of an entry whose body is `b`, under one
typing of the caller's bindings and of the objects, where the program's named
constants are `constants`, but for the objects' walks, decided. `startFormed_of_check` holds it to `StartFormed`: a condition
added there has to be added here. -/
def startCheck (tc : TypeCells U) (b : Body U) (s : EntryStart) (callerTy : String → U) (objectTy : Nat → U)
    (constants : List (String × U × Owned) := []) : Bool :=
  formedCheck s && keptCheck b s &&
    s.objects.zipIdx.all (fun x => startValue tc s.objects objectTy (objectTy x.2) x.1.value) &&
    s.caller.all (fun x => startValue tc s.objects objectTy (callerTy x.1) x.2 && (!machineName x.1 &&
      (((copyPrefix :: temporaryStarts).all fun w => !w.toList.isPrefixOf x.1.toList) && !namesOpened x.1))) &&
    (b.params.all fun p => decide (p.2.2 = .ref) || passedValue tc s objectTy p.1 p.2.1) &&
    b.params.all fun p => decide (p.2.2 = .own) ||
      s.args.all fun a => a.1 != p.1 || startSelects tc constants s callerTy objectTy b p.1 p.2.1 a.2

theorem checked_start {tc : TypeCells U} {b : Body U} {s : EntryStart} {callerTy : String → U}
    {objectTy : Nat → U} {constants : List (String × U × Owned)}
    (check : startCheck tc b s callerTy objectTy constants = true)
    (walks : ∀ (i : Nat) (x : StartObject), s.objects[i]? = some x → x.walk = releaseWalk tc (objectTy i)) :
    s.Formed ∧ FrozenKept b s ∧ StartTyped tc (some b) constants s callerTy objectTy := by
  unfold startCheck at check
  simp only [Bool.and_eq_true] at check
  obtain ⟨⟨⟨⟨⟨formed, kept⟩, objects⟩, caller⟩, args⟩, refs⟩ := check
  refine ⟨formed_of_check formed, kept_of_check kept, ?_, ?_, ?_, ?_⟩
  · intro i x get
    exact ⟨List.all_eq_true.mp objects (x, i) (List.mk_mem_zipIdx_iff_getElem?.mpr get), walks i x get⟩
  · intro x v mem
    have here := List.all_eq_true.mp caller (x, v) mem
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at here
    refine ⟨here.1, here.2.1, openName_of (fun w reserved is => ?_) here.2.2.2⟩
    have no := List.all_eq_true.mp here.2.2.1 w reserved
    rw [List.isPrefixOf_iff_prefix.mpr is] at no
    cases no
  · intro b' eq x t param
    obtain rfl := Option.some.inj eq
    have here := List.all_eq_true.mp args (x, t, .own) param
    have here : passedValue tc s objectTy x t = true := by simpa using here
    unfold passedValue at here
    obtain ⟨⟨y, h⟩, mem, here⟩ := List.any_eq_true.mp here
    simp only [Bool.and_eq_true, beq_iff_eq] at here
    obtain ⟨rfl, typed⟩ := here
    cases h with
    | owned v => exact ⟨v, mem, typed⟩
    | ref => cases typed
    | range => cases typed
  · intro b' eq x t param h arg
    obtain rfl := Option.some.inj eq
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp refs (x, t, .ref) param) with own | here
    · exact nomatch (of_decide_eq_true own : BindMode.ref = BindMode.own)
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp here (x, h) arg) with other | here
    · simp at other
    · exact here

theorem startFormed_meets_of_check {tc : TypeCells U} {b : Body U} {s : EntryStart} {callerTy : String → U}
    {objectTy : Nat → U} {constants : List (String × U × Owned)}
    (check : startCheck tc b s callerTy objectTy constants = true)
    (walks : ∀ (i : Nat) (x : StartObject), s.objects[i]? = some x → x.walk = releaseWalk tc (objectTy i))
    {meets : (Nat → U) → Prop} (ok : meets objectTy) :
    StartFormed tc (some b) s meets constants := by
  obtain ⟨formed, kept, typed⟩ := checked_start check walks
  exact ⟨formed, fun b' eq => by cases eq; exact kept, callerTy, objectTy, typed, ok⟩

theorem startFormed_of_check {tc : TypeCells U} {b : Body U} {s : EntryStart} {callerTy : String → U}
    {objectTy : Nat → U} {constants : List (String × U × Owned)}
    (check : startCheck tc b s callerTy objectTy constants = true)
    (walks : ∀ (i : Nat) (x : StartObject), s.objects[i]? = some x → x.walk = releaseWalk tc (objectTy i)) :
    StartFormed tc (some b) s (constants := constants) :=
  startFormed_meets_of_check check walks trivial

end

/-- The entry of lowered code. -/
def bodyOf (L : Lowered) : Body T := L.prog.getD 0 {}

/-- `main(r: &Shared<Outer>)` reads the second field of the state the handle
`r` selects names. -/
def readsLentState : Lowered :=
  { prog := [{
      params := [("r", "Shared<Outer>", .ref)], locals := [("v", "Outer", .ref), ("x", "u64", .own)],
      row := [rowReads "r"],
      nodes := [
        nd [.atomicBegin "v" (via "r") {}] [1],
        nd [.init "x" (.leaf (bare (via "v" [.field 1]))), .scopeExit []] [2],
        nd [.atomicEnd "v"] [3],
        nd [.scopeExit [["v"]]] [4],
        nd [retStatus 0] []] }] }

/-- The caller lends its handle of an object whose state is `v`, a `t`. -/
def lendsState (t : T) (v : Owned) : EntryStart := { lentHandle with objects := [object t 1 v] }

def outer : EntryStart := lendsState "Outer" (strct [strct [u 1], u 2])
#guard exitOf (ran readsLentState outer) == some 0
#guard startCheck cells (bodyOf readsLentState) outer (fun _ => "Shared<Outer>") (fun _ => "Outer")

-- The caller's `k` is a `Shared<u64>`, which is no `&Shared<Outer>`'s target
-- [TYPE-8, PROG-3]. The entry stops at its read of the state.
def number : EntryStart := lendsState "u64" (u 5)
#guard (ran readsLentState number).ended.isNone
#guard !startCheck cells (bodyOf readsLentState) number (fun _ => "Shared") (fun _ => "u64")
-- No other typing admits it.
example : ¬ StartFormed cells (some (bodyOf readsLentState)) number := by
  intro ⟨_, _, callerTy, objectTy, typed, _⟩
  have selects := typed.refs _ rfl "r" "Shared<Outer>" List.mem_cons_self (.ref (lent "k")) List.mem_cons_self
  have type : callerTy "k" = "Shared<Outer>" := by
    have here : argPlaced cells (startStore (Ty := T) [] number) (startRootTy [] callerTy objectTy) (bodyOf readsLentState) "r"
        "Shared<Outer>" (.one (lent "k")) = true := by
      unfold startSelects at selects
      dsimp only at selects
      exact (Bool.and_eq_true_iff.mp selects).1
    have placed : RowEdit.selectionPlaced cells (startStore (Ty := T) [] number) (startRootTy [] callerTy objectTy)
        "Shared<Outer>" (.one (lent "k")) = true := by
      rcases Bool.or_eq_true_iff.mp here with part | word
      · exact Bool.or_eq_true_iff.mpr (.inl part)
      · exact (Bool.and_eq_true_iff.mp word).2
    simpa [startRootTy, lent, RowEdit.selectionPlaced, RowEdit.selectionTyped, RowEdit.wordPos, RowEdit.addressTy,
      RowEdit.route] using placed
  have handle : startValue cells number.objects objectTy (callerTy "k") (.handle ([], 0)) = true :=
    (typed.caller "k" _ List.mem_cons_self).1
  have names := startValue_shared handle (x := object "u64" 1 (u 5)) rfl rfl
  rw [type] at names
  have state : cells.state "Shared<Outer>" = some "Outer" := by decide +kernel
  have eq : objectTy 0 = "Outer" := Option.some.inj (names.symm.trans state)
  have fits : fitsTy cells (objectTy 0) (u 5) = true := startValue_fits (typed.objects 0 _ rfl).1
  rw [eq] at fits
  exact absurd fits (by decide +kernel)

-- An element of a storage, and a range of elements, of the parameter's type
-- and of another.
#guard startCheck cells (bodyOf (readsAt 0)) lastTwo (fun _ => "Slots<u8>") (fun _ => "u64")
#guard !startCheck cells { params := [("r", "Range<u64>", .ref)] } lastTwo (fun _ => "Slots<u8>") (fun _ => "u64")
#guard startCheck cells (bodyOf writesThrough) { lastTwo with args := passes "r" (slotOf 1) } (fun _ => "Slots<u8>")
  (fun _ => "u64")
#guard !startCheck cells { params := [("r", "u64", .ref)] } { lastTwo with args := passes "r" (slotOf 1) }
  (fun _ => "Slots<u8>") (fun _ => "u64")

-- A descriptor word of the caller's storage, for a parameter the row only
-- reads [TYPE-2]. The word is no part of a type, so a caller passes it to no
-- parameter the row writes, and as no other type than the word's.
def wordCheck (row : List RowEntry) (t : T) (r q : Place) : Bool :=
  startCheck cells { params := [("r", t, .ref), ("q", "u64", .ref)], row } (copiesFrom r q)
    (fun x => if x == "w" then "Slots<u64>" else "u64") (fun _ => "u64")
#guard wordCheck [rowReads "r", rowWrites "q"] "u64" lentWord (lent "k")
#guard !wordCheck [rowReads "r", rowWrites "q"] "u64" (lent "k") lentWord
#guard !wordCheck [rowReads "r", rowWrites "q"] "u8" lentWord (lent "k")
-- Neither the slots, which stand at the step after the words, nor a step
-- below a number is one.
#guard !wordCheck [rowReads "r", rowWrites "q"] "u64" ((lent "w").below [Layout.slots]) (lent "k")
#guard !wordCheck [rowReads "r", rowWrites "q"] "u64" ((lent "k").below [Layout.len]) (lent "k")

/-! A reference to a named constant selects a part of the type the constant is
declared with [CONST-2, TYPE-8]. -/

/-- `body`, in a program that declares the constant `c` of type `t`, whose
value is `v`. -/
def withConstant (body : Body T) (t : T) (v : Owned) (static : v.releaseWork = false := by decide +kernel) : Lowered :=
  { prog := [{ body with consts := [("c", t)] }], consts := [("c", v)]
    consts_static := by simp [static]
    consts_names := by simp }

/-- The named constants of a program. -/
def constantsOf (L : Lowered) : List (String × T × Owned) := OwnProgram.constants L.prog L.consts

/-- `main(r: &u8)` returns what `r` selects. -/
def readsByte : Body T :=
  { params := [("r", "u8", .ref)], locals := [("y", "u8", .own)], row := [rowReads "r"],
    nodes := [nd [.init "y" (.leaf (bare (via "r")))] [1], nd [.ret [.agg false 0 [bare (B "y")]] none] []] }

/-- The constant's place. -/
def constantAt (path : Path) : Place := ⟨.constant "c", path⟩

/-- What the entry receives: a reference to `q`. -/
def lendsConstant (q : Place) : EntryStart := { args := passes "r" q }

/-- Whether the start is typed where it passes the constant of `L`. -/
def constantCheck (L : Lowered) (s : EntryStart) : Bool :=
  startCheck cells (bodyOf L) s (fun _ => "u8") (fun _ => "u8") (constantsOf L)

def byteConstant : Lowered := withConstant readsByte "u8" (.int 8 false 4)
#guard exitOf (ran byteConstant (lendsConstant (constantAt []))) == some 4
theorem byteConstant_startFormed :
    StartFormed cells (some (bodyOf byteConstant)) (lendsConstant (constantAt []))
      (constants := constantsOf byteConstant) :=
  startFormed_of_check (callerTy := fun _ => "u8") (objectTy := fun _ => "u8") (by decide +kernel)
    fun _ _ h => by simp [lendsConstant] at h

-- A `u64` constant is no `&u8`'s target, under any typing of what the start holds.
def wideConstant : Lowered := withConstant readsByte "u64" (u 4)
#guard !constantCheck wideConstant (lendsConstant (constantAt []))
example : ¬ StartFormed cells (some (bodyOf wideConstant)) (lendsConstant (constantAt []))
    (constants := [("c", "u64", u 4)]) := by
  intro ⟨_, _, callerTy, objectTy, typed, _⟩
  have selects := typed.refs _ rfl "r" "u8" List.mem_cons_self (.ref (constantAt [])) List.mem_cons_self
  have here : argPlaced cells (startStore [("c", "u64", u 4)] (lendsConstant (constantAt [])))
      (startRootTy [("c", "u64", u 4)] callerTy objectTy) (bodyOf wideConstant) "r" "u8"
      (.one (constantAt [])) = true := by
    unfold startSelects at selects
    dsimp only at selects
    exact (Bool.and_eq_true_iff.mp selects).1
  have placed : RowEdit.selectionPlaced cells (startStore [("c", "u64", u 4)] (lendsConstant (constantAt [])))
      (startRootTy [("c", "u64", u 4)] callerTy objectTy) "u8" (.one (constantAt [])) = true := by
    rcases Bool.or_eq_true_iff.mp here with part | word
    · exact Bool.or_eq_true_iff.mpr (.inl part)
    · exact (Bool.and_eq_true_iff.mp word).2
  simp [startRootTy, constantAt, RowEdit.selectionPlaced, RowEdit.selectionTyped, RowEdit.wordPos, RowEdit.addressTy,
    RowEdit.route] at placed
example : constantsOf wideConstant = [("c", "u64", u 4)] := rfl

-- A constant no body declares has no type to be passed as.
#guard !constantCheck { byteConstant with prog := [readsByte] } (lendsConstant (constantAt []))

-- A slot of a constant storage, and a range of its slots, of the parameter's
-- type and of another. The words of the storage are no elements of it.
def storageConstant (body : Body T) : Lowered :=
  withConstant body "Slots<u8>" (storage 2 2 0 [some (.int 8 false 4), some (.int 8 false 6)])
def constantRange (elems : List Place) : EntryStart :=
  { args := [("r", .range (constantAt []).run elems), (entryName "r", .range (constantAt []).run elems)] }
#guard constantCheck (storageConstant readsByte) (lendsConstant (constantAt [Layout.slots, 1]))
#guard exitOf (ran (storageConstant readsByte) (lendsConstant (constantAt [Layout.slots, 1]))) == some 6
#guard !constantCheck (storageConstant { params := [("r", "u64", .ref)] })
  (lendsConstant (constantAt [Layout.slots, 1]))
#guard constantCheck (storageConstant (bodyOf (readsAt 0))) (constantRange [constantAt [Layout.slots, 1]])
#guard exitOf (ran (storageConstant (bodyOf (readsAt 0))) (constantRange [constantAt [Layout.slots, 1]])) == some 6
#guard !constantCheck (storageConstant { params := [("r", "Range<u64>", .ref)] })
  (constantRange [constantAt [Layout.slots, 1]])
#guard !constantCheck (storageConstant (bodyOf (readsAt 0))) (constantRange [constantAt [Layout.len]])

/-- `main(r: &u64, h: Frozen<u64>)` releases `h`, then reads `r`. -/
def readsAfterRelease : Lowered :=
  { prog := [{
      params := [("r", "u64", .ref), ("h", "Shared", .own)], locals := [("y", "u64", .own)], row := [rowReads "r"],
      nodes := [
        nd [.scopeExit [["h"]]] [1],
        nd [.init "y" (.leaf (bare (via "r")))] [2],
        nd [retStatus 0] []] }] }

/-- The cells where `Shared` stands for a handle of a frozen `u64`. -/
def frozenCells : TypeCells T :=
  { cells with
    object := fun t => if t == "Shared" then some (.frozen, "u64") else none }

/-- The value of the frozen object. -/
def frozenValue : Place := ⟨.frozen ([], 0), []⟩

/-- `r` is a reference into a frozen object, whose handles are `h` and those
of the caller's bindings. -/
def lendsFrozen (caller : List (String × Owned)) : EntryStart :=
  { args := [("r", .ref frozenValue), ("h", .owned (.handle ([], 0))), (entryName "r", .ref frozenValue)],
    caller, objects := [⟨.frozen, caller.length + 1, u 5, releaseWalk cells "u64"⟩] }

-- The caller keeps the handle it formed the reference through.
def keepsFrozen : EntryStart := lendsFrozen [("k", .handle ([], 0))]
#guard exitOf (ran readsAfterRelease keepsFrozen) == some 0
#guard startCheck frozenCells (bodyOf readsAfterRelease) keepsFrozen (fun _ => "Shared") (fun _ => "u64")

-- The entry gets the one handle and a reference formed through it. A caller
-- that consumes the handle invalidates the reference [REF-2], so none passes
-- both. The entry stops at its read.
def givesFrozen : EntryStart := lendsFrozen []
#guard (ran readsAfterRelease givesFrozen).ended.isNone
#guard !startCheck frozenCells (bodyOf readsAfterRelease) givesFrozen (fun _ => "Shared") (fun _ => "u64")

/-- Without a binding of the caller no handle is kept. -/
theorem no_caller_keeps {s : EntryStart} (none_ : s.caller = []) {written : List Place} {o : ObjId} :
    ¬ HandleKept s written o := by
  intro kept
  induction kept with
  | caller mem => rw [none_] at mem; cases mem
  | frozen _ _ _ _ ih => exact ih

example (tc : TypeCells T) : ¬ StartFormed tc (some (bodyOf readsAfterRelease)) givesFrozen := fun formed =>
  no_caller_keeps (s := givesFrozen) rfl (formed.kept _ rfl "r" "u64" (.ref frozenValue) List.mem_cons_self List.mem_cons_self
    frozenValue (.inl List.mem_cons_self) _ rfl)

/-- `main(r: &u64, q: &Shared)` stores a new handle where `q` points, which
releases the one there, then reads `r`. -/
def readsAfterStore : Lowered :=
  { prog := [{
      params := [("r", "u64", .ref), ("q", "Shared", .ref)], locals := [("n", "Shared", .own), ("y", "u64", .own)],
      row := [rowReads "r", rowWrites "q"],
      nodes := [
        nd [.share "n" (.leaf (lit (u 6))) "u64"] [1],
        nd [.assign (via "q") (.leaf (mv (B "n"))), .scopeExit []] [2],
        nd [.init "y" (.leaf (bare (via "r")))] [3],
        nd [retStatus 0] []] }] }

/-- The caller lends `k`, which holds a handle of the frozen object, and `r`,
a reference into that object. `others` are its other bindings. -/
def lendsBoth (others : List (String × Owned)) : EntryStart :=
  { args := [("r", .ref frozenValue), ("q", .ref (lent "k")), (entryName "r", .ref frozenValue),
      (entryName "q", .ref (lent "k"))],
    caller := ("k", .handle ([], 0)) :: others,
    objects := [⟨.frozen, others.length + 1, u 5, releaseWalk cells "u64"⟩] }

-- The entry overwrites the only other handle, and stops at its read. Where
-- the caller keeps one more, in a binding or in a part of one, it ends.
#guard (ran readsAfterStore (lendsBoth [])).ended.isNone
#guard !startCheck frozenCells (bodyOf readsAfterStore) (lendsBoth []) (fun _ => "Shared") (fun _ => "u64")
#guard exitOf (ran readsAfterStore (lendsBoth [("j", .handle ([], 0))])) == some 0
#guard startCheck frozenCells (bodyOf readsAfterStore) (lendsBoth [("j", .handle ([], 0))]) (fun _ => "Shared")
  (fun _ => "u64")
#guard startCheck frozenCells (bodyOf readsAfterStore) (lendsBoth [("j", strct [boxed (u 1), .handle ([], 0)])])
  (fun x => if x == "j" then "BoxHandle" else "Shared") (fun _ => "u64")
example (tc : TypeCells T) : ¬ StartFormed tc (some (bodyOf readsAfterStore)) (lendsBoth []) := by
  intro formed
  have none_ : ∀ written : List Place, lent "k" ∈ written → ∀ o, ¬ HandleKept (lendsBoth []) written o := by
    intro written lost o kept
    induction kept with
    | caller mem _ free =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
      have here := free (lent "k") lost
      simp [Place.covers, lent] at here
    | frozen _ _ _ _ ih => exact ih
  have kept := formed.kept _ rfl "r" "u64" (.ref frozenValue) List.mem_cons_self List.mem_cons_self
    frozenValue (.inl List.mem_cons_self) _ rfl
  exact none_ _ (by decide +kernel) _ kept

/-- `main(r: &u64, q: &BoxHandle)` stores `v` in field `i` of what `q`
selects, which releases the value there, then reads `r`. -/
def readsAfterField (i : Nat) (v : Owned) : Lowered :=
  { prog := [{
      params := [("r", "u64", .ref), ("q", "BoxHandle", .ref)], locals := [("y", "u64", .own)],
      row := [rowReads "r", rowWrites "q" [.field i]],
      nodes := [
        nd [.assign (via "q" [.field i]) (.leaf (lit v)), .scopeExit []] [1],
        nd [.init "y" (.leaf (bare (via "r")))] [2],
        nd [retStatus 0] []] }] }

/-- The caller lends `j`, a struct whose second field is the frozen object's
only handle, and a reference into the object. -/
def lendsPart : EntryStart :=
  { args := [("r", .ref frozenValue), ("q", .ref (lent "j")), (entryName "r", .ref frozenValue),
      (entryName "q", .ref (lent "j"))],
    caller := [("j", strct [boxed (u 1), .handle ([], 0)])],
    objects := [⟨.frozen, 1, u 5, releaseWalk cells "u64"⟩] }

-- A write of the field beside the handle leaves it, and one of its own field
-- ends it, so that the entry stops at its read [REF-2, EFF-5].
def partCheck (L : Lowered) : Bool :=
  startCheck frozenCells (bodyOf L) lendsPart (fun _ => "BoxHandle") (fun _ => "u64")
#guard startWrites (bodyOf (readsAfterField 0 (boxed (u 2)))) lendsPart == [(lent "j").below [0]]
#guard exitOf (ran (readsAfterField 0 (boxed (u 2))) lendsPart) == some 0
#guard partCheck (readsAfterField 0 (boxed (u 2)))
#guard (ran (readsAfterField 1 (u 2)) lendsPart).ended.isNone
#guard !partCheck (readsAfterField 1 (u 2))
#guard !startCheck frozenCells { bodyOf (readsAfterField 0 (boxed (u 2))) with row := [rowReads "r", rowWrites "q"] }
  lendsPart (fun _ => "BoxHandle") (fun _ => "u64")

-- An entry that writes a range writes each of its elements.
#guard startWrites { bodyOf (readsAt 0) with row := [rowWrites "r"] } lastTwo == [slotOf 1, slotOf 2]

-- An entry whose row does not reach `r` may overwrite the handle: the call
-- compares no path of `r` with the write [EFF-5].
#guard startCheck frozenCells { bodyOf readsAfterStore with row := [rowWrites "q"] } (lendsBoth [])
  (fun _ => "Shared") (fun _ => "u64")

-- A frozen object's value may hold the handle of another, which it keeps.
example {s : EntryStart} {written : List Place} {z : StartObject} (kept : HandleKept s written ([], 0))
    (outer : s.objects[0]? = some z) (kind : z.kind = .frozen) (holds : z.value = strct [u 1, .handle ([], 1)]) :
    HandleKept s written ([], 1) :=
  .frozen kept outer kind (by rw [holds]; decide +kernel)

/-! The typing holds of the two controls, whose objects have their types'
walks, and the ownership judgment accepts both entries, whatever it asks of
the derivation. -/

theorem one_walk {tc : TypeCells T} {a : StartObject} {objectTy : Nat → T} (h : a.walk = releaseWalk tc (objectTy 0)) :
    ∀ (i : Nat) (x : StartObject), [a][i]? = some x → x.walk = releaseWalk tc (objectTy i)
  | 0, _, get => by cases get; exact h
  | _ + 1, _, get => by simp at get

theorem outer_startFormed : StartFormed cells (some (bodyOf readsLentState)) outer :=
  startFormed_of_check (callerTy := fun _ => "Shared<Outer>") (objectTy := fun _ => "Outer") (by decide +kernel)
    (one_walk rfl)

theorem keepsFrozen_startFormed : StartFormed frozenCells (some (bodyOf readsAfterRelease)) keepsFrozen :=
  startFormed_of_check (callerTy := fun _ => "Shared") (objectTy := fun _ => "u64") (by decide +kernel) (one_walk rfl)

#guard accepted cells (fun _ _ _ => true) readsLentState.prog
#guard accepted frozenCells (fun _ _ _ => true) readsAfterRelease.prog

end OwnFixture.EntryStartTesting
