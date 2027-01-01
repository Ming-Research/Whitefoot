import Whitefoot.OwnProofs.StartAgrees
import Whitefoot.OwnProofs.EntryKeySets
import Whitefoot.EntryHandleTypes
import Whitefoot.OwnProofs.StackOrder
import Whitefoot.OwnProofs.EntryAnchors
import Fixtures.EntryArguments
import Whitefoot.Equality
import Whitefoot.ViewsAgree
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
    have here : argSelection cells (startStore (Ty := T) [] number) (startRootTy [] callerTy objectTy) (bodyOf readsLentState) "r"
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
  have here : argSelection cells (startStore [("c", "u64", u 4)] (lendsConstant (constantAt [])))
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

-- The caller keeps the same handle and object in every case. The
-- declared referent type and the path within the object still matter.
private def frozenSelection (t : T) (h : Held) : Bool :=
  startSelects frozenCells [] keepsFrozen (fun _ => "Shared") (fun _ => "u64")
    (bodyOf readsAfterRelease) "r" t h

#guard frozenSelection "u64" (.ref frozenValue)
#guard !(Held.ref frozenValue).anchored (fun _ => false) { roots := keepsFrozen.roots }
#guard !frozenSelection "Shared" (.ref frozenValue)
#guard !frozenSelection "u64" (.ref (frozenValue.below [0]))
#guard !frozenSelection "u64" (.ref frozenValue [lent "k"])
#guard !startCheck frozenCells
  { bodyOf readsAfterRelease with params := [("r", "Shared", .ref), ("h", "Shared", .own)] }
  keepsFrozen (fun _ => "Shared") (fun _ => "u64")

-- The entry gets the one handle and a reference formed through it. A caller
-- that consumes the handle invalidates the reference [REF-2], so none passes
-- both. The entry stops at its read.
def givesFrozen : EntryStart := lendsFrozen []
#guard (ran readsAfterRelease givesFrozen).ended.isNone
#guard !startCheck frozenCells (bodyOf readsAfterRelease) givesFrozen (fun _ => "Shared") (fun _ => "u64")

-- With no caller the entry itself uses activation zero. Its own h
-- is a candidate by address alone, but cannot stand in for a caller.
private def inheritedHeads (start : EntryStart) (val : Valuation) (recorded : List Place) : List Place :=
  let s : Store := { roots := start.roots }
  RowEdit.writtenHeads (ctxAt frozenCells (fun _ _ => false) (bodyOf readsAfterRelease) 0)
    val s s start.act [] (fun _ => some recorded) (via "r")

example : RowEdit.callerPaths { roots := givesFrozen.roots } = [lent "h"] := by rfl
example (val : Valuation) : inheritedHeads givesFrozen val [] = [] := by rfl
example (val : Valuation) : inheritedHeads givesFrozen val [lent "h"] = [lent "h"] := by rfl
example (val : Valuation) : inheritedHeads keepsFrozen val [] = [lent "k"] := by rfl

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
private theorem no_surviving_loan : ∀ written : List Place, lent "k" ∈ written → ∀ o, ¬ HandleKept (lendsBoth []) written o := by
  intro written lost o kept
  induction kept with
  | caller mem _ free =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
    have here := free (lent "k") lost
    simp [Place.covers, lent] at here
  | frozen _ _ _ _ ih => exact ih

example (tc : TypeCells T) : ¬ StartFormed tc (some (bodyOf readsAfterStore)) (lendsBoth []) := by
  intro formed
  have kept := formed.kept _ rfl "r" "u64" (.ref frozenValue) List.mem_cons_self List.mem_cons_self
    frozenValue (.inl List.mem_cons_self) _ rfl
  exact no_surviving_loan _ (by decide +kernel) _ kept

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

-- At the bare read h has been released. The reference itself has no
-- selectors. Its address type must come from a current caller binding.
private def afterHandle (a : EntryStart) : Store :=
  ({ acts := a.acts, roots := a.roots } : Store).setRoot (.binding a.act "h") none

private def inheritedRead (a : EntryStart) (t : T) : Bool :=
  let c : Ctx T := { tc := frozenCells, body := bodyOf readsAfterRelease, node := 1, pr := fun _ _ => false }
  let nodes : NodeMap Pt T := { startTypes with caller := fun _ => some t }
  let s := afterHandle a
  let rt := stackRootTy readsAfterRelease.prog nodes [] s
  accessHeld c Sym.own s s rt a.act [] { kind := .read, place := frozenValue }
    ⟨.read, [.path ⟨.refParam "r", []⟩], false, some (via "r"), none⟩

private def forwardedSource (a : EntryStart) (t : T) : Bool :=
  let c : Ctx T := { tc := frozenCells, body := bodyOf readsAfterRelease, node := 1, pr := fun _ _ => false }
  let nodes : NodeMap Pt T := { startTypes with caller := fun _ => some t }
  let s := afterHandle a
  sourceTyped c Sym.own s s (stackRootTy readsAfterRelease.prog nodes [] s) a.act [] (fun _ => none)
    (via "r") "u64"

#guard inheritedRead keepsFrozen "Shared"
#guard forwardedSource keepsFrozen "Shared"
#guard inheritedRead lendsPart "BoxHandle"
#guard forwardedSource lendsPart "BoxHandle"
#guard !inheritedRead keepsFrozen "u64"
#guard !forwardedSource keepsFrozen "u64"
#guard !inheritedRead (lendsFrozen [("k", .handle ([], 1))]) "Shared"
#guard !forwardedSource (lendsFrozen [("k", .handle ([], 1))]) "Shared"

-- A local whole-range row exercises the entry boundary. Even with
-- no selected slots, the base still needs the caller's handle type.
private def rangeCells : TypeCells T :=
  { cells with object := fun t => if t == "Shared" then some (.frozen, "Slots<u8>") else none }

private def rangeBody : Body T := { bodyOf (readsAt 0) with row := [rowWrites "r"] }

private def frozenRange (es : List Place) : EntryStart :=
  { passesRange frozenValue es with
    caller := [("k", .handle ([], 0))]
    objects := [⟨.frozen, 1, storage 1 1 0 [some (.int 8 false 4)], releaseWalk rangeCells "Slots<u8>"⟩] }

private def rangeSource (t : T) : Bool :=
  let a := frozenRange []
  let c : Ctx T := { tc := rangeCells, body := rangeBody, node := 0, pr := fun _ _ => false }
  let nodes : NodeMap Pt T := { startTypes with caller := fun _ => some t }
  let s : Store := { acts := a.acts, roots := a.roots }
  sourceTyped c Sym.own s s (stackRootTy [rangeBody] nodes [] s) a.act [] (fun _ => none)
    (via "r") "Range<u8>"

#guard formedCheck (frozenRange [])
#guard keptCheck rangeBody (frozenRange [])
#guard startCheck rangeCells rangeBody (frozenRange []) (fun _ => "Shared") (fun _ => "Slots<u8>")
#guard startCheck cells rangeBody (passesRange (lent "k") []) (fun _ => "Slots<u8>") (fun _ => "u64")
#guard (startWrites rangeBody (frozenRange [])).isEmpty
#guard startWrites rangeBody (frozenRange [frozenValue.below [Layout.slots, 0]]) ==
  [frozenValue.below [Layout.slots, 0]]
#guard (Sel.elems frozenValue.run []).inFrozen
#guard rangeSource "Shared"
#guard !rangeSource "u64"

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

namespace SiblingWrite

private def body := bodyOf (readsAfterField 0 (boxed (u 2)))
private def before : Store := { roots := lendsPart.roots }
private def field := (lent "j").below [0]
private def head := (lent "j").below [1]
private def after := before.setRoot (lent "j").root
  (some (.owned (strct [boxed (u 2), .handle ([], 0)])))
private def types : Root → Option T
  | .binding ([], 0) "j" => some "BoxHandle"
  | _ => none

#guard before.get? (lent "j") != after.get? (lent "j")
#guard before.get? head == after.get? head
#guard RowEdit.handleHead frozenCells after types head == some (([], 0), "u64")
#guard !(startWrites body lendsPart).any (·.covers head)
#guard (startWrites (bodyOf (readsAfterField 1 (u 2))) lendsPart).any (·.covers head)

private theorem edit : HostPlaces.Written [field] before after :=
  .put (v := .owned (boxed (u 2))) List.mem_cons_self (by intro c eq; cases eq) rfl (.refl _)

/-- The write changes the root. Its sibling still supplies the address
type for both the live holder and the parameter's saved binding. -/
example : EntriesTyped.FrozenBinding frozenCells after types lendsPart.act "r" "u64" ∧
    EntriesTyped.FrozenBinding frozenCells after types lendsPart.act (entryName "r") "u64" := by
  obtain ⟨formed, kept, typed⟩ := checked_start (constants := []) (tc := frozenCells) (b := body) (s := lendsPart)
    (callerTy := fun _ => "BoxHandle") (objectTy := fun _ => "u64") (by decide +kernel) (one_walk rfl)
  have roots : ∀ r h, lendsPart.Holds r h → before.root? r = some h :=
    fun _ _ held => Store.root?_of_mem formed.nodup_roots (EntryStart.mem_of_holds held)
  have decl : ∀ x v, (x, v) ∈ lendsPart.caller → types (.binding ([], 0) x) = some "BoxHandle" := by
    intro x v mem
    cases List.mem_singleton.mp mem
    rfl
  obtain ⟨q, k, src, live, headTy, replay⟩ := HandleOrigin.frozen_position
    (z := .one frozenValue) (o := ([], 0)) (h := .ref frozenValue) (x := "r") (t := "u64")
    formed typed kept roots decl List.mem_cons_self List.mem_cons_self rfl rfl
  have old : EntryAnchors.TypedSelection frozenCells body lendsPart "r" before types "u64" (.one frozenValue) :=
    fun _ => ⟨q, k, "u64", src, live, headTy, replay⟩
  have current : EntryAnchors.TypedSelection frozenCells body lendsPart "r" after types "u64" (.one frozenValue) := by
    refine EntryKeys.written_selection old rfl edit ?_ ?_ (fun _ _ _ => rfl)
    · intro p mem
      cases List.mem_singleton.mp mem
      rfl
    · intro p mem
      cases List.mem_singleton.mp mem
      exact ⟨field, List.mem_cons_self, rfl⟩
  exact ⟨current.binding (h := .ref frozenValue) rfl rfl rfl,
    current.binding (h := .ref frozenValue) rfl rfl rfl⟩

end SiblingWrite

-- #2321's loan has no handle in the entry activation or in its selectors.
private def lentFrozen : EntryStart :=
  { args := passes "r" frozenValue
    caller := [("keep", .handle ([], 0))]
    objects := [{ object "u64" 1 (u 9) with kind := .frozen }] }

private def loanBody : Body T := { params := [("r", "u64", .ref)], row := [rowReads "r"] }

private theorem loanFormed : lentFrozen.Formed := formed_of_check (by decide +kernel)

private def loanCode : Started Lowered := ⟨{ prog := [loanBody] }, lentFrozen, loanFormed⟩

private def loanTypes : NodeMap Pt T := { startTypes with
  caller := fun x => if x == "keep" then some "Shared" else none }

private abbrev loanStore := (Machine.start loanCode : Machine Pt).store

example : ∃ obj, (Machine.start loanCode : Machine Pt).obj? ([], 0) = some obj ∧ obj.kind = .frozen :=
  StackOrder.frozen_at_start (c := loanCode) ⟨0, _, rfl, rfl, rfl⟩

#guard !selectorRootsLive (fun _ => false) loanStore (.ref frozenValue)

example : EntryAnchors.Supports loanBody lentFrozen loanStore "r" (.ref frozenValue) ∧
    ∃ q k, EntryAnchors.ProtectedBy loanBody lentFrozen "r" loanStore q k frozenValue ∧
      RowEdit.handleHead frozenCells loanStore (stackRootTy [loanBody] loanTypes [] loanStore) q =
        some (k, "u64") ∧
      EntriesTyped.SupportedPosition frozenCells loanStore (stackRootTy [loanBody] loanTypes [] loanStore)
        "u64" (.one frozenValue) := by
  obtain ⟨formed, kept, typed⟩ := checked_start (constants := []) (tc := frozenCells) (b := loanBody) (s := lentFrozen)
    (callerTy := fun _ => "Shared") (objectTy := fun _ => "u64") (by decide +kernel) (one_walk rfl)
  have roots : ∀ r h, lentFrozen.Holds r h → loanStore.root? r = some h :=
    fun _ _ held => Machine.start_root?_of_holds (c := loanCode) held
  have decl : ∀ x v, (x, v) ∈ lentFrozen.caller →
      stackRootTy [loanBody] loanTypes [] loanStore (.binding ([], 0) x) = some "Shared" := by
    intro x v mem
    cases List.mem_singleton.mp mem
    rfl
  have par : ("r", "u64", BindMode.ref) ∈ loanBody.params := List.mem_cons_self
  have arg : ("r", Held.ref frozenValue) ∈ lentFrozen.args := List.mem_cons_self
  obtain ⟨q, k, source, live, head, replay⟩ := HandleOrigin.frozen_position
    (z := .one frozenValue) (o := ([], 0)) formed typed kept roots decl par arg rfl rfl
  exact ⟨EntryAnchors.supports kept roots par arg (by intro _ mem; cases mem),
    q, k, ⟨rfl, source, live⟩, head, replay _ _ .refl head⟩

private abbrev loanRT := stackRootTy [loanBody] loanTypes [] loanStore

-- The stack admits this reference but has no type for its root.
-- Only the caller's declaration distinguishes the two proposed types.
#guard argPlaced frozenCells loanStore loanRT loanBody "r" "u64" (.one frozenValue)
#guard (loanRT frozenValue.root).isNone
#guard !argSelection frozenCells loanStore loanRT loanBody "r" "u64" (.one frozenValue)
#guard argSelection frozenCells (startStore (Ty := T) [] lentFrozen)
  (startRootTy [] (fun _ => "Shared") (fun _ => "u64")) loanBody "r" "u64" (.one frozenValue)
#guard !argSelection frozenCells (startStore (Ty := T) [] lentFrozen)
  (startRootTy [] (fun _ => "Shared") (fun _ => "Shared")) loanBody "r" "u64" (.one frozenValue)

/-- The handle the caller keeps supports the reference in every store, which
records none. -/
private theorem lent_live {b : Body T} {start : EntryStart} (kept : HandleKept start (startWrites b start) ([], 0))
    (s : Store) : selectorRootsLive (lentObjects (some b) start) s (.ref frozenValue) = true := by
  refine Anchors.live_iff.mpr ⟨fun _ mem => (by cases mem), Anchors.anchored_iff.mpr fun z mem _ =>
    .inl ⟨([], 0), ?_, ?_⟩⟩
  · exact (by decide +kernel : ∀ z ∈ (Held.ref frozenValue).named, z.root = .frozen ([], 0)) z mem
  · unfold lentObjects
    exact (@decide_eq_true_iff _ (Classical.propDecidable _)).mpr ⟨b, rfl, kept⟩

private theorem loanArguments :
    EntryArguments frozenCells loanStore loanRT loanBody lentFrozen.act lentFrozen.args
      (fun _ h => ∀ a ∈ h.selectors, selectorBacked (loanStore.get? a) = true) := by
  have only : ∀ x t, (x, t, BindMode.ref) ∈ loanBody.params → x = "r" ∧ t = "u64" := by
    intro x t mem
    cases List.mem_singleton.mp mem
    exact ⟨rfl, rfl⟩
  have arg : ∀ v, ("r", v) ∈ lentFrozen.args → v = .ref frozenValue := by
    intro v mem
    rcases List.mem_cons.mp mem with first | last
    · exact (Prod.mk.inj first).2
    · exact absurd (Prod.mk.inj (List.mem_singleton.mp last)).1 (by decide +kernel)
  refine ⟨⟨rfl, by decide +kernel, ?_, ⟨?_, ?_, ?_, ?_⟩, by decide +kernel⟩, ?_, ?_, ?_⟩
  · intro x t mem v hv
    obtain ⟨rfl, rfl⟩ := only x t mem
    obtain rfl := arg v hv
    exact ⟨.one frozenValue, rfl, by decide +kernel⟩
  · intro x t mem
    cases List.mem_singleton.mp mem
  · intro x t mem v hv
    obtain ⟨rfl, rfl⟩ := only x t mem
    obtain rfl := arg v hv
    exact ⟨.inl ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, rfl⟩
  · intro x t mem v hv a ha
    obtain ⟨rfl, rfl⟩ := only x t mem
    obtain rfl := arg v hv
    cases ha
  · intro x t mem write
    obtain ⟨rfl, rfl⟩ := only x t mem
    cases write
  · rintro q ⟨p, mem, e, saved, sel⟩
    obtain rfl := List.mem_singleton.mp mem
    change some (Held.ref frozenValue) = some e at saved
    cases saved
    cases sel
  · intro q mem
    cases mem
  · intro q mem
    cases mem

/-- At the installed machine the loan needs only the declared object
type beside the stack. The caller's handle is absent from the selectors. -/
example : argSelection frozenCells loanStore
    (HandleTypes.withFrozen loanRT (lentFrozen.creations loanTypes.object)) loanBody "r" "u64" (.one frozenValue) = true := by
  obtain ⟨formed, _, typed⟩ := checked_start (constants := []) (tc := frozenCells) (b := loanBody) (s := lentFrozen)
    (callerTy := fun _ => "Shared") (objectTy := fun _ => "u64") (by decide +kernel) (one_walk rfl)
  have decl : ∀ i obj, lentFrozen.objects[i]? = some obj → loanTypes.object i = some "u64" := by
    intro i obj get
    have bound : i < 1 := (List.getElem?_eq_some_iff.mp get).1
    obtain rfl : i = 0 := by omega
    rfl
  exact HandleOrigin.entry_selection (h := .ref frozenValue) formed typed
    (EntryCreationTypes.canonical (nodes := loanTypes) (ot := fun _ => "u64") decl)
    (fun _ _ held => Machine.start_root?_of_holds (c := loanCode) held)
    List.mem_cons_self List.mem_cons_self rfl (by decide +kernel)

/-- So the entry's arguments have the support each later frame asks of them. -/
example :
    EntryArguments frozenCells loanStore loanRT loanBody lentFrozen.act lentFrozen.args
      (LiveSupport (lentObjects (some loanBody) lentFrozen) loanStore) :=
  { loanArguments with
    values := { loanArguments.values with
      selectors := fun x t mem v hv => by
        cases List.mem_singleton.mp mem
        have eq : v = .ref frozenValue := by
          rcases List.mem_cons.mp hv with first | last
          · exact (Prod.mk.inj first).2
          · exact absurd (Prod.mk.inj (List.mem_singleton.mp last)).1 (by decide +kernel)
        rw [eq]
        exact lent_live (.caller (path := []) List.mem_cons_self rfl (by decide +kernel)) _ } }

example :
    EntryArguments frozenCells loanStore loanRT loanBody lentFrozen.act lentFrozen.args
      (EntryAnchors.Supports loanBody lentFrozen loanStore) ∧
    ArgumentValues frozenCells (StartState.before loanCode) loanRT loanBody lentFrozen.args
      (EntryAnchors.Supports loanBody lentFrozen (StartState.before loanCode)) :=
  Kernel.EntryArguments.external (c := loanCode) loanArguments (kept_of_check (by decide +kernel))

example : EntriesTyped.FrozenBinding frozenCells loanStore loanRT lentFrozen.act "r" "u64" ∧
    EntriesTyped.FrozenBinding frozenCells loanStore loanRT lentFrozen.act (entryName "r") "u64" := by
  obtain ⟨formed, kept, typed⟩ := checked_start (constants := []) (tc := frozenCells) (b := loanBody) (s := lentFrozen)
    (callerTy := fun _ => "Shared") (objectTy := fun _ => "u64") (by decide +kernel) (one_walk rfl)
  refine HandleOrigin.frozen_bindings formed typed kept
    (fun _ _ held => Machine.start_root?_of_holds (c := loanCode) held) ?_ loanArguments.toEntryInputs List.mem_cons_self
  intro x v mem
  cases List.mem_singleton.mp mem
  rfl

example (val : Valuation) :
    EntryAnchors.InitialFrame frozenCells val loanStore (Machine.start loanCode : Machine Pt).trace
      loanRT loanBody lentFrozen ∧
    EntriesTyped.FrameBindings frozenCells loanStore loanRT loanBody lentFrozen.act (entryState loanBody) ∧
    EntryAnchors.TypedSelection frozenCells loanBody lentFrozen "r" loanStore loanRT "u64" (.one frozenValue) := by
  obtain ⟨_, kept, typed⟩ := checked_start (constants := []) (tc := frozenCells) (b := loanBody) (s := lentFrozen)
    (callerTy := fun _ => "Shared") (objectTy := fun _ => "u64") (by decide +kernel) (one_walk rfl)
  have decl : ∀ x v, (x, v) ∈ lentFrozen.caller → loanRT (.binding ([], 0) x) = some "Shared" := by
    intro x v mem
    cases List.mem_singleton.mp mem
    rfl
  obtain ⟨frame, bindings, refs⟩ := HandleOrigin.external_entry (c := loanCode) typed kept decl loanArguments.toEntryInputs val
  obtain ⟨h, z, arg, _, sel, _, _, position⟩ := refs "r" "u64" List.mem_cons_self
  have atArg : h = .ref frozenValue := by
    have lookup : some (Held.ref frozenValue) = some h := EntryStart.lookup_of_mem loanFormed.args arg
    exact (Option.some.inj lookup).symm
  subst h
  obtain rfl : Sel.one frozenValue = z := Option.some.inj sel
  exact ⟨frame, bindings, position⟩

example (R : SeqRun (Started Lowered) Pt T) (cellsEq : R.tc = frozenCells)
    (g : Frame Pt) (act : g.act = lentFrozen.act) :
    EntryKeys.ExternalKeys R loanBody lentFrozen loanStore [g] := by
  apply EntryKeys.external_start loanCode R (rt := loanRT) act
  · rw [cellsEq]
    exact loanArguments.toEntryInputs
  · exact kept_of_check (by decide +kernel)

namespace LentWindow

/-! A body whose declared `writes(r[lo..hi])` chapter 7 keeps as `writes(r)`,
the steps before the first position, may receive a frozen window: with an
empty interval it writes nothing. The base of the entry condition holds there
and gives the whole frame. The condition that the body may write each place its
row covers does not. -/

example : staticSteps [.range "lo" "hi"] = [] := rfl

/-- The cells where `Shared` stands for a handle of a frozen window. -/
private def windowCells : TypeCells T :=
  { cells with object := fun t => if t == "Shared" then some (.frozen, "Slots<u64>") else none }

private def body : Body T :=
  { params := [("r", "Slots<u64>", .ref)], row := [rowWrites "r"], nodes := [nd [retStatus 0] []] }

/-- The caller keeps the handle of a frozen window with one filled slot and
lends the window itself. -/
private def start : EntryStart :=
  { args := passes "r" frozenValue
    caller := [("keep", .handle ([], 0))]
    objects := [⟨.frozen, 1, slotsOf (u 1) (u 2), releaseWalk windowCells "Slots<u64>"⟩] }

private theorem formed : start.Formed := formed_of_check (by decide +kernel)

private def code : Started Lowered := ⟨{ prog := [body] }, start, formed⟩

private abbrev store := (Machine.start code : Machine Pt).store

private abbrev types := stackRootTy [body] loanTypes [] store

private theorem inputs : EntryInputs windowCells store types body start.act start.args
    (fun _ h => ∀ a ∈ h.selectors, selectorBacked (store.get? a) = true) := by
  have only : ∀ x t, (x, t, BindMode.ref) ∈ body.params → x = "r" ∧ t = "Slots<u64>" := by
    intro x t mem
    cases List.mem_singleton.mp mem
    exact ⟨rfl, rfl⟩
  have arg : ∀ v, ("r", v) ∈ start.args → v = .ref frozenValue := by
    intro v mem
    rcases List.mem_cons.mp mem with first | last
    · exact (Prod.mk.inj first).2
    · exact absurd (Prod.mk.inj (List.mem_singleton.mp last)).1 (by decide +kernel)
  refine ⟨rfl, by decide +kernel, ?_, ⟨?_, ?_, ?_, ?_⟩, by decide +kernel⟩
  · intro x t mem v hv
    obtain ⟨rfl, rfl⟩ := only x t mem
    obtain rfl := arg v hv
    exact ⟨.one frozenValue, rfl, by decide +kernel⟩
  · intro x t mem
    cases List.mem_singleton.mp mem
  · intro x t mem v hv
    obtain ⟨rfl, rfl⟩ := only x t mem
    obtain rfl := arg v hv
    exact ⟨.inl ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, rfl⟩
  · intro x t mem v hv a ha
    obtain ⟨rfl, rfl⟩ := only x t mem
    obtain rfl := arg v hv
    cases ha
  · intro x t mem _ q ks hq
    obtain ⟨rfl, rfl⟩ := only x t mem
    cases arg _ hq
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

example (val : Valuation) :
    EntryAnchors.InitialFrame windowCells val store (Machine.start code : Machine Pt).trace types body start ∧
    EntriesTyped.FrameBindings windowCells store types body start.act (entryState body) := by
  obtain ⟨_, kept, typed⟩ := checked_start (constants := []) (tc := windowCells) (b := body) (s := start)
    (callerTy := fun _ => "Shared") (objectTy := fun _ => "Slots<u64>") (by decide +kernel) (one_walk rfl)
  have decl : ∀ x v, (x, v) ∈ start.caller → types (.binding ([], 0) x) = some "Shared" := by
    intro x v mem
    cases List.mem_singleton.mp mem
    rfl
  obtain ⟨frame, bindings, _⟩ := HandleOrigin.external_entry (c := code) typed kept decl inputs val
  exact ⟨frame, bindings⟩

example (rt : Root → Option T) (support : String → Held → Prop) :
    ¬ EntryArguments windowCells store rt body start.act start.args support := by
  intro h
  have written : (writeEntryPlaces store body start.act).contains frozenValue = true := by decide +kernel
  exact h.unfrozen _ (List.contains_iff_mem.mp written) ([], 0) rfl

end LentWindow

#guard !heldFits (fun _ => false) frozenCells loanStore [] loanBody "r" (.ref frozenValue)
#guard !heldFits (· == ([], 1)) frozenCells loanStore [] loanBody "r" (.ref frozenValue)
#guard heldFits (· == ([], 0)) frozenCells loanStore [] loanBody "r" (.ref frozenValue)

-- The caller's handle is `k`'s, whichever store the entry has reached. Where
-- the entry's row writes `k`, or the caller has none, nothing supports `r`.
private theorem keeps_k : HandleKept keepsFrozen (startWrites (bodyOf readsAfterRelease) keepsFrozen) ([], 0) :=
  .caller (path := []) List.mem_cons_self rfl (by decide +kernel)

example (s : Store) : selectorRootsLive (lentObjects (some (bodyOf readsAfterRelease)) keepsFrozen) s
    (.ref frozenValue) = true := lent_live keeps_k s

example : ¬ selectorRootsLive (lentObjects (some (bodyOf readsAfterRelease)) givesFrozen)
    { roots := givesFrozen.roots } (.ref frozenValue) = true := by
  intro live
  have inside := Anchors.anchored_iff.mp (Anchors.live_iff.mp live).2 frozenValue (by decide +kernel) rfl
  rcases inside with ⟨o, _, is⟩ | ⟨_, mem, _⟩
  · unfold lentObjects at is
    obtain ⟨_, _, kept⟩ := (@decide_eq_true_iff _ (Classical.propDecidable _)).mp is
    exact no_caller_keeps (s := givesFrozen) rfl kept
  · cases mem

private def keptTypes : Root → Option T :=
  stackRootTy readsAfterRelease.prog { startTypes with caller := fun _ => some "Shared" }
    [] (afterHandle keepsFrozen)

/-- Removing the other handle leaves the very same typed source for the
reference, even though it has no selector of its own. -/
example : ∃ q k, EntryAnchors.ProtectedBy (bodyOf readsAfterRelease) keepsFrozen "r"
    (afterHandle keepsFrozen) q k frozenValue ∧
    RowEdit.handleHead frozenCells (afterHandle keepsFrozen) keptTypes q = some (k, "u64") ∧
    EntriesTyped.SupportedPosition frozenCells (afterHandle keepsFrozen) keptTypes "u64"
      (.one frozenValue) := by
  let s : Store := { roots := keepsFrozen.roots }
  obtain ⟨formed, kept, typed⟩ := checked_start (constants := []) (tc := frozenCells) (b := bodyOf readsAfterRelease)
    (s := keepsFrozen) (callerTy := fun _ => "Shared") (objectTy := fun _ => "u64")
    (by decide +kernel) (one_walk rfl)
  have roots : ∀ r h, keepsFrozen.Holds r h → s.root? r = some h :=
    fun _ _ held => Store.root?_of_mem formed.nodup_roots (EntryStart.mem_of_holds held)
  obtain ⟨q, k, src, live, head, replay⟩ := HandleOrigin.frozen_position
    (rt := keptTypes) (z := .one frozenValue) (o := ([], 0))
    (h := .ref frozenValue) (x := "r") (t := "u64")
    formed typed kept roots (fun _ _ _ => rfl) List.mem_cons_self List.mem_cons_self rfl rfl
  have same : (afterHandle keepsFrozen).root? q.root = s.root? q.root := by
    obtain ⟨x, v, mem, eq, _⟩ := src.caller
    cases List.mem_singleton.mp mem
    rw [eq]
    rfl
  have values : Anchors.ValuesKept s (afterHandle keepsFrozen) := .of_roots rfl
  have current : RowEdit.handleHead frozenCells (afterHandle keepsFrozen) keptTypes q =
      some (k, "u64") := (RowEdit.handleHead_root same rfl).trans head
  have prior : EntriesTyped.PositionAt frozenCells s keptTypes q k "u64" "u64" (.one frozenValue) :=
    ⟨head, replay⟩
  have later := prior.moved values (RowOperands.get_congr same) current
  exact ⟨q, k, ⟨rfl, src, live.moved values (RowOperands.get_congr same)⟩,
    later.head, later.current⟩

-- A second step binds a local alias without adding a selector. The
-- saved parameter and the alias use the original caller position.
private def aliasStore : Store :=
  (afterHandle keepsFrozen).setRoot (.binding keepsFrozen.act "alias") (some (.ref frozenValue))

/-- The parameter fits after the release of `h` and the forming of the alias. -/
example : heldFits (lentObjects (some (bodyOf readsAfterRelease)) keepsFrozen) frozenCells aliasStore []
    (bodyOf readsAfterRelease) "r" (.ref frozenValue) = true := by
  have shape : selFitsExcept frozenCells aliasStore [] "u64" (Held.ref frozenValue).sel? = true := by decide +kernel
  have live := lent_live keeps_k aliasStore
  exact (show (selFitsExcept frozenCells aliasStore [] "u64" (Held.ref frozenValue).sel? &&
    selectorRootsLive (lentObjects (some (bodyOf readsAfterRelease)) keepsFrozen) aliasStore
      (.ref frozenValue)) = true from Bool.and_eq_true_iff.mpr ⟨shape, live⟩)

example : EntriesTyped.FrozenBinding frozenCells aliasStore keptTypes keepsFrozen.act "alias" "u64" ∧
    EntriesTyped.FrozenBinding frozenCells aliasStore keptTypes keepsFrozen.act (entryName "r") "u64" := by
  let s : Store := { roots := keepsFrozen.roots }
  let b := bodyOf readsAfterRelease
  obtain ⟨formed, kept, typed⟩ := checked_start (constants := []) (tc := frozenCells) (b := b)
    (s := keepsFrozen) (callerTy := fun _ => "Shared") (objectTy := fun _ => "u64")
    (by decide +kernel) (one_walk rfl)
  have roots : ∀ r h, keepsFrozen.Holds r h → s.root? r = some h :=
    fun _ _ held => Store.root?_of_mem formed.nodup_roots (EntryStart.mem_of_holds held)
  obtain ⟨q, k, src, live, head, replay⟩ := HandleOrigin.frozen_position
    (rt := keptTypes) (z := .one frozenValue) (o := ([], 0))
    (h := .ref frozenValue) (x := "r") (t := "u64")
    formed typed kept roots (fun _ _ _ => rfl) List.mem_cons_self List.mem_cons_self rfl rfl
  let atStore := fun u => EntryAnchors.TypedSelection frozenCells b keepsFrozen "r" u keptTypes
    "u64" (.one frozenValue)
  have initial : atStore s := fun _ => ⟨q, k, "u64", src, live, head, replay⟩
  have step : ∀ u v : Store, atStore u → Anchors.ValuesKept u v →
      v.root? (Root.binding ([], 0) "k") = u.root? (Root.binding ([], 0) "k") → atStore v := by
    intro u v before values same
    have root : ∀ a i, EntryAnchors.Source keepsFrozen (startWrites b keepsFrozen) a i →
        v.root? a.root = u.root? a.root := by
      intro a i origin
      obtain ⟨x, w, mem, eq, _⟩ := origin.caller
      cases List.mem_singleton.mp mem
      rw [eq]
      exact same
    exact EntryAnchors.TypedSelection.used before rfl values
      (fun a i origin get => (RowOperands.get_congr (p := a) (root a i origin)).trans get)
      (fun a i h => RowOperands.addressTy_congr (root a i h.source) rfl)
  have after := step s (afterHandle keepsFrozen) initial (.of_roots rfl) rfl
  have alias := step _ aliasStore after (.of_roots rfl) rfl
  exact ⟨EntryAnchors.TypedSelection.binding (h := .ref frozenValue) alias rfl rfl rfl,
    EntryAnchors.TypedSelection.binding (h := .ref frozenValue) alias rfl rfl rfl⟩

private def rangeTypes : Root → Option T
  | .binding _ _ => some "Shared"
  | _ => none

example : EntriesTyped.SupportedPosition rangeCells { roots := (frozenRange []).roots }
    rangeTypes
    "Range<u8>" (.elems frozenValue.run []) := by
  let s : Store := { roots := (frozenRange []).roots }
  obtain ⟨formed, kept, typed⟩ := checked_start (constants := []) (tc := rangeCells) (b := rangeBody) (s := frozenRange [])
    (callerTy := fun _ => "Shared") (objectTy := fun _ => "Slots<u8>") (by decide +kernel) (one_walk rfl)
  have roots : ∀ r h, (frozenRange []).Holds r h → s.root? r = some h :=
    fun _ _ held => Store.root?_of_mem formed.nodup_roots (EntryStart.mem_of_holds held)
  obtain ⟨_, _, _, _, head, replay⟩ := HandleOrigin.frozen_position
    (rt := rangeTypes) (z := .elems frozenValue.run []) (o := ([], 0))
    (h := .range frozenValue.run []) (x := "r") (t := "Range<u8>")
    formed typed kept roots (fun _ _ _ => rfl) List.mem_cons_self List.mem_cons_self rfl rfl
  exact replay _ _ .refl head

theorem outer_startFormed : StartFormed cells (some (bodyOf readsLentState)) outer :=
  startFormed_of_check (callerTy := fun _ => "Shared<Outer>") (objectTy := fun _ => "Outer") (by decide +kernel)
    (one_walk rfl)

theorem keepsFrozen_startFormed : StartFormed frozenCells (some (bodyOf readsAfterRelease)) keepsFrozen :=
  startFormed_of_check (callerTy := fun _ => "Shared") (objectTy := fun _ => "u64") (by decide +kernel) (one_walk rfl)

/-- The original parameter has its source at entry. Requiring the same
support as a used parameter would reject it in every store. -/
example (s : Store) :
    let b := { bodyOf readsAfterStore with row := [rowWrites "q"] }
    EntryAnchors.Supports b (lendsBoth []) { roots := (lendsBoth []).roots } "r" (.ref frozenValue) ∧
    ¬ LiveSupport (lentObjects (some b) (lendsBoth [])) s "r" (.ref frozenValue) := by
  intro b
  have formed : StartFormed frozenCells (some b) (lendsBoth []) :=
    startFormed_of_check (callerTy := fun _ => "Shared") (objectTy := fun _ => "u64")
      (by decide +kernel) (one_walk rfl)
  refine ⟨EntryAnchors.supports (ty := "u64") (formed.kept b rfl)
    (fun _ _ held => EntryStart.lookup_of_mem formed.formed.nodup_roots (EntryStart.mem_of_holds held))
    List.mem_cons_self List.mem_cons_self (fun _ mem => by cases mem), ?_⟩
  intro live
  have stands := Anchors.anchored_iff.mp (Anchors.live_iff.mp live).2 frozenValue List.mem_cons_self rfl
  rcases stands with ⟨o, _, lent⟩ | ⟨q, mem, _⟩
  · unfold lentObjects at lent
    obtain ⟨body, eq, kept⟩ := (@decide_eq_true_iff _ (Classical.propDecidable _)).mp lent
    cases eq
    exact no_surviving_loan _ (by decide +kernel) o kept
  · cases mem

example (s : Store) :
    LiveSupport (lentObjects (some (bodyOf readsAfterRelease)) keepsFrozen) s "r" (.ref frozenValue) :=
  EntryAnchors.live_of_used (ty := "u64") (keepsFrozen_startFormed.kept _ rfl)
    List.mem_cons_self List.mem_cons_self rfl (fun _ mem => by cases mem)

/-- The unused entry copy can recover its original source at entry even
though the write to q need not preserve that source. -/
theorem unused_copy_source :
    ∃ q k, EntryAnchors.Source (lendsBoth []) [] q k ∧
      EntryAnchors.Live { roots := (lendsBoth []).roots } q k frozenValue := by
  let b := { bodyOf readsAfterStore with row := [rowWrites "q"] }
  have formed : StartFormed frozenCells (some b) (lendsBoth []) :=
    startFormed_of_check (callerTy := fun _ => "Shared") (objectTy := fun _ => "u64")
      (by decide +kernel) (one_walk rfl)
  have arg : ("r", Held.ref frozenValue) ∈ (lendsBoth []).args := List.mem_cons_self
  have origin : EntryAnchors.Origin b (lendsBoth []) (entryName "r") (.ref frozenValue) ([], 0) :=
    ⟨"r", "u64", List.mem_cons_self, .inr rfl, arg,
      formed.kept b rfl "r" "u64" _ List.mem_cons_self arg frozenValue (.inl List.mem_cons_self) _ rfl⟩
  obtain ⟨y, t, q, k, param, name, _, src, live⟩ :=
    EntryAnchors.of_origin (s := { roots := (lendsBoth []).roots }) (p := frozenValue)
      (fun _ _ held => EntryStart.lookup_of_mem formed.formed.nodup_roots (EntryStart.mem_of_holds held))
      origin rfl
  change (y, t, BindMode.ref) ∈ [("r", "u64", BindMode.ref), ("q", "Shared", BindMode.ref)] at param
  rcases List.mem_cons.mp param with eq | rest
  · cases eq
    exact ⟨q, k, src, live⟩
  · cases List.mem_singleton.mp rest
    exact absurd name (by decide +kernel)

/-- The caller's handle protects the used argument even though the entry
argument lists no selector. No translation premise is needed. -/
theorem keepsFrozen_external :
    ∃ q k, EntryAnchors.Source keepsFrozen (startWrites (bodyOf readsAfterRelease) keepsFrozen) q k ∧
      EntryAnchors.Live { roots := keepsFrozen.roots } q k frozenValue := by
  have formed := keepsFrozen_startFormed
  exact EntryAnchors.used (x := "r") (ty := "u64") (h := .ref frozenValue) (o := ([], 0))
    (formed.kept _ rfl)
    (fun _ _ held => EntryStart.lookup_of_mem formed.formed.nodup_roots (EntryStart.mem_of_holds held))
    List.mem_cons_self List.mem_cons_self rfl List.mem_cons_self rfl

theorem keepsFrozen_used :
    EntryAnchors.Uses (bodyOf readsAfterRelease) keepsFrozen
      { roots := keepsFrozen.roots } "r" (.ref frozenValue) := by
  have formed := keepsFrozen_startFormed
  apply EntryAnchors.Supports.uses
  exact EntryAnchors.supports (ty := "u64") (formed.kept _ rfl)
    (fun _ _ held => EntryStart.lookup_of_mem formed.formed.nodup_roots (EntryStart.mem_of_holds held))
    List.mem_cons_self List.mem_cons_self (by simp [Held.selectors])

/-- Passing the same target on requires no extra selector. The protected
source remains that of the original parameter. -/
theorem keepsFrozen_forwarded :
    ∃ q k, EntryAnchors.ProtectedBy (bodyOf readsAfterRelease) keepsFrozen "r"
      { roots := keepsFrozen.roots } q k frozenValue := by
  obtain ⟨q, k, src⟩ := keepsFrozen_used rfl frozenValue List.mem_cons_self ([], 0) rfl
  exact ⟨q, k, src.forward (.inl (by decide +kernel))⟩

/-- The unused copy imposes no ongoing requirement on the caller's store. -/
theorem unused_copy_after_write (after : Store) :
    EntryAnchors.Uses { bodyOf readsAfterStore with row := [rowWrites "q"] }
      (lendsBoth []) after "r" (.ref frozenValue) := by
  intro read
  cases read

#guard accepted cells (fun _ _ _ => true) readsLentState.prog
#guard accepted frozenCells (fun _ _ _ => true) readsAfterRelease.prog

/-! ## A saved ordinary map range with a frozen selecting key set -/

namespace SavedKeys

private def keys := Prelude.KeySet.mk 1 9 [[97]]
private def entries := (Sel.entries (lent "table") keys).capture [frozenValue]

private def loan (second : Bool) : EntryStart :=
  { args := [("r", entries), ("copy", entries), ("q", .ref (lent "k")),
      (entryName "r", entries), (entryName "copy", entries), (entryName "q", .ref (lent "k"))]
    caller := [("table", .emptyMap 0), ("k", .handle ([], 0))] ++
      if second then [("other", .handle ([], 0))] else []
    objects := [⟨.frozen, if second then 2 else 1, keys.owned, releaseWalk cells "KeySet"⟩] }

private def replaceKey (reads : List RowEntry) : Body T :=
  { params := [("r", "Entries<u8>", .ref), ("copy", "Entries<u8>", .ref), ("q", "Frozen<KeySet>", .ref)]
    row := rowWrites "q" :: reads
    locals := [("n", "Frozen<KeySet>", .own)]
    nodes := [
      nd [.share "n" (.leaf (lit keys.owned)) "KeySet"] [1],
      nd [.assign (via "q") (.leaf (mv (B "n"))), .scopeExit []] [2],
      nd [retStatus 0] []] }

private def check (second : Bool) (reads : List RowEntry) : Bool :=
  startCheck cells (replaceKey reads) (loan second)
    (fun x => if x == "table" then "Map<u8>" else "Frozen<KeySet>") (fun _ => "KeySet")

#guard check false []
#guard !check false [rowReads "r"]
#guard !check false [rowReads "copy"]
#guard check true [rowReads "copy"]
#guard entries.selectors == [frozenValue]
#guard entries.basePlace == some (lent "table")
#guard startWrites (replaceKey []) (loan false) == [lent "k"]

-- The two names have equal saved values. Only the second name occurs in
-- this row. Its backing cannot be discharged by looking at the first.
private def saved : Store := { roots := (loan true).roots }
private def used (x : String) :=
  EntryKeys.UsedSelector (replaceKey [rowReads "copy"]) (loan true) saved (loan true).act x entries frozenValue

example : used "copy" :=
  ⟨⟨"Entries<u8>", List.mem_cons_of_mem _ List.mem_cons_self⟩,
    List.mem_cons_of_mem _ List.mem_cons_self, rfl, List.mem_cons_self, rfl⟩

example : ¬ used "r" := by
  intro occurrence
  cases occurrence.2.2.2.2

-- Keep both saved bindings, but remove the backing of the selected key.
private def released : Store := saved.setRoot frozenValue.root none

example : SavedBacking (replaceKey [rowReads "copy"]) released "r" entries := by
  intro q member demand
  change q ∈ [frozenValue] at member
  obtain rfl := List.mem_singleton.mp member
  rcases demand with ordinary | ⟨_, read⟩
  · cases ordinary
  · cases read

example : ¬ SavedBacking (replaceKey [rowReads "copy"]) released "copy" entries := by
  intro back
  have present := back frozenValue List.mem_cons_self
    (.inr ⟨⟨"Entries<u8>", List.mem_cons_of_mem _ List.mem_cons_self⟩, rfl⟩)
  cases present

example : SavedBacking (replaceKey [rowReads "copy"]) saved "copy" entries := by
  intro q member _
  change q ∈ [frozenValue] at member
  obtain rfl := List.mem_singleton.mp member
  rfl

example : ¬ SavedBacking (replaceKey []) {} "r"
    ((Sel.entries (lent "table") keys).capture [lent "ordinary"]) := by
  intro back
  have present := back (lent "ordinary") List.mem_cons_self (.inl rfl)
  cases present

private def invalidated (x : String) : Bool :=
  let b := replaceKey []
  let c : Ctx T := { tc := cells, body := b, node := 1, pr := fun _ _ => false }
  let initial := entryState b
  let after := writeEffect c initial (via "q")
  initial.holders.any (fun h => h.name == x && h.invalid.isNone) &&
    after.holders.any (fun h => h.name == x && h.invalid.isSome)

#guard invalidated "r" && invalidated "copy"

-- Observe the boundary after releasing the old key and before retiring
-- the entry frame. The saved names alone do not keep the object alive.
private def boundary (second : Bool) : Bool :=
  let code : Lowered := { prog := [replaceKey []] }
  let a := loan second
  (List.range 12).any fun n =>
    let m := runTo code n (startWith code a)
    let old := m.obj? ([], 0)
    m.store.get? (lent "k") == some (.owned (.handle ([], 1))) &&
    old.any (fun obj => obj.ended == 1 && obj.live == second) &&
    m.store.root? (.binding a.act (entryName "r")) == some entries &&
    m.store.root? (.binding a.act (entryName "copy")) == some entries &&
    selectorBacked (m.store.get? frozenValue) == second &&
    (second || (m.store.get? frozenValue).isNone)

#guard boundary false
#guard boundary true

end SavedKeys

end OwnFixture.EntryStartTesting
