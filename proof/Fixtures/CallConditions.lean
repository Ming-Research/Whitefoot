import Fixtures.ComparedCalls
import Fixtures.HostSteps
import Whitefoot.ArgumentStatements
import Whitefoot.CallProof.HostWrites
import Whitefoot.CallProof.MatchArms
import Whitefoot.CallProof.Transfers

/-!
# What the premises and conditions of part L6's statements exclude

Each section has one call, step or type of which a statement would say
something false without the condition the section names.
-/

namespace CallConditions

open Kernel Probe

/-! ## FN-10: two arguments of one name

The new activation keeps the last value bound to a name, so it does not hold
both. -/
namespace SameNames

def given : List (String × Held) := [("x", .owned (u8 1)), ("x", .owned (u8 2))]

def twice : Script := ⟨[
  [ fun _ => .finish (.tail (1, 0) given []) ],
  [ fun _ => .finish (.ret []) ]
]⟩

def frame : Frame Pt := { point := (0, 0), act := ([], 0), origin := [] }
def strand : Strand Pt := { id := [], frames := [frame] }
def after : Machine Pt := (stepBy twice {} (Machine.start twice) []).getD (Machine.start twice)

theorem steps : stepBy twice {} (Machine.start twice) [] = some after :=
  HostSteps.some_getD (by decide +kernel)

#guard after.store.get? (v ([], 1) "x") == some (.owned (u8 2))

example : ¬ (given.map (·.1)).Nodup := by decide

/-! With distinct names the new activation holds each argument. -/

def apart : List (String × Held) := [("x", .owned (u8 1)), ("y", .owned (u8 2))]

def once : Script := ⟨[
  [ fun _ => .finish (.tail (1, 0) apart []) ],
  [ fun _ => .finish (.ret []) ]
]⟩

example (m : Machine Pt) (step : stepBy once {} (Machine.start once) [] = some m) :
    ∃ act, m.store.get? (v act "x") = some (.owned (u8 1)) ∧ m.store.get? (v act "y") = some (.owned (u8 2)) := by
  obtain ⟨_, f, _, _, _, _, bound, _⟩ :=
    tailTransferAsCall Script Pt once {} (Machine.start once) m [] strand frame [] (1, 0) apart [] rfl rfl rfl rfl
      rfl (by decide) step
  exact ⟨f.act, bound ("x", .owned (u8 1)) (by simp [apart]), bound ("y", .owned (u8 2)) (by simp [apart])⟩

end SameNames

/-! ## HOST-3: a write place the strand reaches as another

The strand accumulates into its copy of `cell`, so the host's write of `cell`
is an access of the copy. -/
namespace Redirected

def act0 : ActId := ([], 0)
def cell : Place := v act0 "cell"
def copy : Place := v act0 "copy"

def waiting : Strand Pt :=
  { id := [], frames := [{ point := (0, 0), act := act0, origin := [] }], redirect := [(cell, copy)],
    mode := .host 0 (v act0 "out") [cell] (0, 1) none }

def before : Machine Pt :=
  { store := { roots := [(cell.root, .owned (u8 0)), (copy.root, .owned (u8 0))], acts := [act0] },
    strands := [waiting] }

def env : Env := { inputs := { hostWrites := fun _ _ => [.owned (u8 1)] } }

def after : Machine Pt := (produceStep env before []).getD before

theorem steps : produceStep env before [] = some after := HostSteps.some_getD (by decide +kernel)

#guard after.store.get? copy == some (.owned (u8 1))
#guard after.store.get? cell == some (.owned (u8 0))

example : copy ∉ [cell] := by decide +kernel

example (e : Event) (mem : e ∈ after.trace.toList.drop before.trace.size) (a : Access) (kind : e.kind = .access a) :
    ∃ st ∈ before.strands, st.id = e.strand ∧ ∃ (k : Nat) (dest : Place) (writes : List Place) (next : Pt),
      st.mode = .host k dest writes next none ∧ ∃ w ∈ writes, a.place = st.reached w :=
  (hostCallWithinRow Pt env before after [] (.inl steps) e mem a kind).2

end Redirected

/-! ## HOST-2: the node of a host call that waits

While the call waits its frame stands at the point after it, so the frame no
longer tells which node's row names what the host may write.
`HostCallMadeAt` gives the frame that made the call. -/
namespace WaitingCall

def calling : Script := ⟨[[
  fun a => .finish (.host "fill" [] true (v a "n") [v a "out"] (0, 1)),
  fun _ => .finish (.ret []) ]]⟩

def frame : Frame Pt := { point := (0, 0), act := ([], 0), origin := [] }
def strand : Strand Pt := { id := [], frames := [frame] }
def waiting : Machine Pt := (stepBy calling {} (Machine.start calling) []).getD (Machine.start calling)

theorem steps : stepBy calling {} (Machine.start calling) [] = some waiting :=
  HostSteps.some_getD (by decide +kernel)

/-- Whether a strand waits for an outcome the host has not produced. -/
def waits (x : Strand Pt) : Bool :=
  match x.mode with
  | .host _ _ _ _ none => true
  | _ => false

#guard ((waiting.strand? []).bind (·.frames.head?)).map (·.point) == some (0, 1)

theorem made : HostCallMadeAt calling {} waiting [] (Machine.start calling) frame := by
  have h : (waiting.strand? []).any waits = true := by decide +kernel
  cases found : waiting.strand? [] with
  | none => rw [found] at h; cases h
  | some x =>
    rw [found] at h
    have h : waits x = true := h
    unfold waits at h
    split at h
    · rename_i mode
      exact ⟨strand, x, x, waiting, _, _, _, _, ⟨.refl _, rfl, rfl, rfl, rfl, [], rfl⟩, steps, .refl _,
        found, mode, found, mode, rfl⟩
    · cases h

end WaitingCall

/-! ## ERR-2: labels of two kinds

An enum of one variant `A` whose only value is an integer. The coverage
judgment accepts a match on it with an integer label beside the variant's, and
both arms select the value; `LabelsOfType` excludes the integer label. -/
namespace TwoKinds

inductive Letter where
  | one
  deriving DecidableEq

instance : TypeSys Letter where
  intRange _ := none
  variants _ := some ["A"]
  resultParts _ := none
  step _ _ := none

def cells : TypeCells Letter :=
  { copy := fun _ => true, dropStatus := fun _ => .allowed, fields := fun _ => [], variants := fun _ => [],
    elem := fun _ => none, window := fun _ => false, subscript := fun _ => ⟨true, false, fun _ _ i => i⟩,
    rangeKind := fun _ => none, pageSize := fun _ => 1, segmentExtent := fun _ _ _ => none,
    segmented := fun _ => false, handle := fun _ => false, primitive := fun _ => true,
    scalar := fun _ x => x == .int 8 false 5, releaseAction := fun _ => false, word := .one }

def reading : Realization Letter Pt :=
  { site := fun _ => none, entry := fun _ => none,
    states := fun _ _ => { tc := cells, pr := fun _ => false, resolve := fun _ => none, opened := [] },
    val := fun _ _ _ => 0, variantOf := fun _ _ => some "A", okTag := 0, errTag := 1 }

def arms : List (List Label) := [[.variant "A"], [.int 5]]

theorem exact_ : TypeValuesExact cells reading := by
  intro t x _
  refine ⟨fun lo hi h => ?_, fun vs h => ?_, fun s e h => ?_⟩
  · cases h
  · cases h
    exact ⟨"A", rfl, List.mem_singleton.mpr rfl⟩
  · cases h

#guard (err2Check Letter.one arms false).isNone
#guard fitsTy cells Letter.one (.int 8 false 5)
#guard armsSelecting (reading.variantOf .one (.int 8 false 5)) (Owned.int 8 false 5).intValue arms false == 2

example : ¬ LabelsOfType Letter.one arms := by
  intro kinds
  have int : (some ["A"] : Option (List String)) = none ∧ _ := kinds (.int 5) (by decide)
  cases int.1

example (v : Owned) (typed : fitsTy cells Letter.one v = true) :
    armsSelecting (reading.variantOf .one v) v.intValue [[.variant "A"]] false = 1 :=
  matchSelectsExactlyOne Letter Pt cells reading .one _ false v exact_
    (fun l mem => by rw [List.mem_singleton.mp (show l ∈ [Label.variant "A"] from mem)]; rfl) (by decide +kernel) typed

end TwoKinds

/-! ## WAIT-3: a started call with a destination for no result

A callee of no result returns nothing for a destination its start names,
which is stuck, so no node starts it with one. -/
namespace NoResult

open Probe.Calls

def callee : Fn FTy Clause := { name := "f", boundary := bnd [] [], body := none }

def reading : Realization FTy Pt :=
  { site := fun _ => none, entry := fun _ => some (1, 0), states := fun _ _ => overlapAt [], val := fun _ _ _ => 0,
    variantOf := fun _ _ => none, okTag := 0, errTag := 1 }

example : ¬ sourceCallEnds reading callee { callee := "f", args := [], starts := true }
    (.start (1, 0) [] (some (v ([], 0) "d")) (0, 1) none) := by
  rintro ⟨_, _, _, ⟨started, _⟩ | ⟨_, _, _, _, eq, one, _⟩⟩
  · cases started
  · cases eq
    exact absurd (one rfl) (by decide)

def started : Script := ⟨[
  [ fun a => .finish (.start (1, 0) [] (some (v a "d")) (0, 1)),
    fun _ => .finish (.join (0, 2)),
    fun _ => .finish (.ret [statusOwned 0]) ],
  [ fun _ => .finish (.ret []) ]
]⟩

#guard match stepBy started {} (Machine.start started) [] with
  | some m => match stepStrand started {} m [0] with
    | .stop (.stuck why) => why == whyResults
    | _ => false
  | none => false

end NoResult

/-! ## EFF-5: one range reference passed for two parameters

The row is `reads(a[i]), writes(b[j])`, and one reference to three elements of
`w` is passed for both parameters. The elements are proved apart. The write
covers one of the elements the reference selects and nothing of the window
they start from, so the judgment of the store holds. -/
namespace OneRange

open Probe.Calls ComparedCalls

def positions (s : Sym) : Nat :=
  if s == symIx "lo" then 0 else if s == symIx "hi" then 3 else if s == symIx "j" then 1 else 0

def reading : Realization FTy Nat := { realization true 0 1 with val := fun _ _ => positions }

def run : CodePath := loc "w" [.range "lo" "hi"]

def site : CallSite :=
  { callee := "grow", args := [.ref [run], .ref [run], .byValue false none [] "i", .byValue false none [] "j"] }

def filled : Held := held 3 0 [some 7, some 8, some 9]

#guard (eff5Check (answers true) (callee Ring.row) site).isNone
#guard reading.standsAt (machine filled) frame "main" 0 (loc "w" [.range "lo" "hi", .index "i"])
#guard reading.standsAt (machine filled) frame "main" 0 (loc "w" [.range "lo" "hi", .index "j"])
#guard (reading.placesAt (machine filled) frame "main" 0 (loc "w" [.range "lo" "hi", .index "j"])).any
  (reading.placesAt (machine filled) frame "main" 0 run).contains

theorem judged : ArgumentsApart reading (machine filled) frame "main" 0 site (callee Ring.row) (args 0 1) :=
  argumentsApart_of (by decide +kernel)

/-- A range of no element, a parameter's referent, beside the window it starts
from, which the call writes whole. The range has no place to compare, and the
lookup of its element fails in the window the write covers. -/
def fromEmpty : CallSite := { site with args := [.ref [⟨.refParam "r", []⟩], .ref [loc "w"],
  .byValue false none [] "i", .byValue false none [] "j"] }

def emptied : Machine Nat :=
  { store := StateProbe.storeOf [("w", filled), (entryName "r", .range (StateProbe.pl "w").run [] [])] }

def whole : EffRow := [ent .reads "a" [.index "i"], ent .writes "b" []]

#guard reading.standsAt emptied frame "main" 0 ⟨.refParam "r", []⟩
#guard (reading.placesAt emptied frame "main" 0 ⟨.refParam "r", []⟩).isEmpty
#guard !reading.standsAt emptied frame "main" 0 ⟨.refParam "r", [.index "i"]⟩
#guard pairsApart false reading emptied fromEmpty (callee whole)
#guard positionsHold reading emptied fromEmpty (callee whole) (args 0 1)

theorem refused : ¬ ArgumentsApart reading emptied frame "main" 0 fromEmpty (callee whole) (args 0 1) :=
  fun h => absurd (around_decided h) (by decide +kernel)

end OneRange

/-! ## EFF-5: a kept position that is a term

`h(v, w, i)` requires a fact of `v[i + 1]` and writes `w`. The position stands
for its value at the call, so what it reads of the caller's element depends on
the value passed for `i`, whatever the caller's own `i` is. -/
namespace Arithmetic

open Probe.Calls

def one : Term := .lit 64 false 1
def next : Term := .add (.name "i") one

def callee : Boundary FTy Clause :=
  bnd [refP "v", refP "w", valP "i"] [ent .writes "w" []]
    (reqs := [⟨[⟨"v", [.position (.index (termKey next)) ⟨[next], false, true, true⟩]⟩]⟩])

def site : CallSite :=
  { callee := "h", args := [.ref [loc "a"], .ref [loc "a" [.index "k"]], .byValue false none [] "j"] }

/-- Whether the call passing `a`, `a[k]` and `j` passes EFF-5 at a caller that
proved `k` distinct from `x`. -/
def accepts (x : String) : Bool := (eff5Check (overlapAt [(x, "k"), ("k", x)]) callee site).isNone

#guard (footprint callee site.args).map (·.access.path) == [loc "a" [.index "(j + 1u64)"]]
#guard accepts "(j + 1u64)"
#guard !accepts "(i + 1u64)"
#guard !accepts "j"

/-! The reads of a requirement of `b.items[at]` for a call of `h(a, b, i)`. -/

def reading (pos : Term) : Boundary FTy RelClause :=
  relCallee [RelClause.ofRequires emptyBlock ["i"] (.rel (.cmp .eq (itemAt pos) (.lit 64 false 0)))] []

def reads (pos : Term) (a b : List CodePath) : List CodePath :=
  (footprint (reading pos) [.ref a, .ref b, .byValue false none [] "k"]).map (·.access.path)

/-- `x.len - 1`, through a reference `x`, written with its referent selection
or without. -/
def lastOf (x : String) : Term := .sub (.measure (.deref (.name x)) "len") one
def lastOf' (x : String) : Term := .sub (.measure (.name x) "len") one

def item (root pos : String) : CodePath := loc root [.field "items", .index pos]
def len (root : String) : CodePath := loc root [.measure "len"]

-- A position that reads another parameter reads that parameter's argument.
#guard reads (lastOf "a") [loc "x"] [loc "y"] == [item "y" "(x#len - 1u64)", len "x"]
#guard reads (lastOf' "a") [loc "x"] [loc "y"] == reads (lastOf "a") [loc "x"] [loc "y"]
#guard reads (lastOf "a") [loc "x" [.field "left", .index "j"]] [loc "y"] ==
  [item "y" "(x.left[j]#len - 1u64)", loc "x" [.field "left", .index "j", .measure "len"]]
#guard reads (lastOf "a") [⟨.refParam "r", []⟩] [loc "y"] ==
  [item "y" "(r^#len - 1u64)", ⟨.refParam "r", [.measure "len"]⟩]
-- An argument of two paths gives one read for each.
#guard reads (lastOf "a") [loc "x", loc "z"] [loc "y"] ==
  [item "y" "(x#len - 1u64)", item "y" "(z#len - 1u64)", len "x", len "z"]
-- A parameter is one path throughout a read.
#guard reads (lastOf "b") [loc "x"] [loc "y", loc "z"] ==
  [item "y" "(y#len - 1u64)", item "z" "(z#len - 1u64)", len "y", len "z"]
-- A summary's descendant is spelled apart from the path it is below.
#guard reads (lastOf "a") [loc "x" [.below 1 "p"]] [loc "y"] !=
  reads (lastOf "a") [loc "x"] [loc "y"]
-- A function's own contract reads its reference parameters at the entry.
#guard (selfFootprint (reading (lastOf "a"))).map (·.access.path) ==
  [⟨.refParam "b", [.field "items", .index "(entry(a)^#len - 1u64)"]⟩, ⟨.refParam "a", [.measure "len"]⟩]

/-! The length of a range reference is the one its argument captured, whatever
path the argument has [REF-4]. -/

def ranged (b : Boundary FTy RelClause) : Boundary FTy RelClause :=
  { b with params := b.params.map fun p => if p.name == "a" then { p with mode := .rangeRef } else p }

def rangedReads (pos : Term) (a b : List CodePath) : List CodePath :=
  (footprint (ranged (reading pos)) [.ref a, .ref b, .byValue false none [] "k"]).map (·.access.path)

def page : CodePath := loc "p" [.page "z"]

#guard rangedReads (lastOf "a") [page] [loc "y"] == [item "y" "(argument 0#len - 1u64)"]
#guard rangedReads (lastOf' "a") [page] [loc "y"] == rangedReads (lastOf "a") [page] [loc "y"]
#guard rangedReads (.sub (.measure (.entry (.deref (.name "a"))) "len") one) [page] [loc "y"] ==
  rangedReads (lastOf "a") [page] [loc "y"]
-- A variable that joins two references is one argument, with one length.
#guard (rangedReads (lastOf "a") [page, loc "q" [.page "z"]] [loc "y"]).eraseDups ==
  [item "y" "(argument 0#len - 1u64)"]
-- An element of the range is storage, read through the argument's path.
#guard rangedReads (.index (.deref (.name "a")) (.name "i")) [page] [loc "y"] ==
  [item "y" "p.pages[z][k]", loc "p" [.page "z", .index "k"]]
-- In the function's own contract it is the parameter's length at the entry.
#guard (selfFootprint (ranged (reading (lastOf "a")))).map (·.access.path) ==
  [⟨.refParam "b", [.field "items", .index "(entry(a)^#len - 1u64)"]⟩]

end Arithmetic

/-! ## EFF-5: a destination judged after its position moved

The call's node writes its result to `w[i]`. A valuation that gives `i`
another value at the return gives the row's entry another place, and the
destination the call named is under none. -/
namespace MovedPosition

open Probe.Calls ComparedCalls

def called : Realization FTy Nat := realization true 0 1
def returned : Realization FTy Nat := realization true 1 1
def filled : Held := held 2 0 [some 7, some 8]
def target : CodePath := loc "w" [.index "i"]

def under (r : Realization FTy Nat) (d : Place) : Bool :=
  (r.placesAt (machine filled) frame "main" 0 target).any (·.covers d)

#guard (called.placesAt (machine filled) frame "main" 0 target).length == 1
#guard (called.placesAt (machine filled) frame "main" 0 target).all (under called)
#guard (called.placesAt (machine filled) frame "main" 0 target).all fun d => !under returned d

end MovedPosition

end CallConditions
