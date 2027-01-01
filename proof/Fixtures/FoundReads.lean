import Fixtures.ChapterSetting
import Fixtures.EndedTemporaries
import Fixtures.StoreWays
import Whitefoot.DescribeProof.Expressions.ListedRuns

/-!
# What a read at a found place takes

`FormsProof.place_read` takes the read of a place below a root or through a reference
where the value it names is what the store has there and the reference is valid. Each of
the two is needed: `ActTaken` refuses the read with another value, and through a
reference that has ended.
-/

namespace FoundReads

open Kernel RelProbe StateProbe StateCounter StatementInstances

/-! ## Below a parameter's referent

The row of `StoreWays` names nothing of `r`, so what a read of `r^[0]` names is an input
of the read. The store has 1 there. -/

def named (k : Int) : SValuation :=
  { StoreWays.values [] with own := fun y => if y == "e" then some (.owned (u k)) else none }

/-- Whether the read of `r^[0]` is taken with the value `k`, the bindings in `valid` being
those whose references are valid. -/
def below (k : Int) (valid : List Root) : Bool :=
  (takeActs (named k) StoreWays.start [.lit "i" (u 0) u64, .read "e" "r^" [.index "i"]]
    { StoreWays.entered with history := valid } (named k)).isSome

#guard below 1 [rootOf "x", rootOf "r"]
#guard !below 7 [rootOf "x", rootOf "r"]
#guard !below 1 [rootOf "x"]

/-! ## Through a reference a binding holds

`r` holds `&x^[0]`, which the acts of `EndedTemporaries` make. -/

/-- Whether the read through it is taken, where the store has the array `zs` when it is
made, and the bindings in `valid` have valid references. The state has the entry's array,
whose first element is 1. -/
def through (zs : List Int) (valid : List Root) : Option Bool :=
  let acts := EndedTemporaries.literals [5, 6] ++ [EndedTemporaries.element, EndedTemporaries.kept]
  let vs := EndedTemporaries.values [5, 6]
  let all : List Root := [rootOf "x", rootOf "b", rootOf "r"]
  (takeActs vs EndedTemporaries.start acts { EndedTemporaries.entered with history := all } vs).map fun (a, v) =>
    let st := EndedTemporaries.start.applyAll acts
    let there := { a with store := a.store.setRoot (pl "obj").root (some (.owned (arrV zs))), history := valid }
    (takeActs vs st [.readThrough "e" "b" []] there v).isSome

#guard through [1, 2] [rootOf "x", rootOf "b", rootOf "r"] == some true
#guard through [5, 6] [rootOf "x", rootOf "b", rootOf "r"] == some false
#guard through [1, 2] [rootOf "x"] == some false

end FoundReads

namespace FoundReads.RangeParameter

open Kernel ChapterSettingCases

/-! ## An interval taken from a range parameter [REF-4]

The caller passes the first slot of an array as `part`. The callee takes
`&part^[0..hi]` with a known root and a parent. This keeps the slot's
physical path even though the formal version lists the elements directly. -/

def base : Place := .binding ([], 0) "a"
def store : Store := { roots := [(base.root, .owned array)], acts := [([], 0)] }
def partTy : MT := .owned (.run false Ty.u8)
def refTy : MT := .ref (.run false Ty.u8)
def first : Held := .range base.run [base.below [Layout.slots, 0]]

def endpoints (hi : Nat) (x : String) : Option Held :=
  if x == "lo" then some (.owned (u64V 0)) else if x == "hi" then some (.owned (u64V hi)) else none

def passed : Option Held :=
  selectionAt input.cells.overModes store base (.owned arrayT) (endpoints 1) (.interval .contiguous "lo" "hi" none)

def interval := Capture.interval .contiguous "lo" "hi" (some "&part")

def selected (hi : Nat) : Option Held :=
  selectionAt input.cells.overModes store base partTy (fun x => if x == "&part" then passed else endpoints hi x)
    interval

def before (hi : Nat) : State σ :=
  let entry := entryRoots σ {
    fn := "take"
    params := [("part", refTy, true)]
    ranges := [("part", .contiguous)]
    ctx := { params := [("part", refTy)] }
    contract := { params := ["part"], result := "out", requires := [], ensures := [] } }
  entry.applyAll [.lit "lo" (u64V 0) (MT.owned Ty.u64), .lit "hi" (u64V hi) (MT.owned Ty.u64)]

def form : Act σ :=
  .formRange "same" "size" "part^" [] refTy interval (.sub (.name "hi") (.name "lo"))

#guard decide (passed = some first)
#guard form.formedIn (before 0) && form.formedIn (before 1)
#guard ((before 1).versionType "part^" []).any (MT.same partTy)
#guard decide (selected 0 = some (.range base.run []))
#guard decide (selected 1 = some first)

def binding : Place := .binding ([], 1) "part"

def arrived : ArrivalAt σ :=
  let s : Store := { roots := (binding.root, first) :: store.roots, acts := ([], 1) :: store.acts }
  { store := s, entry := s
    history := [⟨binding.root, [base.below [Layout.slots, 0]], first.support, true⟩]
    place := fun r => if r == "part" then some binding else if r == "part^" then some base else none
    took := fun _ => none }

def values (hi : Nat) : SValuation where
  base x := if x == entryVerName "part^" then some (.agg false 0 (Parts.ofList (full [5]))) else none
  own x := if x == "&part" then passed else if x == "same" then selected hi else none
  place := arrived.place
  took := arrived.took

/-- Check the new values, the range including its extent, and the parent
read by the canonical selector. -/
def ready (hi : Nat) : Bool :=
  let st := before hi
  let v := values hi
  StatementInstances.newNodesB st v form &&
    rangeAt σ st v arrived "same" "part^" [] refTy interval (st.canonTerm (.sub (.name "hi") (.name "lo"))) &&
    decide (contentIn (evalAll σ v st) (st.canon "&part") = some first)

#guard ready 0
#guard ready 1
#guard !ready 2

-- The caller supplied one slot. A second is out of bounds, and substituting
-- an empty capture for the one selected cannot pass the same step.
local instance : DecidableEq σ.Ty := inferInstanceAs (DecidableEq MT)

def takesInterval (hi captured : Nat) : Bool :=
  let v := { values hi with own := (values captured).own }
  (StatementInstances.takeAct (fun _ _ _ h => h) v (before hi) v arrived form).isSome

#guard takesInterval 0 0
#guard takesInterval 1 1
#guard !takesInterval 2 2
#guard !takesInterval 1 0
#guard !StatementInstances.takesSlotsB (σ := σ) (some partTy) (some refTy) passed

-- [REF-4] At the upper endpoint of the one-slot parameter, [1..1]
-- captures no slots. [0..1] cannot substitute another slot of the array.
def takesSelection (step : Act σ) (capture : Held) (a : ArrivalAt σ := arrived) : Bool :=
  let v := { values 1 with own := fun x => if x == "same" then some capture else (values 1).own x }
  (StatementInstances.takeAct (fun _ _ _ h => h) v (before 1) v a step).isSome

def atEnd : Act σ :=
  .formRange "same" "size" "part^" [] refTy (.interval .contiguous "hi" "hi" (some "&part"))
    (.sub (.name "hi") (.name "hi"))

#guard atEnd.formedIn (before 1)
#guard takesSelection atEnd (.range (base.run.advance 1) [])
#guard !takesSelection atEnd (.range base.run [])
#guard !takesSelection atEnd first
#guard takesSelection form first
#guard !takesSelection form (.range base.run [base.below [Layout.slots, 1]])
#guard !takesSelection form first { arrived with history := [] }

/-- Even an empty interval cannot supply an owned value of the run type. -/
theorem run_not_owned : ¬ ∃ w, σ.typed w partTy = true := by
  rintro ⟨w, h⟩
  exact Bool.false_ne_true (ChapterInput.typed_no_run (I := input) (ty := partTy) (a := w) h).symm

theorem empty_slots : TakesSlots σ (some partTy) (some refTy) (some (.range base.run [])) :=
  ⟨partTy, MT.owned Ty.u8, base.run, [], [], rfl, rfl, rfl, rfl, fun _ h => nomatch h⟩

/-- The slot at physical path `[Layout.slots, 0]` cannot have any of the
formal version's paths `[k]`. Requiring `TakesSlots` unconditionally would
therefore exclude the selector's result. -/
theorem selected_not_slots : ¬ TakesSlots σ (some partTy) (some refTy) (some first) := by
  rintro ⟨ty, _, b, es, ks, type, _, _, result, slots⟩
  cases type
  unfold first at result
  cases result
  obtain ⟨k, same⟩ := slots _ (.head _)
  exact absurd (show (2 : Nat) = 1 from congrArg (fun p : Place => p.path.length) same) (by decide)

/-- The two positive checks above suffice to take the actual formation,
including when the interval contains a slot of the caller's array. -/
theorem taken {hi : Nat} (h : ready hi = true) :
    ActTaken σ (before hi) (values hi) arrived arrived form := by
  unfold ready at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨rfl, StatementInstances.newNodesB_sound h.1.1, h.1.2, fun noRun => ?_, fun _ inside => nomatch inside⟩
  exact (noRun ((before hi).canon "&part") base.run [base.below [Layout.slots, 0]] [] rfl h.2).elim

/-- An interval directly over storage still has to pass the slot check. -/
theorem direct_slots {st : State σ} {v : SValuation} {a b : ArrivalAt σ}
    (h : ActTaken σ st v a b (.formRange "same" "size" "a" [] refTy
      (.interval .contiguous "lo" "hi" none) (.sub (.name "hi") (.name "lo")))) :
    TakesSlots σ (st.versionType "a" []) (some refTy) (v.own "same") :=
  (h.2.2.2.1 fun _ _ _ _ eq => by cases eq).1

/-- A parent name alone cannot discharge the slot condition. -/
theorem plain_parent_slots {st : State σ} {v : SValuation} {a b : ArrivalAt σ} {p : Place}
    (h : ActTaken σ st v a b form)
    (plain : contentIn (evalAll σ v st) (st.canon "&part") = some (.ref p)) :
    TakesSlots σ (st.versionType "part^" []) (some refTy) (v.own "same") := by
  refine (h.2.2.2.1 fun r _ _ _ parent => ?_).1
  change some (st.canon "&part") = some r at parent
  cases parent
  rw [plain]
  intro eq
  cases eq

/-! ## The entry of a range parameter

`StateReading.listed` asks that the type the parameter refers to be a run's.
With the type of the array the elements lie in, the entry is formed too and
its state well formed, but the version's elements are below the array's
slots. These are signatures alone, of no accepted program. -/

def signature (t : MT) : EntrySig σ :=
  { fn := "take"
    params := [("part", t, true)]
    ranges := [("part", .contiguous)]
    ctx := { params := [("part", t)] }
    contract := { params := ["part"], result := "out", requires := [], ensures := [] } }

theorem run_lists : (signature refTy).ListsRuns := by
  intro x t ty mem _ refers _ V z lo hi
  cases List.mem_singleton.1 mem
  have same : some partTy = some ty := refers
  cases same
  exact ChapterInput.listed_slot (I := input) false Ty.u8 rfl V z lo hi

def storageTy : MT := .ref (.one arrayT)

#guard (signature refTy).formed && (signature storageTy).formed
#guard (entryRoots σ (signature storageTy)).WellFormed
#guard decide ((entryRoots σ (signature storageTy)).projectionOf "part^" = some "&part")
#guard decide ((σ.slot (.owned arrayT) array 0).map (σ.toRelSetting.slotPath (.owned arrayT)) = some [Layout.slots, 0])

theorem storage_not_listed : ¬ (signature storageTy).ListsRuns := by
  intro lists
  have impossible := lists "part" storageTy (.owned arrayT) (.head _) rfl rfl rfl array 0 (by decide) (by decide)
  change some [Layout.slots, 0] = some [0] at impossible
  cases impossible

end FoundReads.RangeParameter
