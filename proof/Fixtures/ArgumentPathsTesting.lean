import Fixtures.ArgumentPaths

/-!
# Tests of the premise on kept positions against EFF-5

EFF-5: a position of a requirement stands "for its value at the call", a read of
storage included. `f(v: &a[i], w: &a)` of `Fixtures/ArgumentPaths.lean` has here
a requirement that reads `w[w.len - 1]`, and appends to `w` before its second
node. The position is 3 at the call and stays 3; the last index of `w` is 4 at
the second node. `CoverPositionsKeptAt` refuses a reading that gives the position
the length `w` has now, at a machine the run reaches, and what it asks of this
call holds of the reading that keeps the value. `Fixtures/ArgumentPaths.lean`
refuses a moved position of a row, a single name.
-/

namespace ArgumentPathsTesting

open Kernel Probe Probe.Calls ArgumentPathCases

/-! ## The program -/

/-- `w^.len - 1`. -/
def lastOf : Term := .sub (.measure (.deref (.name "w")) "len") (.lit 64 false 1)

def rd : FootRead := ⟨"w", [.position (.index (termKey lastOf)) ⟨[lastOf], false, true, false⟩]⟩
def clause : Clause := ⟨[rd]⟩

def f : Fn FTy Clause :=
  { twiceFn with boundary := { twiceFn.boundary with requires := [clause] } }

def mainFn : Fn FTy Clause :=
  { name := "main", boundary := bnd [] [] (results := [.record]), body := some (mainBody callsDirect) }

def prog : Prog FTy Clause := [mainFn, f, pushFn]

/-! ## The run -/

def lineOf (c : Script) : Nat → Machine Pt → Option (Machine Pt)
  | 0, m => some m
  | n + 1, m => (stepBy c {} m []).bind (lineOf c n)

theorem lineOf_reaches {c : Script} : ∀ {n : Nat} {m x : Machine Pt}, lineOf c n m = some x → Reaches c {} m x
  | 0, m, x, h => by
    cases h
    exact .refl _
  | n + 1, m, x, h => by
    cases step : stepBy c {} m [] with
    | none =>
      simp only [lineOf, step] at h
      cases h
    | some y =>
      simp only [lineOf, step] at h
      exact .step m y x (.strand []) step (lineOf_reaches h)

def code : Script := direct
def start : Machine Pt := Machine.start code

/-- `main` at its call of `f`. -/
def atCall : Machine Pt := (lineOf code 1 start).getD start
/-- `f` as it begins. -/
def begun : Machine Pt := (stepBy code {} atCall []).getD atCall
/-- `f` at its second node, one element appended. -/
def later : Machine Pt := (lineOf code 3 begun).getD begun

def strandOf (m : Machine Pt) : Strand Pt := (m.strand? []).getD { id := [], frames := [] }
def frameOf (m : Machine Pt) : Frame Pt :=
  (strandOf m).frames.head?.getD { point := (9, 9), act := ([], 9), origin := [] }

theorem to_call : lineOf code 1 start = some atCall := HostSteps.some_getD (by decide +kernel)
theorem begins : stepBy code {} atCall [] = some begun := HostSteps.some_getD (by decide +kernel)
theorem to_later : lineOf code 3 begun = some later := HostSteps.some_getD (by decide +kernel)

def isRun : Mode Pt → Bool
  | .run => true
  | _ => false

/-- What `RunningFrame` asks of a machine but that the execution reaches it. -/
def runs (m : Machine Pt) : Bool :=
  m.ended.isNone && (m.strand? []).isSome && (strandOf m).pending.isEmpty && isRun (strandOf m).mode &&
    (strandOf m).frames.head?.isSome

theorem running {m : Machine Pt} (there : Reaches code {} start m) (h : runs m = true) :
    RunningFrame code {} m [] (strandOf m) (frameOf m) := by
  simp only [runs, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨ended, strand⟩, pending⟩, mode⟩, frames⟩ := h
  refine ⟨there, Option.isNone_iff_eq_none.mp ended, HostSteps.some_getD strand, List.isEmpty_iff.mp pending, ?_,
    ?_⟩
  · cases eq : (strandOf m).mode with
    | run => rfl
    | _ =>
      rw [eq] at mode
      cases mode
  · unfold frameOf
    cases eq : (strandOf m).frames with
    | nil =>
      rw [eq] at frames
      cases frames
    | cons x rest => exact ⟨rest, rfl⟩

theorem reaches_call : Reaches code {} start atCall := lineOf_reaches to_call
theorem reaches_later : Reaches code {} begun later := lineOf_reaches to_later

theorem reaches_from_start : Reaches code {} start later :=
  lineOf_reaches (show lineOf code 5 start = some later by
    have one : lineOf code 5 start = (lineOf code 1 start).bind (lineOf code 4) := by
      simp only [lineOf]
      cases stepBy code {} start [] <;> rfl
    rw [one, to_call]
    show (stepBy code {} atCall []).bind (lineOf code 3) = some later
    rw [begins]
    exact to_later)

theorem call_begins : BeginsAt code {} atCall [] (strandOf atCall) (frameOf atCall) begun (frameOf later).act where
  running := running reaches_call (by decide +kernel)
  step := begins
  fresh := by decide +kernel
  begun := by decide +kernel

/-! ## The two readings -/

/-- The last index of `main`'s window `a` in a machine. -/
def lastNow (m : Machine Pt) : Nat := ((wordAt m.store (v ([], 0) "a") Layout.len).getD 0) - 1

#guard lastNow atCall == 3
#guard lastNow later == 4

/-- The symbol of a position that is no name of the fixture: the one position
the requirement has, as `f` and as its caller spell it. -/
def position : Sym := symIx "w.len - 1"

/-- The reading that gives the position the length the window has now. -/
def moving : Realization FTy Pt :=
  { usual with val := fun m _ s => if s = position then lastNow m else 3 }

theorem at_f : AtNode prog moving (frameOf later).point "f" 1 f twiceBody := ⟨by decide +kernel, rfl, rfl⟩
theorem at_main : AtNode prog moving (frameOf atCall).point "main" 1 mainFn (mainBody callsDirect) :=
  ⟨by decide +kernel, rfl, rfl⟩

theorem other_argument {y : String} (hv : y ≠ "v") (hw : y ≠ "w") :
    f.boundary.argument callsDirect.args y = none := by
  simp [Boundary.argument, f, twiceFn, bnd, refP, List.findIdx?_cons, Ne.symm hv, Ne.symm hw]

theorem passed_paths : PassedPaths moving atCall (frameOf atCall) "main" 1 f.boundary callsDirect.args begun
    (frameOf later).act chosen := by
  intro x paths given
  by_cases hv : x = "v"
  · subst hv
    cases given
    exact ⟨by decide +kernel, .one (slot 3), .one (slot 3), Entry.one_of (by decide +kernel),
      Entry.one_of (by decide +kernel), Sel.IsPrefix.refl _⟩
  · by_cases hw : x = "w"
    · subst hw
      cases given
      exact ⟨by decide +kernel, .one (v ([], 0) "a"), .one (v ([], 0) "a"), Entry.one_of (by decide +kernel),
        Entry.one_of (by decide +kernel), Sel.IsPrefix.refl _⟩
    · rw [other_argument hv hw] at given
      cases given

/-- The requirement's read as `f`'s own cover, and as the call compares it. -/
def own : CodePath :=
  ⟨.refParam "w", rd.stepsAt true f.boundary (selfArgs f.boundary) [("w", ⟨.refParam "w", []⟩)]⟩
def compared : CodePath :=
  { chosen "w" with steps := (chosen "w").steps ++
      rd.stepsAt false f.boundary callsDirect.args (("w", chosen "w") ::
        f.boundary.chosenPaths callsDirect.args chosen rd.others) }

#guard own == ⟨.refParam "w", [.index "(entry(w)^#len - 1u64)"]⟩
#guard compared == loc "a" [.index "(a#len - 1u64)"]
#guard (false, own) ∈ comparedCovers f.boundary
#guard compared ∈ (footprint f.boundary callsDirect.args).map (·.access.path)

theorem compared_as : ComparedAs f.boundary callsDirect.args chosen false own compared :=
  .read clause rd [] (by simp [f, twiceFn, bnd]) (by simp [ContractReads.reads, clause]) (by decide +kernel)
    (by decide +kernel)

/-- The position moved with the window's length, which the premise refuses. -/
theorem moved_refused : ¬ CoverPositionsKeptAt code {} prog moving later := by
  intro h
  have kept := (h [] _ _ "f" 1 f twiceBody (running reaches_from_start (by decide +kernel)) at_f).1 atCall []
    (strandOf atCall) (frameOf atCall) begun "main" 1 mainFn (mainBody callsDirect) callsDirect chosen false own
    compared "w" [.index .u64 position] (.path ⟨.binding "a", []⟩) [.index .u64 position] call_begins reaches_later at_main
    rfl rfl passed_paths compared_as rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have values : [[lastNow later]] = [[lastNow atCall]] := by
    simpa [SamePositions, StepR.syms, moving] using kept
  exact absurd values (by decide +kernel)

/-- What it asks of this call holds where the position keeps its value. -/
example : SamePositions (usual.val later (frameOf later)) (usual.val atCall (frameOf atCall))
    [.index FTy.u64 position] [.index FTy.u64 position] := rfl

end ArgumentPathsTesting
