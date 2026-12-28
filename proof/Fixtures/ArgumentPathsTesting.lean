import Fixtures.ArgumentPaths
import Fixtures.HostSteps

/-!
# A test of the premise on kept positions against EFF-5

EFF-5: a position of a requirement stands "for its value at the call", a read of
storage included. `f(w: &a)` requires a fact of `w[w.len - 1]` and appends to
`w` in its first node. With four elements at the call the position is 3 and
stays 3, while the last index of `w` is 4 from the second node on.
`CoverPositionsKeptAt` refuses a reading that gives the position the length `w`
has at each node, at the machine that runs the second. The script holds the
steps of control alone: the premise reads the values from the reading.
`Fixtures/ArgumentPaths.lean` refuses a moved position of a row, a single name.
-/

namespace ArgumentPathsTesting

open Kernel Probe Probe.Calls
open ArgumentPathCases (inOrder passing appends)
open ArgumentPathCases.Entry (one_of)

/-! ## The program -/

/-- `w^.len - 1`. -/
def lastOf : Term := .sub (.measure (.deref (.name "w")) "len") (.lit 64 false 1)

def rd : FootRead := ⟨"w", [.position (.index (termKey lastOf)) ⟨[lastOf], false, true, false⟩]⟩
def clause : Clause := ⟨[rd]⟩
/-- The read as one of `f`'s contract. -/
def contractRead : ContractRead := ⟨rd, false⟩

def fBody : BodyView FTy := inOrder [.other, .other, .ret []]
def f : Fn FTy Clause :=
  { name := "f", boundary := bnd [refP "w"] (appends "w") (reqs := [clause]), body := some fBody }

def site : CallSite := { callee := "f", args := [.ref [loc "a"]] }
def mainBody : BodyView FTy := inOrder [.call site 0, .ret []]
def mainFn : Fn FTy Clause := { name := "main", boundary := bnd [] [], body := some mainBody }

def prog : Prog FTy Clause := [mainFn, f]

def script : Script := ⟨[
  [ fun a => .finish (.call (1, 0) (passing [("w", .ref (v a "a"))]) [] (0, 1)), fun _ => .finish (.ret []) ],
  [ fun _ => .finish (.goto (1, 1)), fun _ => .finish (.goto (1, 2)), fun _ => .finish (.ret []) ] ]⟩

/-! ## The run -/

/-- `main` at its call of `f`. -/
def atCall : Machine Pt := Machine.start script
/-- `f` as it begins. -/
def entered : Machine Pt := (stepBy script {} atCall []).getD atCall
/-- `f` at its second node. -/
def later : Machine Pt := (stepBy script {} entered []).getD entered

def strandOf (m : Machine Pt) : Strand Pt := (m.strand? []).getD { id := [], frames := [] }
def frameOf (m : Machine Pt) : Frame Pt :=
  (strandOf m).frames.head?.getD { point := (9, 9), act := ([], 9), origin := [] }

theorem first : stepBy script {} atCall [] = some entered := HostSteps.some_getD (by decide +kernel)
theorem second : stepBy script {} entered [] = some later := HostSteps.some_getD (by decide +kernel)

theorem reaches_later : Reaches script {} entered later := .step _ _ _ (.strand []) second (.refl _)
theorem reaches_from_start : Reaches script {} (Machine.start script) later :=
  .step _ _ _ (.strand []) first reaches_later

def isRun : Mode Pt → Bool
  | .run => true
  | _ => false

/-- What `RunningFrame` asks of a machine but that the execution reaches it. -/
def runs (m : Machine Pt) : Bool :=
  m.ended.isNone && (m.strand? []).isSome && (strandOf m).pending.isEmpty && isRun (strandOf m).mode &&
    (strandOf m).frames.head?.isSome

theorem running {m : Machine Pt} (there : Reaches script {} (Machine.start script) m) (h : runs m = true) :
    RunningFrame script {} m [] (strandOf m) (frameOf m) := by
  simp only [runs, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨ended, strand⟩, pending⟩, mode⟩, frames⟩ := h
  refine ⟨there, Option.isNone_iff_eq_none.mp ended, HostSteps.some_getD strand, List.isEmpty_iff.mp pending, ?_, ?_⟩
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

theorem call_begins : BeginsAt script {} atCall [] (strandOf atCall) (frameOf atCall) entered (frameOf later).act where
  running := running (.refl _) (by decide +kernel)
  step := first
  fresh := by decide +kernel
  begun := by decide +kernel

/-! ## The reading -/

/-- The symbol of the requirement's one position, as `f` and as its caller
spell it: neither spelling is a name of the fixture. -/
def position : Sym := symIx "w.len - 1"

/-- The last index of `w` where a frame runs: `f` has appended once from its
second node on. -/
def lastNow (fr : Frame Pt) : Nat := if fr.point = (1, 0) ∨ fr.point.1 = 0 then 3 else 4

/-- The reading that gives the position the length the window has now. -/
def moving : Realization FTy Pt := { ArgumentPathCases.usual with val := fun _ fr _ => lastNow fr }

theorem at_f : AtNode prog moving (frameOf later).point "f" 1 f fBody := ⟨by decide +kernel, rfl, rfl⟩
theorem at_main : AtNode prog moving (frameOf atCall).point "main" 0 mainFn mainBody := ⟨by decide +kernel, rfl, rfl⟩

def chosen (_ : String) : CodePath := loc "a"

theorem passed_paths :
    PassedPaths moving atCall (frameOf atCall) "main" 0 f.boundary site.args entered (frameOf later).act chosen := by
  intro x paths given
  by_cases hw : x = "w"
  · subst hw
    cases given
    exact ⟨by decide +kernel, .one (v ([], 0) "a"), .one (v ([], 0) "a"), one_of (by decide +kernel),
      one_of (by decide +kernel), Sel.IsPrefix.refl _⟩
  · have none_ : f.boundary.argument site.args x = none := by
      simp [Boundary.argument, f, bnd, refP, List.findIdx?_cons, Ne.symm hw]
    rw [none_] at given
    cases given

/-- The requirement's read as `f`'s own cover, and as the call compares it. -/
def own : CodePath :=
  ⟨.refParam "w", contractRead.stepsAt true f.boundary (selfArgs f.boundary) [("w", ⟨.refParam "w", []⟩)]⟩
def compared : CodePath :=
  ⟨.binding "a", contractRead.stepsAt false f.boundary site.args
    (("w", loc "a") :: f.boundary.chosenPaths site.args chosen contractRead.others)⟩

#guard own == ⟨.refParam "w", [.index "(entry(w)^#len - 1u64)"]⟩
#guard compared == loc "a" [.index "(a#len - 1u64)"]
#guard (comparedCovers f.boundary).contains (false, own)
#guard ((footprint f.boundary site.args).map (·.access.path)).contains compared

theorem compared_as : ComparedAs f.boundary site.args chosen false own compared :=
  .read contractRead []
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr
      ⟨rd, List.mem_flatMap.mpr ⟨clause, List.mem_singleton.mpr rfl, List.mem_singleton.mpr rfl⟩, rfl⟩)))
    (by decide +kernel) (by decide +kernel)

/-- The position moved with the window's length, which the premise refuses. -/
theorem moved_refused : ¬ CoverPositionsKeptAt script {} prog moving later := by
  intro h
  have kept := (h [] _ _ "f" 1 f fBody (running reaches_from_start (by decide +kernel)) at_f).1 atCall []
    (strandOf atCall) (frameOf atCall) entered "main" 0 mainFn mainBody site chosen false own compared "w"
    [.index .u64 position] (.path ⟨.binding "a", []⟩) [.index .u64 position] call_begins reaches_later at_main rfl rfl
    passed_paths compared_as rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have values : [[lastNow (frameOf later)]] = [[lastNow (frameOf atCall)]] := kept
  exact absurd values (by decide +kernel)

/-- What it asks of this call holds at `f`'s first node, before the append. -/
example : SamePositions (moving.val entered (frameOf entered)) (moving.val atCall (frameOf atCall))
    [.index FTy.u64 position] [.index FTy.u64 position] := by
  show [[lastNow (frameOf entered)]] = [[lastNow (frameOf atCall)]]
  decide +kernel

end ArgumentPathsTesting
