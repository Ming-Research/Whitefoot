import Fixtures.Examples
import Fixtures.Lowering
import Whitefoot.OwnProofs.Common

/-!
# The steps of objects the realization relation refuses

A program may make a frozen object (`frozen_new`), make a decision cell
(`decision_cell_new`) and close a shared object (`shared_close`) [EXEC-2,
PRE-1]. Each program below takes one of these steps and runs to its end on
the machine, and none realizes any ownership body: `controlMatches`
(`Whitefoot/Realizes.lean`) names none of the three controls. A further
handle of a frozen object is refused earlier, by the types of its event
(`evTyped`).
-/

namespace Probe.ObjectControls

open Kernel Probe

section
variable {C P : Type} [Code C P]

/-- The name of a control this fixture is about. -/
def objectStep : Control P → Option String
  | .create .frozen .. => some "frozen"
  | .create .word .. => some "word"
  | .close .. => some "close"
  | _ => none

/-- The control of that kind the root context's row ends with at a machine. -/
def stepNamed (c : C) (m : Machine P) : Option String :=
  if m.ended.isSome then none else
  match m.strand? [] with
  | some st =>
    match st.pending, st.mode, st.frames with
    | [], .run, f :: _ =>
      match execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
      | .ok _ _ ctl => objectStep ctl
      | .stuck _ => none
    | _, _, _ => none
  | none => none

/-- The first such control on the root context's steps from `m`. -/
def firstStep (c : C) (env : Env) : Nat → Machine P → Option String
  | 0, _ => none
  | k + 1, m =>
    match stepNamed c m with
    | some name => some name
    | none =>
      match stepAt c env m (.strand []) with
      | some m' => firstStep c env k m'
      | none => none

theorem firstStep_reaches {c : C} {env : Env} {name : String} :
    ∀ (k : Nat) (m : Machine P), firstStep c env k m = some name →
      ∃ m', Reaches c env m m' ∧ stepNamed c m' = some name
  | 0, _, h => by simp [firstStep] at h
  | k + 1, m, h => by
    unfold firstStep at h
    split at h
    · rename_i n hn
      cases h
      exact ⟨m, .refl m, hn⟩
    · split at h
      · rename_i m' hs
        obtain ⟨n, hr, hn⟩ := firstStep_reaches k m' h
        exact ⟨n, .step m m' n _ hs hr, hn⟩
      · cases h

/-- Code that reaches such a step realizes no program, under no type cells,
derivation, node map or valuation. -/
theorem realizes_nothing {Ty : Type} [DecidableEq Ty] {c : C} {env : Env} {name : String} {k : Nat}
    (h : firstStep c env k (Machine.start c) = some name) (tc : TypeCells Ty)
    (pr : Nat → Nat → Query Ty → Bool) (prog : OwnProgram Ty) (nodeOf : P → Option (Nat × Nat))
    (val : Machine P → Frame P → Valuation) : ¬ RealizesProgram c env tc pr prog nodeOf val := by
  intro hreal
  obtain ⟨m, hr, hm⟩ := firstStep_reaches k _ h
  unfold stepNamed at hm
  split at hm
  · cases hm
  · rename_i hend
    split at hm
    · rename_i st hs
      split at hm
      · rename_i f rest hp hmode hf
        have hrun : RunningFrame c env m [] st f :=
          ⟨hr, by simpa using hend, hs, hp, hmode, rest, hf⟩
        obtain ⟨fn, j, _, hz⟩ := realizes_at hreal hrun
        split at hm
        · rename_i store evs ctl hrow
          rw [hrow] at hz
          have hk := stepRealizes_controls hz
          cases ctl <;> (try cases ‹ObjKind›) <;>
            simp [objectStep, Control.realizable, Control.concurrent] at hm hk
        · cases hm
      · cases hm
    · cases hm

end

/-- `frozen_new` of a value; the handle's scope then ends. -/
def freezes : Script := ⟨[
  [ fun a => .finish (.create .frozen Owned.handles (u8 1) (v a "f") (0, 1)),
    fun a => .finish (.scopeExit ["f"] [(v a "f", Owned.handles)] (0, 2)),
    fun _ => .finish (.ret [statusOwned 0]) ] ]⟩

/-- `decision_cell_new`; the cell's scope then ends. -/
def decides : Script := ⟨[
  [ fun a => .finish (.create .word Owned.handles (.agg false 0 .nil) (v a "cell") (0, 1)),
    fun a => .finish (.scopeExit ["cell"] [(v a "cell", Owned.handles)] (0, 2)),
    fun _ => .finish (.ret [statusOwned 0]) ] ]⟩

/-- A shared object is made and its one handle closed, so that the close
receives the state. -/
def closesLast : Script := ⟨[
  [ fun a => .finish (.create .shared Owned.handles (u8 1) (v a "cell") (0, 1)),
    fun a => .finish (.close (v a "cell") (v a "got") (0, 2)),
    fun a => .finish (.scopeExit ["got"] [(v a "got", Owned.handles)] (0, 3)),
    fun _ => .finish (.ret [statusOwned 0]) ] ]⟩

/-- The contrast: a shared object made and released. -/
def shares : Script := ⟨[
  [ fun a => .finish (.create .shared Owned.handles (u8 1) (v a "cell") (0, 1)),
    fun a => .finish (.scopeExit ["cell"] [(v a "cell", Owned.handles)] (0, 2)),
    fun _ => .finish (.ret [statusOwned 0]) ] ]⟩

-- Each program runs to its end.
#guard [freezes, decides, closesLast, shares].all fun c => exitOf (run c) == some 0
#guard (firstStep shares {} 12 (Machine.start shares)).isNone

section
variable {Ty : Type} [DecidableEq Ty] (tc : TypeCells Ty) (pr : Nat → Nat → Query Ty → Bool)
  (prog : OwnProgram Ty) (nodeOf : Pt → Option (Nat × Nat)) (val : Machine Pt → Frame Pt → Valuation)

theorem frozen_refused : ¬ RealizesProgram freezes {} tc pr prog nodeOf val :=
  realizes_nothing (name := "frozen") (k := 8) (by decide +kernel) tc pr prog nodeOf val

theorem word_refused : ¬ RealizesProgram decides {} tc pr prog nodeOf val :=
  realizes_nothing (name := "word") (k := 8) (by decide +kernel) tc pr prog nodeOf val

theorem close_refused : ¬ RealizesProgram closesLast {} tc pr prog nodeOf val :=
  realizes_nothing (name := "close") (k := 8) (by decide +kernel) tc pr prog nodeOf val

end

/-! ## A further handle of a frozen object -/

/-- The fixtures' cells with a frozen object's handle type, which gives no
state, so no atomic statement reaches a frozen value. -/
def frozenCells : TypeCells OwnFixture.T :=
  { OwnFixture.cells with
    object := fun t => if t == "Frozen<u64>" then some (.frozen, "u64") else OwnFixture.cells.object t
    handle := fun t => t == "Frozen<u64>" || OwnFixture.cells.handle t
    releaseAction := fun t => t == "Frozen<u64>" || OwnFixture.cells.releaseAction t }

/-- A body with two handles of one type. -/
def twoHandles (t : String) : Body OwnFixture.T := { locals := [("a", t, .own), ("b", t, .own)] }

/-- The event of `b = share(&a)`. -/
def further : Ev OwnFixture.T := .handle "b" (OwnFixture.B "a")

#guard evTyped frozenCells [] 0 (twoHandles "Shared") further
#guard evTyped frozenCells [] 0 (twoHandles "Frozen<u64>") further
-- a type that names no object's kind is no handle to share
#guard !evTyped { frozenCells with object := OwnFixture.cells.object } [] 0 (twoHandles "Frozen<u64>") further

end Probe.ObjectControls
