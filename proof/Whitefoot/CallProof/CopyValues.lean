module

public import Whitefoot.CallProof.StepValues
public import Whitefoot.ConcurrencyProof.MemberOrdinaryPlaces

/-! # No member's copy of a cell holds a reference

A member accumulates into its copy by operations on values [PAR-4]. The machine
starts each copy with a value. Of all its operations only a row, or the
arguments that a row passes, can store a reference. An argument has no copy's
name (`CopyNamesApart`), so what remains is one step of one row: a row records
no reference at a copy (`RowsSpareCopies`). `holdNone` proves from it that no
copy holds a reference at any turn of the execution.

Nothing here formalizes a sentence of the specification: it is proof machinery
for the operands of installed members.
-/

@[expose] public section


namespace Kernel.CallProof.InputReach

/-- **One step.** No row that a step before `m` ran bound a reference at a
member's copy of a cell. The row names no copy itself, so this asks that the
place a source row stores a reference at is none of the cells that its strand
accumulates: a cell's variable holds a value [PAR-4], and a reference is stored
in a variable of a reference's type [REF-1]. -/
def RowsSpareCopies {C P : Type} [Code C P] (c : C) (env : Env) (m : Machine P) : Prop :=
  ∀ (m₀ : Machine P) (st : Strand P) (f : Frame P) (callers : List (Frame P)) (s' : Store) (evs : List RowEvent)
      (ctl : Control P),
    StepTaken c env m m₀ st.id → st ∈ m₀.strands → st.mode = .run → st.pending = [] → st.frames = f :: callers →
    execRow st.reach (Code.rowAt c f.point f.act) m₀.store [] = .ok s' evs ctl →
    ∀ R ts b, RowEvent.refBind R ts b ∈ evs → ¬ MemberCopy R

namespace CopyValues

open FrameStep StepWalk ReadyArrivalsProof FrameReach StepValues

variable {P : Type} {m n : Machine P} {C : Type} [Code C P] {c : C} {env : Env}

/-- The values at the members' copies. -/
abbrev Copied (R : Root) (_ : Held) : Prop := MemberCopy R

theorem copy_reserved (i : Nat) : (copyName i).startsWith copyPrefix = true := by
  rw [copyName, String.startsWith_string_iff, String.toList_append]
  exact ⟨_, rfl⟩

theorem apart : StepValues.Apart Copied := by
  rintro act n _ plain ⟨b, i, _, eq⟩
  have reserved := copy_reserved i
  rw [← (Root.binding.inj eq).2, plain] at reserved
  cases reserved

/-- The start stores references only in its own activation, which is no
member's. -/
theorem start : StepValues.Good Copied (Machine.start c : Machine P) := by
  intro R h copy found
  refine Classical.byContradiction fun ne => ?_
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ ne
  obtain ⟨x, eq, _⟩ := Machine.start_selects (EntryStart.mem_of_lookup found) hp
  obtain ⟨a, i, member, eq'⟩ := copy
  exact member ((congrArg Prod.fst (Root.binding.inj (eq'.symm.trans eq)).1).trans (EntryStart.act_fst _))

/-- At every machine an execution passes through no copy holds a reference. -/
theorem free {z : Machine P} (names : CopiesUnnamedIn c env z) (stays : RowsStayLocalIn c env z)
    (rows : RowsSpareCopies c env z) (passed : PassesThrough c env z m) : StepValues.Good Copied m := by
  refine reaches_invariant (c := c) (env := env) (m₀ := Machine.start c)
    (fun m : Machine P => Reaches c env m z → StepValues.Good Copied m) (fun _ => start) ?_ passed.1 passed.2
  intro m n src here hm step rest
  have path : Reaches c env m z := .step _ _ _ src step rest
  have hm := hm path
  cases src with
  | terminate =>
    simp only [stepAt, terminateStep] at step
    repeat' split at step
    all_goals first
      | (cases step; done)
      | (cases step; exact hm)
  | host s =>
    simp only [stepAt] at step
    split at step
    · rename_i may
      refine StepValues.produced (fun st k dest writes next hs mode => ?_) step hm
      have id : st.id = s := by simpa using List.find?_some hs
      subst id
      refine stays.2.1 m n st k dest writes next here ?_ rest hs mode
      simp only [stepAt, may, ↓reduceIte]
      exact step
    · cases step
  | strand s =>
    have step : stepBy c env m s = some n := step
    have refs := refs_reaches (stay_before stays path) here
    have given : ∀ (st : Strand P) (f : Frame P) (callers : List (Frame P)) (s' : Store) (evs : List RowEvent)
        (ctl : Control P), m.strand? s = some st → st.mode = .run → st.pending = [] →
        st.frames = f :: callers → execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok s' evs ctl →
        StepValues.Apart Copied ∧ ctl.receivesValue env m f.origin = true ∧ ctl.outsideCopies = true ∧ StepValues.Free Copied s' := by
      intro st f callers s' evs ctl look mode owes frames row
      have id : st.id = s := Lineage.foundId look
      subst id
      have mem : st ∈ m.strands := List.mem_of_find?_eq_some look
      have taken : StepTaken c env z m st.id := ⟨here, n, step, rest⟩
      obtain ⟨received, valid, _⟩ := stays.1 m st f callers s' evs ctl taken mem mode owes frames row
      refine ⟨apart, received, Ordinary.checkedControl
        (names m st.id taken st f callers s' evs ctl look mode owes frames row), fun R h copy found => ?_⟩
      refine Classical.byContradiction fun ne => ?_
      rcases (StepValues.row_recorded valid row).2 R h found ne with old | ⟨ts, b, bound, _⟩
      · exact ne (hm R h copy old)
      · exact rows m st f callers s' evs ctl taken mem mode owes frames row R ts b bound copy
    obtain ⟨n', e, next⟩ := stepBy_next step
    simp only [stepBy, next] at step
    split at step
    · cases step
      have good : StepValues.Good Copied n' := StepValues.own given refs.plain refs.result refs.host next hm
      exact good
    · cases step

end CopyValues

/-- **No copy holds a reference.** One step of one row is left to the source. -/
theorem holdNone {C P : Type} [Code C P] {c : C} {env : Env} {ms : Nat → Machine P} {p : Nat} (run : RunTo c env ms p)
    (names : CopiesUnnamedIn c env (ms p)) (stays : RowsStayLocalIn c env (ms p))
    (rows : RowsSpareCopies c env (ms p)) : CopiesHoldNone ms p :=
  fun _ R h lt copy found => CopyValues.free names stays rows
    ⟨run.started (Nat.le_of_lt lt), run.reaches (Nat.le_of_lt lt) (Nat.le_refl p)⟩ R h copy found

#print axioms holdNone

end Kernel.CallProof.InputReach
