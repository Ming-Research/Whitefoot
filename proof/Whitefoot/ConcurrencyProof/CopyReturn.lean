module

public import Whitefoot.ConcurrencyProof.CopyWriteback
public import Whitefoot.ConcurrencyProof.CellRuns

/-! # A return to a redirected destination [WAIT-2]

The returning row evaluates the results and the control installs them.
The row can use other bindings. It must spare this copy until the
control writes it. Dropping the callee's activation cannot drop a root
that is still active in the successor.
-/

@[expose] public section


namespace Kernel.JoinCopies
open FrameStep Varied

variable {P : Type} {q : Place} {m n : Machine P} {y : StrandId} {r : StrandReach}
  {code : Row P} {store : Store} {evs : List RowEvent} {ctl : Control P}

theorem CopyChanges.quietRow (inv : Inv m)
    (row : execRow r code m.store [] = .ok store evs ctl)
    (quiet : ∀ a ∈ RowEvent.accesses evs, a.writes = true → a.place.root ≠ q.root) :
    CopyChanges y m (m.afterRow y store evs) q := by
  refine ⟨(Rel.refl inv).row row, ?_⟩
  rw [Machine.afterRow, Machine.noteClaims_store, Machine.emit_store]
  apply (execRow_frame code m.store [] store evs ctl row inv.bound).2.2 q.root |>.within
  rintro p w ⟨a, v, mem, write, rfl, _⟩ root
  exact (quiet a (List.mem_filterMap.mpr ⟨_, mem, rfl⟩) write root).elim

theorem CopyChanges.drop {a : Machine P} (h : CopyChanges y a m q) (act : ActId)
    (apart : ∀ name, q.root ≠ .binding act name) : CopyChanges y a (m.dropActivation act) q :=
  ⟨h.rel.drop act, .same h.edits (root?_drop_other _ _ apart)⟩

variable {C : Type} [Code C P] {c : C} {env : Env} {st : Strand P}
  {f g : Frame P} {gs : List (Frame P)} {results : List Owned}

theorem returnEdits (inv : Inv m) (step : stepBy c env m y = some n)
    (look : m.strand? y = some st) (mode : st.mode = .run) (idle : st.pending = [])
    (frames : st.frames = f :: g :: gs)
    (row : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok store evs (.ret results))
    (quiet : ∀ a ∈ RowEvent.accesses evs, a.writes = true → a.place.root ≠ q.root)
    (live : ∀ act name, q.root = .binding act name → act ∈ n.store.acts) :
    Edits (fun p w => WrittenAt (stepEvents m n) p w ∧
      (p = q → ∃ v, w = some (.owned v))) q.root m.store n.store := by
  obtain ⟨next, es, raw⟩ := stepBy_next step
  have done := ReplaySteps.commitOf step raw
  obtain ⟨going, ⟨t, found, active⟩, room⟩ := stepStrand_next_shape raw
  cases look.symm.trans found
  have run : stepStrand c env m y = rowStep c env m { st with steps := st.steps + 1 } := by
    simp only [stepStrand, going, look, active, room, idle, mode, Bool.false_eq_true, ↓reduceIte]
  rw [run, rowStep_ok (st := { st with steps := st.steps + 1 }) frames row] at raw
  have apart : ∀ name, q.root ≠ .binding f.act name := by
    intro name eq
    have mem := live f.act name eq
    rw [done] at mem
    exact ((ReplayEffects.ret_cons raw rfl).2.2.2 f.act |>.mp mem).2 rfl
  have start := CopyChanges.quietRow (y := st.id) inv row quiet
  have base := (start.emit st.id (activationEnd (m.afterRow st.id store evs) f.act)).drop f.act apart
  simp only [applyControl, List.isEmpty_cons, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at raw
  split at raw <;> try contradiction
  split at raw <;> try contradiction
  split at raw <;> try contradiction
  split at raw <;> try contradiction
  split at raw <;> try contradiction
  rename_i out pairs
  cases raw
  rw [done]
  refine (base.pairs pairs ?_).edits
  intro v mem
  split at mem
  · obtain ⟨u, _, eq⟩ := List.mem_map.mp (List.of_mem_zip mem).2
    exact ⟨u, eq.symm⟩
  · cases mem

end Kernel.JoinCopies
