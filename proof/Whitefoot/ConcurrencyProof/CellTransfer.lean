module

public import Whitefoot.ConcurrencyProof.CellDelivery
public import Whitefoot.ConcurrencyProof.Guards
public import Whitefoot.ConcurrencyProof.ReplaySteps
public import Whitefoot.OwnProofs.ExitControlSame

/-! # Accumulating assignments through the end of their machine step [PAR-4]

A scope exit may record an end and enqueue releases. Those releases run
in later steps. No access of this step can come from the scope end.
-/

@[expose] public section


namespace Kernel.CellDelivery

open Varied ReplaySteps CellWriteValues

variable {P C : Type} [Code C P] {c : C} {env : Env} {m n : Machine P}
  {st : Strand P} {f : Frame P} {fs : List (Frame P)} {ctl : Control P}
  {es : List RowEvent} {t : Store} {y : StrandId} {q : Place}

private theorem controlTail {accs : List Access} {eff out : List Effect}
    (record : m.record = true) (transfer : Transfers ctl)
    (act : applyControl env m st f fs ctl accs eff = .next n out) :
    n.store = m.store ∧ ∃ tail, Guards.kinds n = Guards.kinds m ++ tail ∧
      ∀ a, EvKind.access a ∉ tail := by
  rcases transfer with ⟨_, rfl⟩ | ⟨ends, _, _, rfl⟩
  · refine ⟨ControlSame.goto_store act, [], ?_, by simp⟩
    simp only [applyControl] at act
    cases act
    exact (List.append_nil _).symm
  · refine ⟨ControlSame.scopeExit_store act, ?_⟩
    simp only [applyControl] at act
    split at act
    · cases act
      split
      · exact ⟨[], (List.append_nil _).symm, by simp⟩
      · exact ⟨[.scopeEnd (ends.map (Root.binding f.act))],
          Guards.emit_kinds m st.id _ record, by simp⟩
    · cases act

theorem transferStep (reach : Reaches c env (Machine.start c) m)
    (step : stepBy c env m y = some n) (look : m.strand? y = some st)
    (idle : st.pending = []) (mode : st.mode = .run) (frames : st.frames = f :: fs)
    (row : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok t es ctl)
    (transfer : Transfers ctl) :
    n.store = t ∧ Logged es (stepEvents m n) ∧
      ∀ e ∈ stepEvents m n, ∀ a, e.kind = .access a →
        ∃ b ∈ RowEvent.accesses es, a.kind = b.kind ∧ a.place = b.place := by
  obtain ⟨stamp, windows, u, effects, act, rfl⟩ := rowNextOfWith step look idle mode frames row
  have record := (FrameStep.inv_reaches reach (FrameStep.inv_start c)).record
  have noted := Guards.noted (RowEvent.accesses es)
    (({ m with store := t } : Machine P).emit st.id (stamp.kinds es))
  rw [Machine.afterStampedRow_eq] at act
  have recorded : ((({ m with store := t } : Machine P).emit st.id (stamp.kinds es)).noteClaims
      (RowEvent.accesses es)).record = true :=
    noted.2.1.trans ((Guards.Log.emit_record _ _ _).trans record)
  obtain ⟨store, tail, ends, quiet⟩ := controlTail recorded transfer act
  have start : Guards.kinds ((({ m with store := t } : Machine P).emit st.id (stamp.kinds es)).noteClaims
      (RowEvent.accesses es)) = Guards.kinds m ++ stamp.kinds es := by
    refine Eq.trans ?_ (Guards.emit_kinds ({ m with store := t } : Machine P) st.id _ record)
    exact congrArg (fun l : Array Event => l.toList.map (·.kind)) noted.1
  have all : Guards.kinds (commit u effects) = Guards.kinds m ++ (stamp.kinds es ++ tail) := by
    rw [← List.append_assoc, ← start]
    exact ends
  have log := Guards.step_kinds all
  refine ⟨store.trans (by rw [Machine.noteClaims_store, Machine.emit_store]),
    ⟨stamp, _, log.trans (List.append_assoc _ _ _)⟩, ?_⟩
  intro e mem a kind
  have seen : EvKind.access a ∈ (stepEvents m (commit u effects)).map (·.kind) :=
    List.mem_map.mpr ⟨e, mem, kind⟩
  rw [log] at seen
  obtain ⟨b, here, rfl⟩ := stamp.mem.mp ((List.mem_append.mp seen).resolve_right (quiet a))
  exact ⟨b, here, rfl, rfl⟩

/-- What a row's accesses keep to, the step's recorded accesses keep to. -/
theorem Exact.recorded (one : Exact q es) {a : Access}
    (found : ∃ b ∈ RowEvent.accesses es, a.kind = b.kind ∧ a.place = b.place) (write : a.writes = true)
    (hit : a.place.overlaps q = true) : a.place = q ∧ a.kind ≠ .consume := by
  obtain ⟨b, mem, kind, place⟩ := found
  rw [kind, place]
  refine one b mem ?_ (place ▸ hit)
  unfold Access.writes at write ⊢
  rw [← kind]
  exact write

/-- Index the final put before projecting to edits for the copy proof.
Keep the stronger value predicate until projecting to owned contents. -/
theorem assignmentStep {T : Owned → Prop} {v : Owned}
    (reach : Reaches c env (Machine.start c) m)
    (step : stepBy c env m y = some n) (look : m.strand? y = some st)
    (idle : st.pending = []) (mode : st.mode = .run) (frames : st.frames = f :: fs)
    (row : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok t es ctl)
    (transfer : Transfers ctl) (one : FinalWrite q es)
    (got : t.get? q = some (.owned v)) (typed : T v) :
    (∀ e ∈ stepEvents m n, ∀ a, e.kind = .access a → a.writes = true →
      a.place.overlaps q = true → a.place = q ∧ a.kind ≠ .consume) ∧
    (∀ i w, CellWriteValues.At st.reach (Code.rowAt c f.point f.act) m.store t es ctl i q w →
      ∃ e a, (stepEvents m n)[i]? = some e ∧ e.kind = .access a ∧ a.place = q ∧
        a.writes = true ∧ w = some (.owned v) ∧ T v) ∧
    FrameStep.Edits (fun p w => FrameStep.WrittenAt (stepEvents m n) p w ∧
      (p = q → ∃ u, w = some (.owned u) ∧ T u)) q.root m.store n.store := by
  obtain ⟨store, log, accesses⟩ := transferStep reach step look idle mode frames row transfer
  refine ⟨fun e he a ha => one.exact.recorded (accesses e he a ha), ?_, ?_⟩
  · intro i w edit
    obtain ⟨e, a, found, kind, place, writes, _⟩ := edit.logged log
    exact ⟨e, a, found, kind, place, writes, (one.installed edit).trans got, typed⟩
  rw [store]
  exact one.typedEdits row got typed _ log

#print axioms transferStep
#print axioms assignmentStep

end Kernel.CellDelivery
