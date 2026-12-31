module

public import Whitefoot.ConcurrencyProof.CopyReturn
public import Whitefoot.ConcurrencyProof.CopyProgress
public import Whitefoot.ConcurrencyProof.CopyWriteback
public import Whitefoot.OwnProofs.ExitControlSame

/-! # The last write of an accumulating row [PAR-4, WAIT-2]

The operand can execute a whole row of its own. Only a successful
continuation is used here. In either operand order its result comes
from the operation table and is owned. The old value is saved before
the final write, so the subsequent transfer leaves that write in place.
-/

@[expose] public section


namespace Kernel.JoinCopies
open FrameStep Varied Operand

variable {P : Type} {r : StrandReach} {p temp q : Place} {ctl : Control P}
  {hold : Held → Held}

/-- A successful execution ends in a put of an owned value at the
redirected destination, followed by a transfer. -/
def EndsInPut (r : StrandReach) (row : Row P) (q : Place) : Prop :=
  ∀ s t before events ctl, execRow r row s before = .ok t events ctl →
    Transfers ctl ∧ ∃ (u : Store) (v : Owned), u.put q (some (.owned v)) = some t

theorem finalWrite (v : Owned) (dest : p.redirectBy r.redirect = q)
    (transfer : Transfers ctl) : EndsInPut r (.write p (.owned v) (.finish ctl)) q := by
  intro s t before events result ok
  simp only [execRow] at ok
  split at ok <;> try contradiction
  rename_i u _ put
  simp only [RowResult.ok.injEq] at ok
  obtain ⟨rfl, rfl, rfl⟩ := ok
  subst q
  exact ⟨transfer, s, v, put⟩

theorem displaced (v : Owned) (dest : p.redirectBy r.redirect = q)
    (transfer : Transfers ctl) : EndsInPut r (displace hold p temp ctl (.owned v)) q := by
  intro s t before events result ok
  unfold displace at ok
  rw [execRow] at ok
  split at ok <;> try contradiction
  rw [execRow] at ok
  split at ok <;> try contradiction
  exact finalWrite v dest transfer _ _ _ _ _ ok

private theorem evaluated {k : Held → Row P} {left : Bool} {eval : List Owned → Except String Owned}
    {old operand : Held} (finish : ∀ v, EndsInPut r (k (.owned v)) q) :
    EndsInPut r (operated left eval k old operand) q := by
  unfold operated
  split
  · unfold fromResult
    split
    · exact finish _
    · intro _ _ _ _ _ ok
      cases ok
  · intro _ _ _ _ _ ok
    cases ok

theorem accumulated {left : Bool} {eval : List Owned → Except String Owned}
    {operand : Row Held} {k : Held → Row P} (finish : ∀ v, EndsInPut r (k (.owned v)) q) :
    EndsInPut r (accRow left eval p operand k) q := by
  intro s t before events result ok
  cases left with
  | true =>
    simp only [accRow, ↓reduceIte] at ok
    rw [execRow] at ok
    split at ok <;> try contradiction
    obtain ⟨_, _, _, _, rest⟩ := of_execRow_graft ok
    exact evaluated finish _ _ _ _ _ rest
  | false =>
    simp only [accRow, Bool.false_eq_true, ↓reduceIte] at ok
    obtain ⟨_, _, _, _, rest⟩ := of_execRow_graft ok
    rw [execRow] at rest
    split at rest <;> try contradiction
    exact evaluated finish _ _ _ _ _ rest

variable {C : Type} [Code C P] {c : C} {env : Env} {m n : Machine P}
  {st : Strand P} {y : StrandId} {f : Frame P} {fs : List (Frame P)}

/-- Link the row to the actual machine after the transfer, including a
scope exit that queues work for a later step. -/
theorem rowPut (step : stepBy c env m y = some n) (look : m.strand? y = some st)
    (mode : st.mode = .run) (idle : st.pending = []) (frames : st.frames = f :: fs)
    (finish : EndsInPut st.reach (Code.rowAt c f.point f.act) q) :
    ∃ (u : Store) (v : Owned), u.put q (some (.owned v)) = some n.store := by
  obtain ⟨next, es, raw⟩ := stepBy_next step
  have done := ReplaySteps.commitOf step raw
  obtain ⟨store, evs, ctl, row⟩ := row_of_step raw look mode idle frames
  obtain ⟨transfer, put⟩ := finish _ _ _ _ _ row
  obtain ⟨live, ⟨t, found, active⟩, room⟩ := stepStrand_next_shape raw
  cases look.symm.trans found
  have run : stepStrand c env m y = rowStep c env m { st with steps := st.steps + 1 } := by
    simp only [stepStrand, live, look, active, room, idle, mode, Bool.false_eq_true, ↓reduceIte]
  rw [run, rowStep_ok (st := { st with steps := st.steps + 1 }) frames row] at raw
  have same : next.store = store := by
    rcases transfer with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
    · rw [ControlSame.goto_store raw, Machine.noteClaims_store, Machine.emit_store]
    · rw [ControlSame.scopeExit_store raw, Machine.noteClaims_store, Machine.emit_store]
  rw [done]
  change ∃ (u : Store) (v : Owned), u.put q (some (.owned v)) = some next.store
  rwa [same]

/-- Collapse writes to a whole binding to its last actual put. An event
supplies the location only. The value comes from the store transition. -/
theorem lastEdit {u : Store} {v : Owned} (whole : q.path = [])
    (put : u.put q (some (.owned v)) = some n.store)
    (event : WrittenAt (stepEvents m n) q (some (.owned v))) :
    Edits (fun p w => WrittenAt (stepEvents m n) p w ∧
      (p = q → ∃ v, w = some (.owned v))) q.root m.store n.store := by
  have reset : m.store.put q (some (.owned v)) = some (m.store.setRoot q.root (some (.owned v))) := by
    simp only [Store.put, whole]
  refine .same (.put .refl ⟨event, fun _ => ⟨v, rfl⟩⟩ rfl reset) ?_
  have value := StateProof.get?_put_self put
  rw [Store.get?, whole] at value
  exact value.trans (Store.root?_setRoot_self _ _ _).symm


/-- Classify the active strand only when there is a write. A transfer
can leave pending work. A joining strand can be nested arbitrarily deep. -/
inductive WriteSite (c : C) (m : Machine P) : StepSource → Place → Prop
  | row {q : Place} {y : StrandId} {st : Strand P} {f : Frame P} {fs : List (Frame P)} :
      m.strand? y = some st → st.mode = .run → st.pending = [] → st.frames = f :: fs →
      EndsInPut st.reach (Code.rowAt c f.point f.act) q → WriteSite c m (.strand y) q
  | ret {q : Place} {y : StrandId} {st : Strand P} {f g : Frame P} {gs : List (Frame P)}
      {store : Store} {evs : List RowEvent} {results : List Owned} :
      m.strand? y = some st → st.mode = .run → st.pending = [] → st.frames = f :: g :: gs →
      execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok store evs (.ret results) →
      (∀ a ∈ RowEvent.accesses evs, a.writes = true → a.place.root ≠ q.root) →
      WriteSite c m (.strand y) q
  | join {q : Place} {y : StrandId} {st : Strand P} {ids : List StrandId} {cells : List Cell} {next : P} :
      m.strand? y = some st → st.pending = [] → st.mode = .joining ids cells next →
      WriteSite c m (.strand y) q

theorem IntervalStep.writes {last : Machine P} {b : MemberSite P} {k : MemberKey}
    {z : StrandId} {src : StepSource} {x : CellPart}
    (h : IntervalStep c env last b z k m n src) (under : z <+: src.concerns)
    (exactPart : ∀ e ∈ stepEvents m n, ∀ a, e.kind = .access a → a.writes = true →
      a.place.overlaps (x.copy (z, 0)) = true → a.place = x.copy (z, 0) ∧ a.kind ≠ .consume)
    (site : x.sub = [] → ∀ e ∈ stepEvents m n, ∀ a, e.kind = .access a → a.writes = true →
      a.place = x.copy (z, 0) → WriteSite c m src (x.copy (z, 0))) :
    Writes m n (x.copy (z, 0)) := by
  refine ⟨exactPart, ?_⟩
  rintro whole ⟨e, mem, a, kind, write, hit⟩ live
  have eq := (exactPart e mem a kind write hit).1
  cases site whole e mem a kind write eq with
  | row look mode idle frames finish =>
    obtain ⟨u, v, put⟩ := rowPut (c := c) (env := env) h.step look mode idle frames finish
    exact lastEdit (n := n) whole put ⟨e, mem, a, kind, write, eq, nofun⟩
  | ret look mode idle frames row quiet =>
    exact returnEdits (inv_reaches h.before (inv_start c)) (env := env) h.step look mode idle frames row quiet live
  | join look pending mode =>
    exact joinedEdits h.state h.before h.step look pending mode under x

#print axioms IntervalStep.writes

end Kernel.JoinCopies
