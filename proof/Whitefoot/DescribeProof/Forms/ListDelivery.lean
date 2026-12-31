module

public import Whitefoot.DescribeProof.Forms.ListObjects
public import Whitefoot.DescribeProof.BodyKept

/-!
# Delivering one result to a list slot (#2122)

The earlier slots are compared to the store before the row, even for a
control that changes another root after writing the result. The type is
that of the original item, before a part move rewrites the expression.
-/

@[expose] public section


namespace Kernel.FormsProof.ListStage

open DescribeProof

def Earlier (act : ActId) (i : Nat) (before after : Store) : Prop :=
  ∀ j, j < i → after.get? (listSlot act j) = before.get? (listSlot act j)

def Filled (σ : StateSetting) (act : ActId) (i : Nat) (before after : Store) (ty : Option σ.Ty) : Prop :=
  Earlier act i before after ∧ ∃ w, after.get? (listSlot act i) = some (.owned w) ∧
    ∀ t, ty = some t → typedHeld σ (.owned w) t = true

/-- The slot comparison at the machine immediately after a successful
stage, with the releases owed by its successor accounted for. -/
def Fills (R : Reader) (src : SourceProgram) (env : Env) (m : Machine SourcePt) (s : StrandId)
    (f : Frame SourcePt) (strand : Strand SourcePt) (i n : Nat) (ty : Option (R.setting src).Ty) : Prop :=
  ∀ t events ctl, execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok t events ctl →
    ∀ m1 st1, stepBy (R.code src) env m s = some m1 → m1.strand? s = some st1 →
      st1.goesOn = some { f with point := { f.point with phase := afterListed n i } } ∧
      Filled (R.setting src) f.readAct i m.store (m1.store.emptied st1.owedPlaces) ty

variable {σ : StateSetting} {act : ActId} {i : Nat} {before u written after : Store} {ty : Option σ.Ty}

theorem Earlier.emptied (same : Earlier act i before u) {owed : List Place}
    (apart : ∀ j, j < i → ∀ p ∈ owed, p.overlaps (listSlot act j) = false) :
    Earlier act i before (u.emptied owed) :=
  fun j lt => (emptied_apart owed u (apart j lt)).trans (same j lt)

/-- The result evidence for an in-row operation is supplied at delivery.
No facts about the execution after the write are required. -/
theorem delivery_filled {w : Owned} (same : Earlier act i before u)
    (typed : ∀ t, ty = some t → typedHeld σ (.owned w) t = true)
    (put : u.put (listSlot act i) (some (.owned w)) = some written) :
    Filled σ act i before written ty :=
  ⟨fun j lt => (earlier_slot put lt).trans (same j lt), w, StateProof.get?_put_self put, typed⟩

theorem Filled.kept (filled : Filled σ act i before written ty)
    (kept : ∀ j, j ≤ i → after.get? (listSlot act j) = written.get? (listSlot act j)) :
    Filled σ act i before after ty := by
  obtain ⟨same, w, got, typed⟩ := filled
  exact ⟨fun j lt => (kept j (Nat.le_of_lt lt)).trans (same j lt),
    w, (kept i (Nat.le_refl i)).trans got, typed⟩

theorem Filled.emptied (filled : Filled σ act i before written ty) {owed : List Place}
    (apart : ∀ j, j ≤ i → ∀ p ∈ owed, p.overlaps (listSlot act j) = false) :
    Filled σ act i before (written.emptied owed) ty :=
  filled.kept fun j le => emptied_apart owed written (apart j le)

/-- The control writes the handle and may also set the new object's state. -/
theorem handle_filled {R : Reader} {src : SourceProgram} {m m1 : Machine SourcePt}
    {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt}
    {fn : SourceFn} {s0 : Tree} {st0 : State (R.setting src)} {inputs : SValuation → Prop}
    {w : Witness R} {permits : HostPermits} {env : Env} {start : EntryStart} {received : start.Formed}
    {events : List RowEvent} {next : SourcePt} {o : ObjId} {exprType : Option (R.setting src).Ty}
    (premises : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (here : Here R src m prior s f strand fn s0 st0 inputs)
    (step : stepBy (R.started src start received) env m s = some m1)
    (row : HandleRow R src m f strand u events i next o)
    (same : Earlier f.readAct i m.store u)
    (typed : ∀ t, exprType = some t → typedHeld (R.setting src) (.owned (.handle o)) t = true) :
    Filled (R.setting src) f.readAct i m.store m1.store exprType := by
  obtain ⟨_, put, kept⟩ := handle_written premises free reach here step row
  exact (delivery_filled same typed put).kept fun j _ => kept j

end Kernel.FormsProof.ListStage
