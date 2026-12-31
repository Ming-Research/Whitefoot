module

public import Whitefoot.DescribeProof.Compose
public import Whitefoot.DescribeProof.MeasuredTrace

/-! # Measured evidence at each ready occurrence in a source view -/

@[expose] public section


namespace Kernel.DescribeProof
open StateProof ReadyArrivalsProof

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {ms : List (Machine SourcePt)} {view : Machine SourcePt → Machine SourcePt}

/-- The trace is in the view. No execution of the mapped machines is required. -/
def MeasuredAt (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt))
    (s : StrandId) (f : Frame SourcePt) : Prop :=
  ∃ inputs st v, R.Traced src s f.readAct (m :: prior) (SPt.of f.point) (R.reading src m prior s f) inputs ∧
    stateAt (R.symbolic src) (R.derives src) (SPt.of f.point) = some st ∧
    Measured st (R.reading src m prior s f) inputs v

/-- On a calls-only prefix the measured history already has the right machines. -/
theorem measuredAt_calls {x : MeasureHistory R src} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    {f : Frame SourcePt} {row alive inputs st v}
    (turns : x.turns = m :: prior) (act : x.act = f.readAct)
    (calls : ∀ n ∈ m :: prior, n.CallsOnly (R.code src))
    (run : MeasuredRun x row alive (SPt.of f.point) (R.reading src m prior x.strand f) inputs st v) :
    MeasuredAt R src (Machine.asStatements (R.code src) m)
      (prior.map (Machine.asStatements (R.code src))) x.strand f := by
  rw [Machine.asStatements_callsOnly (calls m List.mem_cons_self),
    asStatements_calls (fun n hn => calls n (List.mem_cons_of_mem _ hn))]
  have trace := run.point.trace
  rw [turns, act] at trace
  exact ⟨inputs, st, v, trace, run.point.lookup, run.point.measured⟩

def MeasuredOccurrences (R : Reader) (src : SourceProgram) (ms : List (Machine SourcePt))
    (view : Machine SourcePt → Machine SourcePt) : Prop :=
  ∀ i m (prior : List (Machine SourcePt)), prior.length = i → m :: prior <:+ ms →
    ∀ s f, Ready (view m) s f → R.InSource src f.point → MeasuredAt R src (view m) (prior.map view) s f

/-- One valuation covers a ready arrival and makes true both the join bounds
selected there and the forms its state carries. -/
def OccurrenceBounds (R : Reader) (src : SourceProgram) (ms : List (Machine SourcePt))
    (view : Machine SourcePt → Machine SourcePt) : Prop :=
    ∀ x ∈ readyArrivals (R.setting src) (R.history src) (R.symbolic src).joinOf
      (R.symbolic src).preds (R.symbolic src).opens referentBinding (fromStart (ms.map view)),
      R.InSource src x.1 →
      ∃ st v, stateAt (R.symbolic src) (R.derives src) (SPt.of x.1) = some st ∧
        CoversUnder (R.setting src) st x.2 v ∧
        (∀ fact ∈ st.facts, fact.source = .join → v.holds fact.cond = true →
          fact.Selected (frameOf (R.setting src) st (evalAll (R.setting src) v st) x.2.entry x.2.store x.2.history) →
          Holds (R.setting src).toRelSetting
            (frameOf (R.setting src) st (evalAll (R.setting src) v st) x.2.entry x.2.store x.2.history) fact.stated) ∧
        CarriedHold (R.setting src) st v x.2.entry x.2.store x.2.history

theorem measured_bounds (ex : Execution (R.started src start received) env ms)
    (ids : ∀ m, (view m).strands.map (·.id) = m.strands.map (·.id))
    (all : MeasuredOccurrences R src ms view) : OccurrenceBounds R src ms view := by
  intro x hx source
  obtain ⟨i, machine, s, f, at_, pair, rfl⟩ := mem_readyArrivals_of hx
  obtain ⟨m, prior, rfl, size, sub, ready, records⟩ := ready_occurrence ex view ids i machine s f at_ pair
  obtain ⟨_, st, v, _, lookup, ev⟩ := all i m prior size sub s f ready source
  rw [records]
  exact ⟨st, v, lookup, ev.covered, fun fact hf _ hc hs => (ev.covered.2.2.2.2 fact hf hc).1 hs, ev.holds⟩

theorem measured_coverage (ex : Execution (R.started src start received) env ms)
    (ids : ∀ m, (view m).strands.map (·.id) = m.strands.map (·.id))
    (all : MeasuredOccurrences R src ms view) :
    ArrivalsCoveredIn (R.setting src) (R.symbolic src) (R.derives src) (R.history src)
      (R.symbolic src).joinOf (R.symbolic src).preds (R.symbolic src).opens referentBinding SPt.of
      (R.InSource src) (ms.map view) := by
  intro x hx source
  obtain ⟨st, v, lookup, covered, _⟩ := measured_bounds ex ids all x hx source
  exact ⟨st, lookup, v, covered⟩

end Kernel.DescribeProof
