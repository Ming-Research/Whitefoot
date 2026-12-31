module

public import Whitefoot.SafetyProof.GuardAttempt
public import Whitefoot.SafetyProof.MemberAttempt
public import Whitefoot.SafetyProof.SuppliedOrigin

/-! Localize an operations stop on the caller's chosen history. -/

@[expose] public section

namespace Kernel.AttemptReplay
open CallProof PrefixInduction

/-- Keep the actual arrival even when other strands have run since it.
Agreement on the accessed places suffices to move the prefix back there.
A waiting guard instead reads the current store under its held objects. -/
def SourceAttempt (R : Reader) (src : SourceProgram)
    (ms : Nat → Machine SourcePt) (p : Nat) (s : StrandId) (why : String) : Prop :=
  ∃ st f rest, (ms p).strand? s = some st ∧ st.frames = f :: rest ∧ R.InSource src f.point ∧
    ((Ready (ms p) s f ∧ ∃ out es,
      RowPrefix st.reach (Code.rowAt (R.code src) f.point f.act) (ms p).store (.outside why) out es ∧
      ∃ j ≤ p, (∃ a ∈ arrivalsAt (fromStart (ms p :: prior ms p)) j, a.strand = s ∧ a.frame = f) ∧
        (∀ k, j ≤ k → k ≤ p → (ms k).strand? s = some st) ∧
        ((∀ a ∈ RowEvent.accesses es, ∀ k, j ≤ k → k < p →
            StorePut.Agrees (ms k).store (ms (k+1)).store a.place) →
          ∃ u, RowPrefix st.reach (Code.rowAt (R.code src) f.point f.act) (ms j).store (.outside why) u es)) ∨
     (∃ o hd seen next row reads, st.completed = false ∧ st.pending = [] ∧
       st.mode = .atomic o hd seen next ∧ hd.words[seen.length]? = none ∧
       (∀ y ∈ (ms p).strands, y.id ≠ s → ∀ i ∈ hd.held o, i ∉ y.holding) ∧
       Guard (hd.held o) (ms p).store why (hd.test (seen.map (·.1))) reads ∧
       AtHeader (R.code src) f row ∧
       RowPrefix { holding := hd.held o } row (ms p).store (.outside why) (ms p).store (reads.map guardEvent)))

theorem locate {R : Reader} {w : Witness R} {src : SourceProgram} {env : Env}
    {start : EntryStart} {received : start.Formed} {permits : HostPermits}
    {ms : Nat → Machine SourcePt} {p : Nat} {s : StrandId} {why : String}
    (run : RunTo (R.started src start received) env ms p)
    (accepts : R.Accepts src) (calls : CallPremises w src env start received)
    (base : R.TrustedBase permits src env start)
    (free : RaceFreeRuns (R.started src start received) env)
    (paths : letI := R.bodyTypes src; PathsResolveByStep (R.functions src) (w.realization src))
    (placed : PointsPlaced w src) (guards : SuppliedGuardsDefined R src env start)
    (install : ∀ st f, RunningFrame (R.started src start received) env (ms p) s st f →
      ¬ R.InSource src f.point → SuppliedOrigin.Installs R src env start received ms p f.act)
    (stop : stepStrand (R.started src start received) env (ms p) s = .stop (.stuck why))
    (owner : stuckOwner why = some .operations) : SourceAttempt R src ms p s why := by
  have source := SuppliedOrigin.sourceOnly run accepts calls base free paths placed guards install stop owner
  rcases attempted stop owner with
    ⟨f, st, ready, found, out, es, path⟩ |
    ⟨st, o, hd, seen, next, found, active, idle, mode, done, held, reads, path⟩
  · obtain ⟨t, look, _, _, _, rest, frames⟩ := ready.2
    have eq := Option.some.inj (look.symm.trans found)
    subst t
    have arrival := MemberEntry.atArrival (c := R.started src start received) run ready found path
    exact ⟨st, f, rest, found, frames, source st f rest found frames,
      .inl ⟨ready, out, es, path, arrival⟩⟩
  · obtain ⟨f, rest, row, frames, site, prefix_⟩ :=
      waiting (run.started (Nat.le_refl p)) found mode owner path
    exact ⟨st, f, rest, found, frames, source st f rest found frames,
      .inr ⟨o, hd, seen, next, row, reads, active, idle, mode, done, held, path, site, prefix_⟩⟩

end Kernel.AttemptReplay
