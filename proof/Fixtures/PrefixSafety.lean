import Whitefoot.SafetyProof.Composition
import Whitefoot.ConcurrencyProof.SourceStops

namespace Kernel

-- Even a strand still joining a nonempty list of children needs no
-- reduction when it holds no cells.
example {C P : Type} [Code C P] {c : C} {env : Env} {m : Machine P}
    {G : P → Prop} {s : StrandId} {why : String}
    (rows : RowsSettle c G) (reach : Reaches c env (Machine.start c) m)
    (plain : ∀ st ∈ m.strands, ∀ ids cells next, st.mode = .joining ids cells next → cells = [])
    (stuck : stepStrand c env m s = .stop (.stuck why)) : why ∉ reduceStops :=
  SourceStops.noReductionStop rows reach plain stuck

-- A history is supplied by the caller. A later choice to overlap is unrestricted.
example {R : Reader} {src : SourceProgram} {start : EntryStart} {env : Env}
    {received : start.Formed}
    (history : ∀ m prior, Execution (R.started src start received) env (m :: prior) → NoneTaken m →
      (∀ s why, stepStrand (R.started src start received) env m s ≠ .stop (.stuck why)) ∧
      ArrivalsCoveredIn (R.setting src) (R.symbolic src) (R.derives src) (R.history src)
        (R.symbolic src).joinOf (R.symbolic src).preds (R.symbolic src).opens referentBinding SPt.of (R.InSource src)
        ((m :: prior).map (Machine.asStatements (R.code src))) ∧ ¬ Race m.trace) :
    (∀ m, Reaches (R.code src) env (R.startOf src start) m → NoneTaken m →
      ∀ s why, stepStrand (R.code src) env m s ≠ .stop (.stuck why)) ∧
    R.FactsHoldAt src env start ∧
    (∀ m, Reaches (R.code src) env (R.startOf src start) m → NoneTaken m → ¬ Race m.trace) :=
  safetyOfPrefixes history

end Kernel
