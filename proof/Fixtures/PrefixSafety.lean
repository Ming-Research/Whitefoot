import Whitefoot.CallProof.Progress
import Whitefoot.SafetyProof.LaunchOrder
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

open PrefixInduction

-- The destination supplies locality, cells, waits and counts. Its own
-- launch judgments are unavailable until after this step. Keep the
-- waiting exclusion for progress even if this edge takes permission.
example {Q T : Type} [DecidableEq T] {c : Started SiteCode} {env : Env}
    {J : Judges Q} {r : LaunchReading SourcePt Q T} {u m : Machine SourcePt} {src : StepSource}
    (choice : PermittedLaunches c env J r.views (Machine.start c))
    (formed : SitesFormed c.code) (views : ViewsHaveTheirMembers c.code J r.views)
    (names : ReaderNames c.code.base.params c.code.base.source) (plain : c.start.CallerPlain)
    (reach : Reaches c env (Machine.start c) u) (edge : stepAt c env u src = some m)
    (past : Before c env (Prior c env J r) m)
    (cells : CellsStandIn c env r.views (launchDenotes r) m)
    (waits : WaitsInViewIn c J (viewsAt c r.views m) env m)
    (rows : RowsStayLocalIn c env m) (now : HandlesCountedIn m) :
    Ordered m ∧ ∀ s, ¬ MemberWaits c m s :=
  orderedAtEdge choice formed views names plain reach edge past cells waits rows now

-- Dispatch needs the operand of this strand alone, even when its row stops.
example {T K C P : Type} [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P]
    {prog : Prog T K} {c : C} {r : Realization T P} {env : Env} {tc : TypeCells T}
    {m : Machine P} {s : StrandId} {why : String} (h : CallProof.Laid prog c r)
    (typed : ∀ (st : Strand P) (fr : Frame P) (fn : String) (i : Nat) (f : Fn T K) (b : BodyView T) (t : T),
      m.ended = none → m.strand? s = some st → st.completed = false → st.pending = [] →
      st.mode = .run → st.frames.head? = some fr →
      r.site fr.point = some (fn, i) → prog.fn? fn = some f → f.body = some b →
      i ≠ b.normalExit → i ≠ b.returnSink → operandType (b.node i) = some t →
      HandsTyped tc t (r.operand fr.point fr.act) st.reach m.store)
    (exact_ : TypeValuesExact tc r) (reach : Reaches c env (Machine.start c) m)
    (stop : stepStrand c env m s = .stop (.stuck why)) : ¬ L6Stuck why :=
  h.progressAt h.starts_paid typed exact_ reach stop

-- Each dynamic input below concerns just this machine and this attempt.
example {T K : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
    {c : Started SiteCode} {prog : Prog T K} {r : Realization T SourcePt} {tc : TypeCells T}
    {env : Env} {m : Machine SourcePt} {s : StrandId} {why : String} {ty : SourceTyping}
    (accepted : sourceRejections c.code.base.params c.code.base.source ty = [])
    (formed : SourceFormed c.code.base.params c.code.base.source)
    (sites : SitesFormed c.code) (permitted : SitesPermitted c.code)
    (texts : ReaderTexts c.code.base.params c.code.base.source)
    (once : ty.SettlesAsRows c.code.base.params c.code.base.source)
    (laid : CallProof.Laid prog c r) (exact_ : TypeValuesExact tc r)
    (reach : Reaches c env (Machine.start c) m)
    (plain : ∀ st ∈ m.strands, ∀ ids cells next, st.mode = .joining ids cells next → cells = [])
    (free : ¬ MemberWaits c m s) (typed : CallProof.DispatchTyped tc prog r m s)
    (stop : stepStrand c env m s = .stop (.stuck why))
    (own : stuckOwner why ≠ some .ownership) (types : stuckOwner why ≠ some .typing)
    (ops : stuckOwner why ≠ some .operations) (modeled : stuckOwner why ≠ some .unmodeled)
    (statements : why ∉ statementStops) (guards : why ∉ guardStops) : False :=
  prefixProgress accepted formed sites permitted texts once laid exact_ reach plain free typed stop
    own types ops modeled statements guards

#print axioms prefixProgress
#print axioms operationAt
#print axioms CallProof.Laid.progressAt
#print axioms SourceStops.noReductionStop
#print axioms safetyOfPrefixes
#print axioms orderedAtEdge

end Kernel
