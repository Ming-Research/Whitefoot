import Fixtures.TrustedStarts
import Whitefoot.CallProof.Progress
import Whitefoot.SafetyProof.MeasuredPrefixes
import Whitefoot.SafetyProof.CallPrefix
import Whitefoot.SafetyProof.RaceInputs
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

-- Each history gives just the newest measured frames. Earlier records
-- must be recovered from the corresponding suffix of this same list.
example {R : Reader} {src : SourceProgram} {start : EntryStart} {env : Env}
    {received : start.Formed}
    (history : ∀ m prior, Execution (R.started src start received) env (m :: prior) → NoneTaken m →
      (∀ s why, stepStrand (R.started src start received) env m s ≠ .stop (.stuck why)) ∧
      (∀ s f, Ready (m.asStatements (R.code src)) s f → R.InSource src f.point →
        ∃ t inputs v, stateAt (R.symbolic src) (R.derives src) (SPt.of f.point) = some t ∧
          StateProof.Measured t (R.reading src (m.asStatements (R.code src))
            (prior.map (Machine.asStatements (R.code src))) s f) inputs v) ∧ ¬ Race m.trace) :
    (∀ m, Reaches (R.code src) env (R.startOf src start) m → NoneTaken m →
      ∀ s why, stepStrand (R.code src) env m s ≠ .stop (.stuck why)) ∧
    R.FactsHoldAt src env start ∧
    (∀ m, Reaches (R.code src) env (R.startOf src start) m → NoneTaken m → ¬ Race m.trace) :=
  safetyOfMeasuredPrefixes history

open PrefixInduction

-- Neither the count at the destination nor its outgoing launch is
-- needed to assemble the nine inputs of the race step.
example {Q T : Type} [DecidableEq T] {c : Started SiteCode} {env : Env}
    {J : Judges Q} {r : LaunchReading SourcePt Q T} {u m : Machine SourcePt} {src : StepSource}
    (choice : PermittedLaunches c env J r.views (Machine.start c))
    (formed : SitesFormed c.code) (views : ViewsHaveTheirMembers c.code J r.views)
    (names : ReaderNames c.code.base.params c.code.base.source) (plain : c.start.CallerPlain)
    (reach : Reaches c env (Machine.start c) u) (edge : stepAt c env u src = some m)
    (past : Before c env (Prior c env J r) m)
    (cells : CellsStandIn c env r.views (launchDenotes r) m)
    (waits : WaitsInViewIn c J (viewsAt c r.views m) env m)
    (rows : RowsStayLocalIn c env m) :
    JointInduction.RaceInputs c env J (viewsAt c r.views m) (denotesAt c env (launchDenotes r) m) m :=
  raceInputsAtEdge choice formed views names plain reach edge past cells waits rows

-- Specialize the history predicate to the fields that the race stage
-- reads. The induction can keep further evidence in X.
example {R : Reader} {src : SourceProgram} {permits : HostPermits} {env : Env} {start : EntryStart}
    (w : Witness R) (base : R.TrustedBase permits src env start)
    {m u : Machine SourcePt} {source : StepSource} {xs : List (Machine SourcePt)}
    (X : Machine SourcePt → List (Machine SourcePt) → Prop) :
    let c := R.started src start base.entry.2.formed
    let r := w.launchReading src
    let J := R.judges src
    R.sites src = sitesOf (R.params src) (R.source src) →
    ViewsHaveTheirMembers c.code J r.views → ReaderNames (R.params src) (R.source src) →
    Execution c env (m :: u :: xs) → stepAt c env u source = some m → NoneTaken m →
    Before c env (Histories c env X) m →
    (∀ z ys, Execution c env (z :: ys) → X z ys → ¬ Race z.trace ∧ AtLaunch c env J r z) →
    CellsStandIn c env r.views (launchDenotes r) m →
    WaitsInViewIn c J (viewsAt c r.views m) env m → RowsStayLocalIn c env m →
    ∃ (Q : Type) (j : Judges Q) (v : Views Q) (den : Denotes Q), JointInduction.RaceInputs c env j v den m :=
  fun sites views names ex step none past project cells waits rows =>
    ⟨_, _, _, _, readerRaceInputs w base sites views names ex step none (past.project project) cells waits rows⟩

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

-- The call layout used for progress precedes the entry comparison.
-- In particular this application has no entry call or launch grounds.
example {R : Reader} {src : SourceProgram} {permits : HostPermits} {env : Env} {start : EntryStart}
    (w : Witness R) (base : R.TrustedBase permits src env start) (accepted : R.Accepts src) :
    letI := R.bodyTypes src
    let c := R.started src start base.entry.2.formed
    let r := w.realization src
    CallNodesRealized c (R.functions src) r → ControlCellsStructural c (R.functions src) r →
    MembersRealized c (R.functions src) r → CallProof.Laid (R.functions src) c r :=
  prefixLaid w base accepted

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

#print axioms prefixLaid
#print axioms prefixCallBasis
#print axioms prefixProgress
#print axioms operationAt
#print axioms CallProof.Laid.progressAt
#print axioms SourceStops.noReductionStop
#print axioms safetyOfPrefixes
#print axioms raceInputsAtEdge
#print axioms orderedAtEdge

end Kernel

namespace PrefixSafety
open Kernel TrustedStarts OwnFixture.EntryStartTesting

local instance : DecidableEq Ty := Ty.decEq

/-- A caller keeps a frozen scalar. The entry receives no arguments,
and the object contains no further handles. This isolates the object
kind from the hidden shared handle case in TrustedStarts. -/
theorem retainedScalar (b : Body Ty) (params : b.params = [])
    (σ : StateSetting) (own : σ.Ty → Option Ty) (h : σ.History) (store : Store) :
    StartFormed actual (some b) (retained false)
      (StatesMeet (σ := σ) own h store (retained false)) where
  formed := OwnFixture.EntryArguments.formed_of_check (by decide +kernel)
  kept := by
    intro b' eq x t v mem
    cases eq
    simp [params] at mem
  typed := by
    refine ⟨fun _ => Ty.prelude "Frozen" [.u64], fun _ => .u64, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro i obj get
      cases i with
      | zero => cases get; exact ⟨by decide +kernel, rfl⟩
      | succ => cases get
    · intro x v mem
      simp only [retained, List.mem_singleton, Prod.mk.injEq] at mem
      obtain ⟨rfl, rfl⟩ := mem
      exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
    · intro b' eq x t mem
      cases eq
      simp [params] at mem
    · intro b' eq x t mem
      cases eq
      simp [params] at mem
    · intro i obj get shared
      cases i with
      | zero => cases get; cases shared
      | succ => cases get

/-- No choice of ownership types can change the object's kind. This
refutes an intermediate premise, without claiming a stuck execution. -/
theorem noScalarEntry {C P U : Type} [Code C P] [DecidableEq U] (c : C)
    (formed : (retained false).Formed) (tc : TypeCells U) (prog : OwnProgram U) (nodes : NodeMap P U) :
    ¬ EntryRealized (⟨c, retained false, formed⟩ : Started C) tc prog nodes := by
  intro entry
  let obj : StartObject := ⟨.frozen, 1, .int 64 false 7, releaseWalk actual Ty.u64⟩
  have kind : ObjKind.frozen = .shared := (entry.objects 0 obj rfl).1
  cases kind

#print axioms retainedScalar
#print axioms noScalarEntry

end PrefixSafety
