module

public import Whitefoot.DescribeStatements.Rows
public import Whitefoot.DescribeStatements.Premises
public import Whitefoot.OwnProofs.HostPlaces
public import Whitefoot.OwnProofs.WholeRuns

/-! # References at the last event of a returning host call (#2136) -/

@[expose] public section


namespace Kernel

/-- A host control omits read-only references and retains only the elements
of a written range. Compare the references themselves, including the base
of an empty range and the key sets of a selection. -/
def HostReferencesIn {σ : RelSetting} (params : List (RootEntry σ)) (hs : List Held) : Prop :=
  ∀ e ∈ params, e.held.targets.isSome = true → e.held ∈ hs

/-- At the same call, each reference evaluated by the argument acts occurs
among the operands chapter 7 resolves in the final row store. The final
event determines the operands, including the owned first argument of an
update [OP-12]. No preservation or validity judgment is assumed here. -/
def HostReferencesMatch : Prop :=
  ∀ (R : Reader) (w : Witness R) (permits : HostPermits) (src : SourceProgram) (env : Env)
    (start : EntryStart) (received : start.Formed),
    DescribePremises w permits src env start received → RaceFreeRuns (R.started src start received) env →
    ∀ (m : Machine SourcePt) (prior : List (Machine SourcePt)),
    DescribedSoFar (R := R) src env start received m prior → R.Described src env start (m :: prior) →
    ∀ (d : RowDone (Started SiteCode) SourcePt R.BodyTy),
    d.R = (w.realized src env start received).run → d.m = m →
    ∀ fn actual waits dest writes next, d.ctl = .host fn actual waits dest writes next →
    ∀ last hs, d.node.evs.getLast? = some last →
    hostPassed d.context (d.R.val d.m d.f) d.store d.f.act last actual = some hs →
    ∀ st inputs before info b out, R.stateAt src (SPt.of d.f.point) = some st →
    R.Standing src m prior d.strand d.f.readAct (SPt.of d.f.point) (R.reading src m prior d.strand d.f) inputs →
    (SPt.of d.f.point, before, info) ∈ (R.symbolic src).continuations ++ (R.symbolic src).starts →
    ActsTaken (R.setting src) st before (R.reading src m prior d.strand d.f) b inputs out →
    ArgumentStoresAgree b.store d.store d.events d.ctl →
    ∀ v, out v → CoversUnder (R.setting src) (st.applyAll before) b v →
    ∀ params, ReturnArgs (R.setting src) (st.applyAll before) info v params →
    fn = info.callee → HostValuesAgree params actual →
    writes = ((R.setting src).rowWrites info.callee).flatMap (fun a => selectedBy params a.1) →
    HostReferencesIn params hs

end Kernel
