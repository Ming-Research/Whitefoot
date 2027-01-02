module

public import Whitefoot.DescribeProof.HostReturns
public import Whitefoot.DescribeProof.Expressions.CallRows
public import Whitefoot.DescribeProof.CalleeEnds.Arguments

/-! # References evaluated by the caller and resolved by the host event -/

@[expose] public section

namespace Kernel.DescribeProof.HostCalls

/-- The arguments reconstructed by Captured.passes can use different
frame roots from those of ReturnArgs. At the same valuation, the entire
ordered list of values agrees, including range bases and keys. -/
theorem evaluated_values {σ : StateSetting} {st : State σ} {info : CallInfo σ}
    {v : SValuation} {params actual : List (RootEntry σ.toRelSetting)}
    {args : List (String × Held)} (formed : info.argumentsFormed st = true)
    (ret : ReturnArgs σ st info v params) (other : ReturnArgs σ st info v actual)
    (names : args.map Prod.fst = info.contract.params)
    (passed : ∀ e ∈ actual, (e.name, e.held) ∈ args) :
    params.map (·.held) = args.map Prod.snd :=
  Arguments.ordered_values ((EntryFrame.given formed ret).1.trans names.symm)
    (List.nodup_cons.mp ret.2.1).2 (CalleeEnds.arguments_mem formed ret other passed)

/-- Compare the operands as evaluated, before the host control discards
read-only arguments. The list includes the old value for an update. -/
def EvaluatedPaths {C P T : Type} [Code C P] [DecidableEq T]
    (d : RowDone C P T) (e : Ev T) (values : List Held) : Prop :=
  ∀ (k : Nat) u, values[k]? = some u → u.targets.isSome = true →
    ∃ i p, k = i + callOffset e ∧ (CallAccess.callActuals e)[i]? = some (.ref p) ∧
      u.sel? = resolveFormation d.context (d.R.val d.m d.f) d.store d.f.act [] p ∧
      u.selectors = pathSelectors d.store d.f.act (fun _ => none) p

/-- The comparison for the actual argument list suffices at any return
frame of the same valuation. No uniqueness of frame roots is needed. -/
theorem evaluated_at_last {C P T : Type} [Code C P] [DecidableEq T] {σ : StateSetting}
    {st : State σ} {info : CallInfo σ} {v : SValuation}
    {params actual : List (RootEntry σ.toRelSetting)} {args : List (String × Held)}
    (formed : info.argumentsFormed st = true) (ret : ReturnArgs σ st info v params)
    (other : ReturnArgs σ st info v actual) (names : args.map Prod.fst = info.contract.params)
    (all : ∀ e ∈ actual, (e.name, e.held) ∈ args)
    (d : RowDone C P T) {fn : String} {owned : List Owned} {waits : Bool}
    {dest : Place} {writes : List Place} {next : P}
    (ctl : d.ctl = .host fn owned waits dest writes next)
    {e : Ev T} {hs : List Held} (last : d.node.evs.getLast? = some e)
    (passed : hostPassed d.context (d.R.val d.m d.f) d.store d.f.act e owned = some hs)
    (paths : EvaluatedPaths d e (args.map Prod.snd)) : HostReferencesAt params hs := by
  rw [← evaluated_values formed ret other names all] at paths
  exact formed_at_last d ctl last passed paths

#print axioms evaluated_at_last

end Kernel.DescribeProof.HostCalls
