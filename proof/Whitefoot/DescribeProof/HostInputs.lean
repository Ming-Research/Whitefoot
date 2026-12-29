import Whitefoot.DescribeProof.HostPassed
import Whitefoot.DescribeProof.InPlaceCalls

/-!
# Host arguments at a continuation (#2192)

The control retains the owned arguments and the places selected for
writing. The distinction between a reference and a range comes from
the check on the full argument list before the control was made.
-/

namespace Kernel.DescribeProof.HostCalls

theorem passed_modes : ∀ {ps : List (String × PassMode)} {hs : List Held} {bindings : List (String × Held)},
    passArgs ps hs = .ok bindings → hs.map (·.base.isSome) = ps.map (·.2 == .rangeRef)
  | [], [], _, _ => rfl
  | [], _ :: _, _, pass => by cases pass
  | _ :: _, [], _, pass => by cases pass
  | (x, mode) :: ps, v :: hs, _, pass => by
    rw [passArgs] at pass
    cases tail : passArgs ps hs with
    | error why => rw [tail] at pass; cases pass
    | ok rest =>
      rw [tail] at pass
      rw [List.map_cons, List.map_cons, passed_modes tail]
      cases mode <;> cases v <;> first | rfl | cases pass

variable {R : Reader} {src : SourceProgram} {t : CallTarget} {sig : EntrySig (R.setting src)}
  {ty : (R.setting src).Ty} {written : List (R.setting src).Ty} {d : DeclaredFn (R.setting src)}

theorem passed_ranges (agree : DeclarationAgrees R src t sig ty written d)
    {params : List (RootEntry (R.setting src).toRelSetting)} {bindings : List (String × Held)}
    (names : params.map (fun e => (e.name, e.ty)) = d.ctx.params)
    (pass : passArgs t.params (params.map (·.held)) = .ok bindings) :
    ∀ e ∈ params, e.held.base.isSome = (sig.ranges.lookup e.name).isSome := by
  have keys : params.map (·.name) = t.params.map (·.1) := by
    have both := congrArg (List.map Prod.fst) (names.trans agree.types)
    rw [List.map_map, List.map_map] at both
    exact both.trans agree.params.1
  intro e mem
  obtain ⟨i, at_⟩ := List.mem_iff_getElem?.1 mem
  have named := congrArg (fun l : List String => l[i]?) keys.symm
  have modes := congrArg (fun l : List Bool => l[i]?) (passed_modes pass)
  simp only [List.getElem?_map, at_, Option.map_some] at named modes
  obtain ⟨p, there, eq⟩ := Option.map_eq_some_iff.1 named
  rw [there] at modes
  rw [← eq, agree.ranges p (List.mem_of_getElem? there)]
  exact Option.some.inj modes

/-- Use one covered valuation to recover the parameter entries. Every
other valuation gives those same entries up to the unused root names. -/
theorem host_inputs {w : Witness R} {permits : HostPermits} {env : Env} {start : EntryStart}
    {received : start.Formed} (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) {made : Machine SourcePt} {earlier : List (Machine SourcePt)}
    {s : StrandId} {g : Frame SourcePt} {store : Store} {events : List RowEvent}
    {fn : HostFn} {args : List Owned} {waits : Bool} {dest : Place} {writes : List Place} {next : SourcePt}
    {q : SPt} {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {st : State (R.setting src)} {inputs values : SValuation → Prop} {a1 : ArrivalAt (R.setting src)}
    (at_ : ArgumentsAt R src made earlier s g q before info after st inputs a1 values)
    (given : ArgumentsGiven R src made s g st before info (R.reading src made earlier s g) inputs store events
      (.host fn args waits dest writes next) a1 values)
    (five : (SPt.of g.point).phase ≠ 5)
    (agree : DeclarationAgrees R src t sig ty written d) (formed : sig.formed = true)
    (name : fn = t.name) (declared : (R.stateParams src).declared t.name = some d)
    {hs : List Held} {bindings : List (String × Held)} (pass : passArgs t.params hs = .ok bindings)
    (actual : ∀ v, values v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
      ∀ params, ReturnArgs (R.setting src) (st.applyAll before) info v params → params.map (·.held) = hs) :
    info.callee = t.name ∧ info.contract = d.contract ∧ info.ctx = d.ctx ∧ info.resultTy = ty ∧
    ∃ params targets, HostPassed (R.setting src) sig args writes params targets ∧
      ∀ v, values v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
        ReturnArgs (R.setting src) (st.applyAll before) info v params := by
  obtain ⟨edge, owed⟩ := InPlaceCalls.continuation_given h.accepts h.reads at_.into five
  have transfer := EntryRows.owed_transfer h.reads owed at_.state
  obtain ⟨_, _, v, hv, cov⟩ := transfer_covers covered R src h.accepts h.reads h.laws h.sound
    (post := []) (by rw [List.append_nil]; exact transfer) at_.state (traced_run at_.traced) at_.taken
  have each := given.2.2.2.2.2
  obtain ⟨params, ret, callee, owned, places⟩ := each v hv cov
  have same := callee.symm.trans name
  obtain ⟨_, dec, contract, ctx, result⟩ := edge.contract
  rw [same] at dec
  cases declared.symm.trans dec
  have held := actual v hv cov params ret
  have ranges := passed_ranges agree (ret.1.trans (by rw [ctx])) (bindings := bindings) (by rw [held]; exact pass)
  obtain ⟨targets, passed⟩ := host_passed agree formed same ctx (EntryRows.owed_formed h.accepts owed at_.state)
    ret ranges owned places
  refine ⟨same, contract, ctx, result.trans agree.result.1, params, targets, passed, ?_⟩
  intro u hu cover
  obtain ⟨other, args_, _⟩ := each u hu cover
  exact InPlaceCalls.args_alike args_ ret.1 (held.trans (actual u hu cover other args_).symm)

end Kernel.DescribeProof.HostCalls
