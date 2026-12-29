import Whitefoot.DescribeProof.InPlaceWay

/-!
# Branching on an operation result (#2192)

Choose the edge from the walk's value before choosing any valuation.
Two branches can have the same destination, so the destination alone
does not identify the fact to add.
-/

namespace Kernel.DescribeProof.InPlaceCalls

open FormsProof Arrivals

variable {R : Reader} {src : SourceProgram} {m made : Machine SourcePt}
  {prior earlier : List (Machine SourcePt)} {s : StrandId} {f g : Frame SourcePt}
  {strand : Strand SourcePt} {store : Store} {events : List RowEvent} {ctl : Control SourcePt}

/-- A successful test has no store changes or events after its condition.
All witnesses of the operation therefore give this same Boolean. -/
theorem test_walk {act : ActId} (row : CallRow R src prior s act made earlier g strand store events ctl)
    {fn : SourceFn} {stmt e : Tree} {scope : List (String × String)} {fuel : Nat}
    (named : (R.source src).fn? g.point.fn = some fn)
    (read : statementRead (R.params src) (R.source src) fn g.point = some (stmt, scope, fuel))
    (item : (rowExprs stmt).head? = some e) {first other : Option Arrival}
    (shape : Code.rowAt (R.code src) g.point g.act =
      withExpr (R.params src) (R.source src) g.readAct scope fuel e (branchRow g.point first other)) :
    ∃ (truth : Bool) (q : Arrival), (if truth then first else other) = some q ∧
      ctl = .goto { fn := g.point.fn, pos := q.1.1, phase := q.1.2 } ∧
      ∀ callee targs u own r, CalledInPlace R src made s g callee targs u own r →
        u = store ∧ own = events ∧ r = Owned.bool truth := by
  obtain ⟨fin, walk, _⟩ := ends_expr (P := SourcePt) (r := strand.reach) (R.params src) (R.source src)
    g.readAct scope fuel e made.store
  have ran := row.row
  rw [shape] at ran
  cases fin with
  | stops why =>
    rw [walk (branchRow g.point first other) []] at ran
    cases ran
  | gives t es value =>
    have selected : ∃ (truth : Bool) (q : Arrival), value = Held.owned (Owned.bool truth) ∧
        (if truth then first else other) = some q ∧
        ctl = .goto { fn := g.point.fn, pos := q.1.1, phase := q.1.2 } ∧ t = store ∧ es = events := by
      rw [walk (branchRow g.point first other) [], List.nil_append] at ran
      unfold branchRow at ran
      split at ran
      · cases h : first with
        | none => rw [h, goOn, execRow] at ran; cases ran
        | some q =>
          rw [h, goOn, execRow] at ran
          cases ran
          exact ⟨true, q, rfl, rfl, rfl, rfl, rfl⟩
      · cases h : other with
        | none => rw [h, goOn, execRow] at ran; cases ran
        | some q =>
          rw [h, goOn, execRow] at ran
          cases ran
          exact ⟨false, q, rfl, rfl, rfl, rfl, rfl⟩
      · rw [execRow] at ran
        cases ran
    obtain ⟨truth, q, valueEq, target, goes, rfl, rfl⟩ := selected
    refine ⟨truth, q, target, goes, ?_⟩
    rintro callee targs u own r ⟨_, _, _, _, _, _, _, found, named', read', item', _, _, actual⟩
    cases row.running.symm.trans found
    cases named.symm.trans named'
    cases read.symm.trans read'
    cases item.symm.trans item'
    obtain ⟨saved, records, same⟩ := Walks.gives_same heldMark_names actual walk
    exact ⟨saved, records, Held.owned.inj (same.trans valueEq)⟩

/-- The selected branch adds its fact and keeps the operation's store,
including the versions of any reference parameters. -/
theorem test_result {w : Witness R} {permits : HostPermits} {env : Env}
    {start : EntryStart} {received : start.Formed} (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (m :: prior))
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    {next : SourcePt} (row : CallRow R src prior s f.readAct made earlier g strand store events (.goto next))
    (caller : next.caller = g.point.caller)
    {st : State (R.setting src)} {info : CallInfo (R.setting src)} {a : ArrivalAt (R.setting src)}
    {args : SValuation → Prop} {truth : Bool} {site : String}
    (wf : st.WellFormed = true) (formed : info.formedIn st = true)
    (type : info.resultTy = (R.setting src).truth) (saved : store = a.store)
    (empty : hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src)
      (Code.rowAt (R.code src) f.point f.act) f.point f.readAct = []) :
    let S := callContinuation (R.setting src) st info
    let b := { a with history := R.history src (made.afterRow s a.store events).trace }
    let vs := FromCall st info a b (.owned (Owned.bool truth)) args
    let d : Act (R.setting src) := .branch info.result truth site
    d.formedIn S = true →
    (∀ v, vs v → CoversUnder (R.setting src) S b v → versionsFollow (R.setting src) S v b = true) →
    ActsTaken (R.setting src) S [d] b b vs (FromAct S d b b vs) ∧
      R.Moment src m prior s f m.view [] ∧
      TakenResult R src m prior s f (S.applyAll [d]).readMeasures [] b (FromAct S d b b vs) := by
  intro S b vs d ok follow
  obtain ⟨canon, ty⟩ := ResultDeclaration.result_type h.laws wf formed
  have well := (StateProof.Extend.callContinuation_wf h.laws (StateProof.Extend.wellFormed_iff.1 wf) formed).2.wellFormed
  have all : S.actsFormed [d] = true := by simp only [State.actsFormed, ok, Bool.and_true]
  refine ⟨taken_branch (by unfold S; rw [canon, ty, type]) (fun _ hv _ => by unfold S; rw [canon]; exact hv.2.1),
    direct_result h free ex ready arrives row caller (acts_wellFormed h.laws well all) saved ?_
      (act_follows h.laws well ok rfl rfl follow) empty⟩
  apply valid_branch (acts := []) (st0 := S)
  intro r _
  dsimp only [b]
  rw [afterRow_events]
  exact (h.validity _ _).1

open _root_.Kernel.DescribeProof.Formed (walkLeaves)

/-- The test's continuation consists of just the branch. The test target
defers any scope cleanup to its own row. -/
theorem receives_test {w : Witness R} {permits : HostPermits} {env : Env}
    {start : EntryStart} {received : start.Formed} (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (m :: prior))
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    {next : SourcePt} (row : CallRow R src prior s f.readAct made earlier g strand store events (.goto next))
    (caller : next.caller = g.point.caller)
    {e : SymEdge (R.setting src)} {c : SymCall (R.setting src)} {st : State (R.setting src)}
    {inputs args : SValuation → Prop} {a : ArrivalAt (R.setting src)}
    (at_ : ArgumentsAt R src made earlier s g e.callPoint e.acts c.info (walkLeaves e c.after).2 st inputs a args)
    {truth : Bool} {site : String} (branch : c.after = [.branch c.info.result truth site])
    (type : c.info.resultTy = (R.setting src).truth)
    (selected : ∀ callee targs u own r, CalledInPlace R src made s g callee targs u own r →
      u = store ∧ own = events ∧ r = Owned.bool truth)
    (empty : hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src)
      (Code.rowAt (R.code src) f.point f.act) f.point f.readAct = []) :
    Receives R src m prior s f made earlier g e c st a args := by
  have split : walkLeaves e c.after = ([], [.branch c.info.result truth site]) := by rw [branch]; rfl
  obtain ⟨_, _, wf, _⟩ := call_continues_of_reads h.accepts h.reads h.laws at_.into at_.state
  have formed := (call_transfer_of_reads h.reads h.accepts at_.into at_.state).2.2
  have all := transfers_formed R src h.accepts h.reads _ _ _ (after_listed at_)
  rw [split] at all
  unfold Receives
  rw [split]
  intro own r targs here
  obtain ⟨saved, rfl, rfl⟩ := selected _ _ _ _ _ here
  dsimp only
  intro _ _ _ _ follow
  obtain ⟨taken, moment, landed⟩ :=
    test_result h free ex ready arrives row caller (args := args) (site := site) (truth := truth)
      wf formed type saved.symm empty (by simpa only [State.actsFormed, Bool.and_true] using all) follow
  exact ⟨_, _, m.view, [], taken, ⟨rfl, rfl, rfl, fun _ _ _ _ => rfl⟩, moment, landed,
    fun _ _ _ _ ended => absurd ended List.not_mem_nil⟩

end Kernel.DescribeProof.InPlaceCalls
