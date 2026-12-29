import Whitefoot.DescribeProof.CallPoints
import Whitefoot.DescribeProof.Forms.ArgumentBorrows
import Whitefoot.DescribeProof.Forms.CallStops
import Whitefoot.DescribeProof.Forms.Routes
import Whitefoot.DescribeProof.Forms.PlainTrees
import Whitefoot.DescribeProof.Forms.Returning.Back
import Whitefoot.DescribeProof.Forms.Returning.Stages
import Whitefoot.OwnProofs.StepSharesReturns

/-!
# From a returning row to its step (part L8, #2124)

An exit cannot be a continuation in the same activation. The entry return
ends the execution, a child finishes without a frame, and a return to a
caller exposes an older activation. A row with a call still owes a site
if it stops while evaluating the arguments.
-/

namespace Kernel.FormsProof

open DescribeProof DescribeProof.Formed DeliveryProof

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m n : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f g : Frame SourcePt} {strand next : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
  {st0 : State (R.setting src)} {inputs : SValuation → Prop}

theorem Here.return_left (h : Here R src m prior s f strand fn s0 st0 inputs)
    (premises : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    {t : Store} {events : List RowEvent} {rs : List Owned}
    (row : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok t events (.ret rs))
    (step : stepBy (R.code src) env m s = some n) (live : n.ended = none)
    (found : n.strand? s = some next) (on : next.goesOn = some g) : g.act ≠ f.act := by
  obtain ⟨_, y, look, _, empty, mode, callers, frames⟩ := h.ready
  obtain rfl := Option.some.inj (h.at_.symm.trans look)
  obtain ⟨after, effects, raw, rfl⟩ := ReplaySteps.rowNextOf step h.at_ empty mode frames row
  rw [ReplaySteps.commit_strand] at found
  have id := ReplaySteps.foundId h.at_
  cases callers with
  | nil =>
    obtain ⟨x, set, same, stack, _⟩ := StepShares.last_return raw live
    rw [ReplaySteps.rowMachine_strands] at set
    have eq := Option.some.inj (found.symm.trans (ReplaySteps.found h.at_ (same.trans id) set))
    rw [eq] at on
    cases md : x.mode <;> simp [Strand.goesOn, md, stack] at on
  | cons caller rest =>
    have set := (StepShares.return_store raw h.plain).1
    rw [ReplaySteps.rowMachine_strands] at set
    have eq := Option.some.inj (found.symm.trans (ReplaySteps.found (new := { strand with steps := strand.steps + 1, frames := caller :: rest })
      h.at_ id set))
    rw [eq] at on
    have same : caller = g := by simpa [Strand.goesOn, mode] using on
    have order := StackOrder.activationOrder (premises.runsAt free reach).source
      (List.mem_of_find?_eq_some h.at_)
    rw [frames] at order
    have lt := ((List.pairwise_cons.mp order).1 caller List.mem_cons_self).2
    intro act
    rw [same, act] at lt
    exact Nat.lt_irrefl _ lt

/-- The expression at any ordinal of a return is typed at its position. -/
theorem Here.return_typed (h : Here R src m prior s f strand fn s0 st0 inputs)
    (accepts : R.Accepts src) (reads : R.Reads src) (kind : s0.stmt.prod = "return_stmt")
    {e : Tree} (mem : e ∈ s0.stmt.kids.filter (·.prod == "expr")) : (f.point.pos, e) ∈ typedExprs fn := by
  have whole : beforeGuard s0 = s0.stmt := by
    refine Listed.no_guard (by rw [kind]; decide) ?_
    obtain ⟨ks, eq⟩ := node_of_prod (by decide) kind
    rw [eq]
    exact node_unguarded (grown_at reads h.mem h.stands _ _ eq) (by decide +kernel)
  obtain ⟨kid, is⟩ := List.mem_filter.1 mem
  exact kid_typed (h.listed accepts reads).2.2 h.stands whole kid (by rw [kind]; decide) (beq_iff_eq.1 is)

variable (R src m prior s f st0 inputs strand fn) in
def ReturningStep : Prop :=
  (prodAt fn.body f.point.pos = some "atomic_stmt" → f.point.phase ≠ 0) ∧
  Does strand.reach (fun t events c => ¬ PassesCall (R.symbolic src) (SPt.of f.point) →
    Reached R src m prior s f st0 inputs strand.reach
      (symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point) t events c)
    (R.SiteReached src) (Code.rowAt (R.code src) f.point f.act) m.store []

/-- A call at the first stage cannot use a non-list statement reading.
The stage proof follows the argument walk up to its undefined operation. -/
private theorem Here.first_stops (h : Here R src m prior s f strand fn s0 st0 inputs)
    (H : CallTaken.Known w permits src env start received m prior)
    (now : R.Described src env start (m :: prior))
    {x : List Tree × Nat × Bool}
    (stage : listStage? (R.params src) (R.source src) f.point.fn s0.stmt f.point.phase = some x)
    (first : f.point.phase = 0) (passes : PassesCall (R.symbolic src) (SPt.of f.point))
    (why : String) (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .stuck why)
    (owner : stuckOwner why = some .operations) : R.SiteReached src := by
  cases alone : (R.code src).siteAt f.point with
  | some z =>
    exact ((site_prepares H.runs h.ready h.caller alone).2 _ _).2 why ran owner |>.elim
  | none =>
  obtain ⟨q, before, info, after, into⟩ := passes
  rcases CallPoints.call_at H.base.reads h.caller into with five |
      ⟨g, mem, ed, listed, acts, called, is, given⟩ | ⟨g, tree, rd, fuel, written, at_, _⟩
  · omega
  · have transfer := List.mem_append_left (R.symbolic src).starts
      (EntryRows.into_listed H.base.accepts H.base.reads into)
    subst acts given
    obtain ⟨rd, fuel, written, e, dc, call⟩ := CallPoints.stage_call H.base.reads h.caller mem listed is
    exact CallTaken.stage_stops argumentBorrowsPresent H now h.ready h.at_ mem call alone h.state
      ⟨_, h.traced, .inl rfl⟩ transfer ran owner
  · obtain rfl := Option.some.inj (h.fn_.symm.trans at_.found)
    obtain ⟨pi, info', none_⟩ := at_.unlisted
    obtain ⟨pi', where_, stmt, _⟩ := position_info h.stands
    obtain rfl := Option.some.inj (info'.symm.trans where_)
    rw [stmt, stage] at none_
    cases none_

theorem Here.first_list (h : Here R src m prior s f strand fn s0 st0 inputs)
    (premises : DescribePremises w permits src env start received)
    (expressions : ExpressionsTake R src env start m prior) (plain : m.Plain)
    {x : List Tree × Nat × Bool}
    (stage : listStage? (R.params src) (R.source src) f.point.fn s0.stmt f.point.phase = some x)
    (first : f.point.phase = 0)
    (simple : ∀ e, x.1.head? = some e →
      partMove? (scopeAt fn f.point.pos) (.node "return_stmt" [e]) = none ∧
      objectOf (R.params src) (R.source src) e = none)
    (H : CallTaken.Known w permits src env start received m prior)
    (now : R.Described src env start (m :: prior))
    (values : ∀ e ∈ s0.stmt.kids.filter (·.prod == "expr"), borrowedOutright e = none)
    (jumps : PlainJump R src m f strand) :
    ReturningStep R src m prior s f strand fn st0 inputs := by
  obtain ⟨es, i, second⟩ := x
  obtain ⟨kind, exprs, _, startAt⟩ := ListStage.stage (pt := f.point) (s0 := s0) stage
  rcases startAt with ⟨_, rfl, rfl⟩ | late
  case inr => omega
  have len : 2 ≤ es.length := by
    apply Classical.byContradiction
    intro short
    simp [listStage?, kind, exprs, short] at stage
  obtain ⟨e, at_⟩ : ∃ e, es[0]? = some e := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨whole, object⟩ := simple e (by
    change es.head? = some e
    cases es with
    | nil => cases at_
    | cons => exact at_)
  have inside := h.return_typed premises.accepts premises.reads kind (e := e) (by rw [exprs]; exact List.mem_of_getElem? at_)
  cases ordinary : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name e with
  | some dc =>
    obtain ⟨edge, mem⟩ := List.exists_mem_of_ne_nil _ (h.listed premises.accepts premises.reads).1
    have called : edge.exit = none ∧ edge.call ≠ none := by
      have atFn := stage
      rw [h.named] at atFn
      unfold symEdgesOf at mem
      simp only [h.stands, atFn] at mem
      unfold listEdges at mem
      simp only [at_, whole, ordinary] at mem
      split at mem
      · unfold mkEdge at mem
        obtain ⟨⟨⟨q, ph⟩, passed⟩, _, rfl⟩ := List.mem_map.1 mem
        exact ⟨rfl, by simp⟩
      · cases mem
    obtain ⟨_, atPoint, live⟩ := edge_live premises.accepts premises.reads h.caller h.state h.fn_ mem called.1
    have passes := EntryCalls.edge_continues premises.accepts premises.reads h.mem (.inl live) called.2
    rw [atPoint] at passes
    exact ⟨fun is => by simp [prodAt, h.stands, kind] at is,
      fun _ _ _ _ no => (no passes).elim, h.first_stops H now stage first passes⟩
  | none =>
    have takes := stage_opens h premises expressions first stage at_ whole object inside ordinary
      (values e (by rw [exprs]; exact List.mem_of_getElem? at_))
      (return_unselected (pos := f.point.pos) premises plain fun _ mem =>
        .inr (.inr (.inr ⟨0, List.mem_singleton.1 mem⟩))) (h.list_off premises 0) jumps
    exact ⟨fun is => by simp [prodAt, h.stands, kind] at is, fun _ _ _ ran _ => .inl (takes.1 _ _ _ ran), takes.2⟩

/-- At phase 4 and at a join with nothing left to release, the row gives
back the saved values. -/
theorem Here.last_step (h : Here R src m prior s f strand fn s0 st0 inputs)
    (premises : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (m :: prior))
    {pi : PosInfo} {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree}
    (read : ReadAt (R.params src) (R.stateParams src) (R.source src) fn f.point s0 pi rd fuel written)
    (last : GivesBack (R.params src) (R.source src) fn f.point pi.stmt) (jumps : PlainJump R src m f strand) :
    ReturningStep R src m prior s f strand fn st0 inputs := by
  have does := h.back_takes premises free ex read last jumps
  exact ⟨fun _ => by rcases last.phase with eq | eq <;> rw [eq] <;> decide,
    fun _ _ _ ran _ => does.1 _ _ _ ran, does.2⟩

theorem returning_group (premises : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (others : OthersKeep R src env m prior) (writes : WritesTake R src env start m prior)
    (takes : R.Described src env start (m :: prior) → ∀ s f, Ready m s f → R.InSource src f.point → R.rowGroup src f.point = .returning →
      ∀ strand, m.strand? s = some strand → PlainJump R src m f strand → ∃ fn s0 st0 inputs,
        Here R src m prior s f strand fn s0 st0 inputs ∧ ReturningStep R src m prior s f strand fn st0 inputs) :
    GroupTakesEdges .returning R src env start m prior := by
  exact {
    goes := fun described s f ready inSource group noCall n next g step live _ found on same strand t events c look row => by
      obtain ⟨_, _, _, _, h, away, does⟩ := takes described s f ready inSource group strand look
        (plainJump_step premises free reach ready look step)
      rcases does.1 _ _ _ row noCall with went | ⟨rs, rfl, _⟩
      · have taken := went.taken h premises free reach others writes away row step found on
        cases c <;> exact taken
      · exact absurd same (h.return_left premises free reach row step live found on)
    ends := fun described s f strand ready inSource group look _ noCall t events rs row => by
      obtain ⟨_, _, _, _, _, _, does⟩ := takes described s f ready inSource group strand look (by
        intro _ _ _ ran
        rw [row] at ran
        cases ran)
      rcases does.1 _ _ _ row noCall with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, going, _⟩ | ⟨_, eq, ends⟩
      · rcases going.leads with ⟨eq | eq, _⟩ | ⟨_, eq⟩ <;> cases eq
      · cases eq
        exact ends
    stops := fun described s f strand why ready inSource group look row owner => by
      obtain ⟨_, _, _, _, _, _, does⟩ := takes described s f ready inSource group strand look (by
        intro _ _ _ ran
        rw [row] at ran
        cases ran)
      exact does.2 why row owner
    enters := fun is => by cases is
    guards := fun is => by cases is }

end Kernel.FormsProof
