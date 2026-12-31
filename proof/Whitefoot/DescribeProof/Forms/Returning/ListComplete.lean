module

public import Whitefoot.DescribeProof.Forms.Returning.ArgumentSlots
public import Whitefoot.DescribeProof.Forms.Returning.CalleeEnded
public import Whitefoot.DescribeProof.Forms.Returning.ListArrived
public import Whitefoot.DescribeProof.Forms.Returning.ListCalls
public import Whitefoot.DescribeProof.Forms.Returning.Occupied
public import Whitefoot.RowActsStatements.ListCalls

/-!
# The row before each arrival in a returned list (#2124)

`arrival_stage` names the stage an activation executed last. Here each way
that stage can end gives the predecessor of the arrival
(`arrivals_of_items`): the row held operands, wrote the item, or called a
body that has returned since. What a call that entered no body wrote is
`ListCallsFill` (#2192).
-/

@[expose] public section


namespace Kernel.FormsProof.ListStage

open DescribeProof

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {fn : SourceFn} {pos : SPos} {es : List Tree}
  {s : StrandId}

/-- Each arrival past the first item of a returned list has its predecessor
in that list. -/
theorem arrivals_of_items (h : DescribePremises w permits src env start received) (covered : StepStaysCovered)
    (free : RaceFreeRuns (R.started src start received) env)
    (parts : ∀ n earlier, DescribedSoFar (R := R) src env start received n earlier →
      OthersKeep R src env n earlier ∧ ExpressionsTake R src env start n earlier ∧ WritesTake R src env start n earlier)
    {s0 : Tree} (known : (R.source src).fn? fn.name = some fn) (stands : stmtAt fn.body pos = some s0)
    (ret : s0.stmt.prod = "return_stmt") (exprs : s0.stmt.kids.filter (·.prod == "expr") = es)
    (fills : ∀ m prior, DescribedSoFar (R := R) src env start received m prior → ListCallFills R src env start m prior) :
    ListArrivals R src env start received fn pos es s := by
  intro m prior f so now ready name place plain later arrives
  have fn_ : (R.source src).fn? f.point.fn = some fn := by rw [name]; exact known
  have at_ : ListPoint fn f.point := by
    unfold count at later
    split at later
    · next is => exact .inl is
    · refine .inr ⟨by omega, ?_⟩
      rw [place]
      simp [Formed.prodAt, stands, ret]
  obtain ⟨n, earlier, g, strand, store, events, ctl, s1, st1, inputs, es', i, second, e, row, here, stageAt, item,
    goes, ends⟩ := arrival_stage h covered free so ready arrives fn_ at_
  have placed : f.point.pos = g.point.pos := by
    rcases ends with ⟨eq, _⟩ | ⟨eq, _⟩
    · have same := congrArg SourcePt.pos eq
      exact same
    · have same := congrArg SourcePt.pos eq
      exact same
  have placeG : g.point.pos = pos := placed.symm.trans place
  obtain rfl : s1 = s0 := by
    have standsG := here.stands
    rw [placeG] at standsG
    exact Option.some.inj (standsG.symm.trans stands)
  obtain ⟨_, listed, index, _⟩ := stage (pt := g.point) (s0 := s1) stageAt
  obtain rfl : es' = es := listed.symm.trans exprs
  have soThen := soFar_before so row.before
  obtain ⟨others, expressions, writes⟩ := parts n earlier soThen
  rw [← placeG]
  rcases ends with ⟨eq, move, rest, moves, rfl, rfl⟩ | ⟨eq, value, chosen, delivers⟩
  · have phase := congrArg SourcePt.phase eq
    exact predecessor_held h free so.execution ready arrives row True.intro here.named here.caller index phase
      fun _ _ _ ran _ _ step found =>
        (hold_keeps h free (newest_reached soThen.execution) here stageAt item moves ran step found).2
  · have phase := congrArg SourcePt.phase eq
    obtain ⟨stmt, rd, written, gone, form⟩ : ∃ stmt rd written gone,
        ValueRow (actReads (R.params src) (R.stateParams src) (R.source src) fn g.point)
          g.point.pos s1.stmt e second stmt rd written value gone := by
      rcases chosen with ⟨none_, rfl⟩ | ⟨move, moves, late, rfl⟩
      · exact ⟨_, _, _, _, .direct none_⟩
      · exact ⟨_, _, _, _, .held move moves late⟩
    have same := form.declared_same (caller := fn.name) (item_written here h.reads stageAt item)
    have filled : (∀ entry given dests resume, ctl ≠ .call entry given dests resume) →
        (declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name value).isSome = true →
        ListPredecessor (R.stateParams src) fn g.point.pos es' s f m prior := by
      intro bodiless declared
      refine ⟨n, earlier, g, row.before, row.ready, here.named, rfl, here.caller, row.own, ?_⟩
      dsimp only
      rw [index]
      exact .inr ⟨phase, e, item, fills m prior so s f ready arrives _ _ _ _ _ _ _ row bodiless fn s1 es' i second e
        here.fn_ here.stands stageAt item (same.symm.trans declared) eq⟩
    cases delivers with
    | body calls =>
      obtain ⟨dc, declared⟩ := called_declared here h.accepts h.reads stageAt item form calls
      have jumps : PlainJump R src n g strand := fun _ _ _ jump => by
        rw [row.row] at jump
        cases jump
      have older := call_keeps h free (newest_reached soThen.execution) here jumps stageAt item form calls row.row
      obtain ⟨k, rs, atEnd, returned⟩ := callee_ended h free so.execution ready arrives row
      have source : R.InSource src f.point := by
        show ((R.source src).fn? f.point.fn).isSome = true
        rw [fn_]
        rfl
      obtain ⟨current, fn', s2, st2, inputs2, now_⟩ := here_of (h.runsAt free (newest_reached so.execution)) covered now ready source
      obtain rfl : fn' = fn := Option.some.inj (now_.fn_.symm.trans fn_)
      obtain rfl : s2 = s1 := by
        have standsF := now_.stands
        rw [place] at standsF
        exact Option.some.inj (standsF.symm.trans stands)
      exact predecessor_after_call h free covered so ready arrives here.named rfl here.caller index item phase row
        returned older now_ placed ret exprs (by simp [← same, declared]) form declared
    | host calls =>
      obtain ⟨dc, declared⟩ := called_declared here h.accepts h.reads stageAt item form (.inr calls)
      exact filled (fun _ _ _ _ is => nomatch is) (by rw [declared]; rfl)
    | ends _ stops =>
      rw [stops] at goes
      cases goes
    | once _ _ _ once =>
      cases declared : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name value with
      | some dc =>
        exact filled (fun _ _ _ _ is => by rw [is] at once; exact once) (by rw [declared]; rfl)
      | none =>
        cases object : objectOf (R.params src) (R.source src) value with
        | some x =>
          obtain ⟨op, args⟩ := x
          obtain ⟨a, rfl⟩ := object_arity here h.accepts h.reads stageAt item form object
          exact predecessor_object h free so ready arrives row once here others expressions writes stageAt item form
            object
        | none =>
          have original : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name e = none := by
            cases is : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name e with
            | none => rfl
            | some _ =>
              rw [declared, is] at same
              exact absurd same (by simp)
          exact predecessor_ordinary h free so ready arrives row once here others expressions writes stageAt item form
            original declared object

end Kernel.FormsProof.ListStage
