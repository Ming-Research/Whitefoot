import Whitefoot.DescribeProof.Forms.Returning.CalleeEnded
import Whitefoot.DescribeProof.Forms.Returning.ListArrived
import Whitefoot.DescribeProof.Forms.Returning.ListCalls
import Whitefoot.DescribeProof.Forms.Returning.Occupied

/-!
# The row before each arrival in a returned list (#2124)

`arrival_stage` names the stage an activation executed last. Here each way
that stage can end gives the predecessor of the arrival
(`arrivals_of_items`): the row held operands, wrote the item, or called a
body that has returned since. The slot comparisons that other parts of the
proof own are the fields of `ItemsKeep`.
-/

namespace Kernel.FormsProof.ListStage

open DescribeProof

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {fn : SourceFn} {pos : SPos} {es : List Tree}
  {s : StrandId}

/-- The activation stands at the stage of item `i` of the list `es`. -/
structure AtItem (R : Reader) (src : SourceProgram) (env : Env) (start : EntryStart) (received : start.Formed)
    (fn : SourceFn) (es : List Tree) (s : StrandId) (n : Machine SourcePt) (earlier : List (Machine SourcePt))
    (g : Frame SourcePt) (strand : Strand SourcePt) (s0 : Tree) (st0 : State (R.setting src))
    (inputs : SValuation → Prop) (i : Nat) (second : Bool) (e : Tree) : Prop where
  so : DescribedSoFar (R := R) src env start received n earlier
  here : Here R src n earlier s g strand fn s0 st0 inputs
  stage : listStage? (R.params src) (R.source src) g.point.fn s0.stmt g.point.phase = some (es, i, second)
  item : es[i]? = some e

/-- What the rows of a list's stages leave in the slots, where another part
of the proof gives it.

- `held`, `spent`: a row that holds operands keeps the older slots, and the
  held bindings are unselected once an ordinary item has read them.
- `arguments`: the evaluation of a call's arguments keeps the older slots.
- `inPlace`: an operation carried out where it stands writes its result.
- `host`: the host's result is written before the activation arrives again. -/
structure ItemsKeep (R : Reader) (src : SourceProgram) (env : Env) (start : EntryStart) (received : start.Formed)
    (fn : SourceFn) (es : List Tree) (s : StrandId) : Prop where
  held : ∀ {n earlier g strand s0 st0 inputs i e move},
    AtItem R src env start received fn es s n earlier g strand s0 st0 inputs i false e →
    partMove? (scopeAt fn g.point.pos) (.node "return_stmt" [e]) = some move →
    KeepsSlots R src env n s g strand i
  spent : ∀ {n earlier g strand s0 st0 inputs i e stmt rd written value gone},
    AtItem R src env start received fn es s n earlier g strand s0 st0 inputs i true e →
    ValueRow (actReads (R.params src) (R.stateParams src) (R.source src) fn g.point)
      g.point.pos s0.stmt e true stmt rd written value gone →
    declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name value = none →
    objectOf (R.params src) (R.source src) value = none →
    LeavesSpent R src n earlier s g strand rd.names value gone i es.length
  arguments : ∀ {n earlier g strand s0 st0 inputs i second e store events entry args dests resume},
    AtItem R src env start received fn es s n earlier g strand s0 st0 inputs i second e →
    execRow strand.reach (Code.rowAt (R.code src) g.point g.act) n.store [] =
      .ok store events (.call entry args dests resume) →
    Earlier g.act i n.store store
  inPlace : ∀ {n earlier g strand s0 st0 inputs i second e stmt rd written value gone dc},
    AtItem R src env start received fn es s n earlier g strand s0 st0 inputs i second e →
    ValueRow (actReads (R.params src) (R.stateParams src) (R.source src) fn g.point)
      g.point.pos s0.stmt e second stmt rd written value gone →
    declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name value = some dc →
    callOf (R.params src) (R.source src) value = none →
    instanceOf? (R.params src) (R.source src) g.point.fn none value = none →
    WritesValue R src env n s g strand i es.length ((R.stateParams src).exprTy fn g.point.pos e)
  host : ∀ {m prior f n earlier g strand s0 st0 inputs i second e store events hostFn vs waits ws},
    DescribedSoFar (R := R) src env start received m prior → Ready m s f → Reader.Arrives (m :: prior) s f →
    AtItem R src env start received fn es s n earlier g strand s0 st0 inputs i second e →
    CallRow R src prior s f.readAct n earlier g strand store events
      (.host hostFn vs waits (listSlot g.act i) ws f.point) →
    ListPredecessor (R.stateParams src) fn g.point.pos es s f m prior

/-- Each arrival past the first item of a returned list has its predecessor
in that list. -/
theorem arrivals_of_items (h : DescribePremises w permits src env start received) (covered : StepStaysCovered)
    (free : RaceFreeRuns (R.started src start received) env)
    (parts : ∀ n earlier, DescribedSoFar (R := R) src env start received n earlier →
      OthersKeep R src env n earlier ∧ ExpressionsTake R src env start n earlier ∧ WritesTake R src env start n earlier)
    {s0 : Tree} (known : (R.source src).fn? fn.name = some fn) (stands : stmtAt fn.body pos = some s0)
    (ret : s0.stmt.prod = "return_stmt") (exprs : s0.stmt.kids.filter (·.prod == "expr") = es)
    (keep : ItemsKeep R src env start received fn es s) :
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
  have atItem : AtItem R src env start received fn es' s n earlier g strand s1 st1 inputs i second e :=
    ⟨soThen, here, stageAt, item⟩
  rw [← placeG]
  rcases ends with ⟨eq, move, rest, moves, rfl, rfl⟩ | ⟨eq, value, chosen, delivers⟩
  · have phase := congrArg SourcePt.phase eq
    exact predecessor_held h free so.execution ready arrives row True.intro here.named here.caller index phase
      (keep.held atItem moves)
  · have phase := congrArg SourcePt.phase eq
    obtain ⟨stmt, rd, written, gone, form⟩ : ∃ stmt rd written gone,
        ValueRow (actReads (R.params src) (R.stateParams src) (R.source src) fn g.point)
          g.point.pos s1.stmt e second stmt rd written value gone := by
      rcases chosen with ⟨none_, rfl⟩ | ⟨move, moves, late, rfl⟩
      · exact ⟨_, _, _, _, .direct none_⟩
      · exact ⟨_, _, _, _, .held move moves late⟩
    have same := form.declared_same (caller := fn.name) (item_written here h.reads stageAt item)
    cases delivers with
    | body calls =>
      obtain ⟨dc, declared⟩ := called_declared here h.accepts h.reads stageAt item form calls
      obtain ⟨k, rs, atEnd, returned⟩ := callee_ended h free so.execution ready arrives row
      have source : R.InSource src f.point := by
        show ((R.source src).fn? f.point.fn).isSome = true
        rw [fn_]
        rfl
      obtain ⟨current, fn', s2, st2, inputs2, now_⟩ := here_of h covered free so now ready source
      obtain rfl : fn' = fn := Option.some.inj (now_.fn_.symm.trans fn_)
      obtain rfl : s2 = s1 := by
        have standsF := now_.stands
        rw [place] at standsF
        exact Option.some.inj (standsF.symm.trans stands)
      exact predecessor_after_call h free covered so ready arrives here.named rfl here.caller index item phase row
        returned (keep.arguments atItem row.row) now_ placed ret exprs (by simp [← same, declared]) form declared
    | host _ => exact keep.host so ready arrives atItem row
    | ends _ stops =>
      rw [stops] at goes
      cases goes
    | once call instance_ _ once =>
      cases declared : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name value with
      | some dc =>
        exact predecessor_filled h free so.execution ready arrives row once here.named here.caller index item
          (keep.inPlace atItem form declared call instance_)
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
          refine predecessor_ordinary h free so ready arrives row once here others expressions writes stageAt item form
            original declared object ?_
          cases second with
          | true => exact keep.spent atItem form declared object
          | false =>
            cases form with
            | direct => exact fun _ _ _ _ _ _ mem => absurd mem List.not_mem_nil
            | held _ _ late => cases late

end Kernel.FormsProof.ListStage
