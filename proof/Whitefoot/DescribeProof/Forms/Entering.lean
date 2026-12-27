import Whitefoot.DescribeProof.Expressions.GuardWalks
import Whitefoot.DescribeProof.Forms.Taken
import Whitefoot.DescribeProof.Forms.Waiting
import Whitefoot.DescribeProof.Forms.Writing

/-!
# The walks of the edge into an atomic statement's block (part L8, #2123)

The strand that tests a statement's guard runs no row: it found the handle's
place by the row that began the statement and waits since. The edge into the block
finds that place again, from the reading of the machine that tests the guard. The
run that stands there (`waiting_run`) starts the edge with no record of a row, as
`ExpressionsTake.handles` asks (`waiting_inRow`).
-/

namespace Kernel

namespace FormsProof

open DescribeProof

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt}

/-- A run that stands at the point of a strand's frame takes the first acts of an
edge from there with no record of a row, whatever the strand does there. -/
theorem waiting_inRow (reads : ReadsTrace (R.setting src) (R.history src)) {st0 : State (R.setting src)}
    {inputs : SValuation → Prop} {acts : List (Act (R.setting src))}
    (state : R.stateAt src (SPt.of f.point) = some st0)
    (stands : R.Standing src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs)
    (admits : ∃ v, inputs v ∧ CoversUnder (R.setting src) st0 (R.reading src m prior s f) v) (strand : Strand SourcePt)
    (edge : OnEdge R src f st0 acts) :
    InRow R src m prior s f [] acts st0 (R.reading src m prior s f) inputs :=
  (Along.start state stands admits).inRow
    (Stood.start (st0 := st0) (prior := prior) (strand := strand) reads).valid.validWith edge

/-- Recover the frame and the source test for a guard that stopped. The
waiting history supplies the frame even though there is no running row. -/
theorem waiting_test {env : Env} {start : EntryStart} {received : start.Formed}
    {w : Witness R} {permits : HostPermits} (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior) (live : m.ended = none)
    {st : Strand SourcePt} {o : ObjId} {header : Atomic} {seen : List (Held × Nat)} {next : SourcePt}
    (found : m.strand? s = some st) (idle : st.pending = []) (mode : st.mode = .atomic o header seen next)
    (alone : ∀ y ∈ m.strands, y.id ≠ s → o ∉ y.holding) :
    ∃ f callers, st.frames = f :: callers ∧
      m.strands.any (fun y => y.id != st.id && y.holding.contains o) = false ∧
      header = atomicHeaderAt (R.params src) (R.source src) f.point f.readAct ∧ header.held o = [o] := by
  obtain ⟨_, _, _, f, callers, _, _, _, _, _, _, frames, _⟩ :=
    waited prior m so.execution st seen found mode
  have clear : m.strands.any (fun y => y.id != st.id && y.holding.contains o) = false := by
    rw [ExitOthers.strand_id found]
    refine List.any_eq_false.mpr fun y mem hit => ?_
    simp only [Bool.and_eq_true] at hit
    obtain ⟨other, held⟩ := hit
    exact alone y mem (bne_iff_ne.mp other) (List.contains_iff_mem.mp held)
  have same := (guard_checked h free (newest_reached so.execution) live found idle mode frames clear).1
  refine ⟨f, callers, frames, clear, same, ?_⟩
  rw [same]
  unfold atomicHeaderAt
  rw [← atomicHeaderBy_beside posInfo (R.params src) (R.source src) f.point f.readAct]
  rfl

/-- The continuation in `atomicHeader` after the guard's expression. -/
def guardResult : Held → Row Bool
  | .owned (.agg false 1 .nil) => .finish (.goto true)
  | .owned (.agg false 0 .nil) => .finish (.goto false)
  | _ => .outside "a guard that is no Bool"

private theorem guard_result (o : ObjId) (t : Store) (acc : List Access) (x : Held) :
    (∀ reads, evalTest [o] (rowTest (guardResult x)) t acc = .ok (true, reads) →
      x = .owned (Owned.bool true)) ∧
    (∀ why, evalTest [o] (rowTest (guardResult x)) t acc = .error why →
      stuckOwner why ≠ some .operations) := by
  unfold guardResult
  split
  · exact ⟨fun _ _ => rfl, fun _ eq => by cases eq⟩
  · exact ⟨(fun _ eq => by cases eq), fun _ eq => by cases eq⟩
  · refine ⟨(fun _ eq => by cases eq), fun why eq => ?_⟩
    cases eq
    decide +kernel

/-- Only a true test reaches the branch act. A stopped test reaches its
operation within the expression, before the branch. Neither changes the store. -/
theorem guard_takes {start : EntryStart} {env : Env} (expressions : ExpressionsTake R src env start m prior)
    (live : m.ended = none) {strand : Strand SourcePt} {callers : List (Frame SourcePt)}
    {o : ObjId} {header : Atomic} {seen : List (Held × Nat)} {next : SourcePt}
    (found : m.strand? s = some strand) (idle : strand.pending = [])
    (mode : strand.mode = .atomic o header seen next) (frames : strand.frames = f :: callers)
    (alone : m.strands.any (fun y => y.id != strand.id && y.holding.contains o) = false)
    {fn : SourceFn} (fn_ : (R.source src).fn? f.point.fn = some fn)
    {tree g : Tree} {rd : ActReads (R.setting src)} {fuel : Nat} {q : SPos} {w : Tree → Tree}
    (reads : (tree, rd, fuel, q, w) ∈ rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point)
    (guard_ : atomicGuard? tree = some g) (inside : (q, w g) ∈ typedExprs fn)
    {name x site : String} {acts done : List (Act (R.setting src))}
    (gives : exprActs (R.params src) (R.stateParams src) (R.source src) rd (R.setting src).truth fuel name g =
      some (acts, x)) (typed : rd.exprTy g = some (R.setting src).truth)
    {st0 : State (R.setting src)} {inputs held : SValuation → Prop} {a : ArrivalAt (R.setting src)}
    (along : Along R src m prior s f st0 inputs done a held)
    (edge : OnEdge R src f st0 (done ++ acts ++ [.branch x true site]))
    (valid : ValidWith m s f.readAct [] (st0.applyAll done) a) (same : Alike m.store a.store) :
    let test := rowTest (withExpr (R.params src) (R.source src) f.readAct rd.names fuel g guardResult)
    (∀ accesses, evalTest [o] test m.store [] = .ok (true, accesses) →
      ∃ b out, Along R src m prior s f st0 inputs (done ++ acts ++ [.branch x true site]) b out ∧
        ActsTaken (R.setting src) (st0.applyAll done) (acts ++ [.branch x true site]) a b held out ∧
        b.store = a.store) ∧
    (∀ why, evalTest [o] test m.store [] = .error why → stuckOwner why = some .operations → R.SiteReached src) := by
  intro test
  have edge' := OnEdge.before edge
  obtain ⟨fin, walk⟩ := ends_guard (holding := [o]) (R.params src) (R.source src) f.readAct rd.names fuel g a.store
  obtain ⟨type, takes⟩ := expressions.guards live s f strand callers o header seen next found idle mode frames alone
    fn fn_ tree rd fuel q w reads g guard_ inside name acts x gives _ a held (along.inRow valid edge')
  obtain ⟨value, stop⟩ := walked along (Formed.expr_rootless gives) edge' (fun ne => absurd rfl ne)
    (takes (fun r => same.root r trivial) (fun i => same.act i "" trivial) fin walk)
  rw [← alike_evalTest same [o] test []]
  cases fin with
  | stops why =>
    have failed : evalTest [o] test a.store [] = .error why := walk guardResult []
    rw [failed]
    refine ⟨(fun _ eq => by cases eq), fun why' eq => ?_⟩
    cases eq
    exact stop why rfl
  | gives t events h =>
    obtain ⟨b, out, further, taken, store, _, content⟩ := value t events h rfl
    obtain ⟨acc, result⟩ := walk.2 guardResult []
    have result : evalTest [o] test a.store [] = evalTest [o] (rowTest (guardResult h)) a.store acc := result
    rw [result]
    refine ⟨fun accesses ok => ?_, fun why err owner => absurd owner ((guard_result o a.store acc h).2 why err)⟩
    obtain rfl := (guard_result o a.store acc h).1 accesses ok
    have branch : ActsTaken (R.setting src) ((st0.applyAll done).applyAll acts) [.branch x true site] b b out _ :=
      taken_branch (type _ typed) (fun v hv cover => (content v hv (by rw [State.applyAll_append]; exact cover)).1)
    refine ⟨b, _, ?_, taken.append branch, store.trans walk.1⟩
    apply branch_along further
    rw [State.applyAll_append]
    exact branch

end FormsProof

end Kernel
