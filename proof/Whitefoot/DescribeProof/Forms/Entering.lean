module

public import Whitefoot.DescribeProof.Expressions.GuardWalks
public import Whitefoot.DescribeProof.Expressions.NoCalls
public import Whitefoot.DescribeProof.Expressions.FoundPlaces
public import Whitefoot.DescribeProof.Forms.Formals
public import Whitefoot.DescribeProof.Forms.Plain
public import Whitefoot.DescribeProof.Forms.Taken
public import Whitefoot.DescribeProof.Forms.Waiting
public import Whitefoot.DescribeProof.KnownReferents.AtomicSyntax
public import Whitefoot.DescribeProof.Forms.Writing

/-!
# The walks of the edge into an atomic statement's block (part L8, #2123)

The strand that tests a statement's guard runs no row: it found the handle's
place by the row that began the statement and waits since. The edge into the block
finds that place again, from the reading of the machine that tests the guard. The
run that stands there (`waiting_run`) starts the edge with no record of a row, as
`ExpressionsTake.handles` asks.
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open DescribeProof

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt}

/-- Recover the frame and the source test for a guard that stopped. The
waiting history supplies the frame even though there is no running row. -/
theorem waiting_test {env : Env} {start : EntryStart} {received : start.Formed}
    {w : Witness R} {permits : HostPermits} (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior) (live : m.ended = none)
    {st : Strand SourcePt} {o : ObjId} {header : Atomic} {seen : List (Held × Nat)} {next : SourcePt}
    (found : m.strand? s = some st) (idle : st.pending = []) (mode : st.mode = .atomic o header seen next)
    (alone : TargetsAvailable m s (header.held o)) :
    ∃ f callers, st.frames = f :: callers ∧
      (header.held o).any (fun i => m.strands.any fun y => y.id != st.id && y.holding.contains i) = false ∧
      header = { atomicHeaderAt (R.params src) (R.source src) f.point f.readAct with beside := header.beside } := by
  obtain ⟨_, _, _, f, callers, _, _, _, _, _, _, frames, _⟩ :=
    waited prior m so.execution st seen found mode
  have clear : (header.held o).any (fun i => m.strands.any fun y => y.id != st.id && y.holding.contains i) = false := by
    rw [ExitOthers.strand_id found]
    refine List.any_eq_false.mpr fun i inside hit => ?_
    obtain ⟨y, mem, hit⟩ := List.any_eq_true.mp hit
    simp only [Bool.and_eq_true] at hit
    obtain ⟨other, held⟩ := hit
    exact alone y mem (bne_iff_ne.mp other) i inside (List.contains_iff_mem.mp held)
  exact ⟨f, callers, frames, clear,
    (guard_checked (h.runsAt free (newest_reached so.execution)) (h.tries free) live found idle mode frames clear).1⟩

private theorem guard_result (os : List ObjId) (t : Store) (acc : List Access) (x : Held) :
    (∀ reads, evalTest os (rowTest (guardResult x)) t acc = .ok (true, reads) →
      x = .owned (Owned.bool true)) ∧
    (∀ why, evalTest os (rowTest (guardResult x)) t acc = .error why →
      stuckOwner why ≠ some .operations) := by
  unfold guardResult
  split
  · exact ⟨fun _ _ => rfl, fun _ eq => by cases eq⟩
  · exact ⟨(fun _ eq => by cases eq), fun _ eq => by cases eq⟩
  · refine ⟨(fun _ eq => by cases eq), fun why eq => ?_⟩
    cases eq
    decide +kernel

/-- Only a true test reaches the branch act. A stopped test reaches its
operation within the expression, before the branch. Neither changes the arrival. -/
theorem guard_takes {start : EntryStart} {env : Env} (expressions : ExpressionsTake R src env start m prior)
    (live : m.ended = none) {strand : Strand SourcePt} {callers : List (Frame SourcePt)}
    {o : ObjId} {header : Atomic} {seen : List (Held × Nat)} {next : SourcePt}
    (found : m.strand? s = some strand) (idle : strand.pending = [])
    (mode : strand.mode = .atomic o header seen next) (frames : strand.frames = f :: callers)
    (alone : (header.held o).any (fun i => m.strands.any fun y => y.id != strand.id && y.holding.contains i) = false)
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
    (∀ accesses, evalTest (header.held o) test m.store [] = .ok (true, accesses) →
      ∃ b out, Along R src m prior s f st0 inputs (done ++ acts ++ [.branch x true site]) b out ∧
        ActsTaken (R.setting src) (st0.applyAll done) (acts ++ [.branch x true site]) a b held out ∧
        b = a) ∧
    (∀ why, evalTest (header.held o) test m.store [] = .error why → stuckOwner why = some .operations →
      R.SiteReached src) := by
  intro test
  have edge' := OnEdge.before edge
  obtain ⟨fin, walk⟩ := ends_guard (holding := header.held o)
    (R.params src) (R.source src) f.readAct rd.names fuel g a.store
  obtain ⟨type, takes⟩ := expressions.guards live s f strand callers o header seen next found idle mode frames alone
    fn fn_ tree rd fuel q w reads g guard_ inside name acts x gives _ a held (along.inRow valid edge')
  obtain ⟨value, stop⟩ := walked along (Formed.expr_rootless gives) edge' (fun ne => absurd rfl ne)
    (takes (fun r => same.root r trivial) (fun i => same.act i "" trivial) fin walk)
  rw [← alike_evalTest same (header.held o) test []]
  cases fin with
  | stops why =>
    have failed : evalTest (header.held o) test a.store [] = .error why := walk guardResult []
    rw [failed]
    refine ⟨(fun _ eq => by cases eq), fun why' eq => ?_⟩
    cases eq
    exact stop why rfl
  | gives t events h =>
    obtain ⟨b, out, further, taken, _, left, content⟩ := value t events h rfl
    obtain ⟨acc, result⟩ := walk.2 guardResult []
    have result : evalTest (header.held o) test a.store [] =
        evalTest (header.held o) (rowTest (guardResult h)) a.store acc := result
    rw [result]
    refine ⟨fun accesses ok => ?_, fun why err owner =>
      absurd owner ((guard_result (header.held o) a.store acc h).2 why err)⟩
    obtain rfl := (guard_result (header.held o) a.store acc h).1 accesses ok
    have branch : ActsTaken (R.setting src) ((st0.applyAll done).applyAll acts) [.branch x true site] b b out _ :=
      taken_branch (type _ typed) (fun v hv cover => (content v hv (by rw [State.applyAll_append]; exact cover)).1)
    refine ⟨b, _, ?_, taken.append branch, left⟩
    apply branch_along further
    rw [State.applyAll_append]
    exact branch

/-- Join the read that returns the object identity to its place walk. -/
theorem lookup_walk {r : StrandReach} {t u : Store} {events : List RowEvent}
    {W : (KeyedPlace → Row SourcePt) → Row SourcePt} {z : KeyedPlace} {i : ObjId}
    (walk : Walks r t W (.gives u events z))
    (defined : ({kind := .read, place := z.place.redirectBy r.redirect} : Access).defined u r.holding = true)
    (got : u.get? (z.place.redirectBy r.redirect) = some (.owned (.handle i))) :
    Walks r t (fun k => W fun y => .read y.place k)
      (.gives u (events ++ [.access {kind := .read, place := z.place.redirectBy r.redirect} none])
        (.owned (.handle i))) := by
  intro k acc
  rw [walk (fun y => .read y.place k) acc, ← List.append_assoc]
  simp only [execRow, defined, got]

private theorem guard_truth {σ : StateSetting} {source : Source} {prm : RowParams} {sp : SourceStateParams σ}
    {fn : SourceFn} {pos : SPos} {s0 g : Tree} (types : TypesRead source prm sp) (mem : fn ∈ source.fns)
    (here : pos ∈ fnPositions fn) (stands : stmtAt fn.body pos = some s0)
    (kind : s0.stmt.prod = "atomic_stmt") (guard_ : atomicGuard? s0.stmt = some g) :
    sp.exprTy fn (pos ++ [0, 0]) g = some σ.truth := by
  refine types.passed fn mem (some σ.truth, sp.exprTy fn (pos ++ [0, 0]) g) ?_ _ rfl
  unfold passedEquations statementsOf
  dsimp only
  refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨(pos, s0),
    List.mem_filterMap.2 ⟨pos, here, by rw [stands]; rfl⟩, ?_⟩))
  have tested : conditionOf pos s0.stmt = some (pos ++ [0, 0], g) := by
    simp [conditionOf, testKind?, valueForm?, kind, guard_]
  show (some σ.truth, sp.exprTy fn (pos ++ [0, 0]) g) ∈
    (conditionOf pos s0.stmt).toList.map fun (at_, c) => (some σ.truth, sp.exprTy fn at_ c)
  rw [tested]
  exact List.mem_singleton.2 rfl

/-- The optional suffix of the entry edge in `stmtEdges`. -/
def guardActs {σ : StateSetting} (prm : RowParams) (sp : SourceStateParams σ) (source : Source)
    (fn : SourceFn) (pt : SourcePt) (tree : Tree) (rd : ActReads σ) (fuel : Nat)
    (name site : String) : Option (List (Act σ)) :=
  match atomicGuard? tree with
  | some g =>
    (exprActs prm sp source (guardReadsAt sp fn pt.pos tree rd) σ.truth fuel name g).map fun (acts, x) =>
      acts ++ [.branch x true site]
  | none => some []

/-- A guard with acts calls no function, so its statement goes into the block once
its header's test holds. -/
theorem guardActs_plain {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {source : Source}
    {fn : SourceFn} {pt : SourcePt} {tree : Tree} {rd : ActReads σ} {fuel : Nat} {name site caller : String}
    {acts : List (Act σ)} (made : guardActs prm sp source fn pt tree rd fuel name site = some acts) :
    guardCall? prm source caller tree = none := by
  unfold guardActs at made
  cases guard_ : atomicGuard? tree with
  | none => simp [guardCall?, guard_]
  | some g =>
    simp only [guard_] at made
    obtain ⟨_, gives, _⟩ := Option.map_eq_some_iff.mp made
    exact no_guard_call guard_ (no_function gives caller)

/-- The source header and the last acts of the opening edge agree for
every test. With no guard, the test succeeds without an expression or branch. -/
theorem header_takes {start : EntryStart} {env : Env} (expressions : ExpressionsTake R src env start m prior)
    (reads : R.Reads src) (live : m.ended = none) {strand : Strand SourcePt} {callers : List (Frame SourcePt)}
    {o : ObjId} {header : Atomic} {seen : List (Held × Nat)} {next : SourcePt}
    (found : m.strand? s = some strand) (idle : strand.pending = [])
    (mode : strand.mode = .atomic o header seen next) (frames : strand.frames = f :: callers)
    (alone : (header.held o).any (fun i => m.strands.any fun y => y.id != strand.id && y.holding.contains i) = false)
    {fn : SourceFn} (caller : f.point.caller = none) (fn_ : (R.source src).fn? f.point.fn = some fn)
    (mem : fn ∈ (R.source src).fns) {s0 : Tree} (here : f.point.pos ∈ fnPositions fn) (stands : stmtAt fn.body f.point.pos = some s0)
    (first : f.point.phase = 0) (kind : s0.stmt.prod = "atomic_stmt") (targets : (atomicTargets s0.stmt).isEmpty = false)
    {pi : PosInfo} (stmt : pi.stmt = s0.stmt) (scope : pi.scope = scopeAt fn f.point.pos)
    (fuel : pi.fuel = s0.stmt.tokens.length * 4 + 8) {readOnly : Bool}
    (source : header.test = (atomicHeader (R.params src) (R.source src) f.point f.readAct pi readOnly).test)
    {name site : String} {acts done : List (Act (R.setting src))}
    (made : guardActs (R.params src) (R.stateParams src) (R.source src) fn f.point s0.stmt
      (actReads (R.params src) (R.stateParams src) (R.source src) fn f.point) pi.fuel name site = some acts)
    {st0 : State (R.setting src)} {inputs held : SValuation → Prop} {a : ArrivalAt (R.setting src)}
    (along : Along R src m prior s f st0 inputs done a held)
    (edge : OnEdge R src f st0 (done ++ acts))
    (valid : ValidWith m s f.readAct [] (st0.applyAll done) a) (same : Alike m.store a.store) :
    let result := evalTest (header.held o) (header.test (seen.map (·.1))) m.store []
    (∀ accesses, result = .ok (true, accesses) →
      ∃ b out, Along R src m prior s f st0 inputs (done ++ acts) b out ∧
        ActsTaken (R.setting src) (st0.applyAll done) acts a b held out ∧ b = a) ∧
    (∀ why, result = .error why → stuckOwner why = some .operations → R.SiteReached src) := by
  have idempotent : s0.stmt.stmt = s0.stmt := by
    cases eq : s0.stmt with
    | leaf t => rfl
    | node p ks =>
      rw [eq] at kind
      obtain rfl : p = "atomic_stmt" := kind
      rfl
  have original : atomicGuard? s0 = atomicGuard? s0.stmt := by unfold atomicGuard?; rw [idempotent]
  rw [source]
  simp only [atomicHeader, guardScope, stmt, scope]
  unfold guardActs at made
  cases guard_ : atomicGuard? s0.stmt with
  | none =>
    simp only [guard_] at made ⊢
    cases made
    rw [List.append_nil]
    exact ⟨fun _ _ => ⟨a, held, along, .nil _ _ _, rfl⟩, fun _ eq => by cases eq⟩
  | some g =>
    let rd := guardReadsAt (R.stateParams src) fn f.point.pos s0.stmt
      (actReads (R.params src) (R.stateParams src) (R.source src) fn f.point)
    have listed : (s0.stmt, rd, pi.fuel, f.point.pos ++ [0, 0], id) ∈
        rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point := by
      unfold rowReads
      rw [stands, fuel]
      refine List.mem_append_right _ ?_
      have entry : f.point.sourcePhase = 0 := (sourcePhase_plain caller).trans first
      simp only [guardRead_entry entry kind targets, guardedReads_entry entry]
      exact List.mem_singleton.2 rfl
    have inside := Listed.guard_typed here stands (original.trans guard_)
      (KnownReferents.guard_seen reads mem stands kind guard_).2
    have typed : rd.exprTy g = some (R.setting src).truth := guard_truth reads.types mem here stands kind guard_
    simp only [guard_] at made ⊢
    cases gives : exprActs (R.params src) (R.stateParams src) (R.source src) rd (R.setting src).truth pi.fuel name g with
    | none =>
      unfold rd at gives
      rw [gives] at made
      cases made
    | some pair =>
      obtain ⟨gs, x⟩ := pair
      have eq := gives
      unfold rd at eq
      rw [eq] at made
      cases made
      rw [← List.append_assoc] at edge ⊢
      simp only [no_function gives f.point.fn, Bool.false_eq_true, ↓reduceIte]
      exact guard_takes expressions live found idle mode frames alone fn_ listed guard_ inside gives typed
        along edge valid same

end FormsProof

end Kernel
