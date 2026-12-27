import Whitefoot.DescribeProof.Expressions.GuardWalks
import Whitefoot.DescribeProof.Expressions.FoundPlaces
import Whitefoot.DescribeProof.Forms.Formals
import Whitefoot.DescribeProof.Forms.Taken
import Whitefoot.DescribeProof.Forms.Waiting
import Whitefoot.DescribeProof.Forms.Plain
import Whitefoot.DescribeProof.Forms.PlainTrees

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

open DeliveryProof

private theorem skip_targets (tail : List Tree) : ∀ prefix_ : List Tree,
    (∀ k ∈ prefix_, k.isLeafOf "when" = false) →
    (prefix_ ++ tail).dropWhile (fun k => !k.isLeafOf "when") = tail.dropWhile (fun k => !k.isLeafOf "when")
  | [], _ => rfl
  | k :: ks, free => by
    simp only [List.cons_append, List.dropWhile_cons, free k List.mem_cons_self, Bool.not_false, ↓reduceIte]
    exact skip_targets tail ks fun x mem => free x (List.mem_cons_of_mem _ mem)

/-- The targets may repeat, but none contains a direct child spelled
`when`. The optional guard is followed only by the block. -/
theorem guard_expression {tree g : Tree} (grown : Grown tree) (kind : tree.prod = "atomic_stmt")
    (guard_ : atomicGuard? tree = some g) : g.prod = "expr" := by
  obtain ⟨ks, rfl⟩ := node_of_prod (by decide) kind
  obtain ⟨prod, lookup, shape⟩ := shapes_kids (grown _ _ rfl)
  rw [rhs_of chk_atomic lookup] at shape
  obtain ⟨targets, tail, rfl, before, after⟩ := inv_seqApp (xs := atomicPre.take 6)
    (ys := .opt (.seq [Ebnf.k "when", Ebnf.r "expr"]) :: blockTail []) shape
  have free := unguarded_kids before (by decide +kernel)
  unfold atomicGuard? at guard_
  change (match (targets ++ tail).dropWhile fun k => !k.isLeafOf "when" with
    | _ :: x :: _ => some x
    | _ => none) = some g at guard_
  rw [skip_targets tail targets free] at guard_
  obtain ⟨test, body, rfl, opt, block⟩ := inv_seqCons after
  rcases inv_opt opt with rfl | present
  · have empty := skip_targets [] body (unguarded_kids block (by decide +kernel))
    rw [List.append_nil] at empty
    simp [empty] at guard_
  obtain ⟨_, _, rfl, word, rest⟩ := inv_seqCons present
  obtain ⟨tok, rfl, sat⟩ := inv_term word
  obtain ⟨_, _, rfl, expr, _⟩ := inv_seqCons rest
  obtain ⟨_, _, rfl, _, _⟩ := inv_ref expr
  have text : tok.text = "when" := text_of_fixed sat
  simp [Tree.isLeafOf, text] at guard_
  subst g
  rfl

/-- The first target occurs before the guard. When the realization gives
one target, this is the place whose walk the waiting strand must repeat. -/
theorem single_handle_walked {fn : SourceFn} {pos : SPos} {s0 p : Tree} {x : String}
    (grown : Grown s0.stmt) (kind : s0.stmt.prod = "atomic_stmt")
    (here : pos ∈ fnPositions fn) (stands : stmtAt fn.body pos = some s0)
    (single : atomicTargets s0.stmt = [(x, p)]) : Walked fn pos id p := by
  obtain ⟨ks, eq⟩ := node_of_prod (by decide) kind
  obtain ⟨prod, lookup, shape⟩ := shapes_kids (grown _ _ eq)
  rw [rhs_of chk_atomic lookup] at shape
  obtain ⟨_, _, rfl, first, afterKeyword⟩ := inv_seqCons shape
  obtain ⟨keyword, rfl, keyword_⟩ := inv_term first
  obtain ⟨_, _, rfl, binder, afterName⟩ := inv_seqCons afterKeyword
  obtain ⟨name, rfl, name_⟩ := inv_term binder
  obtain ⟨_, _, rfl, equals, afterEqual⟩ := inv_seqCons afterName
  obtain ⟨equal, rfl, equal_⟩ := inv_term equals
  obtain ⟨_, _, rfl, ampersand, afterAmp⟩ := inv_seqCons afterEqual
  obtain ⟨amp, rfl, amp_⟩ := inv_term ampersand
  obtain ⟨_, tail, rfl, target, _⟩ := inv_seqCons afterAmp
  obtain ⟨_, kids, rfl, _, _⟩ := inv_ref target
  have key : keyword.text = "atomic" := text_of_fixed keyword_
  have ident : name.text ≠ "when" := wordless_text (x := .ident) rfl name_
  have sign : equal.text = "=" := text_of_fixed equal_
  have ref_ : amp.text = "&" := text_of_fixed amp_
  have found : (name.text, Tree.node "place" kids) ∈ atomicTargets s0.stmt := by
    rw [eq]
    unfold atomicTargets
    refine List.mem_filterMap.2 ⟨1, List.mem_range.2 ?_, ?_⟩
    · simp [Tree.stmt, Tree.kids]
    · simp [Tree.stmt, Tree.kids, Tree.prod, sign, ref_]
  rw [single, List.mem_singleton] at found
  obtain rfl : Tree.node "place" kids = p := (Prod.mk.inj found).2
  have mem : Tree.node "place" kids ∈ (beforeGuard s0).kids := by
    simp [beforeGuard, eq, Tree.kids, Tree.isLeafOf, key, ident, sign, ref_]
  refine .inl (Listed.typed_at here stands (Listed.trees_place
    (Listed.own_near (Listed.own_kid (n := 1) mem ?_ ?_ (Listed.own_self ?_)) (by omega)) rfl))
  · show Listed.erased true s0.stmt.prod = false
    rw [kind]
    decide
  · simp [Listed.nestedIn, Tree.prod]
  · rfl

/-- The read immediately after the walk uses the entire path it computed. -/
private theorem handle_in_use {σ : StateSetting} {st : State σ} {q : PlaceAt} {r name : String}
    (root : q.root = some r) (formed : (Act.read name r q.path : Act σ).formedIn st = true) :
    q.InUse st [.read name r q.path] := by
  refine ⟨fun _ r' eq => ?_, .inr ⟨_, List.mem_singleton.2 rfl, ⟨.root r, q.path⟩,
    by simp [PlaceAt.paths, root], [], by simp [Act.place?]⟩,
    fun none_ => absurd (root.symm.trans none_) (by simp)⟩
  rw [root] at eq
  cases eq
  cases now : st.rootVer r with
  | some _ => rfl
  | none => simp [Act.formedIn, State.capturePath, State.versionType, now] at formed

/-- Repeating the walk at the waiting frame accounts for all the handle
acts. The root of a direct read cannot be a formal referent. -/
theorem handle_taken {env : Env} {start : EntryStart} (expressions : ExpressionsTake R src env start m prior)
    (laws : StateLaws (R.setting src)) (trace : ReadsTrace (R.setting src) (R.history src))
    (live : m.ended = none) {strand : Strand SourcePt} {callers : List (Frame SourcePt)}
    {o : ObjId} {header : Atomic} {seen : List (Held × Nat)} {next : SourcePt}
    (found : m.strand? s = some strand) (idle : strand.pending = [])
    (mode : strand.mode = .atomic o header seen next) (frames : strand.frames = f :: callers)
    {fn : SourceFn} (fn_ : (R.source src).fn? f.point.fn = some fn)
    {tree p : Tree} {rd : ActReads (R.setting src)} {fuel : Nat} {x name r : String}
    (reads : (tree, rd, fuel, f.point.pos, id) ∈ rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point)
    (target : (x, p) ∈ atomicTargets tree) (inside : Walked fn f.point.pos id p)
    {acts : List (Act (R.setting src))} {q : PlaceAt}
    (gives : placeActs rd name fuel p = some (acts, q)) (root : q.root = some r) (direct : q.through = none)
    {st : State (R.setting src)} {inputs : SValuation → Prop}
    (along : Along R src m prior s f st inputs [] (R.reading src m prior s f) inputs)
    (edge : OnEdge R src f st (acts ++ [.read name r q.path]))
    (well : (st.applyAll acts).WellFormed = true) (known : ReferentsKnown (st.applyAll acts))
    (formed : (Act.read name r q.path : Act (R.setting src)).formedIn (st.applyAll acts) = true)
    {events : List RowEvent} {place : Place}
    (walk : Walks (Q := SourcePt) strand.reach m.store
      (withPlace (R.params src) (R.source src) f.readAct rd.names fuel p) (.gives m.store events place))
    (exists_ : m.store.placeExists place = true) (handle : m.store.get? place = some (.owned (.handle o))) :
    ∃ a out, Along R src m prior s f st inputs (acts ++ [.read name r q.path]) a out ∧
      a.store = m.store ∧ ValidOn m s f.readAct [] events st (R.reading src m prior s f) (st.applyAll acts) a := by
  have row := waiting_inRow trace along.state along.stands along.admits strand edge
  obtain ⟨a, held, taken, store, valid, names⟩ :=
    expressions.handles live s f strand callers o header seen next found idle mode frames fn fn_ tree rd fuel
      f.point.pos id reads x p target inside name acts q gives _ _ _ _ row _ walk
  have read := taken_one (st := st.applyAll acts) (a := a) (b := a) (prior := held)
    (act := .read name r q.path) fun v holds covers => by
      obtain ⟨at_, own⟩ := (names v holds covers (by rw [store]; exact exists_) (handle_in_use root formed)).1 r root
      have type := formed
      simp only [Act.formedIn, Bool.and_eq_true] at type
      have capture := type.1.2
      unfold State.capturePath at capture
      rw [Bool.and_eq_true] at capture
      exact (root_read_taken laws well formed covers at_ (by rw [store]; exact handle)
        (Option.some_get capture.1).symm (fun d formal => by rw [known.own (own direct)] at formal; cases formal)).1
  have reached : Along R src m prior s f st inputs acts a held := by
    simpa only [List.nil_append] using along.step (acts := acts) taken (places_stay taken (Formed.place_rootless gives))
  exact ⟨a, _, reached.step read (fun _ => rfl), store, valid⟩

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

/-- The source header and the last acts of the opening edge agree for
every test. With no guard, the test succeeds without an expression or branch. -/
theorem header_takes {start : EntryStart} {env : Env} (expressions : ExpressionsTake R src env start m prior)
    (reads : R.Reads src) (live : m.ended = none) {strand : Strand SourcePt} {callers : List (Frame SourcePt)}
    {o : ObjId} {header : Atomic} {seen : List (Held × Nat)} {next : SourcePt}
    (found : m.strand? s = some strand) (idle : strand.pending = [])
    (mode : strand.mode = .atomic o header seen next) (frames : strand.frames = f :: callers)
    (alone : m.strands.any (fun y => y.id != strand.id && y.holding.contains o) = false)
    {fn : SourceFn} (fn_ : (R.source src).fn? f.point.fn = some fn) (mem : fn ∈ (R.source src).fns)
    {s0 : Tree} (here : f.point.pos ∈ fnPositions fn) (stands : stmtAt fn.body f.point.pos = some s0)
    (kind : s0.stmt.prod = "atomic_stmt") (targets : (atomicTargets s0.stmt).isEmpty = false)
    {pi : PosInfo} (stmt : pi.stmt = s0.stmt) (scope : pi.scope = scopeAt fn f.point.pos)
    (fuel : pi.fuel = s0.stmt.tokens.length * 4 + 8) {readOnly : Bool}
    (source : header = atomicHeader (R.params src) (R.source src) f.point f.readAct pi readOnly)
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
        ActsTaken (R.setting src) (st0.applyAll done) acts a b held out ∧ b.store = a.store) ∧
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
  simp only [atomicHeader, stmt, scope, Atomic.held, freshObjects]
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
      simp only [targets, Bool.false_eq_true, ↓reduceIte]
      exact List.mem_singleton.2 rfl
    have inside := Listed.guard_typed here stands (original.trans guard_)
      (guard_expression (grown_at reads mem stands) kind guard_)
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
      exact guard_takes expressions live found idle mode frames alone fn_ listed guard_ inside gives typed
        along edge valid same

end FormsProof

end Kernel
