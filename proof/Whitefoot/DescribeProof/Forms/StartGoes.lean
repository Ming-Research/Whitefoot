import Whitefoot.DescribeProof.ClauseReads.InPlace
import Whitefoot.DescribeProof.Forms.ObjectGoes
import Whitefoot.DescribeProof.Forms.PlainTrees
import Whitefoot.DescribeProof.Forms.StartArgs
import Whitefoot.DescribeProof.Forms.StartEnd
import Whitefoot.DescribeProof.Forms.StartScope
import Whitefoot.SourceStarts

/-!
# A statement that starts a call took its edge (part L8, #2123)

A starting call stands as the whole right side of a binding or as a whole
statement (`start_shape`). Its row evaluates the arguments and ends with the start,
and its one edge has the arguments' acts (`Launches`). The row's end gives the
arrival after them, where each argument's name stands for the value the new context
is given (`does_start`), so the step took the edge and the start gives what the edge
says (`launch_goes`, `start_goes`).
-/

namespace Kernel

namespace FormsProof

open DescribeProof DescribeProof.Formed StateProof

/-! ## The forms -/

section Forms

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {e : Tree} {g : SourceFn}
  {as : List (String × Tree)} {fn : SourceFn} {name : String} {pos : SPos} {pi : PosInfo} {rd : ActReads σ} {fuel : Nat}

/-- A call that starts a function calls none and makes no object, and its arguments
are those of the call it marks. -/
theorem start_alone (spawn : spawnOf prm src e = some (g, as)) : ∃ ck, e.kids = [.node "call" ck] ∧
    hasLeaf ck "spawn" = true ∧ callOf prm src e = none ∧ declaredCall? prm sp src e = none ∧
      ∀ z ∈ as, z.2 ∈ (callArgs ck).map (·.2) := by
  obtain ⟨ck, call⟩ := SourceStarts.spawnOf_marked spawn
  obtain ⟨kids, marked⟩ := SourceStarts.spawnCall_shape call
  have none_ : callOf prm src e = none := SourceStarts.callOf_none call
  refine ⟨ck, kids, marked, none_, ?_, ?_⟩
  · unfold declaredCall?
    simp [none_, kids, marked]
  · unfold spawnOf at spawn
    rw [call] at spawn
    dsimp only at spawn
    split at spawn
    · obtain ⟨g', _, eq⟩ := Option.map_eq_some_iff.1 spawn
      cases eq
      intro z mem
      obtain ⟨⟨⟨n, a⟩, p⟩, paired, rfl⟩ := List.mem_map.1 mem
      exact List.mem_map.2 ⟨(n, a), (List.of_mem_zip paired).1, rfl⟩
    · cases spawn

/-- The row of a start: the arguments, then the start of `g`, which goes on at `n`. -/
def launchRow (prm : RowParams) (src : Source) (pt : SourcePt) (act : ActId) (scope : List (String × String))
    (fuel : Nat) (g : SourceFn) (as : List (String × Tree)) (dest : Option Place) (n : SourcePt) : Row SourcePt :=
  withArgs prm src act scope fuel as fun args =>
    match ownedAll (args.map (·.2)) with
    | none => .outside "a starting call's argument that is a reference"
    | some _ =>
      .finish (.start (entryWith g).1 args dest n (if dest.isNone then prm.resultRelease pt g else none))

/-- The edges of a start, which go to `target`. -/
def launchEdges (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (fn : SourceFn) (pt : SourcePt)
    (rd : ActReads σ) (fuel : Nat) (target : Option Arrival) (e : Tree) : List (SymEdge σ) :=
  match startCall prm sp src rd fuel e (fun n => s!"{pt.pos}.{pt.phase} {n}") s!"{pt.pos}.{pt.phase} {"result"}"
      s!"{pt.pos}.{pt.phase} {"call"}" with
  | some (acts, info) => (mkEdge fn pt [] 0 target acts none []).map ({ · with start := some (acts, info) })
  | none => []

/-- The one edge of a start, to the arrival `q`. -/
def launchEdge (pt : SourcePt) (q : Arrival) (acts : List (Act σ)) (info : CallInfo σ) : SymEdge σ :=
  { src := pt, k := 0, dst := { fn := pt.fn, pos := q.1.1, phase := q.1.2 }, passed := q.2, acts,
    start := some (acts, info) }

theorem launch_edges {pt : SourcePt} {q : Arrival} {acts : List (Act σ)} {info : CallInfo σ}
    (stays : throughCompletion fn.body pt.pos pt.phase q = q)
    (quiet : leavingRootsBy posInfo fn pt.pos pt.phase q.1.1 q.1.2 [] = []) :
    (mkEdge fn pt [] 0 (some q) acts none []).map ({ · with start := some (acts, info) }) =
      [launchEdge pt q acts info] := by
  obtain ⟨⟨pos, phase⟩, passed⟩ := q
  have quiet : leavingRootsBy posInfo fn pt.pos pt.phase pos phase [] = [] := quiet
  unfold mkEdge launchEdge
  simp only [Option.map_some, stays, Option.toList_some, List.map_cons, List.map_nil, quiet, List.append_nil]

variable (prm sp src) in
/-- The statement starts the call of its expression `e`, whose result goes to `dest`,
and goes on at `target`. -/
structure Launches (fn : SourceFn) (pt : SourcePt) (pi : PosInfo) (rd : ActReads σ) (fuel : Nat) (e : Tree)
    (target : Option Arrival) (dest : ActId → Option Place) : Prop where
  edges : stmtEdges prm sp src fn pt pi.stmt rd fuel = launchEdges prm sp src fn pt rd fuel target e
  row : ∀ act g as q, spawnOf prm src e = some (g, as) → target = some q →
    stmtRow (fun q _ => q) prm src posInfo pt act fn pi =
      launchRow prm src pt act pi.scope pi.fuel g as (dest act) { fn := pt.fn, pos := q.1.1, phase := q.1.2 }

/-- A call started as a whole statement. -/
theorem expr_launches (kind : pi.stmt.prod = "expr_stmt") (next : pi.next = followingWith fn.body pos) {c : Tree}
    {rest : List Tree} (kids : pi.stmt.kids = c :: rest) (spawn : spawnOf prm src (.node "expr" [c]) = some (g, as)) :
    Launches prm sp src fn { fn := name, pos, phase := 0 } pi rd fuel (.node "expr" [c])
      ((followingWith fn.body pos).map (stmtContinuation posInfo fn pos)) fun _ => none := by
  obtain ⟨_, _, _, call, declared, _⟩ := start_alone (sp := sp) spawn
  have test : testKind? pi.stmt = none := by simp [testKind?, valueForm?, kind]
  refine ⟨?_, fun act g as q spawn goes => ?_⟩
  · simp only [stmtEdges, launchEdges, early0, test, kind, kids, declared, spawn, Option.getD_none,
      ↓reduceIte] <;> rfl
  · obtain ⟨t, on, rfl⟩ := Option.map_eq_some_iff.1 goes
    simp only [stmtRow, early0, kind, kids, call, spawn, next, on, Option.map_some, ↓reduceIte] <;> rfl

/-- One whose result a binding takes. -/
theorem let_launches (kind : pi.stmt.prod = "let_stmt") (form : formOf pi.stmt = none)
    (noValue : valueForm? pi.stmt = none) (noOutcome : propagated? pi.stmt = none)
    (next : pi.next = followingWith fn.body pos) {k : Tree} {x : Tok} {rest : List Tree}
    (kids : pi.stmt.kids = k :: .leaf x :: rest) {rhs e : Tree}
    (right : (k :: .leaf x :: rest).find? (·.prod == "ordinary_let_rhs") = some rhs)
    (expr : rhs.kids.find? (·.prod == "expr") = some e) (spawn : spawnOf prm src e = some (g, as)) :
    Launches prm sp src fn { fn := name, pos, phase := 0 } pi rd fuel e (followingWith fn.body pos) fun act =>
      some (Place.binding act (binderName x.text pos)) := by
  obtain ⟨_, _, _, call, declared, _⟩ := start_alone (sp := sp) spawn
  have test : testKind? pi.stmt = none := by simp [testKind?, noValue, kind]
  refine ⟨?_, fun act g as q spawn on => ?_⟩
  · simp only [stmtEdges, launchEdges, early0, test, kind, form, noOutcome, kids, right, expr, declared, spawn,
      Option.getD_none, Option.any_none, Option.bind_some, Bool.false_eq_true, ↓reduceIte] <;> rfl
  · simp only [stmtRow, early0, kind, form, noValue, kids, right, expr, call, spawn, next, on, Option.map_some,
      Nat.zero_ne_one, beq_iff_eq, ↓reduceIte] <;> rfl

end Forms

/-! ## The statement of a start -/

/-- A node of a statement that is executed is one of its own. -/
private theorem own_whole : ∀ (n : Nat) (t c : Tree), c ∈ ownNodes true n t → c ∈ ownNodes false n t
  | 0, _, _, h => by simp [ownNodes] at h
  | n + 1, .leaf _, _, h => by simpa [ownNodes] using h
  | n + 1, .node p kids, c, h => by
    rw [ownNodes] at h
    split at h
    · cases h
    · rw [ownNodes]
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rcases List.mem_cons.1 h with h | h
      · exact List.mem_cons.2 (.inl h)
      · obtain ⟨k, mem, h⟩ := List.mem_flatMap.1 h
        refine List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨k, mem, ?_⟩)
        split at h
        · cases h
        · next plain =>
          rw [ite_eq_right plain]
          exact own_whole n k c h

/-- In an accepted source a statement whose row has a call that starts a function
binds that call's result or is the call. -/
theorem start_shape {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
    {bound : List (String × Owned)} (reads : StateReading src prm sp bound) {ty : SourceTyping}
    (accepts : sourceRejections prm src ty = []) {fn : SourceFn} (hf : fn ∈ src.fns) {pos : SPos} {s0 : Tree}
    (here : pos ∈ fnPositions fn) (stands : stmtAt fn.body pos = some s0) (named : s0.stmt.prod ≠ "")
    (free : s0.stmt.prod ∉ RootTypes.guardNames) {e : Tree} (mem : e ∈ rowExprs s0.stmt) {g : SourceFn}
    {as : List (String × Tree)} (spawn : spawnOf prm src e = some (g, as)) :
    (∃ a y b c ck, s0.stmt = SourceStarts.letCall a y b ck c ∧ formOf s0.stmt = none ∧
      spawnBinding? s0 = some (y.text, ck) ∧ e = .node "expr" [.node "call" ck]) ∨
      (s0.stmt.prod = "expr_stmt" ∧ ∃ c rest, s0.stmt.kids = c :: rest ∧ e = .node "expr" [c]) := by
  obtain ⟨ck, kids, marked, _, _, _⟩ := start_alone (sp := sp) spawn
  have own := own_whole _ _ _ (call_operands reads hf here stands named free mem kids).1
  rcases (SourceStarts.placed accepts hf stands own (by simp [isSpawnCall, Tree.prod, Tree.kids, marked])).1 with
    binds | whole
  · obtain ⟨⟨x, ck'⟩, binds⟩ := Option.isSome_iff_exists.1 binds
    obtain ⟨a, y, b, c, shape, rfl, form, _⟩ := SourceStarts.binding_shape binds
    refine .inl ⟨a, y, b, c, ck', shape, form, binds, ?_⟩
    rw [shape] at mem
    simpa [rowExprs, SourceStarts.letCall, letRights, Tree.prod, Tree.kids] using mem
  · have kind : s0.stmt.prod = "expr_stmt" := by
      by_cases is : s0.stmt.prod = "expr_stmt"
      · exact is
      · simp [spawnStatement?, is] at whole
    obtain ⟨c, rest, kids0⟩ : ∃ c rest, s0.stmt.kids = c :: rest := by
      cases kids0 : s0.stmt.kids with
      | nil => simp [rowExprs, kind, kids0] at mem
      | cons c rest => exact ⟨c, rest, rfl⟩
    exact .inr ⟨kind, c, rest, kids0, by simpa [rowExprs, kind, kids0] using mem⟩

/-! ## The row -/

section Goes

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {m m1 : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f g : Frame SourcePt} {st0 : State (R.setting src)} {inputs held : SValuation → Prop}
  {strand st1 : Strand SourcePt} {fn : SourceFn} {s0 : Tree} {t : Store} {events acc : List RowEvent}
  {c : Control SourcePt} {pi : PosInfo} {pt : SourcePt} {rd : ActReads (R.setting src)} {fuel : Nat}
  {written : Tree → Tree} {nm : String → String} {as : List (String × Tree)}
  {ps : List (String × List (Act (R.setting src)) × String)} {dest : Option Place} {n : SourcePt}

variable (R src m prior s f st0 inputs as ps dest n) in
/-- The end of a start's row, before its event: the arguments' acts lead to an
arrival with the row's store and the validity of its records, where each argument's
name stands for the value the start passes. -/
def LaunchEnd (t : Store) (events : List RowEvent) (c : Control SourcePt) : Prop :=
  ∃ hs a out entry walk, Along R src m prior s f st0 inputs (argumentActs ps) a out ∧ a.store = t ∧
    ValidAs m s f.readAct events (st0.applyAll (argumentActs ps)) a ∧
    Stand R src (st0.applyAll (argumentActs ps)) a out ps hs ∧
    (∀ z ∈ (as.map (·.1)).zip hs, z.2.targets = none) ∧
    c = .start entry ((as.map (·.1)).zip hs) dest n walk

theorem does_start (row : AtRow R src env entryStart m prior s f st0 strand fn pt pi rd fuel written)
    (argued : Argued rd fuel nm as ps)
    (inside : ∀ z ∈ as, (∃ ak, z.2 = .node "atom" ak) ∧ (f.point.pos, written (atomExpr z.2)) ∈ typedExprs fn)
    {a : ArrivalAt (R.setting src)} (along : Along R src m prior s f st0 inputs [] a held)
    (edge : OnEdge R src f st0 (argumentActs ps)) (callee : SourceFn)
    (stood : Stood R src m s f st0 strand
      (launchRow (R.params src) (R.source src) pt f.readAct rd.names fuel callee as dest n) acc [] a) :
    Does strand.reach (LaunchEnd R src m prior s f st0 inputs as ps dest n) (R.SiteReached src)
      (launchRow (R.params src) (R.source src) pt f.readAct rd.names fuel callee as dest n) a.store acc := by
  unfold launchRow withArgs at stood ⊢
  refine does_args row argued inside along edge stood fun hs b out acc along' _ stood' stand => ?_
  rw [List.nil_append] at along' stood' stand
  dsimp only
  split
  · exact does_outside fun owner => absurd owner (by decide +kernel)
  · next owned =>
    refine does_finish ⟨hs, b, out, _, _, along', rfl, stood'.valid, stand, fun z mem => ?_, rfl⟩
    obtain ⟨v, eq⟩ := ownedAll_values owned (List.mem_map_of_mem mem)
    rw [eq]
    rfl

/-! ## The edge -/

/-- A start of a point is what its only edge starts. -/
theorem start_only {w : Witness R} {permits : HostPermits} (h : DescribePremises w permits src env entryStart received)
    (H : Here R src m prior s f strand fn s0 st0 inputs) {e : SymEdge (R.setting src)}
    {acts : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    (only : symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point = [e])
    (start : e.start = some (acts, info)) {acts' : List (Act (R.setting src))} {info' : CallInfo (R.setting src)}
    (given : (SPt.of f.point, acts', info') ∈ (R.symbolic src).starts) : acts' = acts ∧ info' = info := by
  obtain ⟨fn', hf', e', he', at', start'⟩ := StartsPrecede.start_listed h.accepts h.reads h.laws given
  obtain ⟨here, named, caller⟩ := live_at _ _ _ fn' he'
  have same : f.point.fn = e'.src.fn := congrArg SPt.fn at'
  have one : fn' = fn := same_of_nodup_map h.reads.functionKeys fn' hf' fn H.mem
    (named.symm.trans (same.symm.trans H.named))
  rw [one, ← of_inj H.caller caller same at', only] at here
  cases List.mem_singleton.1 here
  rw [start] at start'
  cases start'
  exact ⟨rfl, rfl⟩

/-- A statement that starts a call took its edge. -/
theorem launch_goes {w : Witness R} {permits : HostPermits} (h : DescribePremises w permits src env entryStart received)
    (H : Here R src m prior s f strand fn s0 st0 inputs)
    (source : Code.rowAt (R.code src) f.point f.act = sourceRowOf (R.params src) (R.source src) posInfo f.point f.act)
    (read : ReadAt (R.params src) (R.stateParams src) (R.source src) fn f.point s0 pi rd fuel id) {e : Tree}
    {target : Option Arrival} {dest : ActId → Option Place}
    (launches : Launches (R.params src) (R.stateParams src) (R.source src) fn f.point pi rd fuel e target dest)
    (mem : e ∈ rowExprs s0.stmt) {callee : SourceFn}
    (spawn : spawnOf (R.params src) (R.source src) e = some (callee, as)) (named : s0.stmt.prod ≠ "")
    (other : s0.stmt.prod ∉ RootTypes.guardNames)
    (goes : ∀ q, target = some q → throughCompletion fn.body f.point.pos f.point.phase q = q ∧
      leavingRootsBy posInfo fn f.point.pos f.point.phase q.1.1 q.1.2 [] = [] ∧
      hiddenSlots (R.params src) (R.source src) (R.symbolic src)
        (Code.rowAt (R.code src) { fn := f.point.fn, pos := q.1.1, phase := q.1.2 } f.act)
        { fn := f.point.fn, pos := q.1.1, phase := q.1.2 } f.readAct = [])
    (free : RaceFreeRuns (R.started src entryStart received) env)
    (ex : Execution (R.started src entryStart received) env (m :: prior))
    (expressions : ExpressionsTake R src env entryStart m prior) (writes : WritesTake R src env entryStart m prior)
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok t events c)
    (step : stepBy (R.started src entryStart received) env m s = some m1) (found : m1.strand? s = some st1)
    (on : st1.goesOn = some g) :
    (∀ names rel n, c ≠ .scopeExit names rel n) ∧ R.EdgeTaken src m prior s f g m1 st1 m1.view [] := by
  have reach := newest_reached ex
  obtain ⟨some_, _, here⟩ := H.listed h.accepts h.reads
  rw [read.edges, launches.edges] at some_
  have edges := launches.edges
  unfold launchEdges at some_ edges
  cases made : startCall (R.params src) (R.stateParams src) (R.source src) rd fuel e
      (fun n => s!"{f.point.pos}.{f.point.phase} {n}") s!"{f.point.pos}.{f.point.phase} {"result"}"
      s!"{f.point.pos}.{f.point.phase} {"call"}" with
  | none =>
    rw [made] at some_
    exact absurd rfl some_
  | some found' =>
    obtain ⟨acts, info⟩ := found'
    rw [made] at some_ edges
    dsimp only at some_ edges
    cases there : target with
    | none =>
      rw [there] at some_
      exact absurd rfl some_
    | some q =>
      obtain ⟨stays, quiet, slots⟩ := goes q there
      obtain ⟨ps, argued, rfl, values⟩ := start_argued made spawn
      rw [there, launch_edges stays quiet] at edges
      have only : symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point =
          [launchEdge f.point q (argumentActs ps) info] := read.edges.trans edges
      have edge_ : launchEdge f.point q (argumentActs ps) info ∈
          symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point := by
        rw [only]
        exact List.mem_singleton.2 rfl
      have rootless := argued.rootless
      have onEdge : OnEdge R src f st0 (argumentActs ps) := by
        obtain ⟨acts', begins, transfer⟩ := (H.listed h.accepts h.reads).2.1 _ edge_
        obtain ⟨more, eq⟩ := begins.1 _ [] (List.append_nil _).symm rootless.plain
        obtain rfl : acts' = argumentActs ps ++ more := eq
        exact ⟨more, transfer⟩
      have formed : st0.actsFormed (argumentActs ps) = true := by
        obtain ⟨more, transfer⟩ := onEdge
        have all := H.formed _ transfer
        rw [actsFormed_append, Bool.and_eq_true] at all
        exact all.1
      obtain ⟨ck, kids, _, _, _, own⟩ := start_alone (sp := R.stateParams src) spawn
      have operands := (call_operands h.reads H.mem here H.stands named other mem kids).2.2
      have row := H.atRow h expressions writes read
      have begun := H.begun h.validity source read
      have shape := launches.row f.readAct callee as q spawn there
      rw [read.scope, read.fuels] at shape
      have stood := begun.stood
      rw [shape] at stood
      have does := does_start row argued (fun z mem => operands z.2 (own z mem)) begun.along onEdge callee stood
      have ran' := ran
      rw [source, read.row, ← H.own, shape] at ran'
      obtain ⟨hs, a, out, entry, walk, along, rfl, valid, stand, owned, rfl⟩ := does.ok ran'
      obtain ⟨run, callers, frames⟩ := ready_running reach H.ready H.at_
      have mine : f.readAct.1 = s := by
        rw [H.own, ExitHistory.frame_ids (Others.owned_reached h free reach).1 run.2.1
          (List.mem_of_find?_eq_some H.at_) f (by rw [frames]; exact List.mem_cons_self), ExitOthers.strand_id H.at_]
      have taken := started_taken h free ex H.ready H.at_ along (row.places along onEdge rootless) valid mine owned ran
        step
      have gives := start_gives h.laws h.accepts H.wellFormed argued along stand formed values
        (fun acts' info' given => start_only h H only rfl given) (fun mem => start_values made mem) H.at_ ran
      refine ⟨fun _ _ _ is => (nomatch is), object_edge (e := launchEdge f.point q (argumentActs ps) info) taken gives
        H.fn_ edge_ rfl rfl (rootless.within.opens (roots := []) (List.append_nil _).symm) H.started
        (fun root mem => ?_) ?_ rfl (((SourcePt.reading_plain rfl).1 f.act).trans H.own.symm) (fun v _ => ?_) found on⟩
      · exact nomatch rootless.plain _ mem
      · refine along_follows h.laws writes H.ready H.wellFormed H.formed H.follows along onEdge
          (fun act mem crossed => ?_) fun pre root post eq => nomatch rootless.plain (.leave root) (by
            have eq : argumentActs ps = pre ++ .leave root :: post := eq
            rw [eq]
            exact List.mem_append_right _ List.mem_cons_self)
        rw [rootless.within act mem] at crossed
        cases crossed
      · rw [slots]
        rfl

/-- A statement whose first row starts a call took its edge. -/
theorem start_goes {w : Witness R} {permits : HostPermits} (h : DescribePremises w permits src env entryStart received)
    (H : Here R src m prior s f strand fn s0 st0 inputs) (first : f.point.phase = 0)
    (listed : listStage? (R.params src) (R.source src) f.point.fn s0.stmt f.point.phase = none)
    (moved : partMove? (scopeAt fn f.point.pos) s0.stmt = none) {e : Tree} (mem : e ∈ rowExprs s0.stmt)
    {callee : SourceFn} (spawn : spawnOf (R.params src) (R.source src) e = some (callee, as))
    (free : RaceFreeRuns (R.started src entryStart received) env)
    (ex : Execution (R.started src entryStart received) env (m :: prior))
    (expressions : ExpressionsTake R src env entryStart m prior) (writes : WritesTake R src env entryStart m prior)
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok t events c)
    (step : stepBy (R.started src entryStart received) env m s = some m1) (found : m1.strand? s = some st1)
    (on : st1.goesOn = some g) :
    (∀ names rel n, c ≠ .scopeExit names rel n) ∧ R.EdgeTaken src m prior s f g m1 st1 m1.view [] := by
  have source : Code.rowAt (R.code src) f.point f.act =
      sourceRowOf (R.params src) (R.source src) posInfo f.point f.act := by
    rcases H.row with row | row
    · exact row
    · rw [row] at ran
      cases ran
  obtain ⟨pi, read⟩ := statement_row (sp := R.stateParams src) H.caller H.fn_ H.stands listed moved
  have stmt : pi.stmt = s0.stmt := (read.whole first).1
  have at_ : f.point = { fn := f.point.fn, pos := f.point.pos, phase := 0 } := by
    rw [← first, ← H.caller]
  have named : s0.stmt.prod ≠ "" := fun none_ => by simp [rowExprs, none_] at mem
  have other : s0.stmt.prod ∉ RootTypes.guardNames := fun guard => by
    simp only [RootTypes.guardNames, List.mem_cons, List.not_mem_nil, or_false] at guard
    rcases guard with guard | guard | guard <;> simp [rowExprs, guard] at mem
  have here := (H.listed h.accepts h.reads).2.2
  rcases start_shape h.reads h.accepts.contexts H.mem here H.stands named other mem spawn with
    ⟨a, y, b, k, ck, shape, form, binds, rfl⟩ | ⟨kind, k, rest, kids, rfl⟩
  · have kind : s0.stmt.prod = "let_stmt" := by rw [shape]; rfl
    have passed : propagated? s0.stmt = none := by
      rw [shape]
      simp [propagated?, SourceStarts.letCall, Tree.prod, Tree.kids]
    have launches := let_launches (sp := R.stateParams src) (name := f.point.fn) (pi := pi)
      (rd := actReads (R.params src) (R.stateParams src) (R.source src) fn f.point)
      (fuel := s0.stmt.tokens.length * 4 + 8) (by rw [stmt]; exact kind) (by rw [stmt]; exact form)
      (by rw [stmt, shape]; simp [valueForm?, SourceStarts.letCall, Tree.prod, Tree.kids])
      (by rw [stmt]; exact passed) read.next (k := .leaf a) (x := y)
      (rest := [.leaf b, .node "ordinary_let_rhs" [.node "expr" [.node "call" ck], .leaf k]])
      (by rw [stmt, shape]; rfl) (rhs := .node "ordinary_let_rhs" [.node "expr" [.node "call" ck], .leaf k])
      (by simp [Tree.prod]) (by simp [Tree.prod, Tree.kids]) spawn
    rw [← at_] at launches
    refine launch_goes h H source read launches mem spawn named other (fun q next => ?_) free ex expressions writes ran
      step found on
    rw [first]
    refine ⟨Formed.stays H.stands (.inl next), started_quiet h.reads H.mem H.stands binds next, ?_⟩
    rw [H.own]
    exact plain_slots h.reads H.mem H.fn_ H.stands (fun _ => ⟨by rw [kind]; decide, passed, moved⟩)
      (e := handleEdge f.point q [] [] none) ⟨rfl, rfl, .inl (following_came next)⟩ f.act
  · have passed : propagated? s0.stmt = none := by
      obtain ⟨ks, eq⟩ := node_of_prod (by decide) kind
      obtain ⟨c', b, rfl⟩ := call_kids (grown_at h.reads H.mem H.stands _ _ eq)
      rw [eq]
      simp [propagated?, Tree.prod, Tree.kids]
    have launches := expr_launches (sp := R.stateParams src) (name := f.point.fn) (pi := pi)
      (rd := actReads (R.params src) (R.stateParams src) (R.source src) fn f.point)
      (fuel := s0.stmt.tokens.length * 4 + 8) (by rw [stmt]; exact kind) read.next (by rw [stmt]; exact kids) spawn
    rw [← at_] at launches
    refine launch_goes h H source read launches mem spawn named other (fun q next => ?_) free ex expressions writes ran
      step found on
    obtain ⟨t', on', rfl⟩ := Option.map_eq_some_iff.1 next
    rw [first]
    refine ⟨SiteResume.continuation_stays H.stands on' 0, continuation_quiet t', ?_⟩
    refine continuation_slots h.reads H (by rw [kind]; decide) passed moved
      (following_came on') (second_row H moved f.act fun pi' same _ => ?_)
    simp only [stmtRow, early1, same, kind, ↓reduceIte]
    exact unread_edge

end Goes

end FormsProof

end Kernel
