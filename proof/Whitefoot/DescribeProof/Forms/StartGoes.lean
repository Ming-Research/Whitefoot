module

public import Whitefoot.DescribeProof.ClauseReads.InPlace
public import Whitefoot.DescribeProof.Forms.LaunchFinish
public import Whitefoot.DescribeProof.Forms.ObjectGoes
public import Whitefoot.DescribeProof.Forms.PlainTrees
public import Whitefoot.DescribeProof.Forms.StartArgs
public import Whitefoot.DescribeProof.Forms.StartEnd
public import Whitefoot.DescribeProof.Forms.StartScope
public import Whitefoot.SourceStarts

/-!
# A statement that starts a call took its edge (part L8, #2123)

A starting call stands as the whole right side of a binding or as a whole
statement (`start_shape`). Its row evaluates the arguments and ends with the start,
and its one edge has the arguments' acts (`Launches`). The row's end gives the
arrival after them, where each argument's name stands for the value the new context
is given (`does_start`), so the step took the edge and the start gives what the edge
says (`launch_goes`, `start_goes`).
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open DescribeProof DescribeProof.Formed DescribeProof.RootTypes StateProof

/-! ## The forms -/

section Forms

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {e : Tree} {g : String}
  {as : List (String × Tree)} {fn : SourceFn} {name : String} {pos : SPos} {pi : PosInfo} {rd : ActReads σ} {fuel : Nat}

/-- A marked start cannot select a plain call edge. -/
theorem start_alone (caller : String) {ck : List Tree} (call : spawnCall? e = some ck) :
    declaredCall? prm sp src caller e = none := by
  have none_ : callOf prm src e = none := SourceStarts.callOf_none call
  obtain ⟨kids, marked⟩ := SourceStarts.spawnCall_shape call
  simp [declaredCall?, none_, instanceOf?, kids, marked]

def sourceFinish (prm : RowParams) (pt : SourcePt) (g : SourceFn) (names : List String)
    (dest : Option Place) (n : SourcePt) (hs : List Held) : Row SourcePt :=
  let args := names.zip hs
  match ownedAll (args.map (·.2)) with
  | none => .outside "a starting call's argument that is a reference"
  | some _ =>
    .finish (.start (entryWith g).1 args dest n (if dest.isNone then prm.resultRelease pt g else none))

theorem source_finish (prm : RowParams) (pt : SourcePt) (g : SourceFn) (names : List String)
    (dest : Option Place) (n : SourcePt) : LaunchFinish names dest n (sourceFinish prm pt g names dest n) := by
  intro hs
  unfold sourceFinish
  dsimp only
  split
  · exact .inl ⟨_, rfl, by decide +kernel⟩
  · rename_i vs owned
    exact .inr ⟨_, _, vs, rfl, owned⟩

/-- The edges of a start, which go to `target`. -/
def launchEdges (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (fn : SourceFn) (pt : SourcePt)
    (rd : ActReads σ) (fuel : Nat) (target : Option Arrival) (e : Tree) : List (SymEdge σ) :=
  match startCall prm sp src fn.name rd fuel e (fun n => s!"{pt.pos}.{pt.phase} {n}") s!"{pt.pos}.{pt.phase} {"result"}"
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

/-- Such a row consumes a whole binding that an argument moves, and stops where an
argument is a borrow. -/
theorem launch_spends {r : StrandReach} (straight : r.redirect = []) {act : ActId}
    {scope : List (String × String)} {x y : String} (there : scope.lookup x = some y)
    (what : moveOf x ∈ as.map (·.2) ∨ ∃ b ∈ as.map (·.2), Borrowing b) {dest : Option Place}
    {n : SourcePt} {k : List Held → Row SourcePt} (finish : LaunchFinish (as.map (·.1)) dest n k) :
    Spends r (.binding act y) (withAtoms prm src act scope fuel (as.map (·.2)) k) := by
  rcases what with mem | borrow
  · refine spends_atoms straight there mem fun hs => ?_
    rcases finish hs with ⟨why, eq, _⟩ | ⟨entry, walk, vs, eq, _⟩
    · rw [eq]; exact quiet_outside _
    · rw [eq]; exact quiet_finish _
  · refine (stops_atoms borrow fun hs len off => ?_).spends _
    have all : ((as.map (·.1)).zip hs).map (·.2) = hs :=
      List.map_snd_zip (by rw [len, List.length_map, List.length_map]; exact Nat.le_refl _)
    rcases finish hs with ⟨why, eq, _⟩ | ⟨entry, walk, vs, _, owned⟩
    · rw [eq]; exact stops_outside _
    · rw [all, ownedAll_none off] at owned
      cases owned

variable (prm sp src) in
/-- The statement starts the call of its expression `e`, whose result goes to `dest`,
and goes on at `target`. -/
structure Launches (fn : SourceFn) (pt : SourcePt) (pi : PosInfo) (rd : ActReads σ) (fuel : Nat) (e : Tree)
    (target : Option Arrival) (dest : ActId → Option Place) : Prop where
  edges : stmtEdges prm sp src fn pt pi.stmt rd fuel = launchEdges prm sp src fn pt rd fuel target e
  starts : RowStart pi.stmt e
  row : ∀ act g as q, startedCall? prm src pt.fn e = some (g, as) →
    (∀ t args, instanceOf? prm src pt.fn (some "spawn") e = some (t, args) →
      let pairs := (t.params.map (·.1)).zip args
      pairs.map (·.2) = args ∧ pairs.map (·.1) = t.params.map (·.1)) →
    target = some q → ∃ k, LaunchFinish (as.map (·.1)) (dest act) { fn := pt.fn, pos := q.1.1, phase := q.1.2 } k ∧
      stmtRow (fun q _ => q) prm src posInfo pt act fn pi =
        withAtoms prm src act pi.scope pi.fuel (as.map (·.2)) k

/-- A call started as a whole statement. -/
theorem expr_launches (kind : pi.stmt.prod = "expr_stmt") (next : pi.next = followingWith fn.body pos) {c : Tree}
    {rest : List Tree} (kids : pi.stmt.kids = c :: rest) (named : name = fn.name)
    (spawn : startedCall? prm src name (.node "expr" [c]) = some (g, as)) :
    Launches prm sp src fn { fn := name, pos, phase := 0 } pi rd fuel (.node "expr" [c])
      ((followingWith fn.body pos).map (stmtContinuation posInfo fn pos)) fun _ => none := by
  obtain ⟨ck, marker⟩ := started_marked spawn
  have call := SourceStarts.callOf_none (prm := prm) (src := src) marker
  have declared := start_alone (prm := prm) (src := src) (sp := sp) fn.name marker
  have object := SourceStarts.objectOf_none (prm := prm) (src := src) marker
  have plain := SourceStarts.instanceOf_unmarked (prm := prm) (src := src) (caller := name) marker
  rw [named] at spawn
  have test : testKind? pi.stmt = none := by simp [testKind?, valueForm?, kind]
  refine ⟨?_, .alone kind kids, fun act g as q started count goes => ?_⟩
  · simp only [stmtEdges, launchEdges, early0, test, kind, kids, declared, spawn, Option.getD_none,
      ↓reduceIte] <;> rfl
  · obtain ⟨t, on, rfl⟩ := Option.map_eq_some_iff.1 goes
    change startedCall? prm src name (.node "expr" [c]) = some (g, as) at started
    unfold startedCall? at started
    split at started
    · rename_i callee pairs body
      cases started
      refine ⟨_, source_finish prm { fn := name, pos, phase := 0 } callee _ _ _, ?_⟩
      simp only [stmtRow, early0, kind, kids, call, body, next, on, Option.map_some, ↓reduceIte] <;> rfl
    · rename_i body
      obtain ⟨⟨t, args⟩, inst, eq⟩ := Option.map_eq_some_iff.1 started
      cases eq
      obtain ⟨vals, names⟩ := count t args inst
      rw [names, vals]
      refine ⟨_, instance_finish t _ _, ?_⟩
      simp only [stmtRow, early0, kind, kids, call, body, next, on, Option.map_some, ↓reduceIte, object, plain, inst]
      exact start_target_row ..

/-- One whose result a binding takes. -/
theorem let_launches (kind : pi.stmt.prod = "let_stmt") (form : formOf pi.stmt = none)
    (noValue : valueForm? pi.stmt = none) (noOutcome : propagated? pi.stmt = none)
    (next : pi.next = followingWith fn.body pos) {k : Tree} {x : Tok} {rest : List Tree}
    (kids : pi.stmt.kids = k :: .leaf x :: rest) {rhs e : Tree}
    (right : (k :: .leaf x :: rest).find? (·.prod == "ordinary_let_rhs") = some rhs)
    (expr : rhs.kids.find? (·.prod == "expr") = some e) (named : name = fn.name)
    (spawn : startedCall? prm src name e = some (g, as)) :
    Launches prm sp src fn { fn := name, pos, phase := 0 } pi rd fuel e (followingWith fn.body pos) fun act =>
      some (Place.binding act (binderName x.text pos)) := by
  obtain ⟨ck, marker⟩ := started_marked spawn
  have call := SourceStarts.callOf_none (prm := prm) (src := src) marker
  have declared := start_alone (prm := prm) (src := src) (sp := sp) fn.name marker
  have object := SourceStarts.objectOf_none (prm := prm) (src := src) marker
  have plain := SourceStarts.instanceOf_unmarked (prm := prm) (src := src) (caller := name) marker
  rw [named] at spawn
  have test : testKind? pi.stmt = none := by simp [testKind?, noValue, kind]
  refine ⟨?_, .bound kind noValue (by rw [kids]; exact right) expr, fun act g as q started count on => ?_⟩
  · simp only [stmtEdges, launchEdges, early0, test, kind, form, noOutcome, kids, right, expr, declared, spawn,
      Option.getD_none, Option.any_none, Option.bind_some, Bool.false_eq_true, ↓reduceIte] <;> rfl
  · change startedCall? prm src name e = some (g, as) at started
    unfold startedCall? at started
    split at started
    · rename_i callee pairs body
      cases started
      refine ⟨_, source_finish prm { fn := name, pos, phase := 0 } callee _ _ _, ?_⟩
      simp only [stmtRow, early0, kind, form, noValue, kids, right, expr, call, body, next, on, Option.map_some,
        Nat.zero_ne_one, beq_iff_eq, ↓reduceIte] <;> rfl
    · rename_i body
      obtain ⟨⟨t, args⟩, inst, eq⟩ := Option.map_eq_some_iff.1 started
      cases eq
      obtain ⟨vals, names⟩ := count t args inst
      rw [names, vals]
      refine ⟨_, instance_finish t _ _, ?_⟩
      simp only [stmtRow, early0, kind, form, noValue, kids, right, expr, call, body, next, on, Option.map_some,
        Nat.zero_ne_one, beq_iff_eq, ↓reduceIte, object, plain, inst]
      exact start_target_row ..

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
    (free : s0.stmt.prod ∉ RootTypes.guardNames) {e : Tree} (mem : e ∈ rowExprs s0.stmt) {ck : List Tree}
    (kids : e.kids = [.node "call" ck]) (marked : hasLeaf ck "spawn" = true) :
    (∃ a y b c ck, s0.stmt = SourceStarts.letCall a y b ck c ∧ formOf s0.stmt = none ∧
      spawnBinding? s0 = some (y.text, ck) ∧ e = .node "expr" [.node "call" ck]) ∨
      (s0.stmt.prod = "expr_stmt" ∧ ∃ c rest, s0.stmt.kids = c :: rest ∧ e = .node "expr" [c]) := by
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
  {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st0 : State (R.setting src)} {inputs held : SValuation → Prop}
  {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree} {acc : List RowEvent}
  {pi : PosInfo} {pt : SourcePt} {rd : ActReads (R.setting src)} {fuel : Nat}
  {written : Tree → Tree} {gone : List String} {stmt : Tree} {nm : String → String} {as : List (String × Tree)}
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

theorem does_start (row : Evaluates R src env entryStart m prior s f st0 strand fn stmt rd fuel written)
    {judged : List (String × Tree)} (argued : Argued rd fuel nm judged ps)
    (order : judged.map Prod.snd = as.map Prod.snd)
    (inside : ∀ z ∈ judged, (∃ ak, z.2 = .node "atom" ak) ∧ (f.point.pos, written (atomExpr z.2)) ∈ typedExprs fn ∧
      RowOrigin R src f fn rd f.point.pos written (atomExpr z.2))
    (unborrowed : ∀ z ∈ judged, borrowedOutright (atomExpr z.2) = none)
    {a : ArrivalAt (R.setting src)} (along : Along R src m prior s f st0 inputs [] a held)
    (edge : OnEdge R src f st0 (argumentActs ps)) {k : List Held → Row SourcePt}
    (finish : LaunchFinish (as.map (·.1)) dest n k)
    (stood : Stood R src m s f st0 strand
      (withAtoms (R.params src) (R.source src) f.readAct rd.names fuel (as.map (·.2)) k) acc [] a) :
    Does strand.reach (LaunchEnd R src m prior s f st0 inputs as ps dest n) (R.SiteReached src)
      (withAtoms (R.params src) (R.source src) f.readAct rd.names fuel (as.map (·.2)) k) a.store acc := by
  rw [← order] at stood ⊢
  refine does_args row argued inside unborrowed along edge stood fun hs b out acc along' _ stood' stand => ?_
  rw [List.nil_append] at along' stood' stand
  rcases finish hs with ⟨why, eq, ne⟩ | ⟨entry, walk, vs, eq, owned⟩
  · rw [eq]
    exact does_outside fun owner => absurd owner ne
  · rw [eq]
    refine does_finish ⟨hs, b, out, _, _, along', rfl, stood'.valid, stand, fun z mem => ?_, rfl⟩
    obtain ⟨v, eq⟩ := ownedAll_values owned (List.mem_map_of_mem mem)
    rw [eq]
    rfl

/-! ## The edge -/

/-- The program's code has the start of an edge from where a strand stands. -/
theorem Here.started_listed (H : Here R src m prior s f strand fn s0 st0 inputs)
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src)) {e : SymEdge (R.setting src)}
    (he : e ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point) (exit : e.exit = none)
    {acts : List (Act (R.setting src))} {info : CallInfo (R.setting src)} (start : e.start = some (acts, info)) :
    (SPt.of f.point, acts, info) ∈ (R.symbolic src).starts := by
  have lives := H.lives accepts reads he exit
  have from_ : e.src = f.point := ((symEdges_fine _ _ _).2.1 e he).1
  obtain ⟨settled, sig, entry, _, _, _, _, part⟩ := RootTypes.part_placed R src accepts reads laws H.mem
  have starts : (R.symbolic src).starts = (R.source src).fns.flatMap fun f => (partOf R src f).starts := by
    change ((R.source src).fns.map (partOf R src)).flatMap (·.starts) = _
    rw [List.flatMap_map]
  have built : (buildFn (R.params src) (R.stateParams src) (R.source src) fn settled).starts =
      (liveEdges (R.params src) (R.stateParams src) (R.source src) fn).filterMap
        fun e => e.start.map (SPt.of e.src, ·) := by
    unfold buildFn
    rw [entry]
    rfl
  rw [starts]
  refine List.mem_flatMap.2 ⟨fn, H.mem, ?_⟩
  rw [part, built]
  exact List.mem_filterMap.2 ⟨e, lives, by rw [start, from_]; rfl⟩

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
    (ordinary : (R.code src).preparationNames f.point = none)
    (source : Code.rowAt (R.code src) f.point f.act = sourceRowOf (R.params src) (R.source src) posInfo f.point f.act)
    (open_ : OpenAt (R.params src) (R.stateParams src) (R.source src) fn f.point s0 pi rd fuel written gone)
    {e e' : Tree} {target : Option Arrival} {dest : ActId → Option Place}
    (launches : Launches (R.params src) (R.stateParams src) (R.source src) fn (opening f.point) pi rd fuel e' target
      dest)
    (kids : RowKids e s0.stmt) (mem : e' ∈ rowExprs pi.stmt) {callee : String}
    (spawn : startedCall? (R.params src) (R.source src) f.point.fn e' = some (callee, as))
    (goes : ∀ q, target = some q → throughCompletion fn.body f.point.pos 0 q = q ∧
      leavingRootsBy posInfo fn f.point.pos 0 q.1.1 q.1.2 [] = [] ∧
      hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src)
        (Code.rowAt (R.code src) { fn := f.point.fn, pos := q.1.1, phase := q.1.2 } f.act)
        { fn := f.point.fn, pos := q.1.1, phase := q.1.2 } f.readAct = [] ∧ q.1.2 ≠ 16)
    (free : RaceFreeRuns (R.started src entryStart received) env)
    (ex : Execution (R.started src entryStart received) env (m :: prior)) (others : OthersKeep R src env m prior)
    (expressions : ExpressionsTake R src env entryStart m prior) (writes : WritesTake R src env entryStart m prior) :
    SharingRow R src env m prior s f strand := by
  have reach := newest_reached ex
  have some_ := open_.some_ (H.listed h.accepts h.reads).1
  rw [launches.edges] at some_
  have edges := launches.edges
  unfold launchEdges at some_ edges
  cases made : startCall (R.params src) (R.stateParams src) (R.source src) fn.name rd fuel e'
      (fun n => s!"{(opening f.point).pos}.{(opening f.point).phase} {n}")
      s!"{(opening f.point).pos}.{(opening f.point).phase} {"result"}"
      s!"{(opening f.point).pos}.{(opening f.point).phase} {"call"}" with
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
      obtain ⟨stays, quiet, slots, off⟩ := goes q there
      have started := spawn
      rw [H.named] at started
      obtain ⟨ps, argued, rfl, values⟩ := start_argued made started
      rw [there, launch_edges (pt := opening f.point) stays quiet] at edges
      have only : symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point =
          [leaving f.point gone (launchEdge (opening f.point) q (argumentActs ps) info)] :=
        open_.edges _ edges fun e mem => by
          rw [List.mem_singleton.1 mem]
          exact ⟨rfl, fun _ => off⟩
      have edge_ : leaving f.point gone (launchEdge (opening f.point) q (argumentActs ps) info) ∈
          symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point := by
        rw [only]
        exact List.mem_singleton.2 rfl
      have rootless := argued.rootless
      have onEdge : OnEdge R src f st0 (argumentActs ps) := by
        obtain ⟨acts', begins, _, transfer⟩ := (H.listed h.accepts h.reads).2.1 _ edge_
        obtain ⟨more, eq⟩ := begins.1 _ (gone.map .leave) rfl rootless.plain
        obtain rfl : acts' = argumentActs ps ++ more := eq
        exact ⟨more, transfer⟩
      have formed : st0.actsFormed (argumentActs ps) = true := by
        obtain ⟨more, transfer⟩ := onEdge
        have all := H.formed _ transfer
        rw [actsFormed_append, Bool.and_eq_true] at all
        exact all.1
      obtain ⟨operands, held⟩ := start_restated h H open_ kids mem launches.starts spawn
      let judged := (R.stateParams src).judgedArgs fn.name e' as
      have inside : ∀ z ∈ judged, (∃ ak, z.2 = .node "atom" ak) ∧
          (f.point.pos, written (atomExpr z.2)) ∈ typedExprs fn ∧
          RowOrigin R src f fn rd f.point.pos written (atomExpr z.2) := by
        intro z hz
        obtain ⟨y, hy, same⟩ := judgedArgs_from hz
        rw [← same]
        exact operands y hy
      have unborrowed : ∀ z ∈ judged, borrowedOutright (atomExpr z.2) = none := by
        refine argued.unborrowed h.laws (Extend.wellFormed_iff.1 H.wellFormed) formed (fun z mem => (inside z mem).1)
          fun p mem => ?_
        obtain ⟨st1, state1, args⟩ := StartsPrecede.start_formed h.accepts
          (H.started_listed h.accepts h.reads h.laws edge_ rfl rfl)
        obtain rfl : st1 = st0 := Option.some.inj (state1.symm.trans H.state)
        have into : (p.1, p.2.2) ∈ info.values := by
          rw [values]
          exact List.mem_map.2 ⟨p, mem, rfl⟩
        obtain ⟨ty, param, refers⟩ := start_values made into
        obtain ⟨_, _, t, typed, same⟩ := argument_value args into param refers
        obtain rfl := h.laws.same_ty _ _ same
        exact ⟨_, typed, by simpa using refers⟩
      have row := H.evaluates ordinary h.laws expressions open_.reads
      have begun := H.opened h.validity source open_
      obtain ⟨orig, pos, site⟩ := open_.start_site H.stands launches.starts
      obtain ⟨k, finish, shape⟩ := launches.row f.readAct callee as q spawn
        (fun _ _ inst => CallTaken.start_operands_of_reading h.reads.instanceArguments H.fn_ pos site inst) there
      rw [open_.scope, open_.fuels] at shape
      have stood := begun.stood
      rw [shape] at stood
      have does := does_start row argued (as := as) (judgedArgs_operands _) inside unborrowed begun.along onEdge finish stood
      refine ⟨fun t events c ran _ => ?_, by rw [source, open_.row, ← H.own, shape]; exact does.2⟩
      have ran' := ran
      rw [source, open_.row, ← H.own, shape] at ran'
      obtain ⟨hs, a, out, entry, walk, along, rfl, valid, stand, owned, rfl⟩ := does.ok ran'
      constructor
      · intro rs eq
        cases eq
      intro m1 st1 g step found on
      have step := (stepBy_started (R.started src entryStart received) env m s).trans step
      have places := row.places along onEdge rootless
      have spent : Spent R src f strand gone := by
        refine ⟨fun y mem => ?_, fun y mem => ?_⟩
        · obtain ⟨x, rfl, _⟩ := held y mem
          exact binder_own _ _
        · obtain ⟨x, _, looked, what⟩ := held y mem
          rw [source, open_.row, ← H.own, shape]
          exact launch_spends H.reach_plain looked what finish
      obtain ⟨run, callers, frames⟩ := ready_running reach H.ready H.at_
      have mine : f.readAct.1 = s := by
        rw [H.own]
        exact (ExitHistory.frame_ids (h.runsAt free reach).source run.2.1
          (List.mem_of_find?_eq_some H.at_) f (by rw [frames]; exact List.mem_cons_self)).trans (ExitOthers.strand_id H.at_)
      obtain ⟨taken, ends⟩ := started_taken h free ex H.ready H.at_ along places valid mine owned ran step
      have refs := refs_last (row_logged (h.runsAt free reach) H.ready H.at_ ran)
        (references_home H others h.laws along argued.eating formed)
      rw [judgedArgs_direct (h.reads.direct _ _)] at argued
      have gives := start_gives h.laws h.accepts H.wellFormed argued along stand formed values
        (fun acts' info' given => start_only h H only rfl given) (fun mem => start_values made mem) H.at_ ran
      refine object_edge (made := argumentActs ps) (gone := gone)
        (e := leaving f.point gone (launchEdge (opening f.point) q (argumentActs ps) info)) rfl taken
        (fun _ => ends.last refs) (spent_left h H spent free reach ran ends formed places) h.validity gives H.fn_ edge_
        rfl rfl (rootless.within.opens (roots := gone) rfl) H.started (fun root mem => ?_) ?_ rfl
        (((SourcePt.reading_plain rfl).1 f.act).trans H.own.symm) (fun v _ _ => ?_) found on
      · exact nomatch rootless.plain _ mem
      · refine along_follows h.laws writes H.ready H.wellFormed H.formed H.follows along onEdge
          (fun act mem => closed_no_effect (Opening.closed_rootless rootless act mem))
          (fun act mem crossed => ?_) fun pre root post eq => nomatch rootless.plain (.leave root) (by
            have eq : argumentActs ps = pre ++ .leave root :: post := eq
            rw [eq]
            exact List.mem_append_right _ List.mem_cons_self)
        rw [rootless.within act mem] at crossed
        cases crossed
      · rw [show (opening f.point).fn = f.point.fn from rfl, slots]
        rfl

/-- A statement whose own row starts a call took its edge. -/
theorem start_goes {w : Witness R} {permits : HostPermits} (h : DescribePremises w permits src env entryStart received)
    (H : Here R src m prior s f strand fn s0 st0 inputs)
    (open_ : OpenAt (R.params src) (R.stateParams src) (R.source src) fn f.point s0 pi rd fuel written gone)
    {e e' : Tree} (kids : RowKids e s0.stmt) (mem : e' ∈ rowExprs pi.stmt) {callee : String}
    (spawn : startedCall? (R.params src) (R.source src) f.point.fn e' = some (callee, as))
    (free : RaceFreeRuns (R.started src entryStart received) env)
    (ex : Execution (R.started src entryStart received) env (m :: prior)) (others : OthersKeep R src env m prior)
    (expressions : ExpressionsTake R src env entryStart m prior) (writes : WritesTake R src env entryStart m prior) :
    SharingRow R src env m prior s f strand := by
  rcases open_.classify H with ⟨ordinary, source⟩ | prep
  case inr => exact sharing_prepares h free (newest_reached ex) H prep
  have at_ := opening_at H
  have inside : e ∈ rowExprs s0.stmt := by rw [kids.rows]; exact List.mem_singleton.2 rfl
  obtain ⟨named, other⟩ := row_named inside
  have here := (H.listed h.accepts h.reads).2.2
  obtain ⟨ck', marker⟩ := started_marked spawn
  obtain ⟨call, marked⟩ := SourceStarts.spawnCall_shape marker
  have W := row_written (root_of (stmt_derived h.reads H.mem H.stands)) inside
  obtain ⟨ck0, same, _⟩ := open_.restated kids W mem call
  have own : e.kids = [.node "call" ck0] := by rw [same.source]; rfl
  rw [same.leaf] at marked
  rcases start_shape h.reads h.accepts.contexts H.mem here H.stands named other inside own marked with
    ⟨a, y, b, k, ck, shape, form, binds, eq⟩ | ⟨kind, _⟩
  · obtain rfl : ck = ck0 := by
      simpa using eq.symm.trans same.source
    have kind : s0.stmt.prod = "let_stmt" := by rw [shape]; rfl
    have shape' := same.binding a y b k shape
    have passed : propagated? s0.stmt = none := by
      rw [shape]
      simp [propagated?, SourceStarts.letCall, Tree.prod, Tree.kids]
    have kind' : pi.stmt.prod = "let_stmt" := open_.kind.trans kind
    have launches := let_launches (sp := R.stateParams src) (name := f.point.fn) (pi := pi) (rd := rd) (fuel := fuel)
      kind' (same.kids.form kind')
      (by rw [shape']; simp [valueForm?, SourceStarts.letCall, Tree.prod, Tree.kids])
      (by rw [shape']; simp [propagated?, SourceStarts.letCall, Tree.prod, Tree.kids]) open_.next
      (k := .leaf a) (x := y)
      (rest := [.leaf b, .node "ordinary_let_rhs" [.node "expr" [.node "call" ck'], .leaf k]])
      (by rw [shape']; rfl) (rhs := .node "ordinary_let_rhs" [.node "expr" [.node "call" ck'], .leaf k])
      (by simp [Tree.prod]) (e := e') (by rw [same.call]; simp [Tree.prod, Tree.kids]) H.named spawn
    rw [← at_] at launches
    refine launch_goes h H ordinary source open_ launches kids mem spawn (fun q next => ?_) free ex others expressions writes
    refine ⟨Formed.stays H.stands (.inl next), started_quiet h.reads H.mem H.stands binds next, ?_,
      following_unjoined next⟩
    rw [H.own]
    exact plain_slots h.reads H.mem H.fn_ H.stands
      (fun zero => ⟨by rw [kind]; decide, passed, (open_.first zero).2⟩)
      (e := handleEdge f.point q [] [] none) ⟨rfl, rfl, .inl (following_came next)⟩ f.act
  · have kind' : pi.stmt.prod = "expr_stmt" := open_.kind.trans kind
    obtain ⟨c0, b, stmt, eq⟩ : ∃ c0 b, pi.stmt = .node "expr_stmt" [c0, .leaf b] ∧ e' = .node "expr" [c0] := by
      have kids' := same.kids
      generalize pi.stmt = stmt0 at kind' kids'
      cases kids' with
      | bare c0 b is => exact ⟨c0, b, rfl, is⟩
      | sets _ _ _ _ _ => exact absurd (show "set_stmt" = "expr_stmt" from kind') (by decide)
      | gives _ _ _ => exact absurd (show "give_stmt" = "expr_stmt" from kind') (by decide)
      | lets _ _ _ _ _ _ _ _ => exact absurd (show "let_stmt" = "expr_stmt" from kind') (by decide)
      | returns _ _ => exact absurd (show "return_stmt" = "expr_stmt" from kind') (by decide)
      | tests p ks among _ =>
        have is : p = "expr_stmt" := kind'
        subst is
        exact absurd among (by decide)
    subst eq
    have passed : propagated? s0.stmt = none := by
      obtain ⟨ks, eq⟩ := node_of_prod (by decide) kind
      obtain ⟨c', b, rfl⟩ := call_kids (grown_at h.reads H.mem H.stands _ _ eq)
      rw [eq]
      simp [propagated?, Tree.prod, Tree.kids]
    have launches := expr_launches (sp := R.stateParams src) (name := f.point.fn) (pi := pi) (rd := rd) (fuel := fuel)
      kind' open_.next (c := c0) (rest := [.leaf b]) (by rw [stmt]; rfl) H.named spawn
    rw [← at_] at launches
    refine launch_goes h H ordinary source open_ launches kids mem spawn (fun q next => ?_) free ex others expressions writes
    obtain ⟨t', on', rfl⟩ := Option.map_eq_some_iff.1 next
    refine ⟨SiteResume.continuation_stays H.stands on' 0, continuation_quiet t', ?_,
      continuation_unjoined (following_unjoined on')⟩
    refine continuation_slots h.reads H (by rw [kind]; decide) (fun zero => ⟨passed, (open_.first zero).2⟩)
      (following_came on') (second_row H open_ (by rw [kind]; decide) f.act fun pi' same' => ?_)
    simp only [stmtRow, early1, same', kind', ↓reduceIte]
    exact unread_edge

end Goes

end FormsProof

end Kernel
