module

public import Whitefoot.DescribeProof.Forms.Holding
public import Whitefoot.DescribeProof.Forms.Returning.ScopeActs
public import Whitefoot.DescribeProof.Forms.Returning.ExitNames

/-!
# Every edge carries the bindings due where it arrives (part L8, #2124)

`stmtEdges_kept` goes through the edges of a statement's row by its kind and the
point's phase: where each goes on, one of the lemmas of `ScopeDue.lean` says
what a binding due there asks of the edge, and `ScopeActs.lean` says that the
edge's acts give it. `symEdges_kept` adds the first row of a statement that
moves a part and the rows of a result list, and so holds of every edge of a
point.
-/

@[expose] public section


namespace Kernel.DescribeProof.Scope

open _root_.Kernel.DescribeProof.Formed
open _root_.Kernel.FormsProof (leavingScope)
open _root_.Kernel.OwedJoins

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {bound : List (String × Owned)} {f : SourceFn} {pos : SPos} {s0 : Tree} {z : String} {phase : Nat} {pt : SourcePt}

/-! ## Where the edges go on -/

theorem far {p : Nat} (h : 14 < p) : [4, 9, 12, 13, 14].contains p = false := by
  rw [← Bool.not_eq_true, List.contains_iff_mem]
  intro mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  omega

theorem open_high (h : 14 < phase) : Open f pos phase := ⟨by omega, by omega, .inl (far h)⟩

/-- What a test's edge asks to be bound is due at the point of the edge's own
row. -/
theorem test_due (reads : StateReading src prm sp bound) (hf : f ∈ src.fns)
    (stands : stmtAt f.body pos = some s0) (B : SameBinds s0 (RootTypes.rowStmt f pos s0))
    (bare : s0.stmt.stmt = s0.stmt) (high : 20 ≤ phase) (h : Tested f z pos s0 (phase - 20)) : Due (deferredTuple prm sp src f) f z pos phase := by
  rcases h with ⟨lt, h⟩ | ⟨le, mine⟩
  · refine .inl ?_
    rw [ite_eq_right (by unfold afterPartMove; omega)]
    have no : ∀ q, z ∉ own f q := h.elim (bound_apart stands) (captured_apart reads hf)
    refine ⟨?_, .inr (.inr (no pos)), fun x _ => no x⟩
    by_cases loop : s0.stmt.prod = "for_stmt"
    · obtain ⟨i, info, stmt, _, header, _⟩ := info_at stands
      unfold leavingScope
      rw [ite_eq_right (by simpa using (by omega : phase ≠ 0))]
      unfold pointScopeBy
      rw [ite_eq_left (by unfold leavePhase; omega), info]
      dsimp only
      rw [stmt, ite_eq_left (by simpa using loop), header]
      unfold scopeOfPoint
      rw [stands]
      simp only [show decide ((2 : Nat) ≥ 2) = true from rfl, Bool.and_true, loop, beq_self_eq_true, ↓reduceIte,
        List.mem_append]
      have one : (blocksOf s0).length = 1 := by
        have value : valueForm? s0.stmt = none := by simp [valueForm?, loop]
        simp [blocksOf, value, formBlocks, loop]
      have zero : phase - 20 = 0 := by omega
      rw [zero] at h
      rcases h with h | h
      · exact .inl (.inl h)
      · unfold captured at h
        rw [ite_eq_left (by simpa using loop)] at h
        exact .inl (.inr h)
    · rcases h with h | h
      · refine mem_test stands bare high loop (.inr ?_)
        unfold boundIn bindsIn at h ⊢
        rw [bare]
        exact h
      · unfold captured at h
        rw [ite_eq_right (by simpa using loop)] at h
        cases h
  · exact .inr ⟨s0, stands, .inr (.inr (.inr ⟨high, mine, by rw [B.blocks]; exact le⟩))⟩

theorem flows_or {deferred : Tree → Prop} {est : List String} {q : Option Arrival} {r : Unit → Option Arrival} {b : Prop}
    (h : Flows deferred f z pos phase est q b) (h' : Flows deferred f z pos phase est (r ()) b) :
    Flows deferred f z pos phase est (q.orElse r) b := by
  cases q with
  | none => exact h'
  | some _ => exact h

/-- A statement that evaluates no expression has one row, its own. -/
theorem bare_row (h : rowExprs s0.stmt = []) : RootTypes.rowStmt f pos s0 = s0.stmt := by
  refine RootTypes.rowStmt_none ?_
  simp [partMove?, endedOwners, h]

theorem loop_nothing (reads : StateReading src prm sp bound) (hf : f ∈ src.fns) (stands : stmtAt f.body pos = some s0)
    (is : s0.stmt.prod = "loop_stmt") {blk : SPos}
    (h : z ∈ (boundIn s0 0 blk).map (·.2) ∨ z ∈ captured s0 pos) : False := by
  have value : valueForm? s0.stmt = none := by simp [valueForm?, is]
  rcases h with h | h
  · rw [bound_none (RootTypes.stmt_derived reads hf stands)
      (RootTypes.stmt_same (RootTypes.stmt_bare_at reads hf stands)) (by rw [value]; exact is) (by decide) loop_no_arm
      (by rw [is]; decide) (by rw [is]; decide)] at h
    simp at h
  · simp [captured, is] at h

/-- Opening the states of the targets declares each of the block's
bindings, without ending any binding of the enclosing scope. -/
theorem state_bindings {rd : ActReads σ} {tag : Nat → String → String} :
    ∀ (l : List ((Tree × String × String) × Nat)) {acts : List (Act σ)}, stateBinds sp rd tag l = some acts →
      Off z acts ∧ ∀ y ∈ l.map Prod.fst, Binds y.2.2 acts
  | [], _, h => by
    rw [stateBinds] at h
    obtain rfl := Option.some.inj h
    exact ⟨off_nil, fun _ h => by cases h⟩
  | ((target, x, binder), i) :: rest, _, h => by
    rw [stateBinds] at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    dsimp only at h
    obtain ⟨more, hr, h⟩ := Option.bind_eq_some_iff.1 h
    obtain rfl := Option.some.inj h
    obtain ⟨off, binds⟩ := state_bindings rest hr
    refine ⟨off_append (off_cons nofun (off_cons nofun (off_one nofun))) off, fun y hy => ?_⟩
    rw [List.map_cons, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact Binds.left ⟨_, _, _, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
    · exact Binds.right (binds y hy)

set_option hygiene false in
/-- The close of a statement that binds nothing: each of its edges goes where a
binding due is due at the point. -/
local macro "scope_quiet" : tactic => `(tactic|
  with_reducible repeat' first
    | exact kept_nil
    | exact hStart _ _ qNext
    | exact hStart _ _ qResume
    | exact hUpdate _ _ _ _ _ _ _ _ _ (by assumption) qResume
    | refine hQuiet _ _ _ _ ?_ ?_
    | refine hCallQuiet _ _ _ _ ?_ ?_
    | refine hObject _ _ _ _ _ False ?_ off_nil False.elim
    | exact qNext
    | exact qAgain
    | exact qResume
    | exact qThird
    | exact qAlone _ _
    | exact flows_or (qDiscard _) qResume
    | exact off_nil
    | exact off_rootless (expr_rootless (by assumption))
    | exact off_rootless (target_rootless (by assumption))
    | refine off_append ?_ ?_
    | split
    | (dsimp only))

private theorem pair_of_many {xs : List Tree} (many : 2 ≤ xs.length) :
    ∃ a b rest, xs = a :: b :: rest := by
  rcases xs with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · simp at many
  · simp at many
  · exact ⟨a, b, rest, rfl⟩

set_option maxHeartbeats 2000000 in
/-- Past evaluation, a result list uses the slots of the original
statement. Its cleanup and collection do not read the rewritten operands. -/
private theorem collected_edges {s t : Tree} (hs : s.prod = "return_stmt") (ht : t.prod = "return_stmt")
    (ms : 2 ≤ (s.kids.filter (·.prod == "expr")).length)
    (mt : 2 ≤ (t.kids.filter (·.prod == "expr")).length)
    (later : pt.phase ≠ 0) (early : ¬ 20 ≤ pt.phase) (rd : ActReads σ) (fuel : Nat) :
    stmtEdges prm sp src f pt s rd fuel = stmtEdges prm sp src f pt t rd fuel := by
  obtain ⟨a, b, xs, left⟩ := pair_of_many ms
  obtain ⟨c, d, ys, right⟩ := pair_of_many mt
  have selfS := RootTypes.stmt_same (s := s) (by rw [hs]; decide)
  have selfT := RootTypes.stmt_same (s := t) (by rw [ht]; decide)
  have via : leavesVia prm f s pt (takenAt prm src f.name f.body s pt.pos pt.phase) =
      leavesVia prm f t pt (takenAt prm src f.name f.body t pt.pos pt.phase) := by
    simp [leavesVia, returnScope, bindsAfter, selfS, selfT, takenAt, takenNames, rowExprs, hs, ht, left, right]
  have scope : returnScope posInfo f s pt.pos pt.phase [] = returnScope posInfo f t pt.pos pt.phase [] := by
    simp [returnScope, bindsAfter, selfS, selfT, hs, ht]
  have siteS : spawnBinding? s = none := by simp [spawnBinding?, selfS, hs]
  have siteT : spawnBinding? t = none := by simp [spawnBinding?, selfT, ht]
  have kindS : testKind? s = none := by simp [testKind?, valueForm?, hs]
  have kindT : testKind? t = none := by simp [testKind?, valueForm?, ht]
  have small : ¬ leavePhase 0 ≤ pt.phase := early
  unfold stmtEdges
  -- Keep the local definitions shared while simplifying the dispatch.
  simp -zeta only [ite_eq_right small, via, scope, siteS, siteT, kindS, kindT, Option.getD_none, hs, ht, left, right,
    beq_self_eq_true, ↓reduceIte]
  extract_lets
  generalize eq : pt.phase = ph
  -- Only the positive phases below the first list continuation remain.
  cases ph with
  | zero => exact absurd eq later
  | succ ph =>
    iterate 19 (cases ph; rfl; rename_i ph)
    omega

section Function

variable (reads : StateReading src prm sp bound) (hf : f ∈ src.fns) (real : z ∈ bindingRoots f)
  {ty : SourceTyping} (accepts : sourceRejections prm src ty = [])
include reads hf real accepts

set_option maxHeartbeats 8000000 in
/-- The edges of a statement's row carry the bindings that are due where they
arrive. -/
theorem stmtEdges_kept (stands : stmtAt f.body pt.pos = some s0) (rd : ActReads σ) (fuel : Nat) :
    Kept (deferredTuple prm sp src f) f z (stmtEdges prm sp src f pt (RootTypes.rowStmt f pt.pos s0) rd fuel) := by
  let deferred := deferredTuple prm sp src f
  have B := row_binds reads hf stands
  have bare : s0.stmt.stmt = s0.stmt := RootTypes.stmt_same (RootTypes.stmt_bare_at reads hf stands)
  have aAgain : pt.phase = 0 → Flows deferred f z pt.pos pt.phase [] (some ((pt.pos, 1), []))
      (Taken deferred f z pt.pos s0 (RootTypes.rowStmt f pt.pos s0) 1 ∨ Given f z pt.pos (RootTypes.rowStmt f pt.pos s0) 1) :=
    flow_again reads hf stands
  have aResume : pt.phase = 0 → ∀ (q : Option Arrival) (b : Prop), Flows deferred f z pt.pos pt.phase [] q b →
      Flows deferred f z pt.pos pt.phase [] (q.map (stmtContinuation posInfo f pt.pos))
        (b ∨ Taken deferred f z pt.pos s0 (RootTypes.rowStmt f pt.pos s0) 1 ∨
          Given f z pt.pos (RootTypes.rowStmt f pt.pos s0) 1) :=
    fun zero _ _ next => flow_resume reads hf stands zero next
  have aTaken : Taken deferred f z pt.pos s0 (RootTypes.rowStmt f pt.pos s0) pt.phase → Due deferred f z pt.pos pt.phase :=
    fun h => .inr ⟨s0, stands, .inl h⟩
  have aGiven : Given f z pt.pos (RootTypes.rowStmt f pt.pos s0) pt.phase → Due deferred f z pt.pos pt.phase :=
    fun h => .inr ⟨s0, stands, .inr (.inl h)⟩
  have aPast : leavePhase 0 ≤ pt.phase → Flows deferred f z pt.pos pt.phase [] (testEdge f.body pt.pos
      (RootTypes.rowStmt f pt.pos s0) (followingWith f.body pt.pos) (pt.phase - leavePhase 0)) (Due deferred f z pt.pos pt.phase) := by
    intro high
    have high : 20 ≤ pt.phase := high
    exact (flow_test reads hf stands (open_high (by omega)) B).more fun h => test_due reads hf stands B bare high h
  have aJump : ∀ d, (RootTypes.rowStmt f pt.pos s0).prod = d →
      d = "give_stmt" ∨ d = "break_stmt" ∨ d = "continue_stmt" → (pt.phase = 0 ∨ pt.phase = 1 ∨ pt.phase = 13) →
      Flows deferred f z pt.pos pt.phase [] (jump f pt.pos (RootTypes.rowStmt f pt.pos s0))
        ((RootTypes.rowStmt f pt.pos s0).prod = "give_stmt" ∧
          ∃ q x, enclosingInit f.body pt.pos = some (q, x) ∧ z ∈ own f q) := by
    intro d is kind at_
    refine flow_jump reads hf stands rfl (by rw [← B.prod, is]; exact kind) (fun jumps => ?_) at_
    have none_ : rowExprs s0.stmt = [] := by
      rw [B.prod] at jumps
      rcases jumps with e | e <;> simp [rowExprs, e]
    rw [bare_row none_]
  have aName : (RootTypes.rowStmt f pt.pos s0).prod = "let_stmt" → ∀ (r a : Tree) (x : Tok) (rest : List Tree),
      r ∈ (RootTypes.rowStmt f pt.pos s0).kids → r.prod ∈ letRights →
      (RootTypes.rowStmt f pt.pos s0).kids = a :: .leaf x :: rest →
      bindsAfter (RootTypes.rowStmt f pt.pos s0) = [x.text] :=
    fun is _ _ _ _ mem right kids => let_name reads hf stands is mem right kids
  have aSpawn : ∀ x ck, spawnBinding? (RootTypes.rowStmt f pt.pos s0) = some (x, ck) →
      bindsAfter (RootTypes.rowStmt f pt.pos s0) = [x] ∧ ∃ ck0, spawnBinding? s0 = some (x, ck0) :=
    fun _ _ h => ⟨spawn_name reads hf stands h, row_spawn accepts hf stands B h⟩
  have aStart : (RootTypes.rowStmt f pt.pos s0).prod = "let_stmt" → ∀ (rhs e : Tree) (x : String × List (String × Tree)),
      (RootTypes.rowStmt f pt.pos s0).kids.find? (·.prod == "ordinary_let_rhs") = some rhs →
      rhs.kids.find? (·.prod == "expr") = some e → startedCall? prm src f.name e = some x → spawnBinding? s0 ≠ none :=
    fun is _ _ _ right expr call => started_binds hf stands accepts is right expr call
  have aField : (RootTypes.rowStmt f pt.pos s0).prod = "let_stmt" → ∀ k,
      formOf (RootTypes.rowStmt f pt.pos s0) = some (k, "destructure") → ∀ b ∈ bindsAfter (RootTypes.rowStmt f pt.pos s0),
      ∃ fld, (fld, b) ∈ (((RootTypes.rowStmt f pt.pos s0).kids.filter (·.prod == "fieldbind_list")).flatMap
        Tree.kids).filterMap fun fb => match fb.kids with
          | [.leaf fld, _, .leaf b] => some (fld.text, b.text)
          | _ => none :=
    fun is _ form _ mem => destructure_field reads hf stands is form mem
  have aIf := if_row (z := z) reads hf stands
  have aMatch := match_row reads hf stands
  generalize RootTypes.rowStmt f pt.pos s0 = s at B aAgain aResume aTaken aGiven aPast aJump aName aSpawn aStart aField aIf aMatch ⊢
  have mine : z ∈ own f pt.pos → ∃ x ∈ bindsAfter s, z = binderName x pt.pos := own_row B stands
  have noLet : s.prod ≠ "let_stmt" → z ∉ own f pt.pos := fun no mem => by
    rw [own_none stands (by rw [← B.prod]; exact no)] at mem
    cases mem
  have opened : ∀ p, pt.phase = p → (p != 5 && p != 6 && ![4, 9, 12, 13, 14].contains p) = true →
      Open f pt.pos pt.phase := fun p at_ lit => by
    rw [at_]
    exact open_lit lit
  unfold stmtEdges
  extract_lets nm nm0 next resume edge again expr? callEdgeWith callEdge taken onEdge branches
    armPattern armSteps held armEdges returned outcome outcomeArms succeeded resultTy failure failed
    exitValue ending returning returningCall objectEdge startEdge names list listed b site discarding alone
    form i moved fields apart values tag targets binders guard
  -- The edges, by where they go on and what their acts make.
  have hEdge : ∀ (k : Nat) q acts owns (b : Prop), Flows deferred f z pt.pos pt.phase [] q b → Off z acts →
      (b → Due deferred f z pt.pos pt.phase ∨ Binds z acts) → Kept deferred f z (edge k q acts none owns) :=
    fun _ _ _ _ _ h off hb => kept_mk h off (fun _ h => by cases h) fun x => (hb x).imp_right .inl
  have hQuiet : ∀ (k : Nat) q acts owns, Flows deferred f z pt.pos pt.phase [] q False → Off z acts →
      Kept deferred f z (edge k q acts none owns) := fun _ _ _ _ h off => hEdge _ _ _ _ False h off False.elim
  have hUpdate : ∀ (k : Nat) q dc u place acts info put owns,
      updateActs rd fuel dc u place nm (nm0 "result") (nm0 "call") (nm "written") = some (acts, info, put) →
      Flows deferred f z pt.pos pt.phase [] q False → Kept deferred f z (edge k q acts (some { info, after := [put] }) owns) := by
    intro k q dc u place acts info put owns made h
    obtain ⟨quiet, still⟩ := RootTypes.update_rootless made
    refine kept_mk h (off_rootless quiet) (fun c e => ?_) False.elim
    cases e
    exact off_rootless (rootless_one still)
  have hJoin : ∀ (k : Nat) q info after owns (b : Prop), Flows deferred f z pt.pos pt.phase [] q b → Off z after →
      (b → Binds z after) → Kept deferred f z (edge k q [] (some { info, after }) owns) := by
    intro k q info after owns b h off hb
    refine kept_mk h off_nil (fun c e => ?_) fun x => .inr (.inr ⟨_, rfl, hb x⟩)
    cases e
    exact off
  have hWith : ∀ est (k : Nat) q dc after (b : Prop), Flows deferred f z pt.pos pt.phase est q b → Off z after →
      (b → Binds z after) → Kept deferred f z (callEdgeWith est k q dc after) := by
    intro est k q dc after b h off hb
    simp only [callEdgeWith]
    split
    · next made =>
      refine kept_mk h (off_rootless (Opening.call_rootless made)) (fun c e => ?_) fun x => .inr (.inr ⟨_, rfl, hb x⟩)
      cases e
      exact off
    · exact kept_nil
  have hCall : ∀ (k : Nat) q dc after (b : Prop), Flows deferred f z pt.pos pt.phase [] q b → Off z after →
      (b → Binds z after) → Kept deferred f z (callEdge k q dc after) :=
    fun k q dc after b h off hb => hWith [] k q dc after b h off hb
  have hCallQuiet : ∀ (k : Nat) q dc after, Flows deferred f z pt.pos pt.phase [] q False → Off z after →
      Kept deferred f z (callEdge k q dc after) := fun _ _ _ _ h off => hCall _ _ _ _ False h off False.elim
  have hObject : ∀ q e name holder after (b : Prop), Flows deferred f z pt.pos pt.phase [] q b → Off z after →
      (b → Binds z after) → Kept deferred f z (objectEdge q e name holder after) := by
    intro q e name holder after b h off hb
    simp only [objectEdge]
    split
    · split
      · next made _ =>
        refine kept_map (fun _ => ⟨rfl, rfl, rfl, rfl⟩) (hEdge _ _ _ _ b h ?_ fun x => .inr (hb x).right)
        exact off_append (off_append (off_rootless (atom_rootless made)) (off_one nofun)) off
      · exact kept_nil
    · exact kept_nil
  have hStart : ∀ q e, Flows deferred f z pt.pos pt.phase [] q False → Kept deferred f z (startEdge q e) := by
    intro q e h
    simp only [startEdge]
    split
    · next made =>
      exact kept_map (fun _ => ⟨rfl, rfl, rfl, rfl⟩)
        (hQuiet _ _ _ _ h (off_rootless (Opening.start_rootless made)))
    · exact kept_nil
  -- The edges of a test.
  have hOn : s0.stmt.prod ≠ "for_stmt" → s0.stmt.prod ≠ "atomic_stmt" → Open f pt.pos pt.phase → ∀ est (k : Nat),
      (z ∈ own f pt.pos → k < (blocksOf s0).length) → Flows deferred f z pt.pos pt.phase est (onEdge est k)
        (z ∈ (boundIn s0 k (pt.pos ++ [k])).map (·.2)) := by
    intro plain still o est k full
    simp only [onEdge]
    exact flow_target reads hf stands o B plain still full
  have hBranches : (testKind? s).getD s.prod = "if_stmt" → Open f pt.pos pt.phase → ∀ acts c, Off z acts →
      Kept deferred f z (branches acts c) := by
    intro kind o acts c off
    obtain ⟨plain, still, none_, full⟩ := aIf kind
    have on := fun (k : Nat) (lt : k < 2) => (hOn plain still o [] k fun mem => by
      have := full mem
      omega).more (c := False) fun mem => by
        rw [none_] at mem
        simp at mem
    exact kept_append (hQuiet _ _ _ _ (on 0 (by omega)) (off_append off (off_one nofun)))
      (hQuiet _ _ _ _ (on 1 (by omega)) (off_append off (off_one nofun)))
  have hSteps : (testKind? s).getD s.prod = "match_stmt" → ∀ after v m, Off z after → HoldsOff z m → ∀ steps est k,
      ((steps, est), k) ∈ (armSteps after v m).zipIdx →
      Off z steps ∧ (z ∈ own f pt.pos → k < (blocksOf s0).length) ∧
        (z ∈ (boundIn s0 k (pt.pos ++ [k])).map (·.2) → Binds z steps) := by
    intro kind after v m off holds steps est k mem
    obtain ⟨plain, still, expr, count, words⟩ := aMatch kind
    obtain ⟨lt, offs, all⟩ := arm_acts (z := z) (pos := pt.pos) (v := v)
      (pattern := armPattern) (A := fun k => nm s!"arm {k}")
      (N := fun k tag => nm s!"arm {k} {tag}") B.self (by rw [B.prod]; exact plain) (by rw [B.prod]; exact still)
      words off holds mem
    refine ⟨offs, fun _ => by rw [← count]; exact lt, fun inside => ?_⟩
    obtain ⟨x, hx, rfl⟩ := inner_row B expr inside
    exact all x hx
  have hArms : (testKind? s).getD s.prod = "match_stmt" → Open f pt.pos pt.phase → ∀ acts after v m, Off z acts →
      Off z after → HoldsOff z m → Kept deferred f z (armEdges acts after v m) := by
    intro kind o acts after v m off off' holds
    obtain ⟨plain, still, _⟩ := aMatch kind
    simp only [armEdges]
    refine kept_flat fun ⟨⟨steps, est⟩, k⟩ hx => ?_
    obtain ⟨offs, full, all⟩ := hSteps kind after v m off' holds steps est k hx
    exact kept_mk (hOn plain still o est k full) (off_append off offs) (fun _ h => by cases h)
      fun mem => .inr (.inl (all mem).right)
  -- The edges of a return and of a propagation's failure.
  have hReturned : ∀ x ∈ returned, ∃ p, x.1 = ((pt.pos, p), []) ∧
      leavesVia prm f s pt (takenAt prm src f.name f.body s pt.pos pt.phase) = some p ∧ Off z x.2 := by
    intro x hx
    simp only [returned, List.mem_map, Option.mem_toList] at hx
    obtain ⟨p, via, rfl⟩ := hx
    refine ⟨p, rfl, via, ?_⟩
    dsimp only
    split
    · exact off_pairs fun _ _ => nofun
    · exact off_nil
  have hEnding : ∀ (k : Nat) acts call, Off z acts → (∀ c, call = some c → Off z c.after) →
      Kept deferred f z (ending k acts call) := by
    intro k acts call off offCall e he
    simp only [ending, List.mem_map] at he
    obtain ⟨x, _, rfl⟩ := he
    exact fun due => ⟨fun mem => off _ mem rfl, fun c h mem => offCall c h _ mem rfl, .inl due⟩
  have hReturning : (∀ p, leavesVia prm f s pt (takenAt prm src f.name f.body s pt.pos pt.phase) = some p →
      Flows deferred f z pt.pos pt.phase [] (some ((pt.pos, p), [])) False) → ∀ (k : Nat) acts, Off z acts →
      Kept deferred f z (returning k acts) := by
    intro out k acts off
    simp only [returning]
    split
    · exact hEnding _ _ _ off fun _ h => by cases h
    · refine kept_flat fun ⟨q, rest⟩ hx => ?_
      obtain ⟨p, to, via, quiet⟩ := hReturned _ hx
      have to : q = ((pt.pos, p), []) := to
      subst to
      exact hQuiet _ _ _ _ (out p via) (off_append off quiet)
  have hReturningCall : (∀ p, leavesVia prm f s pt (takenAt prm src f.name f.body s pt.pos pt.phase) = some p →
      Flows deferred f z pt.pos pt.phase [] (some ((pt.pos, p), [])) False) → ∀ (k : Nat) dc after, Off z after →
      Kept deferred f z (returningCall k dc after) := by
    intro out k dc after off
    simp only [returningCall]
    split
    · split
      · next made =>
        refine hEnding _ _ _ (off_rootless (Opening.call_rootless made)) fun c h => ?_
        cases h
        exact off
      · exact kept_nil
    · refine kept_flat fun ⟨q, rest⟩ hx => ?_
      obtain ⟨p, to, via, quiet⟩ := hReturned _ hx
      have to : q = ((pt.pos, p), []) := to
      subst to
      exact hCallQuiet _ _ _ _ (out p via) (off_append off quiet)
  have outKind : s.prod = "return_stmt" ∨ s.prod = "let_stmt" → Open f pt.pos pt.phase ∨ pt.phase = 13 → ∀ p,
      leavesVia prm f s pt (takenAt prm src f.name f.body s pt.pos pt.phase) = some p →
      Flows deferred f z pt.pos pt.phase [] (some ((pt.pos, p), [])) False := by
    intro kind o p via
    rw [B.prod] at kind
    refine flow_end reads hf stands kind ?_ (o.imp_right fun e => ⟨by rw [e]; decide, .inr (.inl e)⟩)
    rcases leavesVia_cases via with e | e | e | e | e <;> rw [e] <;> decide
  have outLate : pt.phase = 9 ∨ pt.phase = 14 → ∀ p,
      leavesVia prm f s pt (takenAt prm src f.name f.body s pt.pos pt.phase) = some p →
      Flows deferred f z pt.pos pt.phase [] (some ((pt.pos, p), [])) False :=
    fun at_ _ via => flow_late stands at_ (via_late at_ via)
  -- The acts of a propagation and of a result list.
  have hSucceeded : ∀ v, Off z (succeeded v) ∧ (z ∈ own f pt.pos → Binds z (succeeded v)) := by
    intro v
    simp only [succeeded]
    refine ⟨off_flat fun x _ => off_cons nofun (off_cons nofun (off_cons nofun (off_cons nofun
      (off_one (off_machine reads hf real (by decide) _))))), fun mem => ?_⟩
    obtain ⟨x, hx, rfl⟩ := mine mem
    exact ⟨x, _, _, List.mem_flatMap.2 ⟨x, hx, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self))⟩⟩
  have hFailed : ∀ v, Off z (failed v) := by
    intro v
    simp only [failed]
    refine off_cons nofun ?_
    cases failure with
    | none => exact off_nil
    | some pair =>
      obtain ⟨ty, k⟩ := pair
      exact off_cons nofun (off_cons nofun (off_cons (off_machine reads hf real (by decide) _) (off_one nofun)))
  have hListed : ∀ acts, listed = some acts → Off z acts ∧ (z ∈ own f pt.pos → Binds z acts) := by
    intro acts made
    simp only [listed] at made
    obtain ⟨c, _, made⟩ := Option.bind_eq_some_iff.1 made
    obtain ⟨results, _, made⟩ := Option.bind_eq_some_iff.1 made
    obtain ⟨len, made⟩ := RootTypes.guarded made
    cases made
    refine ⟨off_append (off_cons nofun (off_flat fun ⟨r, x⟩ _ => off_cons nofun (off_one nofun)))
      (off_one (off_machine reads hf real (by decide) _)), fun mem => ?_⟩
    obtain ⟨x, hx, rfl⟩ := mine mem
    obtain ⟨r, hr⟩ := zip_image (l := results) (eq_of_beq len) hx
    exact ⟨x, _, _, List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_flatMap.2
      ⟨(r, x), hr, List.mem_cons_of_mem _ List.mem_cons_self⟩))⟩
  have hSite : ∀ x ck chain key ss, site = some (x, ck, chain, key, ss) → spawnBinding? s = some (x, ck) ∧
      blockAt f.body pt.pos.dropLast = some ss ∧ chain = joinsAt f.body pt.pos.dropLast ss key ∧
      key = siteKey ss (joinSiteOf f.body pt.pos.dropLast ss (pt.pos.getLast?.getD 0) x) := by
    intro x ck chain key ss found
    simp only [site] at found
    split at found
    · next e e' =>
      cases found
      exact ⟨e, e', rfl, rfl⟩
    · cases found
  have hApart : s.prod = "let_stmt" → pt.phase = 0 → ∀ es, apart = some es → Kept deferred f z es := by
    intro is at_ es h
    simp only [apart] at h
    split at h
    · next pl form found =>
      cases h
      split
      · next acts q made =>
        split
        · next value bs es hv hbs hes =>
          have each : ∀ y ∈ bs, y.1 ≠ .leave z ∧ y.2 ≠ .leave z := by
            refine gives_mapM (P := fun y : Act σ × Act σ => y.1 ≠ .leave z ∧ y.2 ≠ .leave z) _
              (fun ⟨_, _⟩ _ => ?_) bs hbs
            try dsimp only
            split
            · exact gives_some ⟨nofun, nofun⟩
            · exact gives_some ⟨nofun, nofun⟩
            · exact gives_none
          refine hEdge _ _ _ _ _ (flow_next reads hf stands (opened 0 at_ (by decide)))
            (off_append (off_append (off_append (off_rootless (place_rootless made))
              (off_cons (off_rootless (rootless_one (reading_rootless _ _ _ hv)) _ List.mem_cons_self)
                (off_pairs fun y hy => (each y hy).1))) ?_) (off_pairs fun y hy => (each y hy).2)) fun h => ?_
          · split at hes
            · cases hes
              exact off_nil
            · split at hes
              · split at hes
                · cases hes
                  exact off_one nofun
                · cases hes
              · cases hes
          · obtain ⟨x, hx, rfl⟩ := mine h.1
            obtain ⟨fld, there⟩ := aField is _ form x hx
            obtain ⟨y, hy, made'⟩ := mapM_image hbs there
            dsimp only at made'
            have shape : ∃ v ver, y.2 = .declare x (binderName x pt.pos) v ver := by
              split at made'
              · cases made'
                exact ⟨_, _, rfl⟩
              · cases made'
                exact ⟨_, _, rfl⟩
              · cases made'
            obtain ⟨v, ver, eq⟩ := shape
            exact .inr (Binds.right ⟨x, v, ver, List.mem_map.2 ⟨y, hy, eq⟩⟩)
        · exact kept_nil
      · exact kept_nil
    · cases h
  have hDiscarding : Flows deferred f z pt.pos pt.phase [] (some ((pt.pos, 3), [])) False → ∀ c,
      Flows deferred f z pt.pos pt.phase [] (discarding c) False := by
    intro third c
    simp only [discarding]
    intro a h
    obtain ⟨⟨g, as⟩, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.1 h
    exact third a (congrArg some h)
  -- Where a statement goes on that binds nothing after it.
  have goNext : s.prod ≠ "let_stmt" → Open f pt.pos pt.phase → Flows deferred f z pt.pos pt.phase [] next False :=
    fun no o => (flow_next reads hf stands o).more fun h => noLet no h.1
  have goPlain : s.prod = "return_stmt" ∨ s.prod = "expr_stmt" ∨ s.prod = "set_stmt" → Open f pt.pos pt.phase →
      ∀ p, (p != 5 && p != 6 && ![4, 9, 12, 13, 14].contains p) = true → p ≠ 11 →
      Flows deferred f z pt.pos pt.phase [] (some ((pt.pos, p), [])) False := by
    intro kind o p lit part
    rw [B.prod] at kind
    refine flow_plain reads hf stands o kind part (open_lit lit) ?_
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at lit
    exact lit.2
  have goResume : s.prod = "return_stmt" ∨ s.prod = "expr_stmt" ∨ s.prod = "set_stmt" → Open f pt.pos pt.phase →
      Flows deferred f z pt.pos pt.phase [] resume False := by
    intro kind o a h
    obtain ⟨t, eq, rfl⟩ := Option.map_eq_some_iff.1 h
    unfold stmtContinuation
    split
    · exact goNext (by rcases kind with e | e | e <;> rw [e] <;> decide) o t eq
    · exact goPlain kind o 1 (by decide) (by decide) _ rfl
  have hCounted : pt.phase = 2 → s0.stmt.prod = "for_stmt" → ∀ k,
      Flows deferred f z pt.pos pt.phase [] (onEdge [] k) False := by
    intro at_ is k
    simp only [onEdge]
    exact flow_counted reads hf stands at_ B is
  have hBreak : s.prod = "break_stmt" → (pt.phase = 0 ∨ pt.phase = 1 ∨ pt.phase = 13) →
      Kept deferred f z (match enclosingLoop f.body pt.pos (labelOf s.kids) with
        | some q => edge 0 (followingWith f.body q) [] none []
        | none => []) := by
    intro is at_
    have flows := (aJump _ is (.inr (.inl rfl)) at_).more (c := False) fun h => absurd (is.symm.trans h.1) (by decide)
    unfold jump at flows
    rw [ite_eq_right (by rw [is]; decide), ite_eq_left is] at flows
    split
    · next q found =>
      rw [found] at flows
      exact hQuiet _ _ _ _ flows off_nil
    · exact kept_nil
  have hContinue : s.prod = "continue_stmt" → (pt.phase = 0 ∨ pt.phase = 1 ∨ pt.phase = 13) →
      Kept deferred f z (match enclosingLoop f.body pt.pos (labelOf s.kids) with
        | some q =>
          if (stmtAt f.body q).map (·.stmt.prod) == some "for_stmt" then edge 0 (some ((q, 3), [])) [] none []
          else edge 0 (enterWith f.body q 0) [] none []
        | none => []) := by
    intro is at_
    have flows := (aJump _ is (.inr (.inr rfl)) at_).more (c := False) fun h => absurd (is.symm.trans h.1) (by decide)
    unfold jump at flows
    rw [ite_eq_right (by rw [is]; decide), ite_eq_right (by rw [is]; decide), ite_eq_left is] at flows
    split
    · next q found =>
      rw [found, Option.bind_some] at flows
      split
      · next counted =>
        rw [ite_eq_left counted] at flows
        exact hQuiet _ _ _ _ flows off_nil
      · next plain =>
        rw [ite_eq_right plain] at flows
        exact hQuiet _ _ _ _ flows off_nil
    · exact kept_nil
  -- Where a call's result comes to, no statement of another kind binds one.
  have waits : (testKind? s).getD s.prod ≠ "let_stmt" → (testKind? s).getD s.prod ≠ "give_stmt" →
      Taken deferred f z pt.pos s0 s 1 ∨ Given f z pt.pos s 1 → False := by
    rintro noLet_ noGive (⟨_, _, is, none_, _⟩ | ⟨_, is, _⟩)
    · exact noLet_ (let_kind is none_)
    · exact noGive (kind_of is (by decide))
  clear_value edge callEdgeWith callEdge onEdge branches armSteps armEdges ending returning returningCall objectEdge
    startEdge apart site listed discarding succeeded failed returned
  by_cases leaving : leavePhase 0 ≤ pt.phase
  · rw [ite_eq_left leaving]
    exact hEdge _ _ _ _ _ (aPast leaving) off_nil .inl
  rw [ite_eq_right leaving]
  clear leaving
  generalize dispatched : (testKind? s).getD s.prod = d
  generalize at_ : pt.phase = phase
  split
  -- A release that ends the activation.
  · exact hEnding _ _ _ off_nil fun _ h => by cases h
  -- The join of a call that ran beside the statements before it.
  · split
    · next x ck chain key ss =>
      obtain ⟨spawned, block, rfl, rfl⟩ := hSite _ _ _ _ _ rfl
      obtain ⟨name, ck0, start⟩ := aSpawn x ck spawned
      dsimp only
      split
      · refine hJoin _ _ _ _ _ (z ∈ own f pt.pos) ?_ (off_one nofun) fun mem => ?_
        · rw [at_]
          exact flow_join stands start block
        · obtain ⟨y, hy, rfl⟩ := mine mem
          rw [name] at hy
          rw [List.mem_singleton.1 hy]
          exact binds_one
      · exact kept_nil
    · exact kept_nil
  · split
    · next x ck chain key ss =>
      obtain ⟨spawned, block, rfl, rfl⟩ := hSite _ _ _ _ _ rfl
      obtain ⟨_, ck0, start⟩ := aSpawn x ck spawned
      refine hQuiet _ _ _ _ ?_ off_nil
      rw [at_]
      exact flow_joined reads hf stands start block
    · exact kept_nil
  -- The activation's calls are joined.
  · exact hReturning (outLate (.inl at_)) _ _ off_nil
  · exact hReturning (outLate (.inr at_)) _ _ off_nil
  · exact hReturning (outKind (.inl (RootTypes.kind_plain dispatched (by decide) (by decide))) (.inr at_)) _ _ off_nil
  · exact hReturning (outKind (.inr (RootTypes.kind_plain dispatched (by decide) (by decide))) (.inr at_)) _ _ off_nil
  -- The end of an atomic statement, on a leaving edge and at its block's end.
  · split
    · refine hQuiet _ _ _ _ ?_ (off_pairs fun _ _ => off_referent reads hf real _)
      rw [at_]
      exact flow_ended stands
    · exact kept_nil
  · split
    · exact hQuiet _ _ _ _ (flow_header stands (.inr (.inr (.inl at_))) (.inr (.inr (.inr rfl))))
        (off_pairs fun _ _ => off_referent reads hf real _)
    · exact kept_nil
  · exact hQuiet _ _ _ _ (goNext (by rw [RootTypes.kind_plain dispatched (by decide) (by decide)]; decide)
      (opened 8 at_ (by decide))) off_nil
  -- A binding.
  · have is := RootTypes.kind_plain dispatched (by decide) (by decide)
    have o := opened 0 at_ (by decide)
    have onNext : Flows deferred f z pt.pos pt.phase [] next (z ∈ own f pt.pos) :=
      (flow_next reads hf stands o).more fun h => h.1
    have onAgain : Flows deferred f z pt.pos pt.phase [] again (z ∈ own f pt.pos ∧ propagated? s = none) :=
      (aAgain at_).more fun h => by
        rcases h with h | h
        · exact ⟨h.2.1, h.2.2.2.2.1⟩
        · exact absurd (is.symm.trans h.2.1) (by decide)
    have onResume : Flows deferred f z pt.pos pt.phase [] resume (z ∈ own f pt.pos) :=
      (aResume at_ _ _ onNext).more fun h => by
        rcases h with h | h | h
        · exact h
        · exact h.2.1
        · exact absurd (is.symm.trans h.2.1) (by decide)
    have out := outKind (.inr is) (.inl o)
    split
    · next es => exact hApart is at_ es rfl
    · split
      · split
        · split
          · next made =>
            obtain ⟨off, binds⟩ := hListed _ (by first | rfl | assumption)
            exact hCall _ _ _ _ _ onResume off binds
          · refine hCallQuiet _ _ _ _ ((aAgain at_).more ?_) off_nil
            rintro (taken | given)
            · exact taken.2.2.2.2.2.2 ⟨by assumption, _, by assumption, _, by assumption⟩
            · exact absurd (is.symm.trans given.2.1) (by decide)
          · exact kept_nil
        · exact kept_nil
      · split
        · next e he =>
          split
          · split
            · exact hCall _ _ _ _ _ onAgain off_nil fun h => by
                rw [he] at h
                exact absurd h.2 (by simp)
            · exact kept_append (hCall _ _ _ _ _ onNext (hSucceeded _).1 (hSucceeded _).2)
                (hReturningCall out _ _ _ (hFailed _))
          · split
            · next made =>
              have quiet : Off z _ := off_rootless (expr_rootless made)
              exact kept_append (hEdge _ _ _ _ _ onNext (off_append quiet (hSucceeded _).1)
                fun h => .inr ((hSucceeded _).2 h).right) (hReturning out _ _ (off_append quiet (hFailed _)))
            · exact kept_nil
        · split
          · next k x rest e kids found =>
            obtain ⟨rhs, right, expr⟩ := Option.bind_eq_some_iff.1 found
            have name := aName is rhs k x rest (List.mem_of_find?_eq_some right)
              (by rw [RootTypes.found_prod right]; decide) kids
            have root : z ∈ own f pt.pos → z = binderName x.text pt.pos := fun mem => by
              obtain ⟨y, hy, eq⟩ := mine mem
              rw [name] at hy
              rw [eq, List.mem_singleton.1 hy]
            have binds : ∀ v ver, z ∈ own f pt.pos →
                Binds z ([.declare x.text (binderName x.text pt.pos) v ver] : List (Act σ)) := fun v ver mem => by
              rw [root mem]
              exact binds_one
            dsimp only
            split
            · refine hCall _ _ _ _ (z ∈ own f pt.pos) ?_ (off_one nofun) (binds _ _)
              split
              · exact onResume
              · exact onNext
            · have started : ∃ y, startedCall? prm src f.name e = some y := ⟨_, by assumption⟩
              obtain ⟨y, started⟩ := started
              exact hStart _ _ ((flow_next reads hf stands o).more fun h => aStart is rhs e y right expr started h.2)
            · exact hObject _ _ _ _ _ _ onResume (off_one nofun) (binds _ _)
            · split
              · next made =>
                exact hEdge _ _ _ _ _ onNext (off_append (off_rootless (expr_rootless made)) (off_one nofun))
                  fun h => .inr (binds _ _ h).right
              · exact kept_nil
          · exact kept_nil
  -- A binding once its call has returned.
  · have is := RootTypes.kind_plain dispatched (by decide) (by decide)
    have o := opened 1 at_ (by decide)
    have onNext := flow_next (deferred := deferred) (z := z) (est := []) reads hf stands o
    split
    · exact kept_append (hEdge _ _ _ _ _ onNext (hSucceeded _).1 fun h => .inr ((hSucceeded _).2 h.1))
        (hReturning (outKind (.inr is) (.inl o)) _ _ (hFailed _))
    · next none_ =>
      have bound : ¬ deferredTuple prm sp src f s → Kept deferred f z (edge 0 next [] none []) := by
        intro immediate
        refine hEdge _ _ _ _ _ onNext off_nil fun h => .inl (aTaken ⟨at_, h.1, is, let_plain dispatched, ?_, h.2, immediate⟩)
        cases found : propagated? s with
        | none => rfl
        | some _ => exact absurd (by rw [found]; rfl) none_
      split
      · split
        · next dc found =>
          cases way : dc.way with
          | target t =>
            cases made : listed with
            | none => exact kept_nil
            | some acts =>
              obtain ⟨off, binds⟩ := hListed acts made
              exact hEdge _ _ _ _ _ onNext off fun h => .inr (binds h.1)
          | body | inPlace =>
            apply bound
            rintro ⟨_, dc', found', t, target⟩
            cases found.symm.trans found'
            rw [way] at target
            cases target
        · next missing =>
          apply bound
          rintro ⟨_, dc, found, _⟩
          rw [missing] at found
          cases found
      · next single => exact bound fun tuple => single tuple.1
  -- A delivery.
  · have is := RootTypes.kind_plain dispatched (by decide) (by decide)
    split
    · next q x e init expr =>
      have on : Flows deferred f z pt.pos pt.phase [] (followingWith f.body q) (z = binderName x q) := by
        have eq : jump f pt.pos s = followingWith f.body q := by
          unfold jump
          rw [ite_eq_left is, init]
          rfl
        rw [← eq]
        refine (aJump _ is (.inl rfl) (.inl at_)).more fun ⟨_, q', x', init', mem⟩ => ?_
        cases init.symm.trans init'
        exact init_own reads hf init mem
      have onResumed := (aResume at_ _ _ on).more (c := z = binderName x q) fun h => by
        rcases h with h | h | h
        · exact h
        · exact absurd (is.symm.trans h.2.2.1) (by decide)
        · obtain ⟨_, _, q', x', init', mem⟩ := h
          cases init.symm.trans init'
          exact init_own reads hf init mem
      have binds : ∀ v ver, z = binderName x q → Binds z ([.declare x (binderName x q) v ver] : List (Act σ)) :=
        fun v ver eq => by
          rw [eq]
          exact binds_one
      dsimp only
      split
      · refine hCall _ _ _ _ (z = binderName x q) ?_ (off_one nofun) (binds _ _)
        split
        · exact onResumed
        · exact on
      · exact hObject _ _ _ _ _ _ onResumed (off_one nofun) (binds _ _)
      · split
        · next made =>
          exact hEdge _ _ _ _ _ on (off_append (off_rootless (expr_rootless made)) (off_one nofun))
            fun h => .inr (binds _ _ h).right
        · exact kept_nil
    · exact kept_nil
  · have is := RootTypes.kind_plain dispatched (by decide) (by decide)
    have eq : jump f pt.pos s = (enclosingInit f.body pt.pos).bind fun (q, _) => followingWith f.body q := by
      unfold jump
      rw [ite_eq_left is]
    exact hEdge _ _ _ _ _ (eq ▸ aJump _ is (.inl rfl) (.inr (.inl at_))) off_nil
      fun h => .inl (aGiven ⟨.inl at_, h.1, h.2⟩)
  · have is := RootTypes.kind_plain dispatched (by decide) (by decide)
    have eq : jump f pt.pos s = (enclosingInit f.body pt.pos).bind fun (q, _) => followingWith f.body q := by
      unfold jump
      rw [ite_eq_left is]
    exact hEdge _ _ _ _ _ (eq ▸ aJump _ is (.inl rfl) (.inr (.inr at_))) off_nil
      fun h => .inl (aGiven ⟨.inr (.inr at_), h.1, h.2⟩)
  -- An assignment.
  · have is := RootTypes.kind_plain dispatched (by decide) (by decide)
    have o := opened 0 at_ (by decide)
    have qNext := goNext (by rw [is]; decide) o
    have qAgain : Flows deferred f z pt.pos pt.phase [] again False := goPlain (.inr (.inr is)) o 1 (by decide) (by decide)
    have qResume := goResume (.inr (.inr is)) o
    scope_quiet
  · have is := RootTypes.kind_plain dispatched (by decide) (by decide)
    have qNext := goNext (by rw [is]; decide) (opened 1 at_ (by decide))
    scope_quiet
  -- A call as a statement.
  · have is := RootTypes.kind_plain dispatched (by decide) (by decide)
    have o := opened 0 at_ (by decide)
    have qNext := goNext (by rw [is]; decide) o
    have qThird := goPlain (.inr (.inl is)) o 15 (by decide) (by decide)
    have qDiscard := hDiscarding (goPlain (.inr (.inl is)) o 3 (by decide) (by decide))
    have qResume := goResume (.inr (.inl is)) o
    have qAlone : ∀ dc c, Flows deferred f z pt.pos pt.phase [] (alone dc c) False := by
      intro dc c
      simp only [alone]
      split
      · exact flows_or (qDiscard _) qResume
      · exact qThird
      · exact qNext
    scope_quiet
  · have is := RootTypes.kind_plain dispatched (by decide) (by decide)
    exact hQuiet _ _ _ _ (goNext (by rw [is]; decide) (opened 1 at_ (by decide))) off_nil
  · have is := RootTypes.kind_plain dispatched (by decide) (by decide)
    exact hQuiet _ _ _ _ (goResume (.inr (.inl is)) (opened 3 at_ (by decide))) off_nil
  · have is := RootTypes.kind_plain dispatched (by decide) (by decide)
    exact hQuiet _ _ _ _ (goPlain (.inr (.inl is)) (opened 15 at_ (by decide)) 1 (by decide) (by decide)) off_nil
  -- A return.
  · have is := RootTypes.kind_plain dispatched (by decide) (by decide)
    have o := opened 0 at_ (by decide)
    have qAgain : Flows deferred f z pt.pos pt.phase [] again False := goPlain (.inl is) o 1 (by decide) (by decide)
    have out := outKind (.inl is) (.inl o)
    split
    · split
      · split
        · exact kept_nil
        · split
          · exact hQuiet _ _ _ _ (goPlain (.inl is) o 16 (by decide) (by decide)) off_nil
          · exact hReturningCall out _ _ _ off_nil
      · split
        · split
          · exact hCallQuiet _ _ _ _ qAgain off_nil
          · exact hReturningCall out _ _ _ off_nil
        · exact hObject _ _ _ _ _ False qAgain off_nil False.elim
        · split
          · next made => exact hReturning out _ _ (off_rootless (expr_rootless made))
          · exact kept_nil
    · split
      · next made =>
        dsimp only
        exact hReturning out _ _ (off_append
          (off_rootless (RootTypes.parts_rootless (N := fun i => nm s!"value {i}") made)) (off_pairs fun _ _ => nofun))
      · exact kept_nil
  · exact hReturning (outKind (.inl (RootTypes.kind_plain dispatched (by decide) (by decide)))
      (.inl (opened 1 at_ (by decide)))) _ _ off_nil
  -- A transfer that waited for a join.
  · have is := RootTypes.kind_plain dispatched (by decide) (by decide)
    split
    · split
      · split
        · exact hReturningCall (outKind (.inl is) (.inl (opened 16 at_ (by decide)))) _ _ _ (off_transfer reads hf real pt.pos)
        · exact kept_nil
      · exact kept_nil
    · exact kept_nil
  · exact hReturning (outKind (.inl (RootTypes.kind_plain dispatched (by decide) (by decide)))
      (.inl (opened 17 at_ (by decide)))) _ _ (off_pairs fun _ _ => nofun)
  -- A conditional.
  · have o := opened 0 at_ (by decide)
    obtain ⟨plain, still, none_, full⟩ := aIf dispatched
    have on := fun (k : Nat) (lt : k < 2) => (hOn plain still o [] k fun mem => by
      have := full mem
      omega).more (c := False) fun mem => by
        rw [none_] at mem
        simp at mem
    split
    · split
      · split
        · exact hCall _ _ _ _ _ (aAgain at_) off_nil fun h =>
            (waits (by rw [dispatched]; decide) (by rw [dispatched]; decide) h).elim
        · exact kept_append (hCallQuiet _ _ _ _ (on 0 (by omega)) (off_one nofun))
            (hCallQuiet _ _ _ _ (on 1 (by omega)) (off_one nofun))
      · split
        · next made => exact hBranches dispatched o _ _ (off_rootless (expr_rootless made))
        · exact kept_nil
    · exact kept_nil
  · exact hBranches dispatched (opened 1 at_ (by decide)) _ _ off_nil
  -- A `match`.
  · have o := opened 0 at_ (by decide)
    obtain ⟨plain, still, _⟩ := aMatch dispatched
    have holder : (Act.leave held : Act σ) ≠ .leave z := off_machine reads hf real (by decide) _
    split
    · split
      · split
        · exact hCall _ _ _ _ _ (aAgain at_) off_nil fun h =>
            (waits (by rw [dispatched]; decide) (by rw [dispatched]; decide) h).elim
        · refine kept_flat fun ⟨⟨steps, est⟩, k⟩ hx => ?_
          obtain ⟨offs, full, all⟩ := hSteps dispatched _ _ _ off_nil (value_off holder) steps est k hx
          exact hWith _ _ _ _ _ _ (hOn plain still o est k full) offs all
      · split
        · next made =>
          have quiet : Off z _ := off_rootless (expr_rootless made)
          exact hArms dispatched o _ _ _ _ (off_take quiet) (off_filter (off_drop quiet))
            (matched_off _ _ _ _ _ holder)
        · exact kept_nil
    · exact kept_nil
  · exact hArms dispatched (opened 1 at_ (by decide)) _ _ _ _ off_nil off_nil
      (value_off (off_machine reads hf real (by decide) _))
  -- A loop.
  · have is : s0.stmt.prod = "loop_stmt" := B.prod.symm.trans (RootTypes.kind_plain dispatched (by decide) (by decide))
    refine hEdge _ _ _ _ _ (flow_enter reads hf stands (opened 0 at_ (by decide))) off_nil fun h => ?_
    exact (loop_nothing reads hf stands is h.2).elim
  · have is : s0.stmt.prod = "loop_stmt" := B.prod.symm.trans (RootTypes.kind_plain dispatched (by decide) (by decide))
    refine hEdge _ _ _ _ _ (flow_enter reads hf stands (opened 1 at_ (by decide))) off_nil fun h => ?_
    exact (loop_nothing reads hf stands is h.2).elim
  -- A counted loop.
  · have is := RootTypes.kind_plain dispatched (by decide) (by decide)
    split
    · next fb x found one =>
      split
      · split
        · next las l uas u h1 h2 =>
          refine hEdge _ _ _ _ _ (flow_later reads hf stands (opened 0 at_ (by decide)) (p := 2) (by decide) (by decide)
            (by decide) (open_lit (by decide)) (by decide)) (off_append (off_append (off_rootless (atom_rootless h1))
              (off_rootless (atom_rootless h2))) (off_cons nofun (off_cons nofun (off_one nofun)))) fun h => .inr ?_
          rcases h with ⟨_, h | h⟩ | ⟨kind, _⟩
          · obtain ⟨y, hy, rfl⟩ := inner_row B (by rw [is]; decide) h
            rw [one] at hy
            rw [List.mem_singleton.1 hy]
            exact Binds.right ⟨_, _, _, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
          · unfold captured at h
            split at h
            · rcases List.mem_cons.1 h with e | h
              · rw [e]
                exact Binds.right ⟨_, _, _, List.mem_cons_of_mem _ List.mem_cons_self⟩
              · rw [List.mem_singleton.1 h]
                exact Binds.right ⟨_, _, _, List.mem_cons_self⟩
            · cases h
          · rw [← B.prod, is] at kind
            exact absurd kind (by decide)
        · exact kept_nil
      · exact kept_nil
    · exact kept_nil
  · have is : s0.stmt.prod = "for_stmt" := B.prod.symm.trans (RootTypes.kind_plain dispatched (by decide) (by decide))
    have on := fun k => hCounted at_ is k
    split
    · exact kept_append (hQuiet _ _ _ _ (on 0) (off_one nofun)) (hQuiet _ _ _ _ (on 1) (off_one nofun))
    · exact kept_nil
  · split
    · exact hQuiet _ _ _ _ (flow_header stands (.inr (.inl at_)) (.inl rfl))
        (off_cons nofun (off_cons nofun (off_cons nofun (off_one nofun))))
    · exact kept_nil
  -- A break and a continue.
  · exact hBreak (RootTypes.kind_plain dispatched (by decide) (by decide)) (.inl at_)
  · exact hBreak (RootTypes.kind_plain dispatched (by decide) (by decide)) (.inr (.inr at_))
  · exact hContinue (RootTypes.kind_plain dispatched (by decide) (by decide)) (.inl at_)
  · exact hContinue (RootTypes.kind_plain dispatched (by decide) (by decide)) (.inr (.inr at_))
  -- An invariant.
  · exact hQuiet _ _ _ _ (goNext (by rw [RootTypes.kind_plain dispatched (by decide) (by decide)]; decide)
      (opened 0 at_ (by decide))) off_nil
  -- An atomic statement's start.
  · have is := RootTypes.kind_plain dispatched (by decide) (by decide)
    split
    · next b bs handles binds gs entry _ read made guard_ into =>
      obtain ⟨off, given⟩ := state_bindings (z := z)
        (((atomicTargets s).map (·.2)).zip (atomicBindings s pt.pos)).zipIdx made
      have quiet : Off z gs := by
        simp only [guard] at guard_
        split at guard_
        · obtain ⟨⟨_, _⟩, made, e⟩ := Option.map_eq_some_iff.1 guard_
          cases e
          exact off_append (off_rootless (expr_rootless made)) (off_one nofun)
        · cases guard_
          exact off_nil
      refine hEdge _ _ _ _ _ (into ▸ flow_enter reads hf stands (opened 0 at_ (by decide)))
        (off_append (off_append (off_rootless (RootTypes.reads_rootless _ read)) off) quiet)
        fun h => .inr (Binds.left (Binds.right ?_))
      rcases h.2 with h | h
      · obtain ⟨y, hy, rfl⟩ := inner_row B (by rw [is]; decide) h
        have names : bindsIn s 0 = (atomicTargets s).map (·.1) := by
          unfold bindsIn
          dsimp only
          rw [B.self, ite_eq_right (by simp [is]), ite_eq_left (by simp [is])]
        rw [names] at hy
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hy
        rw [List.zipIdx_map_fst, atomicBindings, List.zip_map'] at given
        exact given _ (List.mem_map_of_mem ht)
      · unfold captured at h
        rw [ite_eq_right (by simp [← B.prod, is])] at h
        cases h
    · exact kept_nil
  · exact kept_nil

omit real accepts in
/-- The edges of a result list's expressions carry the bindings due where they
arrive. -/
theorem listEdges_kept (real : z ∈ bindingRoots f) (stands : stmtAt f.body pt.pos = some s0) {rd : ActReads σ}
    {fuel : Nat} {x : List Tree × Nat × Bool} (stage : listStage? prm src f.name s0.stmt pt.phase = some x)
    (names : rd.names = scopeAt f pt.pos) : Kept (deferredTuple prm sp src f) f z (listEdges prm sp src f pt rd fuel x.1 x.2.1 x.2.2) := by
  obtain ⟨kind, range, _⟩ := RootTypes.stage_return stage
  obtain ⟨es, i, second⟩ := x
  have o : Open f pt.pos pt.phase := by
    rcases range with e | high
    · rw [e]
      exact open_lit (by decide)
    · exact open_high (by omega)
  have on : ∀ p, 14 < p → Flows (deferredTuple prm sp src f) f z pt.pos pt.phase [] (some ((pt.pos, p), [])) False := fun p high =>
    flow_plain reads hf stands o (.inl kind) (by unfold afterPartMove; omega) (open_high high) (far high)
  have later : 14 < afterListed es.length i := by
    unfold afterListed
    split <;> omega
  unfold listEdges
  extract_lets nm value
  have hValue : ∀ rd e leaves, Off z leaves → Kept (deferredTuple prm sp src f) f z (value rd e leaves) := by
    intro rd e leaves off
    simp only [value]
    split
    · split
      · next made =>
        refine kept_mk (on _ later) (off_rootless (Opening.call_rootless made)) (fun c eq => ?_) False.elim
        cases eq
        exact off
      · exact kept_nil
    · split
      · next made _ =>
        exact kept_map (fun _ => ⟨rfl, rfl, rfl, rfl⟩) (kept_mk (on _ later)
          (off_append (off_append (off_rootless (atom_rootless made)) (off_one nofun)) off)
          (fun _ h => by cases h) False.elim)
      · exact kept_nil
    · exact kept_nil
    · split
      · next made =>
        exact kept_mk (on _ later) (off_append (off_rootless (expr_rootless made)) off) (fun _ h => by cases h) False.elim
      · exact kept_nil
  split
  · exact kept_nil
  · next e he =>
    dsimp only [listedItem, ListedItem.resume]
    split
    · exact hValue _ _ _ off_nil
    · next m moves =>
      have held : RootTypes.Numbered m.held := by
        refine RootTypes.held_numbered (pos := pt.pos) (phase := pt.phase) reads hf ?_
        unfold heldMoves
        rw [stands]
        dsimp only
        rw [stage]
        dsimp only
        rw [names] at moves
        rw [he, Option.bind_some, moves]
        exact List.mem_singleton.2 rfl
      dsimp only
      split
      · refine hValue _ _ _ (off_pairs fun x mem eq => ?_)
        obtain ⟨y, there, rfl⟩ := List.mem_map.mp mem
        have eq := Act.leave.inj eq
        exact RootTypes.slot_no_binding reads hf (RootTypes.saved_slot held there (some i) pt.pos) (eq ▸ real)
      · split
        · next made =>
          exact kept_mk (on _ (by omega)) (off_within (_root_.Kernel.FormsProof.partMoveActs_within made))
            (fun _ h => by cases h) False.elim
        · exact kept_nil

/-- Each edge of a point carries the bindings due where it arrives. -/
theorem symEdges_kept : Kept (deferredTuple prm sp src f) f z (symEdgesOf prm sp src f pt) := by
  unfold symEdgesOf
  split
  · exact kept_nil
  · next s0 stands =>
    have kept := fun rd fuel => stmtEdges_kept (pt := pt) reads hf real accepts stands rd fuel
    dsimp only
    split
    · next es i second stage => exact listEdges_kept (x := (es, i, second)) reads hf real stands stage rfl
    · next none' =>
      split
      · next none_ =>
        unfold statementMove? at none_
        split at none_
        · next listed =>
          obtain ⟨kind, many, count⟩ := _root_.Kernel.FormsProof.staged_counts reads hf stands listed
          obtain ⟨es, staged⟩ := Option.isSome_iff_exists.mp listed
          have later : pt.phase ≠ 0 := by
            intro zero
            simp [listStage?, staged, zero] at none'
          have early : ¬20 ≤ pt.phase := by
            intro high
            simp [listStage?, staged, later, high] at none'
          rw [collected_edges kind ((RootTypes.rowStmt_prod f pt.pos s0).trans kind) many count later early]
          exact kept _ _
        · rw [RootTypes.rowStmt_none none_] at kept
          exact kept _ _
      · next m moves =>
        have raw := statementMove_some moves
        split
        · next first =>
          split
          · next acts made =>
            intro e he
            cases List.mem_singleton.1 he
            intro due
            refine ⟨fun mem => off_within (_root_.Kernel.FormsProof.partMoveActs_within made) _ mem rfl, fun c h => ?_,
              .inl ?_⟩
            · have h : (none : Option (SymCall σ)) = some c := h
              cases h
            · show Due (deferredTuple prm sp src f) f z pt.pos pt.phase
              rw [eq_of_beq first]
              exact due_first due
          · exact kept_nil
        · split
          · next second =>
            have second := eq_of_beq second
            have held : RootTypes.Numbered m.held := by
              refine RootTypes.held_numbered (pos := pt.pos) (phase := pt.phase) reads hf ?_
              unfold heldMoves
              rw [stands]
              dsimp only
              split
              · next found => exact absurd found (none' _ _ _)
              · rw [moves]
                exact List.mem_singleton.2 rfl
            have leaves := off_held (σ := σ) reads hf real held pt.pos
            intro e he
            obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
            have at0 : e0.src = { pt with phase := 0 } :=
              ((stmtEdges_fine (f := f) (pt := { pt with phase := 0 }) prm sp src m.stmt _ _
                (by simp [prodAt, stands, partMove_prod raw]) (partMove_binds (f := f) stands raw)).2.1 e0 he0).1
            have kept0 := stmtEdges_kept (pt := { pt with phase := 0 }) reads hf real accepts stands
            rw [RootTypes.rowStmt_some raw] at kept0
            have carries := kept0 _ _ e0 he0
            unfold Carries at carries
            rw [at0] at carries
            have back : Due (deferredTuple prm sp src f) f z pt.pos 0 → Due (deferredTuple prm sp src f) f z pt.pos pt.phase := fun h => by
              rw [second]
              exact due_second h
            split
            · next c call =>
              intro due
              obtain ⟨no, noCall, from_⟩ := carries due
              refine ⟨no, fun c' h => ?_, from_.imp back (Or.imp_right fun ⟨c1, h1, made⟩ => ?_)⟩
              · have h : some { c with after := c.after ++ _ } = some c' := h
                cases h
                exact fun mem => (List.mem_append.1 mem).elim (noCall c call) fun mem => leaves _ mem rfl
              · cases call.symm.trans h1
                exact ⟨_, rfl, made.left⟩
            · next call =>
              intro due
              obtain ⟨no, noCall, from_⟩ := carries due
              refine ⟨fun mem => (List.mem_append.1 mem).elim no fun mem => ?_, noCall,
                from_.imp back (Or.imp Binds.left id)⟩
              split at mem
              · cases mem
              · exact leaves _ mem rfl
          · rw [RootTypes.rowStmt_some raw] at kept
            exact kept _ _

/-- Each edge between the points of the function carries the bindings due where
it arrives. -/
theorem live_kept : ∀ e ∈ liveEdges prm sp src f, Carries (Due (deferredTuple prm sp src f) f z) z e := fun e mem =>
  symEdges_kept reads hf real accepts e (live_at _ _ _ _ mem).1

end Function

end Kernel.DescribeProof.Scope
