module

public import Whitefoot.DescribeProof.Expressions.RowBlocks
public import Whitefoot.DescribeProof.KnownReferents.AtomicSyntax

/-!
# The source types the expressions of a point's row [STATE-3, TYPE-6]

Each expression a row evaluates is one the source types at its position, once
the held values' moves are written back (`stmt_typed`). What the row reads names
and types by is a walk of the source's reading, and the roots of its names have
the types of the names in every state the point's types hold of
(`point_typed`).
-/

@[expose] public section


namespace Kernel.DescribeProof.RowBlocks

open StateProof StateProof.Extend RootTypes
open CallPoints (StageReads returned_typed moved_returned)

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {bound : List (String × Owned)} {f : SourceFn} {rootTy : String → Option σ.Ty} {pageTy : σ.Ty → Option σ.Ty}
  {pos : SPos} {m : PartMove} {rd rd' : ActReads σ} {s0 s e g : Tree}

/-- The value a `let` takes from a conditional or a `match`, or the statement itself. -/
theorem condition_kind (h : (testKind? s).getD s.prod = "if_stmt") :
    (matched s).prod = "if_stmt" ∨ (matched s).prod = "value_if" := by
  unfold testKind? at h
  split at h
  · next e => exact .inl e
  · next e => exact .inr e
  · exact absurd (show ("match_stmt" : String) = "if_stmt" from h) (by decide)
  · exact absurd (show ("match_stmt" : String) = "if_stmt" from h) (by decide)
  · have is : s.prod = "if_stmt" := h
    have none_ : valueForm? s = none := by
      unfold valueForm?
      rw [is] <;> rfl
    exact .inl (by unfold matched; rw [none_]; exact is)

theorem plain_back : Back s0 noMove s0.stmt where
  atoms := HeldAtoms.nil
  prod := rfl
  kids := (written_all_none (m := noMove) rfl _).symm
  plain := .inl (written_none (m := noMove) rfl)

section Typed

variable (reads : StateReading src prm sp bound) (hf : f ∈ src.fns) (hs : stmtAt f.body pos = some s0)
include reads hf hs

/-- An expression of a statement's row is the source's, typed at the statement, or it is an
atomic statement's guard. -/
theorem stmt_typed (b : Back s0 m s) (h : StmtReads sp f pos s rd rd' e) :
    rd' = rd ∧ (pos, m.written e) ∈ typedExprs f ∨
      s.prod = "atomic_stmt" ∧ rd' = guardReadsAt sp f pos s rd ∧ atomicGuard? s = some e := by
  have here : pos ∈ fnPositions f := mem_bodyPositions hs
  have R := root_of (stmt_derived reads hf hs)
  have kid : ∀ n, s.prod = n → n ∉ guardNames → n ≠ "" → Listed.erased true n = false →
      ∀ k ∈ s.kids, k.prod = "expr" → (pos, m.written k) ∈ typedExprs f := by
    intro n is other some_ live k hk isExpr
    have is0 : s0.stmt.prod = n := b.prod.symm.trans is
    have hk0 : m.written k ∈ s0.stmt.kids := by
      rw [b.kids]
      exact List.mem_map.2 ⟨k, hk, rfl⟩
    have isExpr0 : (m.written k).prod = "expr" := (written_prod b.atoms k).trans isExpr
    exact own_expr reads hf here hs (by rw [is0]; exact other) (by rw [is0]; exact some_)
      ((Own.self (by rw [is0]; exact live)).kid R hk0 (by rw [isExpr0]; decide)) isExpr0
  have inner : s.prod = "let_stmt" → ∀ r ∈ s.kids, r.prod ∈ letRights → ∀ k,
      r.kids.find? (·.prod == "expr") = some k → (pos, m.written k) ∈ typedExprs f := by
    intro is r hr right k expr
    have is0 : s0.stmt.prod = "let_stmt" := b.prod.symm.trans is
    have hr0 : m.written r ∈ s0.stmt.kids := by
      rw [b.kids]
      exact List.mem_map.2 ⟨r, hr, rfl⟩
    have right0 : (m.written r).prod ∈ letRights := by
      rw [written_prod b.atoms]
      exact right
    have expr0 := b.inner (fun e => by rw [e] at right; exact absurd right (by decide))
      (fun e => by rw [e] at right; exact absurd right (by decide)) expr
    have own := (right_own R is0 hr0 right0).kid R (List.mem_of_find?_eq_some expr0)
      (by rw [found_prod expr0]; decide)
    exact own_expr reads hf here hs (by rw [is0]; decide) (by rw [is0]; decide) own (found_prod expr0)
  cases h with
  | right is right expr =>
    exact .inl ⟨rfl, inner is _ (List.mem_of_find?_eq_some right) (by rw [found_prod right]; decide) _ expr⟩
  | outcome is h =>
    obtain ⟨rhs, right, expr⟩ := Option.bind_eq_some_iff.1 h
    exact .inl ⟨rfl, inner is _ (List.mem_of_find?_eq_some right) (by rw [found_prod right]; decide) _ expr⟩
  | own is expr =>
    refine .inl ⟨rfl, ?_⟩
    rcases is with is | is
    · exact kid _ is (by decide) (by decide) (by decide) _ (List.mem_of_find?_eq_some expr) (found_prod expr)
    · exact kid _ is (by decide) (by decide) (by decide) _ (List.mem_of_find?_eq_some expr) (found_prod expr)
  | result is mem =>
    obtain ⟨hk, isExpr⟩ := List.mem_filter.1 mem
    exact .inl ⟨rfl, kid _ is (by decide) (by decide) (by decide) _ hk (eq_of_beq isExpr)⟩
  | @discarded c rest is kids =>
    refine .inl ⟨rfl, ?_⟩
    have is0 : s0.stmt.prod = "expr_stmt" := b.prod.symm.trans is
    have kids0 : s0.stmt.kids = m.written c :: rest.map m.written := by rw [b.kids, kids, List.map_cons]
    have call : (m.written c).prod = "call" := by
      obtain ⟨l, shape⟩ := node_of is0 (by decide)
      have d := R.derived.self
      rw [shape] at d kids0
      have kids0 : l = m.written c :: rest.map m.written := kids0
      subst kids0
      exact stmt_call d
    have own := (Own.self (t := s0.stmt) (by rw [is0]; decide)).kid R (y := m.written c)
      (by rw [kids0]; exact List.mem_cons_self) (by rw [call]; decide)
    rw [show m.written (.node "expr" [c]) = atomExpr (m.written c) from written_expr c]
    refine Listed.typed_at here hs ?_
    rw [Listed.no_guard (by rw [is0]; decide) (no_when R.derived (by rw [is0]; decide))]
    exact Listed.trees_atom own (.inr call)
  | condition is expr =>
    refine .inl ⟨rfl, ?_⟩
    have kind := condition_kind is
    cases v : valueForm? s with
    | some t =>
      rw [v] at expr
      obtain ⟨isLet, mem, right⟩ := value_right v
      exact inner isLet t mem right _ expr
    | none =>
      rw [v] at expr
      have same : matched s = s := by
        unfold matched
        rw [v] <;> rfl
      rw [same] at kind
      rcases kind with is | is
      · exact kid _ is (by decide) (by decide) (by decide) _ (List.mem_of_find?_eq_some expr) (found_prod expr)
      · exact kid _ is (by decide) (by decide) (by decide) _ (List.mem_of_find?_eq_some expr) (found_prod expr)
  | @scrutinee c is expr =>
    refine .inl ⟨rfl, ?_⟩
    have expr : (matched s).kids.find? (·.prod == "expr") = some c := expr
    obtain ⟨_, other, node, _, _, kids, only⟩ := matched_back b R (RootTypes.matched_kind is)
    have expr0 : (matched s0.stmt).kids.find? (·.prod == "expr") = some (m.written c) := by
      rw [kids, find_back b.atoms, expr] <;> rfl
    obtain ⟨own, only⟩ := only _ expr0
    obtain ⟨back, _⟩ := dispatched_back b.atoms (found_prod expr) (b.plain.imp id fun ⟨e, he, moves⟩ => by
      rw [only e he] at moves
      exact moves)
    rw [back]
    refine Listed.typed_at here hs ?_
    rw [Listed.no_guard node (no_when R.derived other)]
    exact dispatched_typed R own (found_prod expr0)
  | guard is h => exact .inr ⟨is, rfl, h⟩

/-- A guard is typed in the statement's block. -/
theorem guard_read (is : s0.stmt.prod = "atomic_stmt") (h : atomicGuard? s0.stmt = some g) :
    (pos ++ [0, 0], g) ∈ typedExprs f := by
  have isExpr := (KnownReferents.guard_seen reads hf hs is h).2
  refine Listed.guard_typed (mem_bodyPositions hs) hs ?_ isExpr
  unfold atomicGuard? at h ⊢
  rw [stmt_same (s := s0.stmt) (by rw [is]; decide)] at h
  exact h

end Typed

theorem guard_walks (hs : stmtAt f.body pos = some s0) (is : s0.stmt.prod = "atomic_stmt") :
    WalkReads prm sp src f (pos ++ [0, 0]) noMove (guardReadsAt sp f pos s0.stmt (scopeReads prm sp src f pos)) where
  names z := by
    rw [guard_scope hs is] <;> rfl
  exprs e := by
    rw [written_none (m := noMove) rfl e]
    rfl
  lits := rfl
  measure := rfl
  atoms := HeldAtoms.nil
  same _ a h := by
    have h : (none : Option Tree) = some a := h
    cases h

/-- A second row that evaluates an expression is of a statement that destructures no place. -/
theorem second_apart {scope : List (String × String)} (R : RootTypes.Root s0.stmt) (atoms : HeldAtoms m.held)
    (moves : partMove? scope s0.stmt = some m) (h : StmtReads sp f pos m.stmt rd rd' e) :
    s0.stmt.prod = "let_stmt" → ∀ k ∈ s0.stmt.kids, k.prod ≠ "place" := by
  intro is0 p mem place
  obtain ⟨is, v, kids, isPlace, _⟩ := second_place R atoms moves is0 mem place
  have no : ∀ r ∈ m.stmt.kids, r.prod ∈ letRights → False := by
    intro r hr right
    rw [kids] at hr
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hr
    by_cases one : (k.prod == "place") = true
    · rw [ite_eq_left one, isPlace] at right
      exact absurd right (by decide)
    · rw [ite_eq_right one] at right
      obtain ⟨_, _, _, shape, _⟩ := let_right R.derived.self is0 hk right
      rw [shape] at mem
      simp only [Tree.kids, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with e | e | e | e
      · rw [e] at place
        exact absurd (show ("" : String) = "place" from place) (by decide)
      · rw [e] at place
        exact absurd (show ("" : String) = "place" from place) (by decide)
      · rw [e] at place
        exact absurd (show ("" : String) = "place" from place) (by decide)
      · rw [← e, place] at right
        exact absurd right (by decide)
  have other : ∀ {n : String}, m.stmt.prod = n → "let_stmt" ≠ n → False := fun h ne => ne (is.symm.trans h)
  have tested : ∀ {n : String}, (testKind? m.stmt).getD m.stmt.prod = n → "let_stmt" ≠ n → False := by
    intro n h ne
    cases v : valueForm? m.stmt with
    | some t =>
      obtain ⟨_, mem, right⟩ := value_right v
      exact no t mem right
    | none =>
      have none_ : testKind? m.stmt = none := by simp [testKind?, v, is]
      rw [none_] at h
      exact other h ne
  cases h with
  | right _ right _ => exact no _ (List.mem_of_find?_eq_some right) (by rw [found_prod right]; decide)
  | outcome _ h =>
    obtain ⟨_, right, _⟩ := Option.bind_eq_some_iff.1 h
    exact no _ (List.mem_of_find?_eq_some right) (by rw [found_prod right]; decide)
  | own is _ => exact is.elim (other · (by decide)) (other · (by decide))
  | result is _ => exact other is (by decide)
  | discarded is _ => exact other is (by decide)
  | condition is _ => exact tested is (by decide)
  | scrutinee is _ => exact tested is (by decide)
  | guard is _ => exact other is (by decide)

/-- **The source types each expression of a point's row, by a walk whose names have their roots'
types.** `parts` says that the parts a second row moves are places, which a state at the point
has from the first row. -/
theorem point_typed (reads : StateReading src prm sp bound) (hf : f ∈ src.fns)
    (map : MapRead prm sp src f rootTy pageTy) {pt : SourcePt}
    (parts : leavingSlots prm src f pt.pos pt.phase = true → ∀ m ∈ heldMoves prm src f pt.pos pt.phase,
      MovesParts σ prm src f pt.pos m)
    (h : PointReads prm sp src f pt rd' e) :
    ∃ (q : SPos) (m : PartMove) (B : String → Option σ.Ty), (q, m.written e) ∈ typedExprs f ∧
      WalkTypes prm sp src f q m rd' rootTy B ∧
      ∀ st : State σ, WF st → Typed (Want prm sp src f pt.pos pt.phase) st → Rooted rd' B st := by
  obtain ⟨s0, hs, h⟩ := h
  have here : pt.pos ∈ fnPositions f := mem_bodyPositions hs
  have R := root_of (stmt_derived reads hf hs)
  have second : ∀ index, index = none ∨ index = saveIndex prm src f pt.pos pt.phase →
      ∀ m ∈ heldMoves prm src f pt.pos pt.phase, ∀ H : HeldRead prm sp src f pt.pos m, ∀ e,
      (pt.pos, m.written e) ∈ typedExprs f →
      ∃ (q : SPos) (m' : PartMove) (B : String → Option σ.Ty), (q, m'.written e) ∈ typedExprs f ∧
        WalkTypes prm sp src f q m' (savedReads m pt.pos index (scopeReads prm sp src f pt.pos)) rootTy B ∧
        ∀ st : State σ, WF st → Typed (Want prm sp src f pt.pos pt.phase) st →
          Rooted (savedReads m pt.pos index (scopeReads prm sp src f pt.pos)) B st :=
    fun index key m hm H e mem => ⟨pt.pos, m, _, mem,
      { (second_walks H).types (rootTy := rootTy) with names := ⟨index, fun _ => rfl⟩ },
      fun _ w typed => rooted_names_at index (words reads hf) here (roots_typed reads hf map.toMapGiven w typed) H
        (.inl hm) key (fun _ => rfl) rfl⟩
  have plain : ∀ e, (pt.pos, e) ∈ typedExprs f →
      ∃ (q : SPos) (m' : PartMove) (B : String → Option σ.Ty), (q, m'.written e) ∈ typedExprs f ∧
        WalkTypes prm sp src f q m' (scopeReads prm sp src f pt.pos) rootTy B ∧
        ∀ st : State σ, WF st → Typed (Want prm sp src f pt.pos pt.phase) st →
          Rooted (scopeReads prm sp src f pt.pos) B st :=
    fun e mem => ⟨pt.pos, noMove, _, by rw [written_none (m := noMove) rfl]; exact mem, scope_walks.types,
      fun _ w typed => scope_rooted reads hf map here w typed⟩
  rcases h with ⟨es, i, late, e0, stage, there, branch⟩ | ⟨stage, ⟨_, _, h⟩ | ⟨m, moves, phase, h⟩⟩
  · have kind := (stage_return stage).1
    have list : es = s0.stmt.kids.filter (·.prod == "expr") := stage_exprs stage
    have mem := List.mem_of_getElem? there
    rw [list] at mem
    obtain ⟨child, prod⟩ := List.mem_filter.1 mem
    have typed := returned_typed reads hf hs kind child (eq_of_beq prod)
    rcases branch with ⟨_, rfl, rfl⟩ | ⟨m, moved, isLate, rfl, rfl⟩
    · exact plain _ typed
    · have moved : partMove? (scopeAt f pt.pos) (.node "return_stmt" [e0]) = some m := moved
      have hm : m ∈ heldMoves prm src f pt.pos pt.phase := by
        rw [stage_held hs stage, there, Option.bind_some, moved]
        exact List.mem_cons_self
      have w : RootTypes.Written e0 := row_written R (by
        rw [SourceStarts.return_rows kind]
        exact List.mem_filter.2 ⟨child, prod⟩)
      refine second (some i) (.inr (save_index hs stage).symm) m hm (held_read reads hf map here hm (parts ((stage_leaving hs stage).trans isLate) m hm)) _ ?_
      rw [(moved_returned w moved).2]
      exact typed
  · rcases stmt_typed reads hf hs plain_back h with ⟨rfl, mem⟩ | ⟨is, rfl, test⟩
    · rw [written_none (m := noMove) rfl] at mem
      exact plain _ mem
    · refine ⟨pt.pos ++ [0, 0], noMove, _, ?_, (guard_walks hs is).types, fun _ w typed =>
        rooted_guard here (roots_typed reads hf map.toMapGiven w typed) hs is rfl rfl rfl⟩
      rw [written_none (m := noMove) rfl]
      exact guard_read reads hf hs is test
  · have hm : m ∈ heldMoves prm src f pt.pos pt.phase := by
      rw [unstaged_held hs stage, moves]
      exact List.mem_cons_self
    have H := held_read reads hf map here hm (parts (by rw [unstaged_leaving hs stage, phase]; rfl) m hm)
    have whole := statementMove_some moves
    have back := second_back R H.atoms whole (second_apart R H.atoms whole h)
    rcases stmt_typed reads hf hs back h with ⟨rfl, mem⟩ | ⟨is, _⟩
    · exact second none (.inl rfl) m hm H _ mem
    · exact absurd is (partMove_not_atomic whole)

#print axioms point_typed

end Kernel.DescribeProof.RowBlocks
