module

public import Whitefoot.DescribeProof.Expressions.AtomShapes
public import Whitefoot.DescribeProof.Forms.PlainTrees
public import Whitefoot.DescribeProof.RootTypes.Proved

/-!
# A statement at the row that evaluates it (part L8, #2122)

A statement is evaluated by its own row at phase 0, or, where it moves a part
of a binding, by a second row over the values the first one held. `RowRead`
says of either row how its trees stand for those the source wrote. What the
grammar and the reading say of the source's statement then holds of the row's,
so one lemma for a form serves both rows (`opening_takes`).
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof

section Reads

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ} {bound : List (String × Owned)}
  {fn : SourceFn} {pos : SPos} {s0 s : Tree} {pm : PartMove} {rd : ActReads σ} {written : Tree → Tree}

/-- The row's statement `s` is the source's statement `s0` with the values `pm`
held in place of their moves, `written` gives the source's trees back, and an
expression of the row has the type of the one the source wrote. -/
structure RowRead (sp : SourceStateParams σ) (fn : SourceFn) (pos : SPos) (s0 : Tree) (pm : PartMove) (s : Tree)
    (rd : ActReads σ) (written : Tree → Tree) : Prop where
  back : RootTypes.Back s0 pm s
  same : written = pm.written
  exprs : ∀ e, rd.exprTy e = sp.exprTy fn pos (written e)

/-- A row that holds nothing evaluates the source's own statement. -/
theorem RowRead.own (stmt : s = s0.stmt) (exprs : rd.exprTy = sp.exprTy fn pos) :
    RowRead sp fn pos s0 RootTypes.noMove s rd id := by
  have same := RootTypes.written_none (m := RootTypes.noMove) rfl
  subst stmt
  exact ⟨⟨RootTypes.HeldAtoms.nil, rfl, (RootTypes.map_same fun k _ => same k).symm, .inl same⟩,
    funext fun t => (same t).symm, fun e => by rw [exprs] <;> rfl⟩

/-- Every row that the reading lists for a statement evaluates it so, unless the
statement returns, or destructures a place. -/
theorem RowRead.of_reads (reads : StateReading src prm sp bound) (hf : fn ∈ src.fns) {pt : SourcePt} {fuel : Nat}
    (stands : stmtAt fn.body pt.pos = some s0)
    (mem : (s, rd, fuel, pt.pos, written) ∈ rowReads prm sp src fn pt) (single : s0.stmt.prod ≠ "return_stmt")
    (apart : s0.stmt.prod = "let_stmt" → ∀ k ∈ s0.stmt.kids, k.prod ≠ "place") :
    ∃ pm, RowRead sp fn pt.pos s0 pm s rd written := by
  have unstaged : ∀ phase, listStage? prm src fn.name s0.stmt phase = none := by
    intro phase
    cases stage : listStage? prm src fn.name s0.stmt phase with
    | none => rfl
    | some x => exact absurd (RootTypes.stage_return stage).1 single
  unfold rowReads at mem
  rw [stands] at mem
  dsimp only at mem
  rcases List.mem_append.1 mem with mem | mem
  · rcases List.mem_cons.1 mem with eq | mem
    · simp only [Prod.mk.injEq] at eq
      obtain ⟨rfl, rfl, _, _, rfl⟩ := eq
      exact ⟨_, RowRead.own rfl rfl⟩
    · obtain ⟨m, hm, eq⟩ := List.mem_map.1 mem
      simp only [Prod.mk.injEq] at eq
      obtain ⟨rfl, rfl, _, _, rfl⟩ := eq
      have moves : partMove? (scopeAt fn pt.pos) s0.stmt = some m := by
        have hm := hm
        unfold heldMoves at hm
        rw [stands] at hm
        dsimp only at hm
        rw [unstaged] at hm
        exact statementMove_some (Option.mem_toList.1 hm)
      have held := RootTypes.held_reads (RootTypes.body_derived reads hf) stands hm
      exact ⟨m, RootTypes.second_back (RootTypes.root_of (RootTypes.stmt_derived reads hf stands))
        (fun x hx => ⟨(held x hx).1, (held x hx).2.1⟩) moves apart, rfl, fun _ => rfl⟩
  · split at mem
    · have eq := List.mem_singleton.1 mem
      simp only [Prod.mk.injEq] at eq
      have long := congrArg List.length eq.2.2.2.1
      simp at long
    · cases mem

/-- What the source's statement has, the row's has. -/
theorem back_found (b : RootTypes.Back s0 pm s) {q : String} {c : Tree}
    (there : s0.stmt.kids.find? (·.prod == q) = some c) :
    ∃ c', s.kids.find? (·.prod == q) = some c' ∧ pm.written c' = c := by
  rw [b.kids, RootTypes.find_back b.atoms] at there
  exact Option.map_eq_some_iff.1 there

theorem RowRead.found (r : RowRead sp fn pos s0 pm s rd written) {q : String} {c : Tree}
    (there : s0.stmt.kids.find? (·.prod == q) = some c) :
    ∃ c', s.kids.find? (·.prod == q) = some c' ∧ written c' = c := by
  rw [r.same]
  exact back_found r.back there

/-- So has a part of it, which is no atom and no callee. -/
theorem RowRead.inner (r : RowRead sp fn pos s0 pm s rd written) {k : Tree} {p : String} {cs : List Tree}
    (back : written k = .node p cs) (atom : p ≠ "atom") (callee : p ≠ "callee") {q : String} {c : Tree}
    (there : cs.find? (·.prod == q) = some c) :
    k.prod = p ∧ ∃ c', k.kids.find? (·.prod == q) = some c' ∧ written c' = c := by
  rw [r.same] at back ⊢
  have prod : k.prod = p := by rw [← RootTypes.written_prod r.back.atoms k, back] <;> rfl
  refine ⟨prod, ?_⟩
  have kids := RootTypes.kids_back (m := pm) (k := k) (by rw [prod]; exact atom) (by rw [prod]; exact callee)
  rw [back] at kids
  have kids : cs = k.kids.map pm.written := kids
  rw [kids, RootTypes.find_back r.back.atoms] at there
  exact Option.map_eq_some_iff.1 there

theorem RowRead.prod (r : RowRead sp fn pos s0 pm s rd written) (k : Tree) : (written k).prod = k.prod := by
  rw [r.same]
  exact RootTypes.written_prod r.back.atoms k

/-- The first part of the row's statement. -/
theorem RowRead.first (r : RowRead sp fn pos s0 pm s rd written) {c : Tree} {rest : List Tree}
    (kids : s0.stmt.kids = c :: rest) : ∃ c' rest', s.kids = c' :: rest' ∧ written c' = c := by
  rw [r.back.kids] at kids
  obtain ⟨c', rest', eq, back, _⟩ := List.map_eq_cons_iff.1 kids
  exact ⟨c', rest', eq, by rw [r.same]; exact back⟩

/-- The parts of a `let` that binds one name: its words are the source's. -/
theorem RowRead.binds (r : RowRead sp fn pos s0 pm s rd written) {x y z : Tok} {v : Tree}
    (kids : s0.stmt.kids = [.leaf x, .leaf y, .leaf z, v]) :
    ∃ v', s.kids = [.leaf x, .leaf y, .leaf z, v'] ∧ written v' = v := by
  rw [r.back.kids] at kids
  obtain ⟨a, _, eq, ha, kids⟩ := List.map_eq_cons_iff.1 kids
  obtain ⟨b, _, rfl, hb, kids⟩ := List.map_eq_cons_iff.1 kids
  obtain ⟨c, _, rfl, hc, kids⟩ := List.map_eq_cons_iff.1 kids
  obtain ⟨d, _, rfl, hd, kids⟩ := List.map_eq_cons_iff.1 kids
  obtain rfl := List.map_eq_nil_iff.1 kids
  refine ⟨d, ?_, by rw [r.same]; exact hd⟩
  rw [eq, RootTypes.written_word r.back.atoms ha, RootTypes.written_word r.back.atoms hb,
    RootTypes.written_word r.back.atoms hc]

/-- An expression or a place read alone is written back by its one part. -/
theorem RowRead.one (r : RowRead sp fn pos s0 pm s rd written) (k : Tree) :
    written (.node "expr" [k]) = .node "expr" [written k] := by
  rw [r.same]
  exact RootTypes.written_one k (by decide) (by decide)

theorem RowRead.place (r : RowRead sp fn pos s0 pm s rd written) (p : Tree)
    (free : ∀ t : Tok, p = .node "place" [.node "pbase" [.leaf t]] → pm.held.lookup t.text = none) :
    written (placeExpr p) = placeExpr (written p) := by
  rw [r.same]
  exact (RootTypes.written_expr _).trans (congrArg atomExpr (RootTypes.written_bare p free))

/-- A place whose written tree the source writes starts at no held binding. -/
theorem RowRead.free (r : RowRead sp fn pos s0 pm s rd written) {p : Tree}
    (fit : RootTypes.Each RootTypes.Fit (written p)) :
    ∀ t : Tok, p = .node "place" [.node "pbase" [.leaf t]] → pm.held.lookup t.text = none := fun t e =>
  RootTypes.not_held r.back.atoms (RootTypes.place_shape (x := t) (steps := []) r.back.atoms
    (by rw [← r.same]; exact fit) (by rw [e]; rfl)).2.2.2

/-- An expression of the row borrows a place only where the one the source wrote
for it does. -/
theorem RowRead.outright (r : RowRead sp fn pos s0 pm s rd written) (reads : StateReading src prm sp bound)
    (hf : fn ∈ src.fns) {e : Tree} (is : e.prod = "expr") (inside : (pos, written e) ∈ typedExprs fn)
    (none_ : borrowedOutright (written e) = none) : borrowedOutright e = none := by
  cases h : borrowedOutright e with
  | none => rfl
  | some q =>
    have shape : ∃ a, e = atomExpr a := by
      obtain ⟨ks, rfl⟩ := RootTypes.node_of is (by decide)
      have h' := h
      unfold borrowedOutright at h'
      split at h'
      · next o p kids =>
        have kids : ks = [.node "atom" [.node "borrow_expr" [o, p]]] := kids
        exact ⟨.node "atom" [.node "borrow_expr" [o, p]], by rw [kids] <;> rfl⟩
      · cases h'
    obtain ⟨a, rfl⟩ := shape
    rw [r.same] at inside none_
    exact h.symm.trans (outright_back reads hf r.back.atoms inside none_)

end Reads

end Kernel.FormsProof
