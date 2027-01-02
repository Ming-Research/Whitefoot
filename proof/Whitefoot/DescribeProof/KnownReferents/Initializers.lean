module

public import Whitefoot.DescribeProof.KnownReferents.Declarations
public import Whitefoot.DescribeProof.KnownReferents.SpotActs
public import Whitefoot.DescribeProof.KnownReferents.Syntax
public import Whitefoot.DescribeProof.RootTypes.Rowed

/-!
# Which initializers can declare a fixed reference (part L8, #2193)

An ordinary reference initializer is a single atom and moves no part.
Thus its expression is evaluated directly in the source scope. A call
result, including a starting call's result bound at a later join, cannot
be that initializer.
-/

@[expose] public section


namespace Kernel.DescribeProof.KnownReferents

open RootTypes (Back Own stmt_derived root_of found_prod scopeReads FromLet written_leaf)

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {consts : List (String × Owned)} {f : SourceFn} {q : SPos} {m : PartMove} {rd : ActReads σ}
  {s s0 rhs e k : Tree} {x : Tok} {rest : List Tree} {r R : String}

/-- Only a statement moving a part can have a replacement tree or read
the held operands. -/
def Direct (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn)
    (q : SPos) (s0 s : Tree) (rd : ActReads σ) : Prop :=
  (s = s0.stmt ∧ rd = scopeReads prm sp src f q) ∨
    ∃ e ∈ rowExprs s0.stmt, ∃ a ∈ operandsOf e, (movedPart? a).isSome = true

theorem fixed_direct (d : Direct prm sp src f q s0 s rd) {p : Tree}
    (init : FromLet s0.stmt q r p) (root : RootTypes.Root s0.stmt) :
    s = s0.stmt ∧ rd = scopeReads prm sp src f q := by
  rcases d with h | ⟨t, mem, a, operand, moved⟩
  · exact h
  obtain ⟨is, _, _, _, rhs, e, ak, _, _, right, expr, atom, ref⟩ := init
  obtain ⟨k, x, o, shape, _⟩ := RootTypes.let_shape root.derived.self is right
  have row : e ∈ rowExprs s0.stmt := by
    rw [shape]
    have kind := found_prod right
    obtain ⟨ks, rfl⟩ := RootTypes.node_of kind (by decide)
    have found : ks.find? (·.prod == "expr") = some e := expr
    simp [rowExprs, Tree.prod, Tree.kids, letRights]
    exact found
  cases RootTypes.let_one is mem row
  unfold operandsOf at operand
  rw [atom] at operand
  cases List.mem_singleton.1 operand
  unfold referredPlace? at ref
  split at ref
  · next amp place hk =>
    have hk : ak = [.node "borrow_expr" [amp, place]] := hk
    subst ak
    cases moved
  · next base hk =>
    have hk : ak = [.node "place" [base]] := hk
    subst ak
    cases moved
  · cases ref

/-- The two obligations of an ordinary declaration: its operands are
source operands, and if it is fixed it takes a reference of the source and has
the single atom and the scope needed to pair its last two acts. -/
structure Initializer (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn)
    (q : SPos) (m : PartMove) (rd : ActReads σ) (s0 rhs e : Tree) (r : String) : Prop where
  args : Args (Operand f q m) e
  site : AtStmt f r q
  fixed : (sourceFixes prm src sp f).Whole r → rd = scopeReads prm sp src f q ∧
    s0.stmt.kids.find? (·.prod == "ordinary_let_rhs") = some rhs ∧ (∃ p, FromLet s0.stmt q r p) ∧
      ∃ ak, e.kids = [.node "atom" ak]

theorem Initializer.call (h : Initializer prm sp src f q m rd s0 rhs e r)
    {ck : List Tree} (eq : e.kids = [.node "call" ck]) : ¬ (sourceFixes prm src sp f).Whole r := by
  intro whole
  obtain ⟨_, _, _, _, atom⟩ := h.fixed whole
  have bad : ("atom" : String) = "call" := congrArg Tree.prod (List.cons.inj (atom.symm.trans eq)).1
  exact absurd bad (by decide)

theorem Initializer.declared (h : Initializer prm sp src f q m rd s0 rhs e r)
    {dc : DeclaredCall σ} (eq : declaredCall? prm sp src f.name e = some dc) : ¬ (sourceFixes prm src sp f).Whole r := by
  intro whole
  obtain ⟨_, _, _, _, atom⟩ := h.fixed whole
  unfold declaredCall? callOf instanceOf? at eq
  rw [atom] at eq
  cases eq

theorem Initializer.object (h : Initializer prm sp src f q m rd s0 rhs e r)
    {obj : ObjectOp × List Tree} (eq : objectOf prm src e = some obj) : ¬ (sourceFixes prm src sp f).Whole r := by
  intro whole
  obtain ⟨_, _, _, _, atom⟩ := h.fixed whole
  rw [objectOf, atom] at eq
  cases eq

variable (reads : StateReading src prm sp consts) (hf : f ∈ src.fns) (hs : stmtAt f.body q = some s0)
  (b : Back s0 m s)
include reads hf hs b

theorem right_args {n : String} (is : s.prod = "let_stmt") (part : n ∈ letRights) (notAtom : n ≠ "atom")
    (notCallee : n ≠ "callee") (right : s.kids.find? (·.prod == n) = some rhs)
    (expr : rhs.kids.find? (·.prod == "expr") = some e) : Args (Operand f q m) e := by
  have R := root_of (stmt_derived reads hf hs)
  have original := b.prod.symm.trans is
  have rhs0 := b.find right
  have expr0 := b.inner (by rw [found_prod right]; exact notAtom) (by rw [found_prod right]; exact notCallee) expr
  have own := (RootTypes.right_own R original (List.mem_of_find?_eq_some rhs0)
    (by rw [found_prod rhs0]; exact part)).kid R (List.mem_of_find?_eq_some expr0) (by rw [found_prod expr0]; decide)
  exact seen_args b.atoms (stmt_seen reads hf hs (by rw [original]; decide) (by rw [original]; decide) own)
    (found_prod expr)

theorem ordinary_init (direct : Direct prm sp src f q s0 s rd) (is : s.prod = "let_stmt")
    (kids : s.kids = k :: .leaf x :: rest) (right : s.kids.find? (·.prod == "ordinary_let_rhs") = some rhs)
    (expr : rhs.kids.find? (·.prod == "expr") = some e) :
    Initializer prm sp src f q m rd s0 rhs e (binderName x.text q) := by
  have original := b.prod.symm.trans is
  have root := root_of (stmt_derived reads hf hs)
  have rhs0 := b.find right
  obtain ⟨_, y, _, shape, _, _, binds⟩ := RootTypes.name_after root original (List.mem_of_find?_eq_some rhs0)
    (by rw [found_prod rhs0]; decide)
  have kids0 := b.kids
  rw [shape, kids, List.map_cons, List.map_cons, written_leaf] at kids0
  have eq : y = x := by
    have word := (List.cons.inj (List.cons.inj kids0).2).1
    cases word
    rfl
  subst y
  have site : AtStmt f (binderName x.text q) q := ⟨s0, x.text, hs, .inl ⟨by rw [binds]; exact List.mem_cons_self, rfl⟩⟩
  refine ⟨right_args reads hf hs b is (by decide) (by decide) (by decide) right expr, site, ?_⟩
  intro whole
  rcases whole_local reads hf whole site hs with bad | ⟨p, init⟩ | ⟨_, _, _, arm⟩
  · rw [original] at bad
    exact absurd bad (by decide)
  rotate_left
  · exact absurd (RootTypes.binder_position arm) (by simp)
  obtain ⟨same, scope⟩ := fixed_direct direct init root
  rw [same] at right
  have origin : ∃ p, FromLet s0.stmt q (binderName x.text q) p := ⟨p, init⟩
  obtain ⟨_, _, _, _, _, _, ak, _, _, right', expr', atom, _⟩ := init
  cases right.symm.trans right'
  cases expr.symm.trans expr'
  exact ⟨scope, right, origin, ak, atom⟩

theorem joined_clear (direct : Direct prm sp src f q s0 s rd) {y : String} {ck : List Tree}
    (found : spawnBinding? s = some (y, ck)) : ¬ (sourceFixes prm src sp f).Whole (binderName y q) := by
  have self := RootTypes.stmt_same (s := s) (by rw [b.prod]; exact RootTypes.stmt_bare_at reads hf hs)
  obtain ⟨is, _, _, _, _, _, kids, rfl, right, expr, call⟩ := RootTypes.spawn_let found self
  exact (ordinary_init reads hf hs b direct is kids right expr).call call

omit b in
theorem initialized {sig : EntrySig σ} (entry : sp.entry f = some sig) (formed : sig.formed = true)
    (names : RowNames prm src sp f q m rd) (is : s0.stmt.prod = "let_stmt")
    (init : Initializer prm sp src f q m rd s0 rhs e r) (expr : rhs.kids.find? (·.prod == "expr") = some e)
    {fuel : Nat} {name v : String} {acts : List (Act σ)}
    (made : exprActs prm sp src rd σ.truth fuel name e = some (acts, v)) (y : String) :
    Walks (sourceFixes prm src sp f) (acts ++ [.declare y r v s!"{q}.{0} {"version"}"]) := by
  by_cases fixed : (sourceFixes prm src sp f).Whole r
  · obtain ⟨rfl, right, ⟨p0, origin⟩, _⟩ := init.fixed fixed
    rcases fixed with ⟨_, point⟩ | part | run
    · exact fixed_declaration reads hf entry formed hs is init.site right expr point made y
    · have part : PartOf (prm.storage src) f r := part
      have version : Version f r s!"{q}.{0} {"version"}" :=
        .inr ⟨q, s0, init.site, hs, .inl ⟨.inr ⟨p0, origin⟩, by rw [is]; rfl⟩⟩
      have walks := expr_walks (source_inputs reads hf names) init.args made
      refine .bound walks ⟨_, _, _, _, rfl, version, fun R point => part_apart reads hf part R point, fun R path spot => ?_,
        fun run => (RunOf.no_part reads hf run part).elim⟩ .nil
      obtain ⟨_, p, payload, z, b, steps, S, off, below, rfl, rfl⟩ := spot_site reads hf spot init.site hs
      have from_ : FromLet s0.stmt q r p ∧ payload = [] := by
        rcases S.from_ with h | arm
        · exact h
        · exact (arm_apart reads hf hs arm (.inr ⟨p0, origin⟩)).elim
      obtain ⟨let_, rfl⟩ := from_
      obtain ⟨_, _, _, _, _, _, ak, _, _, right', expr', atom, refers⟩ := let_
      cases right.symm.trans right'
      cases expr.symm.trans expr'
      rw [exprActs, atom] at made
      change atomActs (scopeReads prm sp src f q) name fuel (.node "atom" ak) = some (acts, v) at made
      exact S.atom_spot off below refers made
    · have run : RunOf (prm.storage src) f r := run
      obtain ⟨_, p, payload, z, b, steps, S, on⟩ := run_site reads hf run init.site hs
      have from_ : FromLet s0.stmt q r p ∧ payload = [] := by
        rcases S.from_ with h | arm
        · exact h
        · exact (arm_apart reads hf hs arm (.inr ⟨p0, origin⟩)).elim
      obtain ⟨let_, rfl⟩ := from_
      have version : Version f r s!"{q}.{0} {"version"}" :=
        .inr ⟨q, s0, init.site, hs, .inl ⟨.inr ⟨p, let_⟩, by rw [is]; rfl⟩⟩
      have walks := expr_walks (source_inputs reads hf names) init.args made
      obtain ⟨_, _, _, _, _, _, ak, kids, _, right', expr', atom, refers⟩ := let_
      cases right.symm.trans right'
      cases expr.symm.trans expr'
      rw [exprActs, atom] at made
      change atomActs (scopeReads prm sp src f q) name fuel (.node "atom" ak) = some (acts, v) at made
      have selector : ∀ amp d, ak = [.node "borrow_expr" [amp, p]] → runBorrow? p = none →
          descriptorBorrow? (prm.storage src) p = some d →
            ∀ s, p.kids.getLast? = some s → prm.key src s = none ∧ prm.measure src s = none := by
        intro amp d hak bare desc
        obtain ⟨_, _, map⟩ := RootTypes.map_read reads hf
        obtain ⟨_, _, own, isExpr, _⟩ :=
          RootTypes.let_typed reads hf map.toMapGiven (mem_bodyPositions hs) hs is kids right expr
        have listed := RootTypes.own_expr reads hf (mem_bodyPositions hs) hs (by rw [is]; decide) (by rw [is]; decide)
          own isExpr
        have outright : borrowedOutright e = some p := by
          unfold borrowedOutright
          rw [atom, hak]
          simp [bare]
        obtain ⟨_, _, _, _, _, _, last⟩ := reads.places.descriptors f hf (q, e) listed p d outright desc
        exact last
      have gives := atom_run (F := sourceFixes prm src sp f) refers (fun none_ => S.names reads hf none_)
        (S.inside reads hf on) selector made
      exact .bound walks ⟨_, _, _, _, rfl, version, fun R point => RunOf.no_points reads hf run R point,
        fun _ _ spot => (RunOf.no_part reads hf run ⟨_, _, spot⟩).elim, fun _ => gives⟩ .nil
  · exact (expr_walks (source_inputs reads hf names) init.args made).append (walks_one fixed)

end Kernel.DescribeProof.KnownReferents
