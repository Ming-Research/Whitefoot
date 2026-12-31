module

public import Whitefoot.DescribeProof.Forms.PlainTrees
public import Whitefoot.DescribeProof.RootTypes.Taken

/-!
# The names a result list binds (part L8, #2122)

A `let` of a call's results writes two names or more (`tuple_two`). Where the
call is one of a library or host function, its results are the fields of its one
value in the order of the names (`results_in_order`): the reading says so of the
source's calls (`StateReading.instanceResults`), and the row's call has the
source's callee.
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open DeliveryProof DescribeProof

/-! ## The names -/

/-- A name is no punctuation. -/
theorem name_text {w : String}
    (formed : (match formSegment 0 (bytesOf w) with
      | Except.ok [u] => u.shape == Shape.punct
      | _ => false) = true)
    (plain : w.toList.head? ≠ some '@') {x : Tok} (low : x.shape = .lower) (readable : x.readable = true) : x.text ≠ w := fun same => by
  have punct := RootTypes.readable_text formed plain readable same
  rw [low] at punct
  cases punct

theorem close_formed :
    (match formSegment 0 (bytesOf ")") with
     | Except.ok [u] => u.shape == Shape.punct
     | _ => false) = true := by
  decide +kernel

/-- Two names with a comma between them are both bound. -/
theorem names_two {s0 : Tree} (is : s0.stmt.prod = "let_stmt") {k : String} (form : formOf s0.stmt = some (k, "tuple"))
    {a p x c y : Tok} {rest : List Tree}
    (kids : s0.stmt.kids = .leaf a :: .leaf p :: .leaf x :: .leaf c :: .leaf y :: rest)
    (nx : x.text ≠ ")") (nc : c.text ≠ ")") (ny : y.text ≠ ")") (lx : x.shape = .lower) (ly : y.shape = .lower) :
    2 ≤ (bindsAfter s0).length := by
  obtain ⟨F, reads, names⟩ : ∃ F : Tree → Option String,
      (∀ t : Tok, F (.leaf t) = if t.shape == .lower then some t.text else none) ∧
        bindsAfter s0 = ((s0.stmt.kids.drop 2).takeWhile fun k => !k.isLeafOf ")").filterMap F := by
    refine ⟨fun k => match k with
      | .leaf t => if t.shape == .lower then some t.text else none
      | .node _ _ => none, fun _ => rfl, ?_⟩
    unfold bindsAfter
    dsimp only
    rw [is, form] <;> rfl
  have open_ : ∀ {t : Tok}, t.text ≠ ")" → (!(Tree.leaf t).isLeafOf ")") = true := fun {t} ne => by
    simp [Tree.isLeafOf, ne]
  have named : ∀ {t : Tok}, t.shape = .lower → F (.leaf t) = some t.text := fun {t} low => by
    rw [reads, low]
    rfl
  rw [names, kids, List.drop_succ_cons, List.drop_succ_cons, List.drop_zero,
    List.takeWhile_cons_of_pos (p := fun k : Tree => !k.isLeafOf ")") (a := .leaf x) (open_ nx),
    List.takeWhile_cons_of_pos (p := fun k : Tree => !k.isLeafOf ")") (a := .leaf c) (open_ nc),
    List.takeWhile_cons_of_pos (p := fun k : Tree => !k.isLeafOf ")") (a := .leaf y) (open_ ny),
    List.filterMap_cons_some (named lx)]
  cases at_ : F (.leaf c) with
  | none =>
    rw [List.filterMap_cons_none at_, List.filterMap_cons_some (named ly), List.length_cons, List.length_cons]
    omega
  | some _ =>
    rw [List.filterMap_cons_some at_, List.filterMap_cons_some (named ly), List.length_cons, List.length_cons,
      List.length_cons]
    omega

/-- A `let` of a call's results binds two names or more [GRAM-4]. -/
theorem tuple_two {s0 : Tree} (derived : RootTypes.Each RootTypes.Derived s0.stmt) (is : s0.stmt.prod = "let_stmt")
    {w : String} (form : formOf s0.stmt = some (w, "tuple")) : 2 ≤ (bindsAfter s0).length := by
  obtain ⟨ks, eq⟩ := RootTypes.node_of is (by decide)
  have readable : ∀ t, Tree.leaf t ∈ ks → t.readable = true := fun t mem =>
    (derived.kid (k := .leaf t) (by rw [eq]; exact mem)).self
  have grown : RootTypes.Derived (.node "let_stmt" ks) := by
    rw [← eq]
    exact derived.self
  have one : formOf (.node "let_stmt" ks) = some (w, "tuple") := by
    rw [← eq]
    exact form
  obtain ⟨pr, hp, hk⟩ := grown
  rw [rhs_of chk_let hp] at hk
  obtain ⟨_, _, rfl, h1, rest1⟩ := inv_seqCons hk
  obtain ⟨a, rfl, _⟩ := inv_term h1
  obtain ⟨_, _, rfl, h2, rest2⟩ := inv_seqCons rest1
  obtain rfl := inv_seqNil rest2
  obtain ⟨z, there, h2⟩ := inv_alt h2
  simp only [letOthers, List.mem_cons, List.not_mem_nil, or_false] at there
  rcases there with rfl | rfl | rfl
  · unfold letBind at h2
    obtain ⟨_, _, rfl, h3, _⟩ := inv_seqCons h2
    obtain ⟨x, rfl, sx⟩ := inv_term h3
    have low : x.shape = .lower := eq_of_beq (Bool.and_eq_true_iff.1 sx).1
    have ne : x.text ≠ "(" := name_text RootTypes.paren_formed (by decide) low (readable x (by simp))
    exact absurd one (by simp [formOf, ne, low])
  · obtain ⟨_, _, rfl, h3, rest3⟩ := inv_seqCons h2
    obtain ⟨p, rfl, _⟩ := inv_term h3
    obtain ⟨_, _, rfl, h4, rest4⟩ := inv_seqCons rest3
    obtain ⟨x, rfl, sx⟩ := inv_term h4
    obtain ⟨_, last, rfl, h5, _⟩ := inv_seqCons rest4
    obtain ⟨_, more, rfl, h6, _⟩ := inv_plus h5
    obtain ⟨_, _, rfl, h7, rest7⟩ := inv_seqCons h6
    obtain ⟨c, rfl, sc⟩ := inv_term h7
    obtain ⟨_, _, rfl, h8, rest8⟩ := inv_seqCons rest7
    obtain ⟨y, rfl, sy⟩ := inv_term h8
    obtain rfl := inv_seqNil rest8
    have lx : x.shape = .lower := eq_of_beq (Bool.and_eq_true_iff.1 sx).1
    have ly : y.shape = .lower := eq_of_beq (Bool.and_eq_true_iff.1 sy).1
    refine names_two (a := a) (p := p) (x := x) (c := c) (y := y) (rest := more ++ last) is form
      (by rw [eq]; simp [Tree.kids]) (name_text close_formed (by decide) lx (readable x (by simp))) (fun same => ?_)
      (name_text close_formed (by decide) ly (readable y (by simp))) lx ly
    rw [text_of_fixed sc] at same
    exact absurd same (by decide)
  · obtain ⟨_, _, rfl, h3, _⟩ := inv_seqCons h2
    obtain ⟨z, there, h3⟩ := inv_alt h3
    simp only [List.mem_cons, List.not_mem_nil, or_false] at there
    rcases there with rfl | rfl
    · obtain ⟨t, rfl, st⟩ := inv_term h3
      have upper : t.shape = .upper := eq_of_beq st
      have ne : t.text ≠ "(" := fun same => by
        have punct := RootTypes.readable_text RootTypes.paren_formed (by decide) (readable t (by simp)) same
        rw [upper] at punct
        cases punct
      exact absurd one (by simp [formOf, ne, upper])
    · obtain ⟨_, cs, rfl, _, _⟩ := inv_ref h3
      exact absurd one (by simp [formOf])

/-! ## The order of the results -/

section Order

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source}
  {bound : List (String × Owned)} {m : PartMove}

/-- What a call of an instance names, by what its callee resolves to. -/
theorem instance_is (caller : String) (ck : List Tree) :
    instanceOf? prm src caller none (.node "expr" [.node "call" ck]) =
      if (hasLeaf ck "musttail" || hasLeaf ck "spawn") = true then none
      else match resolveCall prm src (.node "call" ck) with
        | .external _ => (instanceAt prm caller (.node "call" ck)).map fun t => (t, (callArgs ck).map (·.2))
        | _ => none := by
  have marks : (["musttail", "spawn"].any fun m => hasLeaf ck m != ((none : Option String) == some m)) =
      (hasLeaf ck "musttail" || hasLeaf ck "spawn") := by simp
  rw [← marks]
  rfl

/-- A call whose parts are read back names the same instance. -/
theorem instance_back (atoms : RootTypes.HeldAtoms m.held) {caller : String} {ck : List Tree} {t : CallTarget}
    {as : List Tree} (inst : instanceOf? prm src caller none (.node "expr" [.node "call" ck]) = some (t, as)) :
    ∃ as0, instanceOf? prm src caller none (.node "expr" [.node "call" (ck.map m.written)]) = some (t, as0) := by
  rw [instance_is] at inst ⊢
  rw [RootTypes.leaf_back atoms, RootTypes.leaf_back atoms, RootTypes.resolve_written atoms,
    RootTypes.instance_written atoms]
  by_cases marks : (hasLeaf ck "musttail" || hasLeaf ck "spawn") = true
  · rw [ite_eq_left marks] at inst
    cases inst
  · rw [ite_eq_right marks] at inst ⊢
    cases res : resolveCall prm src (.node "call" ck) with
    | external _ =>
      rw [res] at inst
      dsimp only at inst ⊢
      obtain ⟨_, at_, eq⟩ := Option.map_eq_some_iff.1 inst
      cases eq
      rw [at_]
      exact ⟨_, rfl⟩
    | _ =>
      rw [res] at inst
      cases inst

/-- Each result that a library or host function declares is the field of its
index in the type of the call's result, where a result list binds them. -/
theorem results_in_order {fn : SourceFn} {pos : SPos} {s0 s : Tree} (reads : StateReading src prm sp bound)
    (hf : fn ∈ src.fns) (hs : stmtAt fn.body pos = some s0) (back : RootTypes.Back s0 m s)
    (is : s.prod = "let_stmt") (tuple : (formOf s).any (·.2 == "tuple") = true) {c : Tree}
    (find : s.kids.find? (·.prod == "call") = some c) {t : CallTarget} {as : List Tree}
    (inst : instanceOf? prm src fn.name none (.node "expr" [c]) = some (t, as)) {d : DeclaredFn σ}
    (declared : sp.declared t.name = some d) (long : (bindsAfter s).length = d.ctx.results.length) :
    ∀ (k : Nat) (r : String), (d.ctx.results.map (·.1))[k]? = some r → (σ.field d.resultTy r).map (·.1) = some k := by
  have is0 : s0.stmt.prod = "let_stmt" := back.prod.symm.trans is
  have derived := RootTypes.stmt_derived reads hf hs
  have root := RootTypes.root_of derived
  have found0 := back.find find
  have isCall := RootTypes.found_prod found0
  have several : d.ctx.results.length ≠ 1 := by
    obtain ⟨o, form⟩ : ∃ o, formOf s = some (o, "tuple") := by
      cases form : formOf s with
      | none =>
        rw [form] at tuple
        cases tuple
      | some o =>
        rw [form] at tuple
        obtain ⟨o, l⟩ := o
        have named : l = "tuple" := eq_of_beq (show (l == "tuple") = true from tuple)
        exact ⟨o, by rw [named]⟩
    have two := tuple_two derived is0 ((RootTypes.form_back back is).symm.trans form)
    rw [← RootTypes.tuple_binds back is tuple] at two
    omega
  obtain ⟨ck, rfl⟩ := RootTypes.node_of (RootTypes.found_prod find) (by decide)
  have shape : m.written (.node "call" ck) = .node "call" (ck.map m.written) :=
    RootTypes.written_node (by decide) (by decide)
  obtain ⟨as0, inst0⟩ := instance_back back.atoms inst
  have own := (RootTypes.Own.self (t := s0.stmt) (by rw [is0]; decide)).kid root (List.mem_of_find?_eq_some found0)
    (by rw [isCall]; decide)
  have there : (pos, atomExpr (m.written (.node "call" ck))) ∈ typedExprs fn := by
    refine Listed.typed_at (mem_bodyPositions hs) hs ?_
    rw [Listed.no_guard (by rw [is0]; decide) (RootTypes.no_when derived (by rw [is0]; decide))]
    exact Listed.trees_atom own (.inr isCall)
  rw [shape] at there
  exact reads.instanceResults fn hf _ there t as0 d inst0 declared several

end Order

end FormsProof

end Kernel
