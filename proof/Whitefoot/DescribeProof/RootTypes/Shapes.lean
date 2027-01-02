module

public import Whitefoot.BodyPositions
public import Whitefoot.DescribeProof.RootTypes.Backed
public import Whitefoot.DescribeProof.RootTypes.Referents

/-!
# The bindings a statement writes (#2031)

What the grammar says of the statements that bind names: a `let` has one part
that says what it takes (`let_alone`), so its form is the one that part has
(`let_right`, `let_place`), and a `match` has a block for each arm.
-/

@[expose] public section


namespace Kernel.DescribeProof.RootTypes

open DeliveryProof (production_mem kid_ref inv_seqCons inv_seqNil inv_term inv_alt)
open StateProof StateProof.Extend

/-- The part of a `let` that says what it takes is its only one. -/
theorem let_alone {s k : Tree} (h : Derived s) (is : s.prod = "let_stmt") (mem : k ∈ s.kids)
    (part : letParts.contains k.prod = true) {q : String} (hq : letParts.contains q = true) (ne : q ≠ k.prod) :
    s.kids.find? (·.prod == q) = none := by
  cases found : s.kids.find? (·.prod == q) with
  | none => rfl
  | some k' =>
    obtain ⟨ks, rfl⟩ := node_of is (by decide)
    have same : k' = k := one_kid (S := letParts) (by decide) let_parts h (List.mem_of_find?_eq_some found) mem
      (by rw [found_prod found]; exact hq) part
    exact absurd (by rw [← same]; exact (found_prod found).symm) ne

theorem right_part : ∀ q ∈ letRights, letParts.contains q = true := by decide

/-- A `let` that takes a place starts with the type whose parts it names. -/
theorem let_apart {s p : Tree} (R : Root s) (is : s.prod = "let_stmt") (mem : p ∈ s.kids) (place : p.prod = "place") :
    ∃ k first rest, s = .node "let_stmt" (.leaf k :: first :: rest) ∧
      ((∃ t, first = .leaf t ∧ t.shape = .upper ∧ t.text ≠ "(") ∨ ∃ tl, first = .node "type_path" tl) := by
  obtain ⟨ks, rfl⟩ := node_of is (by decide)
  obtain ⟨l, rfl⟩ := node_of place (by decide)
  have mem : Tree.node "place" l ∈ ks := mem
  have words : ∀ t, Tree.leaf t ∈ ks → t.readable = true := fun t ht => (R.derived.kid (k := .leaf t) ht).self
  obtain ⟨pr, hp, shape⟩ := R.derived.self
  have rhs : pr.rhs = .seq [.k "let", .alt [
      .seq [.term .ident, .k "=", .alt [.r "ordinary_let_rhs", .r "propagate_let_rhs", .r "value_match", .r "value_if"]],
      .seq [.k "(", .term .ident, .plus (.seq [.k ",", .term .ident]), .k ")", .k "=", .r "call", .k ";"],
      .seq [.alt [.term .typeid, .r "type_path"], .k "(",
        .opt (.alt [.seq [.r "fieldbind_list", .opt (.seq [.k ",", .k ".."])], .k ".."]), .k ")", .k "=",
        .opt (.k "move"), .r "place", .k ";"]]] :=
    DeliveryProof.rhs_of (n := "let_stmt") (by decide +kernel) hp
  rw [rhs] at shape
  obtain ⟨_, _, rfl, h1, t1⟩ := inv_seqCons shape
  obtain ⟨k, rfl, _⟩ := inv_term h1
  obtain ⟨m, _, rfl, h2, t2⟩ := inv_seqCons t1
  cases inv_seqNil t2
  obtain ⟨y, hy, g⟩ := inv_alt h2
  have mem : Tree.node "place" l ∈ m := by
    rcases List.mem_append.1 mem with mem | mem
    · cases List.mem_singleton.1 mem
    · rwa [List.append_nil] at mem
  have named := kid_ref g mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl
  · exact absurd named (by decide +kernel)
  · exact absurd named (by decide +kernel)
  · obtain ⟨first, rest, rfl, g1, _⟩ := inv_seqCons g
    obtain ⟨z, hz, g2⟩ := inv_alt g1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · obtain ⟨t, rfl, type_⟩ := inv_term g2
      have upper : t.shape = .upper := eq_of_beq type_
      exact ⟨k, .leaf t, rest ++ [], rfl, .inl ⟨t, rfl, upper, fun e => by
        have p := readable_text paren_formed (by decide) (words t (by simp)) e
        rw [upper] at p
        cases p⟩⟩
    · obtain ⟨tl, rfl⟩ := ref_one g2
      exact ⟨k, .node "type_path" tl, rest ++ [], rfl, .inr ⟨tl, rfl⟩⟩

/-- A `let` that takes a place is a destructuring. -/
theorem let_place {s p : Tree} (R : Root s) (is : s.prod = "let_stmt") (mem : p ∈ s.kids) (place : p.prod = "place") :
    formOf s = some ("let_stmt", "destructure") := by
  obtain ⟨k, first, rest, rfl, ⟨t, rfl, upper, paren⟩ | ⟨tl, rfl⟩⟩ := let_apart R is mem place
  · simp [formOf, upper, paren]
  · simp [formOf]

/-- The place a `let` takes apart is the first it has. -/
theorem place_found {s p : Tree} (R : Root s) (is : s.prod = "let_stmt") (mem : p ∈ s.kids) (place : p.prod = "place") :
    s.kids.find? (·.prod == "place") = some p := by
  cases h : s.kids.find? (·.prod == "place") with
  | none => exact absurd (beq_iff_eq.2 place) (List.find?_eq_none.1 h p mem)
  | some p2 =>
    obtain ⟨ks, rfl⟩ := node_of is (by decide)
    rw [one_kid (S := letParts) (by decide) let_parts R.derived.self (List.mem_of_find?_eq_some h) mem
      (by rw [found_prod h]; decide) (by rw [place]; decide)]

theorem binds_production : ∀ p ∈ grammar, p.name = "fieldbind_list" →
    ∀ q ∈ DeliveryProof.refsE p.rhs, q = "fieldbind" := by decide +kernel

/-- The nodes of a list of field binders are the binders. -/
theorem list_binder {l : List Tree} {b : Tree} (h : Derived (.node "fieldbind_list" l)) (mem : b ∈ l)
    (node : b.kids ≠ []) : b.prod = "fieldbind" := by
  obtain ⟨pr, hp, shape⟩ := h
  have hm := production_mem hp
  cases b with
  | leaf _ => exact absurd rfl node
  | node q ks => exact binds_production pr hm.1 hm.2 q (kid_ref shape mem)

def binderLists : List String := ["fieldbind_list"]

theorem let_lists : (grammar.all fun pr => pr.name != "let_stmt" || decide (mostE binderLists pr.rhs ≤ 1)) = true := by
  decide +kernel

/-- A destructuring binds each name its field binders write. -/
theorem part_after {s0 p fb : Tree} (R : Root s0.stmt) (is : s0.stmt.prod = "let_stmt") (mem : p ∈ s0.stmt.kids)
    (place : p.prod = "place") (hb : fb ∈ (s0.stmt.kids.filter (·.prod == "fieldbind_list")).flatMap Tree.kids)
    {fld b : Tok} {y : Tree} (hk : fb.kids = [.leaf fld, y, .leaf b]) : b.text ∈ bindsAfter s0 := by
  obtain ⟨fl, hl, hfb⟩ := List.mem_flatMap.1 hb
  obtain ⟨hl, isList⟩ := List.mem_filter.1 hl
  have isList := eq_of_beq isList
  have found : s0.stmt.kids.find? (·.prod == "fieldbind_list") = some fl := by
    cases h : s0.stmt.kids.find? (·.prod == "fieldbind_list") with
    | none => exact absurd (beq_iff_eq.2 isList) (List.find?_eq_none.1 h fl hl)
    | some fl' =>
      obtain ⟨ks, e⟩ := node_of is (by decide)
      have d := R.derived.self
      have mem' := List.mem_of_find?_eq_some h
      rw [e] at d mem' hl
      rw [one_kid (S := binderLists) (by decide) let_lists d mem' hl (by rw [found_prod h]; decide)
        (by rw [isList]; decide)]
  obtain ⟨l, rfl⟩ := node_of isList (by decide)
  have isBind := list_binder (R.derived.kid hl).self hfb (by rw [hk]; exact List.cons_ne_nil _ _)
  have names : bindsAfter s0 = match s0.stmt.kids.find? (·.prod == "fieldbind_list") with
      | some fl => (fl.kids.filter (·.prod == "fieldbind")).filterMap fun fb =>
          match fb.kids with
          | [_, _, .leaf b] => some b.text
          | _ => none
      | none => [] := by
    unfold bindsAfter
    dsimp only
    rw [is, let_place R is mem place] <;> rfl
  rw [names, found]
  refine List.mem_filterMap.2 ⟨fb, List.mem_filter.2 ⟨hfb, beq_iff_eq.2 isBind⟩, ?_⟩
  show (match fb.kids with
    | [_, _, .leaf b] => some b.text
    | _ => none) = some b.text
  rw [hk] <;> rfl

/-- The words of a `let` of one name. -/
theorem name_after {s0 r : Tree} (R : Root s0.stmt) (is : s0.stmt.prod = "let_stmt") (mem : r ∈ s0.stmt.kids)
    (right : r.prod ∈ letRights) : ∃ k x o, s0.stmt = .node "let_stmt" [.leaf k, .leaf x, .leaf o, r] ∧
      x.shape = .lower ∧ x.readable = true ∧ bindsAfter s0 = [x.text] := by
  obtain ⟨k, x, o, shape, low⟩ := let_right R.derived.self is mem right
  have shaped : x.readable = true := (R.derived.kid (k := .leaf x) (by rw [shape]; simp [Tree.kids])).self
  exact ⟨k, x, o, shape, low, shaped, let_binds shape low shaped⟩

theorem right_own {s r : Tree} (R : Root s) (is : s.prod = "let_stmt") (mem : r ∈ s.kids) (right : r.prod ∈ letRights) :
    Own s r := by
  refine own_child R.small (Own.self (by rw [is]; decide)) mem (rights_live _ right).1 ?_
  unfold Listed.nestedIn
  rw [(rights_live _ right).2, is] <;> rfl

theorem value_right {s v : Tree} (h : valueForm? s = some v) : s.prod = "let_stmt" ∧ v ∈ s.kids ∧ v.prod ∈ letRights := by
  unfold valueForm? at h
  split at h
  · next is =>
    refine ⟨eq_of_beq is, List.mem_of_find?_eq_some h, ?_⟩
    have kind : (v.prod == "value_if" || v.prod == "value_match") = true := by have is := List.find?_some h; exact is
    rcases Bool.or_eq_true_iff.1 kind with e | e <;> rw [eq_of_beq e] <;> decide
  · cases h

/-- The statement that takes a conditional's or a `match`'s value is a `let` of
one name. -/
theorem init_binding {src : Source} {prm : RowParams} {σ : StateSetting} {sp : SourceStateParams σ}
    {bound : List (String × Owned)} {f : SourceFn} (reads : StateReading src prm sp bound) (hf : f ∈ src.fns)
    {pos q : SPos} {x : String} (h : enclosingInit f.body pos = some (q, x)) :
    ∃ s v, stmtAt f.body q = some s ∧ valueForm? s.stmt = some v ∧ bindsAfter s = [x] := by
  unfold enclosingInit at h
  obtain ⟨at_, _, found⟩ := List.exists_of_findSome?_eq_some h
  cases hs : stmtAt f.body at_ with
  | none =>
    rw [hs] at found
    cases found
  | some s0 =>
    rw [hs] at found
    dsimp only at found
    split at found
    · next v k y rest value hk =>
      cases found
      obtain ⟨is, mem, right⟩ := value_right value
      obtain ⟨k', y', o, shape, _, _, binds⟩ := name_after (root_of (stmt_derived reads hf hs)) is mem right
      have same : y' = y := by
        rw [shape] at hk
        have e := (List.cons.inj (List.cons.inj hk).2).1
        cases e
        rfl
      subst same
      exact ⟨s0, v, hs, value, binds⟩
    · cases found

theorem init_root {src : Source} {prm : RowParams} {σ : StateSetting} {sp : SourceStateParams σ}
    {bound : List (String × Owned)} {f : SourceFn} (reads : StateReading src prm sp bound) (hf : f ∈ src.fns)
    {pos q : SPos} {x : String} (h : enclosingInit f.body pos = some (q, x)) : binderName x q ∈ bindingRoots f := by
  obtain ⟨s, _, hs, _, binds⟩ := init_binding reads hf h
  refine introduced_root (e := (x, binderName x q)) (mem_bodyPositions hs) hs (.inl ⟨?_, rfl⟩)
  rw [binds]
  exact List.mem_cons_self

/-! ## A `match` -/

/-- The tree whose arms a `match` has. -/
def matched (s : Tree) : Tree := (valueForm? s).getD s

theorem matched_kind {s : Tree} (h : (testKind? s).getD s.prod = "match_stmt") :
    (matched s).prod = "match_stmt" ∨ (matched s).prod = "value_match" := by
  unfold testKind? at h
  split at h
  · exact absurd (show ("if_stmt" : String) = "match_stmt" from h) (by decide)
  · exact absurd (show ("if_stmt" : String) = "match_stmt" from h) (by decide)
  · next e => exact .inl e
  · next e => exact .inr e
  · have is : s.prod = "match_stmt" := h
    have none_ : valueForm? s = none := by
      unfold valueForm?
      rw [is] <;> rfl
    exact .inl (by unfold matched; rw [none_]; exact is)

theorem arms_kids {s0 : Tree} (plain : s0.stmt.prod ≠ "stmt") :
    armsOf s0.stmt = (matched s0.stmt).kids.filter (·.prod == "arm") := by
  unfold armsOf matched
  rw [stmt_same plain] <;> rfl

/-- The block of an arm binds the names of its binders. -/
theorem arm_binds {s0 : Tree}
    (kind : (matched s0.stmt).prod = "match_stmt" ∨ (matched s0.stmt).prod = "value_match")
    {k : Nat} {arm : Tree} (ha : (armsOf s0)[k]? = some arm) :
    k < (blocksOf s0).length ∧ bindsIn s0 k = (armBinders arm).map (·.2) := by
  have le : k < (armsOf s0).length := (List.getElem?_eq_some_iff.1 ha).1
  have blocks : (blocksOf s0).length = (armsOf s0).length := by
    have e : blocksOf s0 = formBlocks (matched s0.stmt) := by
      unfold blocksOf matched
      dsimp only
      cases valueForm? s0.stmt <;> rfl
    have a : armsOf s0 = (matched s0.stmt).kids.filter (·.prod == "arm") := rfl
    rw [e, a]
    unfold formBlocks
    rcases kind with e | e <;> rw [e] <;> exact List.length_map _
  have other : s0.stmt.prod ≠ "for_stmt" ∧ s0.stmt.prod ≠ "atomic_stmt" ∧ s0.stmt.prod ≠ "stmt" := by
    unfold matched at kind
    cases v : valueForm? s0.stmt with
    | none =>
      rw [v] at kind
      have kind : s0.stmt.prod = "match_stmt" ∨ s0.stmt.prod = "value_match" := kind
      rcases kind with e | e <;> rw [e] <;> decide
    | some t =>
      rw [(value_right v).1]
      decide
  refine ⟨by rw [blocks]; exact le, ?_⟩
  unfold bindsIn
  dsimp only
  rw [ite_eq_right (by simpa using other.1), ite_eq_right (by simpa using other.2.1)]
  have same : armsOf s0.stmt = armsOf s0 := arms_kids other.2.2
  rw [same, ha] <;> rfl

/-- Each binder of an arm is a binding of the function. -/
theorem arm_binding {pos : SPos} {s0 : Tree}
    (kind : (matched s0.stmt).prod = "match_stmt" ∨ (matched s0.stmt).prod = "value_match")
    {k : Nat} {arm : Tree} (ha : (armsOf s0)[k]? = some arm) {p : String × String} (hp : p ∈ armBinders arm) :
    Introduces s0 pos (p.2, binderName p.2 (pos ++ [k])) := by
  obtain ⟨block, binds⟩ := arm_binds kind ha
  exact .inr ⟨k, block, by rw [binds]; exact List.mem_map.2 ⟨p, hp, rfl⟩, rfl⟩

theorem arm_bound {f : SourceFn} {pos : SPos} (here : pos ∈ fnPositions f) {s0 : Tree} (hs : stmtAt f.body pos = some s0)
    (kind : (matched s0.stmt).prod = "match_stmt" ∨ (matched s0.stmt).prod = "value_match")
    {k : Nat} {arm : Tree} (ha : (armsOf s0)[k]? = some arm) {p : String × String} (hp : p ∈ armBinders arm) :
    binderName p.2 (pos ++ [k]) ∈ bindingRoots f := by
  exact introduced_root (e := (p.2, binderName p.2 (pos ++ [k]))) here hs (arm_binding kind ha hp)

end Kernel.DescribeProof.RootTypes
