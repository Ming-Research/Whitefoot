module

public import Whitefoot.DescribeProof.BodyEdges
public import Whitefoot.DescribeProof.KnownReferents.Row
public import Whitefoot.DescribeProof.RootTypes.Rowed

/-!
# The results a list of names takes (part L8, #2187)

A `let` with a list of names writes at least two (`tuple_names`), so the
function its call resolves to returns more than one result, and the type of
its packed results has each at the place of its own order (`tuple_call`).
-/

@[expose] public section


namespace Kernel.DescribeProof

namespace RootTypes

open DeliveryProof (inv_seqCons inv_seqNil inv_term inv_alt inv_plus)

theorem close_formed :
    (match formSegment 0 (bytesOf ")") with
     | Except.ok [u] => u.shape == Shape.punct
     | _ => false) = true := by
  decide +kernel

private theorem two_kept {f : Tree → Option String} {p : Tree → Bool} {x y z : Tree} {u v : String}
    (hx : p x = true) (hy : p y = true) (hz : p z = true) (fx : f x = some u) (fz : f z = some v) (rest : List Tree) :
    2 ≤ (((x :: y :: z :: rest).takeWhile p).filterMap f).length := by
  rw [List.takeWhile_cons_of_pos hx, List.takeWhile_cons_of_pos hy, List.takeWhile_cons_of_pos hz,
    List.filterMap_cons_some fx]
  cases fy : f y with
  | none =>
    rw [List.filterMap_cons_none fy, List.filterMap_cons_some fz, List.length_cons, List.length_cons]
    omega
  | some w =>
    rw [List.filterMap_cons_some fy, List.filterMap_cons_some fz, List.length_cons, List.length_cons, List.length_cons]
    omega

/-- A `let` with a list of names has two or more. -/
theorem tuple_names {s0 : Tree} (R : Root s0.stmt) (is : s0.stmt.prod = "let_stmt")
    (form : formOf s0.stmt = some ("let_stmt", "tuple")) : 2 ≤ (bindsAfter s0).length := by
  have binds : bindsAfter s0 = ((s0.stmt.kids.drop 2).takeWhile fun k => !k.isLeafOf ")").filterMap fun k =>
      match k with
      | .leaf t => if t.shape == .lower then some t.text else none
      | .node _ _ => none := by
    unfold bindsAfter
    dsimp only
    rw [is, form] <;> rfl
  rw [binds]
  obtain ⟨ks, eq⟩ := node_of is (by decide)
  have words : ∀ t, Tree.leaf t ∈ ks → Derived (.leaf t) := fun t ht =>
    (R.derived.kid (k := .leaf t) (by rw [eq]; exact ht)).self
  have derived := R.derived.self
  rw [eq] at derived form ⊢
  obtain ⟨pr, hp, shape⟩ := derived
  have rhs : pr.rhs = .seq [.k "let", .alt [
      .seq [.term .ident, .k "=", .alt [.r "ordinary_let_rhs", .r "propagate_let_rhs", .r "value_match", .r "value_if"]],
      .seq [.k "(", .term .ident, .plus (.seq [.k ",", .term .ident]), .k ")", .k "=", .r "call", .k ";"],
      .seq [.alt [.term .typeid, .r "type_path"], .k "(",
        .opt (.alt [.seq [.r "fieldbind_list", .opt (.seq [.k ",", .k ".."])], .k ".."]), .k ")", .k "=",
        .opt (.k "move"), .r "place", .k ";"]]] :=
    DeliveryProof.rhs_of (n := "let_stmt") (by decide +kernel) hp
  rw [rhs] at shape
  obtain ⟨_, _, whole, h1, t1⟩ := inv_seqCons shape
  obtain ⟨k, rfl, _⟩ := inv_term h1
  obtain ⟨m, _, rfl, h2, t2⟩ := inv_seqCons t1
  cases inv_seqNil t2
  have whole : ks = .leaf k :: m := by rw [whole, List.append_nil, List.singleton_append]
  obtain ⟨y, hy, g⟩ := inv_alt h2
  have lower : ∀ {t : Tok}, satisfies t .ident = true → t.shape = .lower := fun h =>
    eq_of_beq (Bool.and_eq_true_iff.1 h).1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl
  · obtain ⟨_, rest, rfl, g1, _⟩ := inv_seqCons g
    obtain ⟨t, rfl, low⟩ := inv_term g1
    have low := lower low
    have paren : t.text ≠ "(" := fun e => by
      have p := readable_text paren_formed (by decide) (words t (by rw [whole]; simp)) e
      rw [low] at p
      cases p
    rw [whole, List.singleton_append] at form
    have none_ : formOf (.node "let_stmt" (.leaf k :: .leaf t :: rest)) = none := by
      show (if (t.text == "(") = true then _ else if (t.shape == .upper) = true then _ else _) = _
      rw [beq_eq_false_iff_ne.2 paren, low] <;> rfl
    rw [none_] at form
    cases form
  · obtain ⟨_, _, rfl, g1, t3⟩ := inv_seqCons g
    obtain ⟨o, rfl, _⟩ := inv_term g1
    obtain ⟨_, _, rfl, g2, t4⟩ := inv_seqCons t3
    obtain ⟨a, rfl, la⟩ := inv_term g2
    obtain ⟨_, tail, rfl, g3, _⟩ := inv_seqCons t4
    obtain ⟨_, more, rfl, g4, _⟩ := inv_plus g3
    obtain ⟨_, _, rfl, g5, t5⟩ := inv_seqCons g4
    obtain ⟨c, rfl, hc⟩ := inv_term g5
    obtain ⟨_, _, rfl, g6, t6⟩ := inv_seqCons t5
    obtain ⟨b, rfl, lb⟩ := inv_term g6
    cases inv_seqNil t6
    have la := lower la
    have lb := lower lb
    have whole : ks = .leaf k :: .leaf o :: .leaf a :: .leaf c :: .leaf b :: (more ++ tail) := by
      rw [whole]
      simp
    have off : ∀ {t : Tok}, Tree.leaf t ∈ ks → t.shape = .lower → (!(Tree.leaf t).isLeafOf ")") = true := by
      intro t mem low
      have ne : t.text ≠ ")" := fun e => by
        have p := readable_text close_formed (by decide) (words t mem) e
        rw [low] at p
        cases p
      show (!(t.text == ")")) = true
      rw [beq_eq_false_iff_ne.2 ne] <;> rfl
    have ha := off (t := a) (by rw [whole]; simp) la
    have hb := off (t := b) (by rw [whole]; simp) lb
    have comma : c.text = "," := eq_of_beq hc
    have hc : (!(Tree.leaf c).isLeafOf ")") = true := by
      show (!(c.text == ")")) = true
      rw [comma]
      decide
    have named : ∀ {t : Tok}, t.shape = .lower → (if t.shape == .lower then some t.text else none) = some t.text :=
      fun low => by rw [low]; rfl
    rw [whole]
    show 2 ≤ (((Tree.leaf a :: .leaf c :: .leaf b :: (more ++ tail)).takeWhile fun k => !k.isLeafOf ")").filterMap
      _).length
    exact two_kept (p := fun k => !k.isLeafOf ")") ha hc hb (named la) (named lb) (more ++ tail)
  · obtain ⟨_, rest, rfl, g1, _⟩ := inv_seqCons g
    obtain ⟨z, hz, g2⟩ := inv_alt g1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · obtain ⟨t, rfl, type_⟩ := inv_term g2
      have upper : t.shape = .upper := eq_of_beq type_
      have paren : t.text ≠ "(" := fun e => by
        have p := readable_text paren_formed (by decide) (words t (by rw [whole]; simp)) e
        rw [upper] at p
        cases p
      rw [whole, List.singleton_append] at form
      have other : formOf (.node "let_stmt" (.leaf k :: .leaf t :: rest)) = some ("let_stmt", "destructure") := by
        show (if (t.text == "(") = true then _ else if (t.shape == .upper) = true then _ else _) = _
        rw [beq_eq_false_iff_ne.2 paren, upper] <;> rfl
      rw [other] at form
      exact absurd form (by decide)
    · obtain ⟨tl, rfl⟩ := ref_one g2
      rw [whole, List.singleton_append] at form
      have other : formOf (.node "let_stmt" (.leaf k :: .node "type_path" tl :: rest)) =
          some ("let_stmt", "destructure") := rfl
      rw [other] at form
      exact absurd form (by decide)

end RootTypes

namespace CallLanding

open CallEdges EntryCalls OwedRows
open RootTypes (stmt_derived root_of stmt_same)

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source}
  {bound : List (String × Owned)} {f : SourceFn} {pt : SourcePt} {t s : Tree}

/-- The names a call's results are bound to are two or more, and the type of
the packed results has each result as the field of its order. -/
theorem tuple_call (reads : StateReading src prm sp bound) (hf : f ∈ src.fns)
    (stands : stmtAt f.body pt.pos = some t) (rowed : Rowed f pt t s) (kind : s.prod = "let_stmt")
    (form : (formOf s).map (·.2) = some "tuple") {c : Tree} (call : s.kids.find? (·.prod == "call") = some c)
    {g : SourceFn} {as : List (String × Tree)} (calls : callOf prm src (.node "expr" [c]) = some (g, as))
    {ed : SymEdge σ} (edge : ed ∈ symEdgesOf prm sp src f pt) {y : SymCall σ} (called : ed.call = some y)
    (length : (bindsAfter s).length = g.results.length) :
    2 ≤ g.results.length ∧ ∀ (k : Nat) (r : String), g.results[k]? = some r →
      ∃ el, σ.field y.info.resultTy r = some (k, el) := by
  have derived := stmt_derived reads hf stands
  have R := root_of derived
  have same : s.prod = t.stmt.prod := by
    rcases rowed with ⟨_, _, rfl⟩ | ⟨_, _, moved, rfl⟩ | ⟨_, _, _, _, _, rfl⟩
    · rfl
    · exact Formed.partMove_prod moved
    · exact absurd (show ("if_stmt" : String) = "let_stmt" from kind) (by decide)
  have kind0 : t.stmt.prod = "let_stmt" := same.symm.trans kind
  have stage : listStage? prm src f.name t.stmt pt.phase = none := by
    cases stage : listStage? prm src f.name t.stmt pt.phase with
    | none => rfl
    | some x =>
      have other := (RootTypes.stage_return stage).1
      rw [kind0] at other
      exact absurd other (by decide)
  have shape : formOf s = some ("let_stmt", "tuple") := by
    obtain ⟨o, found, is⟩ := Option.map_eq_some_iff.1 form
    have is : o.2 = "tuple" := is
    rw [found, RootTypes.let_form kind found, is]
  have two : 2 ≤ (bindsAfter s).length := by
    rcases rowed with ⟨_, _, rfl⟩ | ⟨_, m, moved, rfl⟩ | ⟨_, guard, _⟩
    rotate_right
    · rw [kind0] at guard
      exact absurd guard (by decide)
    · have self : t.stmt.stmt = t.stmt := stmt_same (by rw [kind0]; decide)
      exact RootTypes.tuple_names (s0 := t.stmt) (by rw [self]; exact R) (by rw [self]; exact kind0)
        (by rw [self]; exact shape)
    · have held : m ∈ heldMoves prm src f pt.pos pt.phase := by
        rw [RootTypes.unstaged_held stands stage, moved]
        exact List.mem_cons_self
      obtain ⟨c0, there0, found0⟩ : ∃ c0 ∈ t.stmt.kids, c0.prod = "call" := by
        have carries : SourceStarts.Carries (scopeAt f pt.pos) t.stmt m.stmt := .inr ⟨m, moved, rfl⟩
        have sides := carries.sides kind0
        have mem : "call" ∈ (m.stmt.kids.map Tree.prod).filter RootTypes.letParts.contains :=
          List.mem_filter.2 ⟨List.mem_map.2 ⟨c, List.mem_of_find?_eq_some call, RootTypes.found_prod call⟩, by decide⟩
        rw [sides] at mem
        obtain ⟨c0, there, is⟩ := List.mem_map.1 (List.mem_filter.1 mem).1
        exact ⟨c0, there, is⟩
      have back := RootTypes.second_back R (KnownReferents.slot_atoms reads hf stands held) moved
        fun is k mem place => by
          have none_ := RootTypes.let_alone R.derived.self is mem (by rw [place]; decide) (q := "call") (by decide)
            (by rw [place]; decide)
          exact absurd (beq_iff_eq.2 found0) (List.find?_eq_none.1 none_ c0 there0)
      rw [RootTypes.tuple_back back kind shape]
      exact RootTypes.tuple_names R kind0 ((RootTypes.form_back back kind).symm.trans shape)
  refine ⟨by omega, fun k r at_ => ?_⟩
  have one := rowed_side derived rowed
  rcases symEdges_sited stands edge (.inl (by rw [called]; exact Option.some_ne_none _)) with
    ⟨_, s', _, _, _, row, _, _, _, _, ret, _⟩ | ⟨five, _⟩ | ⟨_, s', _, _, rowed', ⟨_, measure⟩, _, x, sited, _, info, _⟩ |
      ⟨_, _, _, other⟩
  · obtain rfl := rewritten_same rfl (rewritten_of_row rowed (rowed_plain rowed fun guard => by
      have atomic := guard.2
      rw [kind0] at atomic
      exact absurd atomic (by decide))) row.rewritten
    exact absurd (kind.symm.trans ret) (by decide)
  · have eleven : afterPartMove = 11 := rfl
    rcases rowed with ⟨z, _⟩ | ⟨z, _⟩ | ⟨z, _⟩
    · omega
    · omega
    · exact absurd (five.symm.trans z) (by decide)
  · obtain ⟨rfl, _⟩ := rowed_same rfl rowed rowed'
    have info : x.call.map (·.info) = some y.info := by rw [info, called]; rfl
    obtain ⟨x', cx, is⟩ := Option.map_eq_some_iff.1 info
    rcases sited.1 x' cx with five | ⟨_, dc, making, read⟩
    · exact absurd five.1 (by decide)
    have given := read.given measure making
    obtain ⟨e, made, declared⟩ := making
    obtain rfl := rowCall_same one made (.tuple kind form call)
    rcases declared_cases declared with ⟨g', as', d, is', dec, rfl⟩ | ⟨_, _, _, none_, _⟩ | ⟨_, _, _, _, none_, _⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (calls.symm.trans is'))
      obtain ⟨d', dec', _, _, type_⟩ := Given.contract ⟨_, _, _, _, _, given⟩
      rw [given.callee] at dec'
      obtain rfl := Option.some.inj (dec.symm.trans dec')
      have field := reads.places.lists g (List.mem_of_find?_eq_some (callOf_fn calls)) (by omega) d dec k r at_
      obtain ⟨⟨k', el⟩, found, eq⟩ := Option.map_eq_some_iff.1 field
      have eq : k' = k := eq
      have is : x'.info = y.info := is
      exact ⟨el, by rw [← is, type_, found, eq]⟩
    · rw [calls] at none_
      cases none_
    · rw [calls] at none_
      cases none_
  · rw [stage] at other
    cases other

/-- A landing at a list of names is a `let` with one, and names the function
its call resolves to. -/
theorem LandedAt.list {l : Landing} {g : SourceFn} {next : Option Arrival} (h : LandedAt prm src f pt s l)
    (is : l = .listed g next) : ∃ c as, s.prod = "let_stmt" ∧ (formOf s).map (·.2) = some "tuple" ∧
      s.kids.find? (·.prod == "call") = some c ∧ callOf prm src (.node "expr" [c]) = some (g, as) := by
  rcases h with ⟨_, h⟩ | ⟨_, rfl⟩
  rotate_left
  · exact nomatch is
  cases h with
  | tuple kind form call calls =>
    cases is
    exact ⟨_, _, kind, form, call, calls⟩
  | _ => exact nomatch is

end CallLanding

end Kernel.DescribeProof
