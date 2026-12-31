module

public import Whitefoot.DescribeProof.Forms.AsideParts
public import Whitefoot.DescribeProof.Forms.PlaceMatched
public import Whitefoot.DescribeProof.Forms.PlainTrees
public import Whitefoot.DescribeProof.RootTypes.Operands
public import Whitefoot.DescribeProof.RootTypes.Roots

/-!
# The trees of a match (part L8, #2122)

What the grammar and the reading say of the arms of a match that stands in the
source: its first child but the word is its scrutinee (`matched_kids`), an arm
that binds names a variant (`binders_headed`), and at the type the reading gives
the scrutinee each arm is read as the rows read it (`arms_read`) and selects a
value by what its pattern says (`arms_fit`). A value of a type holds each part a
step leads to (`value_full`).
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open DeliveryProof DescribeProof

/-- A tree that is no statement's node is its own statement. -/
theorem stmt_self {s : Tree} (other : s.prod ≠ "stmt") : s.stmt = s := by
  unfold Tree.stmt
  split
  · exact absurd rfl other
  · rfl

section Kids

open Ebnf

variable {ks : List Tree}

theorem matched_kids {p : String} (test : p = "match_stmt" ∨ p = "value_match")
    (h : Shapes (.ref p) [.node p ks]) : ∃ a e rest, ks = .leaf a :: .node "expr" e :: rest := by
  obtain ⟨q, hq, hk⟩ := shapes_kids h
  have hk : Shapes (.seq (matchPre ++ armsTail)) ks := by
    rcases test with rfl | rfl
    · rwa [rhs_of chk_match hq] at hk
    · rwa [rhs_of chk_vmatch hq] at hk
  obtain ⟨front, rest, rfl, h1, _⟩ := inv_seqApp hk
  unfold matchPre at h1
  obtain ⟨_, _, rfl, h2, rest1⟩ := inv_seqCons h1
  obtain ⟨a, rfl, _⟩ := inv_term h2
  obtain ⟨_, _, rfl, h3, rest2⟩ := inv_seqCons rest1
  obtain ⟨_, e, rfl, _, _⟩ := inv_ref h3
  obtain rfl := inv_seqNil rest2
  exact ⟨a, e, rest, rfl⟩

/-- An arm begins with a word, a type's name where it lists fields. -/
theorem arm_kids (h : Shapes (.ref "arm") [.node "arm" ks]) :
    ∃ t rest, ks = .leaf t :: rest ∧ (t.shape = .upper ∨ ∀ cs, Tree.node "fieldbind_list" cs ∉ rest) := by
  obtain ⟨q, hq, hk⟩ := shapes_kids h
  rw [rhs_of chk_arm hq] at hk
  obtain ⟨front, rest, rfl, h1, h2⟩ := inv_seqApp hk
  unfold armPre at h1
  obtain ⟨head, more, rfl, h3, h4⟩ := inv_seqCons h1
  have free : ∀ cs, Tree.node "fieldbind_list" cs ∉ more ++ rest := by
    intro cs mem
    rcases List.mem_append.1 mem with mem | mem
    · exact absurd (kid_ref h4 mem) (by decide +kernel)
    · exact absurd (kid_ref h2 mem) (by decide +kernel)
  obtain ⟨x, there, h3⟩ := inv_alt h3
  simp only [List.mem_cons, List.not_mem_nil, or_false] at there
  rcases there with rfl | rfl | rfl | rfl
  · obtain ⟨_, tail, rfl, h5, _⟩ := inv_seqCons h3
    obtain ⟨t, rfl, st⟩ := inv_term h5
    exact ⟨t, tail ++ (more ++ rest), by simp, .inl (eq_of_beq st)⟩
  all_goals
    obtain ⟨t, rfl, _⟩ := inv_term h3
    exact ⟨t, more ++ rest, by simp, .inr free⟩

/-- An arm that binds names a variant. -/
theorem binders_headed {arm : Tree} (grown : Grown arm) (is : arm.prod = "arm") :
    ∃ t rest, arm.kids = .leaf t :: rest ∧ (armBinders arm ≠ [] → t.shape = .upper) := by
  obtain ⟨ks, rfl⟩ := node_of_prod (by decide) is
  obtain ⟨t, rest, rfl, head⟩ := arm_kids (grown _ _ rfl)
  refine ⟨t, rest, rfl, fun some_ => head.resolve_right fun free => some_ ?_⟩
  unfold armBinders
  cases found : (Tree.node "arm" (.leaf t :: rest)).kids.find? (·.prod == "fieldbind_list") with
  | none => rfl
  | some fl =>
    exfalso
    have is : fl.prod = "fieldbind_list" := by simpa using List.find?_some found
    obtain ⟨cs, rfl⟩ := node_of_prod (by decide) is
    have mem : Tree.node "fieldbind_list" cs ∈ Tree.leaf t :: rest := List.mem_of_find?_eq_some found
    rcases List.mem_cons.1 mem with eq | mem
    · cases eq
    · exact free cs mem

end Kids

theorem else_formed :
    (match formSegment 0 (bytesOf "else") with
     | Except.ok [u] => u.shape == Shape.lower
     | _ => false) = true := by
  decide +kernel

section Patterns

variable {prm : RowParams} {src : Source} {a : Tree} {p : ArmPattern} {t : Tok} {rest : List Tree}

/-- An arm's pattern is by its first word: a variant for a type's name, all for
the word `else`, and an integer for any other. -/
theorem pattern_head (pattern : patternOf prm src a = some p) (kids : a.kids = .leaf t :: rest) :
    (t.shape = .upper ∧ p = .variant t.text) ∨ (t.shape ≠ .upper ∧ t.text = "else" ∧ p = .other) ∨
      (t.shape ≠ .upper ∧ t.text ≠ "else" ∧ ∃ x, p = .literal x) := by
  unfold patternOf at pattern
  rw [kids] at pattern
  dsimp only at pattern
  by_cases upper : (t.shape == .upper) = true
  · rw [ite_eq_left upper] at pattern
    exact .inl ⟨eq_of_beq upper, (Option.some.inj pattern).symm⟩
  rw [ite_eq_right upper] at pattern
  have upper : t.shape ≠ .upper := fun is => upper (beq_iff_eq.2 is)
  by_cases word : (t.text == "else") = true
  · rw [ite_eq_left word] at pattern
    exact .inr (.inl ⟨upper, eq_of_beq word, (Option.some.inj pattern).symm⟩)
  rw [ite_eq_right word] at pattern
  refine .inr (.inr ⟨upper, fun is => word (beq_iff_eq.2 is), ?_⟩)
  repeat' split at pattern
  all_goals first
    | (cases pattern; done)
    | exact ⟨_, (Option.some.inj pattern).symm⟩

end Patterns

section Arms

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ} {bound : List (String × Owned)}
  {fn : SourceFn} {pos : SPos} {s0 e arm : Tree} {ty : σ.Ty}

theorem arms_inner (self : s0.stmt.stmt = s0.stmt) : armsOf s0.stmt = armsOf s0 := by
  simp only [armsOf, self]

/-- An arm of a statement is a child of it, or of the value form it binds. -/
theorem arm_kid (self : s0.stmt.stmt = s0.stmt) (mem : arm ∈ armsOf s0.stmt) :
    arm.prod = "arm" ∧ (arm ∈ s0.stmt.kids ∨ ∃ v ∈ s0.stmt.kids, arm ∈ v.kids) := by
  simp only [armsOf, self] at mem
  obtain ⟨mem, is⟩ := List.mem_filter.1 mem
  refine ⟨eq_of_beq is, ?_⟩
  cases value : valueForm? s0.stmt with
  | none =>
    rw [value] at mem
    exact .inl mem
  | some v =>
    rw [value] at mem
    unfold valueForm? at value
    split at value
    · exact .inr ⟨v, List.mem_of_find?_eq_some value, mem⟩
    · cases value

variable (reads : StateReading src prm sp bound) (hf : fn ∈ src.fns) (stands : stmtAt fn.body pos = some s0)
  (self : s0.stmt.stmt = s0.stmt)
include reads hf stands self

/-- An arm of a statement of the source is one the grammar derives over formed
tokens. -/
theorem arm_derived (mem : arm ∈ armsOf s0.stmt) :
    arm.prod = "arm" ∧ Grown arm ∧ RootTypes.Each RootTypes.Derived arm := by
  obtain ⟨is, place⟩ := arm_kid self mem
  have grown := grown_at reads hf stands
  have derived := RootTypes.stmt_derived reads hf stands
  rcases place with kid | ⟨v, there, kid⟩
  · exact ⟨is, grown.kid kid, derived.kid kid⟩
  · exact ⟨is, (grown.kid there).kid kid, (derived.kid there).kid kid⟩

variable (here : pos ∈ fnPositions fn)
  (expr : ((valueForm? s0.stmt).getD s0.stmt).kids.find? (·.prod == "expr") = some e)
  (type : sp.exprTy fn pos (dispatchedExpr e) = some ty)
include here expr type

/-- The rows and the setting read the arms of a match alike at the type of its
scrutinee. -/
theorem arms_read : ArmsRead σ prm src (armsOf s0.stmt) ty where
  heads a there some_ := by
    obtain ⟨is, grown, _⟩ := arm_derived reads hf stands self there
    obtain ⟨t, rest, kids, upper⟩ := binders_headed grown is
    exact ⟨t, rest, kids, upper some_⟩
  binds a there t rest tag fields kids upper armed := by
    have there : a ∈ armsOf s0 := by
      rw [← arms_inner self]
      exact there
    exact reads.places.arms fn hf (pos, s0) (List.mem_filterMap.2 ⟨pos, here, by rw [stands]; rfl⟩) a there t tag
      fields e ty (by rw [kids]; rfl) upper armed expr type

/-- Each value of the scrutinee's type is one the arms' patterns speak of. -/
theorem arms_fit (laws : StateLaws σ) (v : Owned) (typed : σ.typed v ty = true) :
    SelectsArm σ prm src (armsOf s0.stmt) ty v where
  variants a there t rest kids upper tag fields armed :=
    ((arms_read reads hf stands self here expr type).binds a there t rest tag fields kids upper armed).1.1
  tagged a there t x pattern armed := by
    obtain ⟨tok, rest, kids⟩ := pattern_kids pattern
    rcases pattern_head pattern kids with ⟨upper, _⟩ | ⟨_, _, no⟩ | ⟨_, _, _, no⟩
    · obtain ⟨tag, fields⟩ := x
      obtain ⟨names, variants, _⟩ := Option.bind_eq_some_iff.1
        ((arms_read reads hf stands self here expr type).binds a there tok rest tag fields kids upper armed).1.1
      obtain ⟨_, _, _, rfl, _⟩ := laws.variants v ty names typed variants
      rfl
    · cases no
    · cases no
  integer a there t pattern := by
    obtain ⟨tok, rest, kids⟩ := pattern_kids pattern
    rcases pattern_head pattern kids with ⟨_, no⟩ | ⟨_, _, no⟩ | ⟨upper, word, _⟩
    · cases no
    · cases no
    have there : a ∈ armsOf s0 := by
      rw [← arms_inner self]
      exact there
    have ranged := reads.places.integers fn hf (pos, s0) (List.mem_filterMap.2 ⟨pos, here, by rw [stands]; rfl⟩) a
      there tok e ty (by rw [kids]; rfl) upper word expr type
    obtain ⟨⟨lo, hi⟩, range⟩ := Option.isSome_iff_exists.1 ranged
    obtain ⟨_, _, _, rfl, _⟩ := laws.ranges v ty lo hi typed range
    rfl
  other a there t rest kids word := by
    obtain ⟨_, _, derived⟩ := arm_derived reads hf stands self there
    have readable : t.readable = true := (derived.kid (k := .leaf t) (by rw [kids]; exact List.mem_cons_self)).self
    rw [RootTypes.readable_text else_formed (by decide) readable word]
    decide

end Arms

/-- An aggregate of a type holds a value at each part a step leads to. -/
theorem value_full {σ : StateSetting} (laws : StateLaws σ) {ty : σ.Ty} (v : Owned) (typed : σ.typed v ty = true)
    (heap : Bool) (tag : Nat) (parts : Parts) (is : v = .agg heap tag parts) (step : SStep) (i : Nat)
    (leads : StepsTo σ ty v step i) : ∃ u, (partsOf v)[i]? = some (some u) := by
  have held : ∃ (s : ObservationStep) (el : σ.Ty), s.part σ v ty = some ([i], el) := by
    cases step with
    | field g =>
      obtain ⟨⟨j, el⟩, field, eq⟩ := Option.map_eq_some_iff.1 leads
      cases eq
      exact ⟨.field g, el, by simp [ObservationStep.part, field]⟩
    | payload variant g =>
      obtain ⟨same, leads⟩ := leads
      obtain ⟨⟨j, el⟩, field, eq⟩ := Option.map_eq_some_iff.1 leads
      cases eq
      have tagged : v.tag? = some tag := by
        rw [is]
        rfl
      rw [tagged] at same
      obtain ⟨names, variants, index⟩ := Option.bind_eq_some_iff.1 same
      exact ⟨.payload variant g, el, by simp [ObservationStep.part, variants, field, index, tagged]⟩
    | index x => exact leads.elim
  obtain ⟨s, el, part⟩ := held
  obtain ⟨u, at_⟩ := Option.isSome_iff_exists.1 (laws.part_present ty el v s [i] typed part)
  subst is
  refine ⟨u, ?_⟩
  show (partsOf.partsList parts)[i]? = some (some u)
  rw [partsList_get]
  unfold Owned.at? at at_
  split at at_
  · next w got =>
    rw [got]
    simpa [Owned.at?] using at_
  · cases at_

end FormsProof

end Kernel
