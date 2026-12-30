import Whitefoot.LaunchSteps

/-! # Instantiating a quotient bound in the launch frame [OP-17, DER-1]

Only the bound variable is replaced. In particular, evaluating an Ok
payload still requires the original route and its reads. -/

namespace Kernel.LaunchQuotient

open RelSubst

def InRange (j : Nat) : Prop := j < 2 ^ 64

theorem unchanged {σ : StateSetting} {s : State σ}
    (plain : ∀ f ∈ s.facts, rowFamily f = none) (o : Obligation) :
    rowProblem s o = some s := by
  have empty : (s.facts.filterMap fun f => (rowFamily f).map (f, ·)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a mem
    obtain ⟨f, h, got⟩ := List.mem_filterMap.mp mem
    rw [plain f h] at got
    cases got
  unfold rowProblem
  rw [empty]
  rfl

/-- An operand may contain arbitrary reads. The coefficient occurs only
in the arithmetic around those operands. -/
inductive Arithmetic (x : String) : Term → Prop where
  | operand {t : Term} : x ∉ Frames.occ t → (∀ r ∈ t.reads, x ∉ Frames.occ r) →
      (∀ j : Nat, t.substMany [(x, tK j)] = t) → Arithmetic x t
  | bound : Arithmetic x (.name x)
  | add {a b} : Arithmetic x a → Arithmetic x b → Arithmetic x (.add a b)
  | sub {a b} : Arithmetic x a → Arithmetic x b → Arithmetic x (.sub a b)
  | mul {a b} : Arithmetic x a → Arithmetic x b → Arithmetic x (.mul a b)

variable {σ : RelSetting} {x : String} {t : Term}

theorem Arithmetic.literal (z : Int) : Arithmetic x (tK z) :=
  .operand (by simp [Frames.occ, tK]) (by intro r h; cases h) (fun _ => rfl)

private theorem value (a : Arithmetic x t) (fr : RelFrame σ) (j : Nat) :
    evalVal σ (fr.bind x j) t = evalVal σ fr (t.substMany [(x, tK j)]) := by
  induction a with
  | operand free _ same => rw [same, evalVal_bind fr x _ _ free]
  | bound =>
    rw [evalVal_bound]
    simp only [Term.substMany, lookup_cons_eq, tK, evalVal]
  | add _ _ left right | sub _ _ left right | mul _ _ left right =>
    simp only [Term.substMany, evalVal, left, right]

private theorem defined (a : Arithmetic x t) (fr : RelFrame σ) (j : Nat)
    (ok : ∀ r ∈ (t.substMany [(x, tK j)]).reads, r.definedIn σ fr = true) :
    ∀ r ∈ t.reads, r.definedIn σ (fr.bind x j) = true := by
  induction a with
  | operand _ free same =>
    rw [same] at ok
    intro r mem
    have fresh := free r mem
    unfold Term.definedIn
    rw [evalVal_bind fr x _ _ fresh, Frames.readAt_bind fr x _ _ false fresh]
    exact ok r mem
  | bound =>
    intro r mem
    have eq : r = .name x := List.mem_singleton.mp mem
    subst r
    rfl
  | @add a b _ _ left right | @sub a b _ _ left right | @mul a b _ _ left right =>
    change ∀ r ∈ (a.substMany [(x, tK j)]).reads ++ (b.substMany [(x, tK j)]).reads,
      r.definedIn σ fr = true at ok
    change ∀ r ∈ a.reads ++ b.reads, r.definedIn σ (fr.bind x j) = true
    intro r mem
    rcases List.mem_append.mp mem with h | h
    · exact left (fun y hy => ok y (List.mem_append_left _ hy)) r h
    · exact right (fun y hy => ok y (List.mem_append_right _ hy)) r h

def Comparison (x : String) (r : Rel) : Prop :=
  ∃ a b, r = rLe a b ∧ Arithmetic x a ∧ Arithmetic x b

private theorem evalComparison {r : Rel} (h : Comparison x r) (fr : RelFrame σ) (j : Nat) :
    evalRel σ (fr.bind x j) r = evalRel σ fr (r.substMany [(x, tK j)]) := by
  obtain ⟨a, b, rfl, ha, hb⟩ := h
  simp only [rLe, Rel.substMany, evalRel, value ha fr j, value hb fr j]

private theorem definedComparison {r : Rel} (h : Comparison x r) (fr : RelFrame σ) (j : Nat)
    (ok : ∀ u ∈ (r.substMany [(x, tK j)]).reads, u.definedIn σ fr = true) :
    ∀ u ∈ r.reads, u.definedIn σ (fr.bind x j) = true := by
  obtain ⟨a, b, rfl, ha, hb⟩ := h
  simp only [rLe, Rel.substMany, Rel.reads] at ok ⊢
  intro u mem
  rcases List.mem_append.mp mem with left | right
  · exact defined ha fr j (fun y hy => ok y (List.mem_append_left _ hy)) u left
  · exact defined hb fr j (fun y hy => ok y (List.mem_append_right _ hy)) u right

/-- Use the half-open range of the original row at the selected integer.
The guard is evaluated under the same binding as the conclusion. -/
theorem instanceHolds {fr : RelFrame σ} {f : Fact} {c : RangeClause} {j : Nat}
    (bounds : c.binders = [⟨x, tK 0, tK (2 ^ 64)⟩])
    (guards : ∀ g ∈ c.guards, Comparison x g) (conclusions : ∀ r ∈ c.concl, Comparison x r)
    (stated : f.stated = .range c) (valid : InRange j)
    (original : f.Selected fr → Holds σ fr f.stated)
    (route : (quotientInstance f c x j).Selected fr) :
    Holds σ fr (quotientInstance f c x j).stated := by
  have h := original route
  rw [stated, Holds, holdsRange, bounds, holdsFrom] at h
  obtain ⟨lo, hi, low, high, body⟩ := h
  have zero : (0 : Int) = lo := Option.some.inj low
  have limit : (2 ^ 64 : Int) = hi := Option.some.inj high
  subst lo hi
  have instanceAt := body j (Int.ofNat_nonneg _) (by unfold InRange at valid; omega)
  rw [holdsFrom] at instanceAt
  let sub := [(x, tK j)]
  change ∀ r ∈ c.concl.map (·.substMany sub), concludes σ fr (c.guards.map (·.substMany sub)) r
  intro r mem
  obtain ⟨q, given, rfl⟩ := List.mem_map.mp mem
  intro reads holds
  rw [← evalComparison (conclusions q given) fr j]
  apply instanceAt q given
  · intro u needed
    rcases List.mem_append.mp needed with g | last
    · obtain ⟨p, hp, read⟩ := List.mem_flatMap.mp g
      refine definedComparison (guards p hp) fr j ?_ u read
      intro y hy
      exact reads y (List.mem_append_left _ (List.mem_flatMap.mpr
        ⟨p.substMany sub, List.mem_map.mpr ⟨p, hp, rfl⟩, hy⟩))
    · exact definedComparison (conclusions q given) fr j
        (fun y hy => reads y (List.mem_append_right _ hy)) u last
  · intro g hg
    rw [evalComparison (guards g hg) fr j]
    exact holds _ (List.mem_map.mpr ⟨g, hg, rfl⟩)

/-- Syntactic origin of the facts in one selected problem. Neither
membership nor the shape of a clause assumes a semantic answer. -/
def FromRows (old : List Fact) (fact : Fact) : Prop :=
  fact ∈ old ∨ ∃ f ∈ old, ∃ (c : RangeClause) (name : String) (j : Nat),
    f.source = .row ∧ f.stated = .range c ∧
    c.binders = [⟨name, tK 0, tK (2 ^ 64)⟩] ∧
    (∀ g ∈ c.guards, Comparison name g) ∧ (∀ r ∈ c.concl, Comparison name r) ∧
    InRange j ∧ fact = quotientInstance f c name j

/-- The constructor used by the operation table has one guard and
one conclusion. Both use the very same coefficient. -/
theorem fromClause {old : List Fact} {f : Fact} {c : RangeClause}
    {make : Nat → ResultFact} {a b q factor rhs upper : Term} {j : Nat}
    (mem : f ∈ old) (row : f.source = .row) (stated : f.stated = .range c)
    (shape : make 0 = .whenG (.cmp .le (.sub a (.mul factor b)) rhs) (.plain (.cmp .le q upper)))
    (made : quotientClause make = some c)
    (ha : Arithmetic "%quotient bound" a) (hb : Arithmetic "%quotient bound" b)
    (hq : Arithmetic "%quotient bound" q) (valid : InRange j) :
    FromRows old (quotientInstance f c "%quotient bound" j) := by
  unfold quotientClause at made
  rw [shape] at made
  cases made
  refine .inr ⟨f, mem, _, "%quotient bound", j, row, stated, rfl, ?_, ?_, valid, rfl⟩
  · intro g hg
    cases List.mem_singleton.mp hg
    exact ⟨_, _, rfl, .sub ha (.mul (.add .bound (.literal 1)) hb), .literal (-1)⟩
  · intro r hr
    cases List.mem_singleton.mp hr
    exact ⟨_, _, rfl, hq, .bound⟩

theorem selectedTruth {τ : StateSetting} {s u : State τ} {o : Obligation}
    {fr : RelFrame τ.toRelSetting} {sv : SValuation}
    (model : ModelsUnder τ s fr sv) (selected : rowProblem s o = some u)
    (origin : ∀ fact ∈ u.facts, FromRows s.facts fact) :
    FactsHold τ u sv fr.entry fr.now fr.history := by
  obtain ⟨fs, rfl⟩ := CertifiedAt.selected_facts selected
  have facts := model.2.2.2.2.2.2
  intro fact member active
  rcases origin fact member with old | ⟨f, old, c, name, j, row, stated, bounds, guards, results, valid, rfl⟩
  · exact facts fact old active
  · refine ⟨instanceHolds bounds guards results stated valid (facts f old active).1, ?_⟩
    intro source
    have impossible : f.source = .type := source
    rw [row] at impossible
    cases impossible

#print axioms fromClause
#print axioms selectedTruth
#print axioms instanceHolds
#print axioms unchanged

end Kernel.LaunchQuotient
