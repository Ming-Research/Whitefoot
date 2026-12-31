module

public import Whitefoot.StateProof.ReadMap
public import Whitefoot.StateProof.Measures

/-! # Bare names measured after rewriting a relation -/

@[expose] public section


namespace Kernel.ReadMapProof
open RelSubst

namespace Measured

variable {m : ReadMap} {P : String → Prop} {whole t : Term}

/-- Keep the complete use when visiting a prefix. Only a direct selection
can start a slot access or be the argument of a captured length. -/
structure PrefixOf (whole t : Term) : Prop where
  slot : t.belowSlot = false → (∀ u, t ≠ .deref u) → whole.belowSlot = false
  len : ∀ u, whole = .measure (.deref u) "len" → t = whole ∨ ∃ v, t = .deref v

theorem self (t : Term) : PrefixOf t t := ⟨fun h _ => h, fun _ _ => .inl rfl⟩

theorem PrefixOf.down {outer : Term} (h : PrefixOf whole outer)
    (notRef : ∀ u, outer ≠ .deref u)
    (slot : t.belowSlot = false → (∀ u, t ≠ .deref u) → outer.belowSlot = false)
    (len : ∀ u, outer = .measure (.deref u) "len" → ∃ v, t = .deref v) :
    PrefixOf whole t := by
  refine ⟨fun a b => h.slot (slot a b) notRef, fun u eq => ?_⟩
  rcases h.len u eq with e | ⟨v, e⟩
  · exact .inr (len u (e.trans eq))
  · exact (notRef v e).elim

def Use (m : ReadMap) (P : String → Prop) (u : ReadUse) : Prop :=
  (u.selection = none → P ((u.mapped m).getD u.root)) ∧
  (u.selection.isSome = true → ∃ y, u.mapped m = some y ∧ (m.length u.root = none → P y))

private theorem identityRename : Rename [] Term.name :=
  ⟨fun y => ⟨y, rfl⟩, fun _ _ => rfl⟩

private theorem selected {x : String} {a : Bool} {k y : String}
    (pre : PrefixOf whole (.measure (selTerm x a) k))
    (use : Use m P ⟨[], x, whole, some a⟩)
    (eq : Term.toValues m [] (.measure (selTerm x a) k) = .measure (.name y) k) : P y := by
  obtain ⟨z, hz, good⟩ := use.2 rfl
  obtain ⟨d, hd, hm⟩ := mapped_sel (a := a) rfl hz
  change m.sel x a = some d at hd
  rw [← mapT_name (.measure (selTerm x a) k)] at eq
  change tv m [] Term.name (.measure (selTerm x a) k) = _ at eq
  rw [tv_measure_sel (φ := Term.name) (x := x) rfl, tv_sel (φ := Term.name) (x := x) rfl, hd] at eq
  rcases hm with ⟨hl, rfl⟩ | ⟨n, hl, alt⟩
  · change m.length x = none at hl
    have : z = y := by
      by_cases h : k = "len" <;> simpa [h, hl] using eq
    exact this ▸ good hl
  · change m.length x = some n at hl
    rcases alt with ⟨⟨u, he⟩, _⟩ | ⟨hs, _⟩
    · change whole = .measure (.deref u) "len" at he
      rcases pre.len u he with e | ⟨v, e⟩
      · rw [he] at e
        have hk := (Term.measure.inj e).2
        simp [hk, hl] at eq
      · cases e
    · have no := pre.slot (by cases a <;> rfl) (fun _ h => by cases h)
      change whole.belowSlot = true at hs
      rw [no] at hs
      cases hs

/-- When a measure remains, its bare argument can only be an ordinary
name or a selection without a mapped length. A nested captured length
would require a whole use that the map refuses. -/
private theorem argument {k y : String} (g : Good [] t)
    (pre : PrefixOf whole (.measure t k))
    (uses : ∀ u ∈ Term.usesIn [] whole t, Use m P u)
    (eq : Term.toValues m [] (.measure t k) = .measure (.name y) k) : P y := by
  cases t with
  | name x =>
    have h := (uses ⟨[], x, whole, none⟩ (by simp [Term.usesIn])).1 rfl
    change P ((m.name x).getD x) at h
    cases hx : m.name x <;> simp [Term.toValues, hx] at eq h <;> exact eq ▸ h
  | deref u =>
    obtain ⟨x, a, _, e⟩ := sel_cases g
    rw [e] at pre uses eq
    exact selected pre (uses _ sel_uses) eq
  | measure b j =>
    by_cases ref : ∃ u, b = .deref u
    · obtain ⟨u, rfl⟩ := ref
      change Good [] (.deref u) at g
      obtain ⟨x, a, _, e⟩ := sel_cases g
      rw [e] at pre uses eq
      rw [Term.usesIn] at uses
      obtain ⟨z, hz, _⟩ := (uses ⟨[], x, whole, some a⟩ sel_uses).2 rfl
      obtain ⟨d, _, hm⟩ := mapped_sel (a := a) rfl hz
      rcases hm with ⟨hl, _⟩ | ⟨_, _, alt⟩
      · change m.length x = none at hl
        cases a <;> by_cases hj : j = "len" <;> simp [selTerm, Term.toValues, hj, hl] at eq
      · rcases alt with ⟨⟨v, he⟩, _⟩ | ⟨hs, _⟩
        · change whole = .measure (.deref v) "len" at he
          rcases pre.len v he with he' | ⟨_, he'⟩
          · rw [he] at he'
            cases he'
          · cases he'
        · have no := pre.slot (by cases a <;> rfl) (fun _ h => by cases h)
          change whole.belowSlot = true at hs
          rw [no] at hs
          cases hs
    · have h := tv_measure_other (m := m) (bd := []) identityRename j b (fun u e => ref ⟨u,e⟩)
      simp only [tv, mapT_name] at h
      simp [Term.toValues, h] at eq
  | _ => simp [Term.toValues] at eq

def Accept (P : String → Prop) (t : Term) : Prop :=
  ∀ y k, t = .measure (.name y) k → P y

def Safe (P : String → Prop) (ts : List Term) : Prop := ∀ t ∈ ts, Accept P t

mutual
theorem term : ∀ t whole : Term, Good [] t → PrefixOf whole t →
    (∀ u ∈ Term.usesIn [] whole t, Use m P u) →
    Safe P (Term.toValues m [] t).formedReads
  | .lit .., _, _, _, _ | .flt .., _, _, _, _ => by simp [Term.toValues, Term.formedReads, Safe]
  | .name x, _, _, _, _ => by
    cases h : m.name x <;> simp [Term.toValues, h, Term.formedReads, Safe, Accept]
  | .entry t, _, _, _, _ => by simp [Term.toValues, Term.formedReads, Safe, Accept]
  | .deref u, _, g, _, _ => by
    obtain ⟨x, a, _, e⟩ := sel_cases g
    rw [e]
    cases a
    · cases h : m.deref x <;> simp [selTerm, Term.toValues, h, Term.formedReads, Safe, Accept]
    · cases h : m.entryDeref x <;> simp [selTerm, Term.toValues, h, Term.formedReads, Safe, Accept]
  | .field t f, whole, g, pre, uses => by
    rw [Term.usesIn] at uses
    simp only [Term.toValues, Term.formedReads, Safe, forall_append]
    exact ⟨term t whole g (pre.down (by simp) (fun h _ => h) (by simp)) uses, by simp [Accept]⟩
  | .payload t v f, whole, g, pre, uses => by
    rw [Term.usesIn] at uses
    simp only [Term.toValues, Term.formedReads, Safe, forall_append]
    exact ⟨term t whole g (pre.down (by simp) (fun h _ => h) (by simp)) uses, by simp [Accept]⟩
  | .index t i, whole, g, pre, uses => by
    rw [Term.usesIn, forall_append] at uses
    have hp : PrefixOf whole t := pre.down (by simp) (by
      intro h no
      cases t <;> first | exact h | exact (no _ rfl).elim) (by simp)
    simp only [Term.toValues, Term.formedReads, Safe, forall_append]
    exact ⟨⟨term t whole g.1 hp uses.1, term i i g.2 (self _) uses.2⟩, by simp [Accept]⟩
  | .measure t k, whole, g, pre, uses => by
    rw [Term.usesIn] at uses
    change Good [] t at g
    have hm := tv_measure (m := m) (bd := []) identityRename g k
    simp only [tv, mapT_name] at hm
    rcases hm with ⟨y, h⟩ | h
    · simp [h, Term.formedReads, Safe, Accept]
    · have hp : PrefixOf whole t := pre.down (by simp) (fun a _ => a) (by
        intro u e
        exact ⟨u, (Term.measure.inj e).1⟩)
      rw [h, Term.formedReads, Safe, forall_append]
      refine ⟨term t whole g hp uses, ?_⟩
      intro x hx y j eq
      obtain rfl := List.mem_singleton.mp hx
      exact argument g pre uses (h.trans (congrArg (fun z => Term.measure z k) (Term.measure.inj eq).1))
  | .row _ _ ts, _, g, _, uses => by
    rw [Term.usesIn] at uses
    rw [Term.toValues, Term.formedReads]
    exact terms ts g uses
  | .add a b, _, g, _, uses => by
    rw [Term.usesIn, forall_append] at uses
    simp only [Term.toValues, Term.formedReads, Safe, forall_append]
    exact ⟨term a a g.1 (self _) uses.1, term b b g.2 (self _) uses.2⟩
  | .sub a b, _, g, _, uses => by
    rw [Term.usesIn, forall_append] at uses
    simp only [Term.toValues, Term.formedReads, Safe, forall_append]
    exact ⟨term a a g.1 (self _) uses.1, term b b g.2 (self _) uses.2⟩
  | .mul a b, _, g, _, uses => by
    rw [Term.usesIn, forall_append] at uses
    simp only [Term.toValues, Term.formedReads, Safe, forall_append]
    exact ⟨term a a g.1 (self _) uses.1, term b b g.2 (self _) uses.2⟩

theorem terms : ∀ ts : Terms, GoodTs [] ts → (∀ u ∈ Terms.usesIn [] ts, Use m P u) →
    Safe P (Terms.toValues m [] ts).formedReads
  | .nil, _, _ => by simp [Terms.toValues, Terms.formedReads, Safe]
  | .cons t ts, g, uses => by
    rw [Terms.usesIn, forall_append] at uses
    rw [Terms.toValues, Terms.formedReads, Safe, forall_append]
    exact ⟨term t t g.1 (self _) uses.1, terms ts g.2 uses.2⟩
end

theorem normalized (t : Term) (a : Bool) (g : Shaped [] t)
    (stable : (Term.toValues m [] (t.normAt a)).stable = true) (whole : Term) (pre : PrefixOf whole (t.normAt a))
    (uses : ∀ u ∈ Term.usesIn [] whole (t.normAt a), Use m P u) :
    Safe P (Term.toValues m [] (t.normAt a)).reads := by
  have good := good_of (m := m) (bd := []) identityRename _ (normal_normAt a t) (shaped_norm t a g)
    (by simpa only [tv, mapT_name] using stable)
  have norm := norm_of_normal _ (tv_normal (m := m) (bd := []) identityRename _ good)
  simp only [tv, mapT_name] at norm
  rw [Term.reads, Term.norm, norm]
  exact term _ _ good pre uses

theorem relation (r : Rel) (g : RelShaped [] r) (stable : (r.toValues m []).stable = true)
    (uses : ∀ u ∈ r.readUses [], Use m P u) : Safe P (r.toValues m []).reads := by
  induction r with
  | truth1 _ _ ih => exact ih g stable uses
  | truth2 _ _ _ iha ihb =>
    simp only [Rel.toValues, Rel.stable, Bool.and_eq_true, Rel.readUses, forall_append, Rel.reads,
      Safe] at stable uses ⊢
    exact ⟨iha g.1 stable.1 uses.1, ihb g.2 stable.2 uses.2⟩
  | cmp _ a b =>
    simp only [Rel.toValues, Rel.stable, Bool.and_eq_true, Rel.readUses, forall_append, Rel.reads,
      Safe] at stable uses ⊢
    exact ⟨normalized a false g.1 stable.1 _ (self _) uses.1, normalized b false g.2 stable.2 _ (self _) uses.2⟩
  | defined _ a b =>
    simp only [Rel.toValues, Rel.stable, Bool.and_eq_true, Rel.readUses, forall_append, Rel.reads,
      Safe] at stable uses ⊢
    exact ⟨normalized a false g.1 stable.1 _ (self _) uses.1, normalized b false g.2 stable.2 _ (self _) uses.2⟩
  | paired a b =>
    simp only [Rel.toValues, Rel.stable, Bool.and_eq_true, Rel.readUses, forall_append, Rel.reads,
      Safe] at stable uses ⊢
    exact ⟨normalized a false g.1 stable.1 _ (self _) uses.1, normalized b false g.2 stable.2 _ (self _) uses.2⟩
  | unchanged t =>
    simp only [Rel.toValues, Rel.stable, Bool.and_eq_true, Rel.readUses, forall_append, Rel.reads,
      Safe] at stable uses ⊢
    exact ⟨normalized t false g.2.2 stable.1 _ (self _) uses.1, normalized t true g.2.2 stable.2 _ (self _) uses.2⟩
  | bare t => exact normalized t false g stable _ (self _) uses
  | isV t _ v =>
    exact normalized t false g stable (.payload (t.normAt false) v "")
      ⟨fun h _ => h, fun _ h => by cases h⟩ uses

end Measured

theorem measured_names {σ : StateSetting} {m : ReadMap} {r out : Rel} {avoid : List String} (P : String → Prop)
    (shape : RelShaped [] r)
    (checked : (Stated.rel r).checkedValues σ m avoid = some (.rel out))
    (names : ∀ u ∈ r.readUses [], u.selection = none → P ((u.mapped m).getD u.root))
    (selected : ∀ u ∈ r.readUses [], u.selection.isSome = true → m.length u.root = none →
      ∀ y, u.mapped m = some y → P y) :
    ∀ p ∈ out.valueMeasures, P p.1 := by
  obtain ⟨eq, stable⟩ := checkedValues_stable checked
  change Stated.rel _ = _ at eq
  cases eq
  have uses : ∀ u ∈ r.readUses [], Measured.Use m P u := by
    intro u hu
    refine ⟨names u hu, fun hs => ?_⟩
    cases hy : u.mapped m with
    | some y => exact ⟨y, rfl, fun hl => selected u hu hs hl y hy⟩
    | none =>
      unfold Stated.checkedValues at checked
      obtain ⟨_, _, checked⟩ := rel_bind_some checked
      obtain ⟨_, guardOk, _⟩ := rel_bind_some checked
      have hn : u.selection.isNone = false := by cases h : u.selection <;> simp_all
      have bad : ((Stated.rel r).readUses.all fun x => (x.mapped m).isSome ||
          (x.selection.isNone && !m.shadowed x.root && (σ.constant x.root).isSome)) ≠ true := by
        intro ok
        have hx := List.all_eq_true.mp ok u hu
        simp [hy, hn] at hx
      simp [guard, bad] at guardOk
  intro p hp
  exact Measured.relation r shape stable uses _ (StateProof.Extend.valueMeasures_mem hp) _ _ rfl

end Kernel.ReadMapProof
