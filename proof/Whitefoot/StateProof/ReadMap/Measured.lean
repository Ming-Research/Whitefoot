import Whitefoot.StateProof.ReadMap.Clause
import Whitefoot.StateProof.Measures

/-! # Bare names measured after rewriting a relation -/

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
      rw [Term.toValues, h] at eq
      cases eq
  | _ => simp [Term.toValues] at eq

end Measured
end Kernel.ReadMapProof
