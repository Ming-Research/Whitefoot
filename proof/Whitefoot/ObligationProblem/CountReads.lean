module

public import Whitefoot.ObligationProblem.Derives
public import Whitefoot.StateProof.ReadMap

/-!
# A question about a count reads no element

An obligation at an exit may read the length of a range whose elements the
stores no longer hold. The derivation then asks further questions, made from
the obligation's own reads: of the ends of its ranges, of its guards, of the
values that hold a payload it reads, of its indices and of the measures those
facts mention. This file follows what such a question may select. `L` says
through which parameters, and at which version, the elements may be read. A
use is kept (`UseKept`) where it is through one of those or is a direct count
itself, and each term made from kept ones is kept.
-/

@[expose] public section


namespace Kernel.ObligationProblem

open ReadMapProof RelSubst

/-- A use goes through a parameter whose elements may be read, or is a direct
count. A use with no selection is of the root's own value. -/
def UseKept (L : String → Bool → Prop) (u : ReadUse) : Prop :=
  ∀ a, u.selection = some a → L u.root a ∨ u.term.directLength? = some (u.root, a)

mutual
/-- Each selection a term makes, but for a direct count in an index or an
operand, goes through a parameter whose elements may be read. -/
def Solid (L : String → Bool → Prop) : Term → Prop
  | .lit .. => True
  | .flt .. => True
  | .name _ => True
  | .deref (.name x) => L x false
  | .deref (.entry (.name x)) => L x true
  | .entry t | .field t _ | .payload t _ _ | .measure t _ | .deref t => Solid L t
  | .index t i => Solid L t ∧ (i.directLength?.isSome = true ∨ Solid L i)
  | .row _ _ args => SolidTs L args
  | .add a b | .sub a b | .mul a b =>
    (a.directLength?.isSome = true ∨ Solid L a) ∧ (b.directLength?.isSome = true ∨ Solid L b)

/-- The same of a row's operands. -/
def SolidTs (L : String → Bool → Prop) : Terms → Prop
  | .nil => True
  | .cons t r => (t.directLength?.isSome = true ∨ Solid L t) ∧ SolidTs L r
end

/-- A term whose uses are kept: a direct count, or one whose selections are
all through parameters whose elements may be read. -/
def Tame (L : String → Bool → Prop) (t : Term) : Prop := t.directLength?.isSome = true ∨ Solid L t

variable {L : String → Bool → Prop}

theorem solid_deref {t : Term} (hx : ∀ x, t ≠ .name x) (he : ∀ x, t ≠ .entry (.name x)) :
    Solid L (.deref t) = Solid L t := by
  cases t with
  | name x => exact absurd rfl (hx x)
  | entry u =>
    cases u with
    | name x => exact absurd rfl (he x)
    | _ => simp only [Solid]
  | _ => simp only [Solid]

theorem direct_shape {t : Term} {x : String} {a : Bool} (h : t.directLength? = some (x, a)) :
    t = .measure (.deref (if a then .entry (.name x) else .name x)) "len" := by
  unfold Term.directLength? at h
  split at h
  · unfold Term.throughParameter? at h
    split at h
    · cases h
      rfl
    · cases h
      rfl
    · cases h
  · cases h

/-- A direct count makes one use, of the count itself. -/
theorem direct_uses {bs : List Binder} {t : Term} (h : t.directLength?.isSome = true) :
    ∀ u ∈ Term.usesIn bs t t, u.term = t ∧ UseKept L u := by
  obtain ⟨⟨x, a⟩, h⟩ := Option.isSome_iff_exists.1 h
  intro u hu
  have hu' : u = ⟨bs, x, t, some a⟩ := by
    have hs := direct_shape h
    cases a
    · rw [ite_eq_right (by decide)] at hs
      subst hs
      simpa [Term.usesIn] using hu
    · rw [ite_eq_left rfl] at hs
      subst hs
      simpa [Term.usesIn] using hu
  rw [hu']
  refine ⟨rfl, fun b hb => ?_⟩
  cases hb
  exact Or.inr h

mutual
/-- Each use a solid term makes is kept, whichever term the use is given. -/
theorem solid_uses {bs : List Binder} : ∀ (n w : Term), Solid L n → ∀ u ∈ Term.usesIn bs w n, UseKept L u
  | .lit .., _, _, u, hu => by simp [Term.usesIn] at hu
  | .flt .., _, _, u, hu => by simp [Term.usesIn] at hu
  | .name x, w, _, u, hu => by
    intro a ha
    cases hx : bs.any (·.var == x) with
    | true => simp [Term.usesIn, hx] at hu
    | false =>
      have hu' : u = ⟨bs, x, w, none⟩ := by simpa [Term.usesIn, hx] using hu
      rw [hu'] at ha
      cases ha
  | .entry t, w, h, u, hu =>
    solid_uses t w (by simpa only [Solid] using h) u (by simpa only [Term.usesIn] using hu)
  | .field t _, w, h, u, hu =>
    solid_uses t w (by simpa only [Solid] using h) u (by simpa only [Term.usesIn] using hu)
  | .payload t _ _, w, h, u, hu =>
    solid_uses t w (by simpa only [Solid] using h) u (by simpa only [Term.usesIn] using hu)
  | .measure t _, w, h, u, hu =>
    solid_uses t w (by simpa only [Solid] using h) u (by simpa only [Term.usesIn] using hu)
  | .deref t, w, h, u, hu => by
    by_cases hx : ∃ x, t = .name x
    · obtain ⟨x, rfl⟩ := hx
      have hu' : u = ⟨bs, x, w, some false⟩ := by simpa [Term.usesIn] using hu
      have h' : L x false := by simpa only [Solid] using h
      rw [hu']
      intro a ha
      cases ha
      exact Or.inl h'
    by_cases he : ∃ x, t = .entry (.name x)
    · obtain ⟨x, rfl⟩ := he
      have hu' : u = ⟨bs, x, w, some true⟩ := by simpa [Term.usesIn] using hu
      have h' : L x true := by simpa only [Solid] using h
      rw [hu']
      intro a ha
      cases ha
      exact Or.inl h'
    rw [uses_deref (fun x h => hx ⟨x, h⟩) (fun x h => he ⟨x, h⟩)] at hu
    rw [solid_deref (fun x h => hx ⟨x, h⟩) (fun x h => he ⟨x, h⟩)] at h
    exact solid_uses t w h u hu
  | .index t i, w, h, u, hu => by
    have hu' : u ∈ Term.usesIn bs w t ++ Term.usesIn bs i i := by simpa only [Term.usesIn] using hu
    have h' : Solid L t ∧ (i.directLength?.isSome = true ∨ Solid L i) := by simpa only [Solid] using h
    rcases List.mem_append.1 hu' with hu | hu
    · exact solid_uses t w h'.1 u hu
    · exact h'.2.elim (fun hd => (direct_uses hd u hu).2) fun hs => solid_uses i i hs u hu
  | .row _ _ args, _, h, u, hu =>
    solidTs_uses args (by simpa only [Solid] using h) u (by simpa only [Term.usesIn] using hu)
  | .add a b, _, h, u, hu => by
    have hu' : u ∈ Term.usesIn bs a a ++ Term.usesIn bs b b := by simpa only [Term.usesIn] using hu
    have h' : (a.directLength?.isSome = true ∨ Solid L a) ∧ (b.directLength?.isSome = true ∨ Solid L b) := by
      simpa only [Solid] using h
    rcases List.mem_append.1 hu' with hu | hu
    · exact h'.1.elim (fun hd => (direct_uses hd u hu).2) fun hs => solid_uses a a hs u hu
    · exact h'.2.elim (fun hd => (direct_uses hd u hu).2) fun hs => solid_uses b b hs u hu
  | .sub a b, _, h, u, hu => by
    have hu' : u ∈ Term.usesIn bs a a ++ Term.usesIn bs b b := by simpa only [Term.usesIn] using hu
    have h' : (a.directLength?.isSome = true ∨ Solid L a) ∧ (b.directLength?.isSome = true ∨ Solid L b) := by
      simpa only [Solid] using h
    rcases List.mem_append.1 hu' with hu | hu
    · exact h'.1.elim (fun hd => (direct_uses hd u hu).2) fun hs => solid_uses a a hs u hu
    · exact h'.2.elim (fun hd => (direct_uses hd u hu).2) fun hs => solid_uses b b hs u hu
  | .mul a b, _, h, u, hu => by
    have hu' : u ∈ Term.usesIn bs a a ++ Term.usesIn bs b b := by simpa only [Term.usesIn] using hu
    have h' : (a.directLength?.isSome = true ∨ Solid L a) ∧ (b.directLength?.isSome = true ∨ Solid L b) := by
      simpa only [Solid] using h
    rcases List.mem_append.1 hu' with hu | hu
    · exact h'.1.elim (fun hd => (direct_uses hd u hu).2) fun hs => solid_uses a a hs u hu
    · exact h'.2.elim (fun hd => (direct_uses hd u hu).2) fun hs => solid_uses b b hs u hu

theorem solidTs_uses {bs : List Binder} : ∀ ts : Terms, SolidTs L ts → ∀ u ∈ Terms.usesIn bs ts, UseKept L u
  | .nil, _, u, hu => by simp [Terms.usesIn] at hu
  | .cons t r, h, u, hu => by
    have hu' : u ∈ Term.usesIn bs t t ++ Terms.usesIn bs r := by simpa only [Terms.usesIn] using hu
    have h' : (t.directLength?.isSome = true ∨ Solid L t) ∧ SolidTs L r := by simpa only [SolidTs] using h
    rcases List.mem_append.1 hu' with hu | hu
    · exact h'.1.elim (fun hd => (direct_uses hd u hu).2) fun hs => solid_uses t t hs u hu
    · exact solidTs_uses r h'.2 u hu
end

/-- The uses of a direct count or a solid term are kept. -/
theorem tame_uses {bs : List Binder} {t : Term} (h : Tame L t) : ∀ u ∈ Term.usesIn bs t t, UseKept L u :=
  h.elim (fun hd u hu => (direct_uses hd u hu).2) (solid_uses t t)

/-- A selection whose use names a term that is no direct count goes through a
parameter whose elements may be read. -/
theorem use_selects {bs : List Binder} {x : String} {w : Term} {a : Bool} (hw : w.directLength? = none)
    (h : UseKept L ⟨bs, x, w, some a⟩) : L x a := by
  rcases h a rfl with h | h
  · exact h
  · have h' : w.directLength? = some (x, a) := h
    rw [hw] at h'
    cases h'

mutual
theorem uses_solid {bs : List Binder} : ∀ (n w : Term), w.directLength? = none →
    (∀ u ∈ Term.usesIn bs w n, UseKept L u) → Solid L n
  | .lit .., _, _, _ => by simp only [Solid]
  | .flt .., _, _, _ => by simp only [Solid]
  | .name _, _, _, _ => by simp only [Solid]
  | .entry t, w, hw, h => by
    have ih := uses_solid t w hw fun u hu => h u (by simpa only [Term.usesIn] using hu)
    simpa only [Solid] using ih
  | .field t _, w, hw, h => by
    have ih := uses_solid t w hw fun u hu => h u (by simpa only [Term.usesIn] using hu)
    simpa only [Solid] using ih
  | .payload t _ _, w, hw, h => by
    have ih := uses_solid t w hw fun u hu => h u (by simpa only [Term.usesIn] using hu)
    simpa only [Solid] using ih
  | .measure t _, w, hw, h => by
    have ih := uses_solid t w hw fun u hu => h u (by simpa only [Term.usesIn] using hu)
    simpa only [Solid] using ih
  | .deref t, w, hw, h => by
    by_cases hx : ∃ x, t = .name x
    · obtain ⟨x, rfl⟩ := hx
      have h' : L x false := use_selects hw (h ⟨bs, x, w, some false⟩ (by simp [Term.usesIn]))
      simpa only [Solid] using h'
    by_cases he : ∃ x, t = .entry (.name x)
    · obtain ⟨x, rfl⟩ := he
      have h' : L x true := use_selects hw (h ⟨bs, x, w, some true⟩ (by simp [Term.usesIn]))
      simpa only [Solid] using h'
    rw [uses_deref (fun x h => hx ⟨x, h⟩) (fun x h => he ⟨x, h⟩)] at h
    rw [solid_deref (fun x h => hx ⟨x, h⟩) (fun x h => he ⟨x, h⟩)]
    exact uses_solid t w hw h
  | .index t i, w, hw, h => by
    have h' : ∀ u ∈ Term.usesIn bs w t ++ Term.usesIn bs i i, UseKept L u := by
      simpa only [Term.usesIn] using h
    have h1 := uses_solid t w hw fun u hu => h' u (List.mem_append_left _ hu)
    have h2 : i.directLength?.isSome = true ∨ Solid L i := by
      cases hd : i.directLength? with
      | some _ => exact Or.inl rfl
      | none => exact Or.inr (uses_solid i i hd fun u hu => h' u (List.mem_append_right _ hu))
    simpa only [Solid] using And.intro h1 h2
  | .row _ _ args, _, _, h => by
    have ih := uses_solidTs args fun u hu => h u (by simpa only [Term.usesIn] using hu)
    simpa only [Solid] using ih
  | .add a b, _, _, h => by
    have h' : ∀ u ∈ Term.usesIn bs a a ++ Term.usesIn bs b b, UseKept L u := by
      simpa only [Term.usesIn] using h
    have h1 : a.directLength?.isSome = true ∨ Solid L a := by
      cases hd : a.directLength? with
      | some _ => exact Or.inl rfl
      | none => exact Or.inr (uses_solid a a hd fun u hu => h' u (List.mem_append_left _ hu))
    have h2 : b.directLength?.isSome = true ∨ Solid L b := by
      cases hd : b.directLength? with
      | some _ => exact Or.inl rfl
      | none => exact Or.inr (uses_solid b b hd fun u hu => h' u (List.mem_append_right _ hu))
    simpa only [Solid] using And.intro h1 h2
  | .sub a b, _, _, h => by
    have h' : ∀ u ∈ Term.usesIn bs a a ++ Term.usesIn bs b b, UseKept L u := by
      simpa only [Term.usesIn] using h
    have h1 : a.directLength?.isSome = true ∨ Solid L a := by
      cases hd : a.directLength? with
      | some _ => exact Or.inl rfl
      | none => exact Or.inr (uses_solid a a hd fun u hu => h' u (List.mem_append_left _ hu))
    have h2 : b.directLength?.isSome = true ∨ Solid L b := by
      cases hd : b.directLength? with
      | some _ => exact Or.inl rfl
      | none => exact Or.inr (uses_solid b b hd fun u hu => h' u (List.mem_append_right _ hu))
    simpa only [Solid] using And.intro h1 h2
  | .mul a b, _, _, h => by
    have h' : ∀ u ∈ Term.usesIn bs a a ++ Term.usesIn bs b b, UseKept L u := by
      simpa only [Term.usesIn] using h
    have h1 : a.directLength?.isSome = true ∨ Solid L a := by
      cases hd : a.directLength? with
      | some _ => exact Or.inl rfl
      | none => exact Or.inr (uses_solid a a hd fun u hu => h' u (List.mem_append_left _ hu))
    have h2 : b.directLength?.isSome = true ∨ Solid L b := by
      cases hd : b.directLength? with
      | some _ => exact Or.inl rfl
      | none => exact Or.inr (uses_solid b b hd fun u hu => h' u (List.mem_append_right _ hu))
    simpa only [Solid] using And.intro h1 h2

theorem uses_solidTs {bs : List Binder} : ∀ ts : Terms, (∀ u ∈ Terms.usesIn bs ts, UseKept L u) → SolidTs L ts
  | .nil, _ => by simp only [SolidTs]
  | .cons t r, h => by
    have h' : ∀ u ∈ Term.usesIn bs t t ++ Terms.usesIn bs r, UseKept L u := by
      simpa only [Terms.usesIn] using h
    have h1 : t.directLength?.isSome = true ∨ Solid L t := by
      cases hd : t.directLength? with
      | some _ => exact Or.inl rfl
      | none => exact Or.inr (uses_solid t t hd fun u hu => h' u (List.mem_append_left _ hu))
    have h2 := uses_solidTs r fun u hu => h' u (List.mem_append_right _ hu)
    simpa only [SolidTs] using And.intro h1 h2
end

theorem uses_tame {bs : List Binder} {t : Term} (h : ∀ u ∈ Term.usesIn bs t t, UseKept L u) : Tame L t := by
  cases hd : t.directLength? with
  | some _ => exact Or.inl (by rw [hd]; rfl)
  | none => exact Or.inr (uses_solid t t hd h)

/-! ## Terms and relations -/

/-- A term in formation's form whose uses are kept. -/
def Kept (L : String → Bool → Prop) (t : Term) : Prop := EntryNormal t ∧ Tame L t

/-- Under whichever binders a term stands, its uses are kept. -/
def TermKept (L : String → Bool → Prop) (t : Term) : Prop := ∀ bs, ∀ u ∈ t.readUses bs, UseKept L u

/-- The same of a relation. -/
def RelKept (L : String → Bool → Prop) (r : Rel) : Prop := ∀ bs, ∀ u ∈ r.readUses bs, UseKept L u

/-- The same of a binder's ends. -/
def BinderKept (L : String → Bool → Prop) (b : Binder) : Prop := TermKept L b.lo ∧ TermKept L b.hi

/-- The uses a clause makes are kept. -/
def StatedKept (L : String → Bool → Prop) (s : Stated) : Prop := ∀ u ∈ s.readUses, UseKept L u

theorem termKept_iff {t : Term} : TermKept L t ↔ Tame L t.norm :=
  ⟨fun h => uses_tame (h []), fun h _ => tame_uses h⟩

theorem termKept_of {bs : List Binder} {t : Term} (h : ∀ u ∈ t.readUses bs, UseKept L u) : TermKept L t :=
  termKept_iff.2 (uses_tame h)

theorem Kept.uses {t : Term} (h : Kept L t) : TermKept L t := by
  refine termKept_iff.2 ?_
  rw [Term.norm, norm_of_normal t h.1]
  exact h.2

theorem TermKept.norm {t : Term} (h : TermKept L t) : Kept L t.norm :=
  ⟨normal_normAt false t, termKept_iff.1 h⟩

theorem lit_kept (b : Nat) (s : Bool) (z : Int) : TermKept L (.lit b s z) := fun _ _ hu => by
  simp [Term.readUses, Term.norm, Term.normAt, Term.usesIn] at hu

theorem relKept_of {bs : List Binder} : ∀ r : Rel, (∀ u ∈ r.readUses bs, UseKept L u) → RelKept L r
  | .truth1 _ a, h => relKept_of a h
  | .truth2 _ a b, h => fun cs u hu =>
    (List.mem_append.1 hu).elim (relKept_of a (fun u hu => h u (List.mem_append_left _ hu)) cs u)
      (relKept_of b (fun u hu => h u (List.mem_append_right _ hu)) cs u)
  | .cmp _ a b, h => fun cs u hu =>
    (List.mem_append.1 hu).elim (termKept_of (t := a) (fun u hu => h u (List.mem_append_left _ hu)) cs u)
      (termKept_of (t := b) (fun u hu => h u (List.mem_append_right _ hu)) cs u)
  | .defined _ a b, h => fun cs u hu =>
    (List.mem_append.1 hu).elim (termKept_of (t := a) (fun u hu => h u (List.mem_append_left _ hu)) cs u)
      (termKept_of (t := b) (fun u hu => h u (List.mem_append_right _ hu)) cs u)
  | .paired a b, h => fun cs u hu =>
    (List.mem_append.1 hu).elim (termKept_of (t := a) (fun u hu => h u (List.mem_append_left _ hu)) cs u)
      (termKept_of (t := b) (fun u hu => h u (List.mem_append_right _ hu)) cs u)
  | .isV t _ _, h => termKept_of (t := t) h
  | .bare t, h => termKept_of (t := t) h
  | .unchanged t, h => fun cs u hu =>
    (List.mem_append.1 hu).elim (termKept_of (t := t) (fun u hu => h u (List.mem_append_left _ hu)) cs u)
      (termKept_of (t := .entry t) (fun u hu => h u (List.mem_append_right _ hu)) cs u)

theorem cmp_kept {op : Cmp} {a b : Term} (ha : TermKept L a) (hb : TermKept L b) : RelKept L (.cmp op a b) :=
  fun bs u hu => (List.mem_append.1 hu).elim (ha bs u) (hb bs u)

theorem paired_kept {a b : Term} (ha : TermKept L a) (hb : TermKept L b) : RelKept L (.paired a b) :=
  fun bs u hu => (List.mem_append.1 hu).elim (ha bs u) (hb bs u)

theorem bor_kept {k : TruthRow} {a b : Rel} (ha : RelKept L a) (hb : RelKept L b) : RelKept L (.truth2 k a b) :=
  fun bs u hu => (List.mem_append.1 hu).elim (ha bs u) (hb bs u)

/-! ### The terms of kept uses -/

mutual
/-- The term of each use of a kept term is that term or a kept index or
operand of it. -/
theorem use_terms {bs : List Binder} : ∀ (n w : Term), EntryNormal n → Solid L n →
    ∀ u ∈ Term.usesIn bs w n, u.term = w ∨ Kept L u.term
  | .lit .., _, _, _, u, hu => by simp [Term.usesIn] at hu
  | .flt .., _, _, _, u, hu => by simp [Term.usesIn] at hu
  | .name x, w, _, _, u, hu => by
    cases hx : bs.any (·.var == x) with
    | true => simp [Term.usesIn, hx] at hu
    | false =>
      have hu' : u = ⟨bs, x, w, none⟩ := by simpa [Term.usesIn, hx] using hu
      rw [hu']
      exact Or.inl rfl
  | .entry t, w, hn, _, u, hu => by
    obtain ⟨x, rfl⟩ := hn
    cases hx : bs.any (·.var == x) with
    | true => simp [Term.usesIn, hx] at hu
    | false =>
      have hu' : u = ⟨bs, x, w, none⟩ := by simpa [Term.usesIn, hx] using hu
      rw [hu']
      exact Or.inl rfl
  | .field t _, w, hn, h, u, hu =>
    use_terms t w hn (by simpa only [Solid] using h) u (by simpa only [Term.usesIn] using hu)
  | .payload t _ _, w, hn, h, u, hu =>
    use_terms t w hn (by simpa only [Solid] using h) u (by simpa only [Term.usesIn] using hu)
  | .measure t _, w, hn, h, u, hu =>
    use_terms t w hn (by simpa only [Solid] using h) u (by simpa only [Term.usesIn] using hu)
  | .deref t, w, hn, h, u, hu => by
    by_cases hx : ∃ x, t = .name x
    · obtain ⟨x, rfl⟩ := hx
      have hu' : u = ⟨bs, x, w, some false⟩ := by simpa [Term.usesIn] using hu
      rw [hu']
      exact Or.inl rfl
    by_cases he : ∃ x, t = .entry (.name x)
    · obtain ⟨x, rfl⟩ := he
      have hu' : u = ⟨bs, x, w, some true⟩ := by simpa [Term.usesIn] using hu
      rw [hu']
      exact Or.inl rfl
    rw [uses_deref (fun x h => hx ⟨x, h⟩) (fun x h => he ⟨x, h⟩)] at hu
    rw [solid_deref (fun x h => hx ⟨x, h⟩) (fun x h => he ⟨x, h⟩)] at h
    exact use_terms t w hn h u hu
  | .index t i, w, hn, h, u, hu => by
    have hu' : u ∈ Term.usesIn bs w t ++ Term.usesIn bs i i := by simpa only [Term.usesIn] using hu
    have h' : Solid L t ∧ (i.directLength?.isSome = true ∨ Solid L i) := by simpa only [Solid] using h
    rcases List.mem_append.1 hu' with hu | hu
    · exact use_terms t w hn.1 h'.1 u hu
    · refine Or.inr ?_
      rcases h'.2 with hd | hs
      · rw [(direct_uses (L := L) hd u hu).1]
        exact ⟨hn.2, Or.inl hd⟩
      · rcases use_terms i i hn.2 hs u hu with e | k
        · rw [e]
          exact ⟨hn.2, Or.inr hs⟩
        · exact k
  | .row _ _ args, _, hn, h, u, hu =>
    Or.inr (use_termsTs args hn (by simpa only [Solid] using h) u (by simpa only [Term.usesIn] using hu))
  | .add a b, _, hn, h, u, hu => by
    have hu' : u ∈ Term.usesIn bs a a ++ Term.usesIn bs b b := by simpa only [Term.usesIn] using hu
    have h' : (a.directLength?.isSome = true ∨ Solid L a) ∧ (b.directLength?.isSome = true ∨ Solid L b) := by
      simpa only [Solid] using h
    refine Or.inr ?_
    rcases List.mem_append.1 hu' with hu | hu
    · rcases h'.1 with hd | hs
      · rw [(direct_uses (L := L) hd u hu).1]
        exact ⟨hn.1, Or.inl hd⟩
      · rcases use_terms a a hn.1 hs u hu with e | k
        · rw [e]
          exact ⟨hn.1, Or.inr hs⟩
        · exact k
    · rcases h'.2 with hd | hs
      · rw [(direct_uses (L := L) hd u hu).1]
        exact ⟨hn.2, Or.inl hd⟩
      · rcases use_terms b b hn.2 hs u hu with e | k
        · rw [e]
          exact ⟨hn.2, Or.inr hs⟩
        · exact k
  | .sub a b, _, hn, h, u, hu => by
    have hu' : u ∈ Term.usesIn bs a a ++ Term.usesIn bs b b := by simpa only [Term.usesIn] using hu
    have h' : (a.directLength?.isSome = true ∨ Solid L a) ∧ (b.directLength?.isSome = true ∨ Solid L b) := by
      simpa only [Solid] using h
    refine Or.inr ?_
    rcases List.mem_append.1 hu' with hu | hu
    · rcases h'.1 with hd | hs
      · rw [(direct_uses (L := L) hd u hu).1]
        exact ⟨hn.1, Or.inl hd⟩
      · rcases use_terms a a hn.1 hs u hu with e | k
        · rw [e]
          exact ⟨hn.1, Or.inr hs⟩
        · exact k
    · rcases h'.2 with hd | hs
      · rw [(direct_uses (L := L) hd u hu).1]
        exact ⟨hn.2, Or.inl hd⟩
      · rcases use_terms b b hn.2 hs u hu with e | k
        · rw [e]
          exact ⟨hn.2, Or.inr hs⟩
        · exact k
  | .mul a b, _, hn, h, u, hu => by
    have hu' : u ∈ Term.usesIn bs a a ++ Term.usesIn bs b b := by simpa only [Term.usesIn] using hu
    have h' : (a.directLength?.isSome = true ∨ Solid L a) ∧ (b.directLength?.isSome = true ∨ Solid L b) := by
      simpa only [Solid] using h
    refine Or.inr ?_
    rcases List.mem_append.1 hu' with hu | hu
    · rcases h'.1 with hd | hs
      · rw [(direct_uses (L := L) hd u hu).1]
        exact ⟨hn.1, Or.inl hd⟩
      · rcases use_terms a a hn.1 hs u hu with e | k
        · rw [e]
          exact ⟨hn.1, Or.inr hs⟩
        · exact k
    · rcases h'.2 with hd | hs
      · rw [(direct_uses (L := L) hd u hu).1]
        exact ⟨hn.2, Or.inl hd⟩
      · rcases use_terms b b hn.2 hs u hu with e | k
        · rw [e]
          exact ⟨hn.2, Or.inr hs⟩
        · exact k

theorem use_termsTs {bs : List Binder} : ∀ ts : Terms, EntryNormalTs ts → SolidTs L ts →
    ∀ u ∈ Terms.usesIn bs ts, Kept L u.term
  | .nil, _, _, u, hu => by simp [Terms.usesIn] at hu
  | .cons t r, hn, h, u, hu => by
    have hu' : u ∈ Term.usesIn bs t t ++ Terms.usesIn bs r := by simpa only [Terms.usesIn] using hu
    have h' : (t.directLength?.isSome = true ∨ Solid L t) ∧ SolidTs L r := by simpa only [SolidTs] using h
    rcases List.mem_append.1 hu' with hu | hu
    · rcases h'.1 with hd | hs
      · rw [(direct_uses (L := L) hd u hu).1]
        exact ⟨hn.1, Or.inl hd⟩
      · rcases use_terms t t hn.1 hs u hu with e | k
        · rw [e]
          exact ⟨hn.1, Or.inr hs⟩
        · exact k
    · exact use_termsTs r hn.2 h'.2 u hu
end

theorem TermKept.terms {t : Term} (h : TermKept L t) {bs : List Binder} : ∀ u ∈ t.readUses bs, Kept L u.term := by
  intro u hu
  have k := h.norm
  rcases k.2 with hd | hs
  · rw [(direct_uses (L := L) hd u hu).1]
    exact k
  · rcases use_terms t.norm t.norm k.1 hs u hu with e | k'
    · rw [e]
      exact k
    · exact k'

theorem RelKept.terms {bs : List Binder} : ∀ {r : Rel}, RelKept L r → ∀ u ∈ r.readUses bs, Kept L u.term
  | .truth1 _ a, h, u, hu => RelKept.terms (r := a) h u hu
  | .truth2 _ a b, h, u, hu =>
    (List.mem_append.1 hu).elim (RelKept.terms (r := a) (fun cs u hu => h cs u (List.mem_append_left _ hu)) u)
      (RelKept.terms (r := b) (fun cs u hu => h cs u (List.mem_append_right _ hu)) u)
  | .cmp _ a b, h, u, hu =>
    (List.mem_append.1 hu).elim (TermKept.terms (t := a) (fun cs u hu => h cs u (List.mem_append_left _ hu)) u)
      (TermKept.terms (t := b) (fun cs u hu => h cs u (List.mem_append_right _ hu)) u)
  | .defined _ a b, h, u, hu =>
    (List.mem_append.1 hu).elim (TermKept.terms (t := a) (fun cs u hu => h cs u (List.mem_append_left _ hu)) u)
      (TermKept.terms (t := b) (fun cs u hu => h cs u (List.mem_append_right _ hu)) u)
  | .paired a b, h, u, hu =>
    (List.mem_append.1 hu).elim (TermKept.terms (t := a) (fun cs u hu => h cs u (List.mem_append_left _ hu)) u)
      (TermKept.terms (t := b) (fun cs u hu => h cs u (List.mem_append_right _ hu)) u)
  | .isV t _ _, h, u, hu => TermKept.terms (t := t) (fun cs u hu => h cs u hu) u hu
  | .bare t, h, u, hu => TermKept.terms (t := t) (fun cs u hu => h cs u hu) u hu
  | .unchanged t, h, u, hu =>
    (List.mem_append.1 hu).elim (TermKept.terms (t := t) (fun cs u hu => h cs u (List.mem_append_left _ hu)) u)
      (TermKept.terms (t := .entry t) (fun cs u hu => h cs u (List.mem_append_right _ hu)) u)

/-! ### The parts kept terms read -/

/-- A read of a field, a payload, an element or a measure. -/
def readsPart : Term → Bool
  | .field .. | .payload .. | .index .. | .measure .. => true
  | _ => false

mutual
theorem formed_parts : ∀ n : Term, EntryNormal n → Tame L n → ∀ q ∈ n.formedReads, readsPart q = true → Kept L q
  | .lit .., _, _, q, h, _ => by simp [Term.formedReads] at h
  | .flt .., _, _, q, h, _ => by simp [Term.formedReads] at h
  | .name x, _, _, q, h, p => by
    have h' : q = .name x := by simpa only [Term.formedReads, List.mem_singleton] using h
    rw [h'] at p
    cases p
  | .entry t, _, _, q, h, p => by
    have h' : q = .entry t := by simpa only [Term.formedReads, List.mem_singleton] using h
    rw [h'] at p
    cases p
  | .field t f, hn, ht, q, h, p => by
    have h' : q ∈ t.formedReads ∨ q = .field t f := by
      simpa only [Term.formedReads, List.mem_append, List.mem_singleton] using h
    rcases h' with h' | rfl
    · rcases ht with hd | hs
      · simp [Term.directLength?] at hd
      · exact formed_parts t hn (Or.inr (by simpa only [Solid] using hs)) q h' p
    · exact ⟨hn, ht⟩
  | .payload t v f, hn, ht, q, h, p => by
    have h' : q ∈ t.formedReads ∨ q = .payload t v f := by
      simpa only [Term.formedReads, List.mem_append, List.mem_singleton] using h
    rcases h' with h' | rfl
    · rcases ht with hd | hs
      · simp [Term.directLength?] at hd
      · exact formed_parts t hn (Or.inr (by simpa only [Solid] using hs)) q h' p
    · exact ⟨hn, ht⟩
  | .measure t m, hn, ht, q, h, p => by
    have h' : q ∈ t.formedReads ∨ q = .measure t m := by
      simpa only [Term.formedReads, List.mem_append, List.mem_singleton] using h
    rcases h' with h' | rfl
    · rcases ht with hd | hs
      · obtain ⟨⟨x, b⟩, hd⟩ := Option.isSome_iff_exists.1 hd
        have shape := direct_shape hd
        injection shape with e _
        rw [e] at h'
        cases b <;> simp [Term.formedReads] at h' <;> rcases h' with rfl | rfl <;> cases p
      · exact formed_parts t hn (Or.inr (by simpa only [Solid] using hs)) q h' p
    · exact ⟨hn, ht⟩
  | .deref t, hn, ht, q, h, p => by
    have h' : q ∈ t.formedReads ∨ q = .deref t := by
      simpa only [Term.formedReads, List.mem_append, List.mem_singleton] using h
    rcases h' with h' | rfl
    · by_cases hx : ∃ x, t = .name x
      · obtain ⟨x, rfl⟩ := hx
        exact formed_parts (.name x) hn (Or.inr (by simp only [Solid])) q h' p
      by_cases he : ∃ x, t = .entry (.name x)
      · obtain ⟨x, rfl⟩ := he
        exact formed_parts (.entry (.name x)) hn (Or.inr (by simp only [Solid])) q h' p
      rcases ht with hd | hs
      · simp [Term.directLength?] at hd
      · rw [solid_deref (fun x h => hx ⟨x, h⟩) (fun x h => he ⟨x, h⟩)] at hs
        exact formed_parts t hn (Or.inr hs) q h' p
    · cases p
  | .index t i, hn, ht, q, h, p => by
    have h' : (q ∈ t.formedReads ∨ q ∈ i.formedReads) ∨ q = .index t i := by
      simpa only [Term.formedReads, List.mem_append, List.mem_singleton] using h
    rcases h' with h' | rfl
    · rcases ht with hd | hs
      · simp [Term.directLength?] at hd
      · have hs' : Solid L t ∧ (i.directLength?.isSome = true ∨ Solid L i) := by simpa only [Solid] using hs
        exact h'.elim (fun h => formed_parts t hn.1 (Or.inr hs'.1) q h p) fun h => formed_parts i hn.2 hs'.2 q h p
    · exact ⟨hn, ht⟩
  | .row _ _ args, hn, ht, q, h, p => by
    rcases ht with hd | hs
    · simp [Term.directLength?] at hd
    · exact formed_partsTs args hn (by simpa only [Solid] using hs) q (by simpa only [Term.formedReads] using h) p
  | .add c d, hn, ht, q, h, p => by
    have h' : q ∈ c.formedReads ∨ q ∈ d.formedReads := by
      simpa only [Term.formedReads, List.mem_append] using h
    rcases ht with hd | hs
    · simp [Term.directLength?] at hd
    · have hs' : (c.directLength?.isSome = true ∨ Solid L c) ∧ (d.directLength?.isSome = true ∨ Solid L d) := by
        simpa only [Solid] using hs
      exact h'.elim (fun h => formed_parts c hn.1 hs'.1 q h p) fun h => formed_parts d hn.2 hs'.2 q h p
  | .sub c d, hn, ht, q, h, p => by
    have h' : q ∈ c.formedReads ∨ q ∈ d.formedReads := by
      simpa only [Term.formedReads, List.mem_append] using h
    rcases ht with hd | hs
    · simp [Term.directLength?] at hd
    · have hs' : (c.directLength?.isSome = true ∨ Solid L c) ∧ (d.directLength?.isSome = true ∨ Solid L d) := by
        simpa only [Solid] using hs
      exact h'.elim (fun h => formed_parts c hn.1 hs'.1 q h p) fun h => formed_parts d hn.2 hs'.2 q h p
  | .mul c d, hn, ht, q, h, p => by
    have h' : q ∈ c.formedReads ∨ q ∈ d.formedReads := by
      simpa only [Term.formedReads, List.mem_append] using h
    rcases ht with hd | hs
    · simp [Term.directLength?] at hd
    · have hs' : (c.directLength?.isSome = true ∨ Solid L c) ∧ (d.directLength?.isSome = true ∨ Solid L d) := by
        simpa only [Solid] using hs
      exact h'.elim (fun h => formed_parts c hn.1 hs'.1 q h p) fun h => formed_parts d hn.2 hs'.2 q h p

theorem formed_partsTs : ∀ ts : Terms, EntryNormalTs ts → SolidTs L ts → ∀ q ∈ Terms.formedReads ts,
    readsPart q = true → Kept L q
  | .nil, _, _, q, h, _ => by simp [Terms.formedReads] at h
  | .cons t r, hn, hs, q, h, p => by
    have h' : q ∈ t.formedReads ∨ q ∈ Terms.formedReads r := by
      simpa only [Terms.formedReads, List.mem_append] using h
    have hs' : (t.directLength?.isSome = true ∨ Solid L t) ∧ SolidTs L r := by simpa only [SolidTs] using hs
    exact h'.elim (fun h => formed_parts t hn.1 hs'.1 q h p) fun h => formed_partsTs r hn.2 hs'.2 q h p
end

theorem TermKept.parts {t : Term} (h : TermKept L t) {q : Term} (hq : q ∈ t.reads) (p : readsPart q = true) :
    Kept L q :=
  formed_parts t.norm h.norm.1 h.norm.2 q hq p

theorem RelKept.parts {q : Term} (p : readsPart q = true) : ∀ {r : Rel}, RelKept L r → q ∈ r.reads → Kept L q
  | .truth1 _ a, h, hm => RelKept.parts p (r := a) h hm
  | .truth2 _ a b, h, hm =>
    (List.mem_append.1 hm).elim (RelKept.parts p (r := a) (fun cs u hu => h cs u (List.mem_append_left _ hu)))
      (RelKept.parts p (r := b) (fun cs u hu => h cs u (List.mem_append_right _ hu)))
  | .cmp _ a b, h, hm =>
    (List.mem_append.1 hm).elim
      (fun hm => TermKept.parts (t := a) (fun cs u hu => h cs u (List.mem_append_left _ hu)) hm p)
      fun hm => TermKept.parts (t := b) (fun cs u hu => h cs u (List.mem_append_right _ hu)) hm p
  | .defined _ a b, h, hm =>
    (List.mem_append.1 hm).elim
      (fun hm => TermKept.parts (t := a) (fun cs u hu => h cs u (List.mem_append_left _ hu)) hm p)
      fun hm => TermKept.parts (t := b) (fun cs u hu => h cs u (List.mem_append_right _ hu)) hm p
  | .paired a b, h, hm =>
    (List.mem_append.1 hm).elim
      (fun hm => TermKept.parts (t := a) (fun cs u hu => h cs u (List.mem_append_left _ hu)) hm p)
      fun hm => TermKept.parts (t := b) (fun cs u hu => h cs u (List.mem_append_right _ hu)) hm p
  | .isV t _ _, h, hm => TermKept.parts (t := t) (fun cs u hu => h cs u hu) hm p
  | .bare t, h, hm => TermKept.parts (t := t) (fun cs u hu => h cs u hu) hm p
  | .unchanged t, h, hm =>
    (List.mem_append.1 hm).elim
      (fun hm => TermKept.parts (t := t) (fun cs u hu => h cs u (List.mem_append_left _ hu)) hm p)
      fun hm => TermKept.parts (t := .entry t) (fun cs u hu => h cs u (List.mem_append_right _ hu)) hm p

theorem RelKept.measures {a : Term} {k : String} {r : Rel} (h : RelKept L r) (hm : Term.measure a k ∈ r.reads) :
    Kept L (.measure a k) := h.parts rfl hm

/-- What a defined read says of its last step has kept uses where the read has. -/
theorem definedGuards_kept {t : Term} (h : Kept L t) : ∀ r ∈ definedGuards t, RelKept L r := by
  intro r hr
  have solid (no : t.directLength? = none) : Solid L t := h.2.resolve_left fun hd => by
    rw [no] at hd
    cases hd
  have plain {u : Term} (normal : EntryNormal u) (tame : Tame L u) : TermKept L u := Kept.uses ⟨normal, tame⟩
  cases t with
  | index t i =>
    have hs : Solid L t ∧ (i.directLength?.isSome = true ∨ Solid L i) := by simpa only [Solid] using solid rfl
    have ki := plain h.1.2 hs.2
    rcases List.mem_cons.1 hr with rfl | hr
    · exact cmp_kept (lit_kept _ _ _) ki
    · rw [List.mem_singleton.1 hr]
      exact cmp_kept ki (plain (u := .measure t "len") h.1.1 (Or.inr (by simpa only [Solid] using hs.1)))
  | payload t vn f =>
    have hs : Solid L t := by simpa only [Solid] using solid rfl
    rw [List.mem_singleton.1 hr]
    exact plain h.1 (Or.inr hs)
  | _ => cases hr

/-! ### Clauses under binders -/

theorem binders_uses : ∀ (rest pre : List Binder), (∀ b ∈ rest, BinderKept L b) →
    ∀ u ∈ binderUses pre rest, UseKept L u
  | [], _, _, _, hu => by cases hu
  | b :: rest, pre, h, u, hu => by
    rcases List.mem_append.1 hu with hu | hu
    · exact (List.mem_append.1 hu).elim ((h b List.mem_cons_self).1 pre u) ((h b List.mem_cons_self).2 pre u)
    · exact binders_uses rest _ (fun c hc => h c (List.mem_cons_of_mem _ hc)) u hu

theorem uses_binders : ∀ (rest pre : List Binder), (∀ u ∈ binderUses pre rest, UseKept L u) →
    ∀ b ∈ rest, BinderKept L b
  | [], _, _, _, hb => by cases hb
  | b :: rest, pre, h, c, hc => by
    rcases List.mem_cons.1 hc with rfl | hc
    · exact ⟨termKept_of fun u hu => h u (List.mem_append_left _ (List.mem_append_left _ hu)),
        termKept_of fun u hu => h u (List.mem_append_left _ (List.mem_append_right _ hu))⟩
    · exact uses_binders rest _ (fun u hu => h u (List.mem_append_right _ hu)) c hc

/-- The binders and guards a question is asked under. -/
structure ScopeKept (L : String → Bool → Prop) (bs : List Binder) (gs : List Rel) : Prop where
  binders : ∀ b ∈ bs, BinderKept L b
  guards : ∀ g ∈ gs, RelKept L g

theorem rangeRels_kept {name : String} {bs : List Binder} {gs rs : List Rel} (scope : ScopeKept L bs gs)
    (h : ∀ r ∈ rs, RelKept L r) :
    StatedKept L (.range { name := name, binders := bs, guards := gs, concl := rs }) := by
  intro u hu
  rcases List.mem_append.1 hu with hu | hu
  · exact binders_uses bs [] scope.binders u hu
  · obtain ⟨r, hr, hu⟩ := List.mem_flatMap.1 hu
    exact (List.mem_append.1 hr).elim (fun hr => scope.guards r hr bs u hu) fun hr => h r hr bs u hu

theorem StatedKept.scope {c : RangeClause} (h : StatedKept L (.range c)) :
    ScopeKept L c.binders c.guards ∧ ∀ r ∈ c.concl, RelKept L r := by
  have rels : ∀ r ∈ c.guards ++ c.concl, RelKept L r := fun r hr =>
    relKept_of r fun u hu => h u (List.mem_append_right _ (List.mem_flatMap.2 ⟨r, hr, hu⟩))
  exact ⟨⟨uses_binders _ [] fun u hu => h u (List.mem_append_left _ hu),
    fun g hg => rels g (List.mem_append_left _ hg)⟩, fun r hr => rels r (List.mem_append_right _ hr)⟩

theorem inScope_kept {bs : List Binder} {gs : List Rel} {r : Rel} (scope : ScopeKept L bs gs) (h : RelKept L r) :
    StatedKept L (inScope bs gs r) := by
  unfold inScope
  split
  · exact h []
  · exact rangeRels_kept scope fun q hq => by
      rw [List.mem_singleton.1 hq]
      exact h

theorem knownAt_kept {bs : List Binder} {gs rs : List Rel} (scope : ScopeKept L bs gs) (h : ∀ r ∈ rs, RelKept L r) :
    ∀ s ∈ knownAt bs gs rs, StatedKept L s := by
  intro s hs
  unfold knownAt at hs
  split at hs
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hs
    exact h r hr []
  · split at hs
    · cases hs
    · rw [List.mem_singleton.1 hs]
      exact rangeRels_kept scope h

/-- The terms of a clause's uses are kept. -/
theorem StatedKept.terms {s : Stated} (h : StatedKept L s) : ∀ u ∈ s.readUses, Kept L u.term := by
  cases s with
  | rel r => exact fun u hu => (relKept_of r h).terms u hu
  | range c =>
    have k := h.scope
    intro u hu
    rcases List.mem_append.1 hu with hu | hu
    · have binders : ∀ (rest pre : List Binder), (∀ b ∈ rest, BinderKept L b) →
          ∀ u ∈ binderUses pre rest, Kept L u.term := by
        intro rest
        induction rest with
        | nil => exact fun _ _ _ hu => by cases hu
        | cons b rest ih =>
          intro pre h u hu
          rcases List.mem_append.1 hu with hu | hu
          · exact (List.mem_append.1 hu).elim ((h b List.mem_cons_self).1.terms u)
              ((h b List.mem_cons_self).2.terms u)
          · exact ih _ (fun c hc => h c (List.mem_cons_of_mem _ hc)) u hu
      exact binders _ [] k.1.binders u hu
    · obtain ⟨r, hr, hu⟩ := List.mem_flatMap.1 hu
      exact (List.mem_append.1 hr).elim (fun hr => (k.1.guards r hr).terms u hu) fun hr => (k.2 r hr).terms u hu

/-! ### The relations the derivation adds -/

variable {σ : StateSetting}

theorem heldRels_kept {ty : σ.Ty} {t : Term} (h : TermKept L t) : ∀ r ∈ heldRels σ ty t, RelKept L r := by
  intro r hr
  have variant : ∀ w, RelKept L (.isV t false w) := fun _ => h
  have variants : ∀ (vs : List String) (q : Rel), RelKept L q →
      RelKept L (vs.foldl (fun r w => .truth2 .bor r (.isV t false w)) q) := by
    intro vs
    induction vs with
    | nil => exact fun _ hq => hq
    | cons v vs ih => exact fun q hq => ih _ (bor_kept hq (variant v))
  unfold heldRels at hr
  split at hr
  · rcases List.mem_cons.1 hr with rfl | hr
    · exact cmp_kept (lit_kept _ _ _) h
    · rw [List.mem_singleton.1 hr]
      exact cmp_kept h (lit_kept _ _ _)
  · rw [List.mem_singleton.1 hr]
    exact variants _ _ (variant _)
  · cases hr
  · rw [List.mem_singleton.1 hr]
    exact paired_kept h h

theorem fixedLen_lit {ty : σ.Ty} {base l : Term} (h : fixedLen σ ty base = some l) : ∃ b s z, l = .lit b s z := by
  unfold fixedLen at h
  obtain ⟨rel, _, hq⟩ := List.exists_of_findSome?_eq_some h
  split at hq
  · split at hq
    · cases hq
      exact ⟨_, _, _, rfl⟩
    · cases hq
  · cases hq

/-- A measure of a term through whose selections the elements may be read. -/
theorem measure_kept {t : Term} (hs : Solid L t.norm) (m : String) : TermKept L (.measure t m) := by
  refine termKept_iff.2 (Or.inr ?_)
  show Solid L (.measure t.norm m)
  simpa only [Solid] using hs

theorem lenBelow_kept {ty : σ.Ty} {t : Term} (hs : Solid L t.norm) :
    (∀ r ∈ (lenBelow σ ty t).1, RelKept L r) ∧ TermKept L (lenBelow σ ty t).2 := by
  have k := measure_kept hs "len"
  unfold lenBelow
  split
  · next l hl =>
    obtain ⟨b, s, z, rfl⟩ := fixedLen_lit hl
    exact ⟨fun _ hr => absurd hr List.not_mem_nil, lit_kept _ _ _⟩
  · exact ⟨fun r hr => by
      rw [List.mem_singleton.1 hr]
      exact paired_kept k k, k⟩

/-- Each value whose variant a kept term names is a kept term. -/
theorem variantValues_kept : ∀ t : Term, TermKept L t → ∀ v ∈ variantValues t, TermKept L v
  | .payload t w f, h, v, hv => by
    have k : TermKept L t := by
      rcases (show Tame L (.payload t.norm w f) from termKept_iff.1 h) with hd | hs
      · simp [Term.directLength?] at hd
      · exact termKept_iff.2 (Or.inr (by simpa only [Solid] using hs))
    rcases List.mem_append.1 (show v ∈ variantValues t ++ [t] from hv) with hv | hv
    · exact variantValues_kept t k v hv
    · rw [List.mem_singleton.1 hv]
      exact k
  | .field t f, h, v, hv => by
    rcases (show Tame L (.field t.norm f) from termKept_iff.1 h) with hd | hs
    · simp [Term.directLength?] at hd
    · exact variantValues_kept t (termKept_iff.2 (Or.inr (by simpa only [Solid] using hs))) v hv
  | .index t i, h, v, hv => by
    rcases (show Tame L (.index t.norm i.norm) from termKept_iff.1 h) with hd | hs
    · simp [Term.directLength?] at hd
    · have hs' : Solid L t.norm ∧ (i.norm.directLength?.isSome = true ∨ Solid L i.norm) := by
        simpa only [Solid] using hs
      exact variantValues_kept t (termKept_iff.2 (Or.inr hs'.1)) v hv
  | .measure t m, h, v, hv => by
    rcases (show Tame L (.measure t.norm m) from termKept_iff.1 h) with hd | hs
    · -- a count is of a selection, which reads no variant
      obtain ⟨⟨x, b⟩, hd⟩ := Option.isSome_iff_exists.1 hd
      injection direct_shape hd with e _
      cases t with
      | deref u => cases hv
      | entry u => cases hv
      | _ => simp [Term.norm, Term.normAt] at e
    · exact variantValues_kept t (termKept_iff.2 (Or.inr (by simpa only [Solid] using hs))) v hv
  | .lit .., _, _, hv => by cases hv
  | .flt .., _, _, hv => by cases hv
  | .name _, _, _, hv => by cases hv
  | .entry _, _, _, hv => by cases hv
  | .deref _, _, _, hv => by cases hv
  | .row .., _, _, hv => by cases hv
  | .add .., _, _, hv => by cases hv
  | .sub .., _, _, hv => by cases hv
  | .mul .., _, _, hv => by cases hv

theorem distinctTerms_mem {t : Term} {ts : List Term} (h : t ∈ distinctTerms ts) : t ∈ ts := by
  have fold : ∀ (ts acc : List Term),
      t ∈ ts.foldl (fun ts t => if ts.any (·.beq t) then ts else ts ++ [t]) acc → t ∈ acc ∨ t ∈ ts := by
    intro ts
    induction ts with
    | nil => exact fun _ h => Or.inl h
    | cons a ts ih =>
      intro acc h
      rcases ih _ h with h | h
      · dsimp only at h
        split at h
        · exact Or.inl h
        · rcases List.mem_append.1 h with h | h
          · exact Or.inl h
          · rw [List.mem_singleton.1 h]
            exact Or.inr List.mem_cons_self
      · exact Or.inr (List.mem_cons_of_mem _ h)
  exact (fold ts [] h).resolve_left (by simp)

end Kernel.ObligationProblem
