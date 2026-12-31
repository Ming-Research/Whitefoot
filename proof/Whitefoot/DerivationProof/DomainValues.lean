module

public import Whitefoot.DerivationProof.Names
public import Whitefoot.DerivationProof.Solve
public import Whitefoot.DerivationProof.FM
public import Whitefoot.DerivationProof.Theory

/-!
# The truth values the state fixes, and the completed problem

A valuation that makes the state true gives an operand the one integer the
state's facts leave it (`fixed_value`), as the theory step is sound, so each
domain atom has the truth value its row gives there (`domainValues_hold`). With
that the completed problem, its combinations named, is true wherever the problem
and its obligation's use are (`elaborate_ext`).
-/

@[expose] public section


namespace Kernel

open Der

/-- DER-1 step 3 is sound. -/
theorem derTheorySound : DerTheorySound :=
  derTheorySound_of derSolveExact derFMDecidesRational

end Kernel

namespace Kernel.Der.NamesProof

open Elaborate

theorem members_hold {J : Interp} : ∀ (l : Lit), l.holds J → ∀ m ∈ l.members, m.holds J
  | .band a b, h, m, hm => by
    rcases List.mem_append.1 hm with h1 | h1
    · exact members_hold a h.1 m h1
    · exact members_hold b h.2 m h1
  | .le _, h, _, hm | .eq _, h, _, hm | .ne _, h, _, hm | .excl .., h, _, hm | .inSet .., h, _, hm
  | .dom .., h, _, hm | .same .., h, _, hm | .bor .., h, _, hm | .bxor .., h, _, hm
  | .bnot _, h, _, hm => by
    rcases List.mem_singleton.1 hm with rfl
    exact h

/-- What the state says holds at a valuation that agrees, below the problem's
own atoms, with one that makes the problem true. -/
theorem stateLits_hold {p : Problem} {I J : Interp} (hW : p.WellFormed) (hM : Model p I)
    (hA : Agree p.next I J) : ∀ l ∈ p.stateLits, l.holds J := by
  have hb := (base_inv hW hM).good
  have hall : ∀ l ∈ (baseSt p).lits ++ (baseSt p).bounds, l.holds J := fun l hl =>
    (holds_agree hA (hb.bnd.lits l hl)).2 (hb.holds.2.1 l hl)
  intro l hl
  rcases List.mem_append.1 hl with h1 | h1
  · obtain ⟨m, hm, hl⟩ := List.mem_flatMap.1 h1
    exact members_hold m (hall m (List.mem_append_left _ hm)) l hl
  · exact hall l (List.mem_append_right _ h1)

theorem excludes_sound {J : Interp} {reads : List Read} {ls : List Lit} (hr : ReadsCoherent J reads)
    (hl : ∀ l ∈ ls, l.holds J) {l : Lit} (h : excludes reads ls l = true) : ¬ l.holds J := by
  intro hh
  refine derTheorySound _ reads (l :: ls) J h hr (fun m hm => ?_)
  rcases List.mem_cons.1 hm with rfl | hm
  · exact hh
  · exact hl m hm

/-- An expression has the one value the literals leave it. -/
theorem fixed_value {J : Interp} {reads : List Read} {ls : List Lit} (hr : ReadsCoherent J reads)
    (hl : ∀ l ∈ ls, l.holds J) {e : Affine} {c : Int} (h : fixedValue reads ls e = some c) :
    e.eval J.val = c := by
  unfold fixedValue at h
  split at h
  · rename_i hc
    cases h
    cases hco : e.coeffs with
    | nil => simp [Affine.eval, hco]
    | cons t ts => simp [Affine.isConst, hco] at hc
  · split at h
    · cases h
    · dsimp only at h
      split at h
      · rename_i hb
        cases h
        obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hb
        have h3 := excludes_sound hr hl h1
        have h4 := excludes_sound hr hl h2
        simp only [Lit.holds, Affine.sub_def, Affine.eval_sub, Affine.eval_ofConst] at h3 h4
        omega
      · cases h

theorem fixed_values {J : Interp} {reads : List Read} {ls : List Lit} (hr : ReadsCoherent J reads)
    (hl : ∀ l ∈ ls, l.holds J) : ∀ (es : List Affine) (zs : List Int),
      es.mapM (fixedValue reads ls) = some zs → es.map (Affine.eval J.val) = zs
  | [], zs, h => by
    simp only [List.mapM_nil] at h
    cases h
    rfl
  | e :: es, zs, h => by
    rw [List.mapM_cons] at h
    cases he : fixedValue reads ls e with
    | none => rw [he] at h; cases h
    | some c =>
      cases hs : es.mapM (fixedValue reads ls) with
      | none => rw [he, hs] at h; cases h
      | some cs =>
        rw [he, hs] at h
        cases h
        rw [List.map_cons, fixed_value hr hl he, fixed_values hr hl es cs hs]

/-- Each domain atom whose operands the state fixes has the value its row
gives. -/
theorem domainValues_hold {p : Problem} {I J : Interp} (hW : p.WellFormed) (hM : Model p I)
    (hA : Agree p.next I J) {reads : List Read} (hr : ReadsCoherent J reads) (ls : List Lit) :
    ∀ l ∈ p.domainValues reads ls, l.holds J := by
  intro l hl
  unfold Problem.domainValues at hl
  by_cases known : p.domains.isEmpty = true
  · rw [ite_eq_left known] at hl
    cases hl
  rw [ite_eq_right known] at hl
  obtain ⟨d, _, hd⟩ := List.mem_filterMap.1 hl
  obtain ⟨f, hf, hd⟩ := Option.bind_eq_some_iff.1 hd
  obtain ⟨zs, hz, hb⟩ := Option.bind_eq_some_iff.1 hd
  obtain ⟨b, hv, rfl⟩ := Option.map_eq_some_iff.1 hb
  show J.dom d.1 (d.2.map (Affine.eval J.val)) = b
  rw [fixed_values hr (stateLits_hold hW hM hA) d.2 zs hz, hA.dom]
  exact hM.domains _ _ _ _ hf hv

/-- More literals give more domain atoms their values. -/
theorem domainValues_sub (p : Problem) (reads : List Read) {ls ls' : List Lit} (h : ∀ l ∈ ls, l ∈ ls') :
    ∀ l ∈ p.domainValues reads ls, l ∈ p.domainValues reads ls' := by
  intro l hl
  unfold Problem.domainValues at hl ⊢
  by_cases known : p.domains.isEmpty = true
  · rw [ite_eq_left known] at hl
    cases hl
  rw [ite_eq_right known] at hl ⊢
  obtain ⟨d, hd, hv⟩ := List.mem_filterMap.1 hl
  refine List.mem_filterMap.2 ⟨d, ?_, hv⟩
  obtain ⟨m, hm, hmd⟩ := List.mem_filterMap.1 ((FM.mem_dedup _ _).1 hd)
  exact (FM.mem_dedup _ _).2 (List.mem_filterMap.2 ⟨m, h m hm, hmd⟩)

/-- Steps 1 and 2 complete a problem made true, its combinations named, into
one made true at an extended valuation. -/
theorem elaborate_ext {p : Problem} {u : Use} {I : Interp} (hW : p.WellFormed) (hM : Model p I)
    (hU : Use.Holds u p.goal I) : ∃ J, (elaborate p u).st.Holds J ∧ Agree p.next I J := by
  obtain ⟨J, hG, hle, hA⟩ := complete_ext hW hM hU
  obtain ⟨J', hA', hH⟩ := name_ext hG (T := truthTags p.ranges) (fun a ha => by
    have h1 : a < p.next := ranges_lt hW (mem_truthTags ha)
    refine ⟨Nat.lt_of_lt_of_le h1 hle, ?_⟩
    show J.val a = 0 ∨ J.val a = 1
    rw [hA.val a h1]
    exact truthTags_tv hM ha)
  have hAJ := hA.trans (hA'.mono hle)
  obtain ⟨hr, hl, hi, hd, hc⟩ := hH
  refine ⟨J', ⟨hr, fun l hm => ?_, hi, hd, hc⟩, hAJ⟩
  rcases List.mem_append.1 hm with h1 | h1
  · exact hl l (List.mem_append_left _ h1)
  · rcases List.mem_append.1 h1 with h1 | h1
    · exact hl l (List.mem_append_right _ h1)
    · exact domainValues_hold hW hM hAJ hr _ l h1

end Kernel.Der.NamesProof

namespace Kernel

open Der

/-- DER-1 steps 1 and 2 lose no solution: a valuation that makes a
well-formed problem and its obligation's use true extends, on the atoms the
derivation introduces, to one that makes the completed problem true. -/
theorem derElaborationSound : DerElaborationSound := by
  intro p u I hW hM hU
  obtain ⟨J, hH, hA⟩ := Der.NamesProof.elaborate_ext hW hM hU
  exact ⟨J, hH, hA.val, hA.dom, hA.mem⟩

end Kernel
