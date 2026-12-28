import Whitefoot.ObligationProblem.TheoryProof
import Whitefoot.StateProof.Measures

/-! # Where a successful bound gets the measures it reads

The integer table is built from comparisons in the given relations.
A successful supremum consults that table for every nonliteral leaf.
Consequently it cannot give a measure of a new bare name a bound just
because the number happens to be defined. -/

namespace Kernel.StateProof.BoundReads

open Bounds Extend ObligationProblem

variable {τ : RelSetting} {t u : Term} {r : Rel}

private theorem linear : ∀ (t : Term) (l : Lin), Term.lin τ t = some l →
    ∀ p ∈ l.terms, p.1.reads ⊆ t.reads := by
  intro t l h p hp
  cases t with
  | add a b =>
    simp only [Term.lin] at h
    obtain ⟨x,y,hx,hy,rfl⟩ := lin_two (g := fun x y => x.plus y) h
    rcases plus_atoms (lin_shape a x hx).1 hp with m | m
    · obtain ⟨q,hq,e⟩ := List.mem_map.mp m
      rw [← e]
      exact fun _ read => List.mem_append_left _ (linear a x hx q hq read)
    · obtain ⟨q,hq,e⟩ := List.mem_map.mp m
      rw [← e]
      exact fun _ read => List.mem_append_right _ (linear b y hy q hq read)
  | sub a b =>
    simp only [Term.lin] at h
    obtain ⟨x,y,hx,hy,rfl⟩ := lin_two (g := fun x y => x.plus (Lin.scale (-1) y)) h
    rcases plus_atoms (lin_shape a x hx).1 hp with m | m
    · obtain ⟨q,hq,e⟩ := List.mem_map.mp m
      rw [← e]
      exact fun _ read => List.mem_append_left _ (linear a x hx q hq read)
    · obtain ⟨q,hq,e⟩ := List.mem_map.mp m
      obtain ⟨s,hs,d⟩ := List.mem_map.mp (scale_atoms hq)
      rw [← e, ← d]
      exact fun _ read => List.mem_append_right _ (linear b y hy s hs read)
  | mul a b =>
    rcases lin_mul h with ⟨_,x,_,hx,rfl⟩ | ⟨_,x,_,hx,rfl⟩
    · obtain ⟨q,hq,e⟩ := List.mem_map.mp (scale_atoms hp)
      rw [← e]
      exact fun _ read => List.mem_append_right _ (linear b x hx q hq read)
    · obtain ⟨q,hq,e⟩ := List.mem_map.mp (scale_atoms hp)
      rw [← e]
      exact fun _ read => List.mem_append_left _ (linear a x hx q hq read)
  | _ =>
    simp only [Term.lin, Option.some.injEq] at h
    subst l
    simp only [List.mem_singleton, List.not_mem_nil] at hp
    first | contradiction | (subst p; exact fun _ m => m)
termination_by t => sizeOf t

private theorem memberReads (b : Bool) {p : Bool × Rel} (h : p ∈ r.parts b) :
    p.2.reads ⊆ r.reads := by
  induction r generalizing b with
  | truth1 op a ih =>
    cases op <;> cases b <;> simp only [Rel.parts, List.mem_singleton] at h
    all_goals first | (subst p; exact fun _ m => m) | exact ih _ h
  | truth2 op a c ha hc =>
    cases op <;> cases b <;> simp only [Rel.parts, List.mem_singleton, List.mem_append] at h
    all_goals first | (subst p; exact fun _ m => m) |
      (rcases h with h | h
       · exact fun _ m => List.mem_append_left _ (ha _ h m)
       · exact fun _ m => List.mem_append_right _ (hc _ h m))
  | _ =>
    cases b <;> simp only [Rel.parts, List.mem_singleton] at h <;> subst p <;> exact fun _ m => m

private theorem integerReads {p : Bool × Rel} {c : Cmp × Term × Term}
    (hc : comparison p = some c) (ht : t ∈ integerTerms τ c) : t.reads ⊆ p.2.reads := by
  have eq : p.2.reads = c.2.1.reads ++ c.2.2.reads := by
    obtain ⟨b,q⟩ := p
    cases q <;> cases b <;> simp only [comparison, Option.some.injEq, reduceCtorEq] at hc
    all_goals first | contradiction | (subst c; rfl)
  rw [eq]
  unfold integerTerms at ht
  split at ht
  · rename_i x y hx hy
    split at ht
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
      rcases List.mem_append.mp hp with m | m
      · exact fun _ h => List.mem_append_left _ (linear _ x hx p m h)
      · exact fun _ h => List.mem_append_right _ (linear _ y hy p m h)
    · cases ht
  · cases ht

private theorem leaf (h : u ∈ t.reads) : ∃ x ∈ leaves t, u ∈ x.reads := by
  cases t with
  | lit .. => cases h
  | add a b | sub a b | mul a b =>
    change u ∈ a.reads ++ b.reads at h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨x,hx,hu⟩ := leaf h
      exact ⟨x,List.mem_append_left _ hx,hu⟩
    · obtain ⟨x,hx,hu⟩ := leaf h
      exact ⟨x,List.mem_append_right _ hx,hu⟩
  | _ => exact ⟨_, List.mem_cons_self, h⟩
termination_by sizeOf t

theorem sup_read {fs : List Rel} {c : Int} (bound : sup τ fs t = some c) (read : u ∈ t.reads) :
    ∃ r ∈ fs, u ∈ r.reads := by
  obtain ⟨x,hx,hu⟩ := leaf read
  obtain ⟨y,hy,eq⟩ := List.any_eq_true.mp (List.all_eq_true.mp (sup_parts bound).1 x hx)
  obtain ⟨cmp,hm,hi⟩ := List.mem_flatMap.mp hy
  obtain ⟨p,hp,hc⟩ := List.mem_filterMap.mp hm
  obtain ⟨q,hq,part⟩ := List.mem_flatMap.mp hp
  rw [← term_beq_iff.mp eq] at hu
  exact ⟨q,hq,memberReads true part (integerReads hc hi hu)⟩

theorem measure_mem {x m : String} (h : Term.measure (.name x) m ∈ r.reads) :
    (x,m) ∈ r.valueMeasures := List.mem_filterMap.mpr ⟨_,h,rfl⟩

theorem not_range {σ : StateSetting} {st : State σ} {xs : List String} {p : String × String}
    (hr : r ∈ rangeRels σ st xs) (hp : p ∈ r.valueMeasures) : False := by
  obtain ⟨x,_,h⟩ := List.mem_flatMap.mp hr
  split at h
  · obtain ⟨s,hs,e⟩ := List.mem_filterMap.mp h
    cases s with
    | range _ => cases e
    | rel q =>
      cases e
      rw [type_no_measure hs] at hp
      cases hp
  · cases h

end Kernel.StateProof.BoundReads
