import Whitefoot.DeclaredInvariantStatements
import Whitefoot.CarriedLimitProofs

/-!
# The positions that carry invariants, proved (part L11)

The three statements of `DeclaredInvariantStatements.lean`. The verdict
follows position by position from `carryLimitDecides`. The other two read
`invariantPositions` once (`position_type`): each entry is carried by its
parameter's type, by that type's referent, or by its result's type. Within one
type's carried set the places of the path and the invariant's rank give the
item, because the set is ordered by exactly those (`carriedOrdered`).
-/

namespace Kernel

namespace CarriedEntry

theorem pairwise_or {A : Type} {R : A → A → Prop} :
    ∀ {l : List A}, l.Pairwise R → ∀ a ∈ l, ∀ b ∈ l, a = b ∨ R a b ∨ R b a
  | [], _, a, ha, _, _ => by cases ha
  | x :: l, h, a, ha, b, hb => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    rcases List.mem_cons.1 ha with ha | ha <;> rcases List.mem_cons.1 hb with hb | hb
    · exact Or.inl (ha.trans hb.symm)
    · rw [ha]
      exact Or.inr (Or.inl (h1 b hb))
    · rw [hb]
      exact Or.inr (Or.inr (h1 a ha))
    · exact pairwise_or h2 a ha b hb

/-- One path and one rank are one item of a type's carried set. -/
theorem carried_key {base : RelSetting} {inp : CarryInputs base} {T : base.Ty} {a b : Lifted base.Ty}
    (ha : a ∈ carried base inp T) (hb : b ∈ carried base inp T) (hp : a.places = b.places)
    (hr : a.rank = b.rank) : a = b := by
  have hl : a.path.length = b.path.length := by
    have h := congrArg List.length hp
    simpa [Lifted.places] using h
  have hno : ∀ c d : Lifted base.Ty, c.path.length = d.path.length → c.places = d.places → c.rank = d.rank →
      ¬ carriedBefore c d := by
    intro c d h1 h2 h3 h
    refine Carry.carriedBefore_irrefl d ?_
    unfold carriedBefore at h ⊢
    rw [h1, h2, h3] at h
    exact h
  rcases pairwise_or (carriedOrdered base inp T) a ha b hb with h | h | h
  · exact h
  · exact absurd h (hno a b hl hp hr)
  · exact absurd h (hno b a hl.symm hp.symm hr.symm)

theorem value_of_name {A B : Type} : ∀ {l : List (A × B)}, (l.map (·.1)).Nodup →
    ∀ {x : A} {a b : B}, (x, a) ∈ l → (x, b) ∈ l → a = b
  | [], _, _, _, _, h, _ => by cases h
  | (y, c) :: l, hn, x, a, b, ha, hb => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 ha with ha | ha <;> rcases List.mem_cons.1 hb with hb | hb
    · exact (Prod.mk.inj ha).2.trans (Prod.mk.inj hb).2.symm
    · exact absurd (List.mem_map.2 ⟨(x, b), hb, (Prod.mk.inj ha).1⟩) hn.1
    · exact absurd (List.mem_map.2 ⟨(x, a), ha, (Prod.mk.inj hb).1⟩) hn.1
    · exact value_of_name hn.2 ha hb

/-- What the type at a position carries is in its carried set, and the type is
no run. -/
theorem at_position {base : RelSetting} {inp : CarryInputs base} {T : base.Ty} {c : Lifted base.Ty}
    (h : c ∈ carriedAtPosition base inp T) : inp.isRun T = false ∧ c ∈ carried base inp T := by
  unfold carriedAtPosition at h
  split at h
  · cases h
  · next hr => exact ⟨Bool.eq_false_iff.2 hr, h⟩

/-- A boundary type that is no run is a position whose limit is judged. -/
theorem limit_position {base : RelSetting} {inp : CarryInputs base} {ctx : PlaceCtx inp.setting}
    {x : String} {T : base.Ty} (h : (x, T) ∈ boundaryTypes inp.setting ctx) (hr : inp.isRun T = false) :
    (x, T) ∈ limitPositions inp ctx :=
  List.mem_filter.2 ⟨h, by simp [hr]⟩

/-- Where an entry of REL-3's type invariant row comes from: a parameter's own
type, for a requirement, a parameter's referent, or a result's type. -/
theorem position_type {σ : RelSetting} {ctx : PlaceCtx σ} {x : String} {c : σ.Carried} {k : PlaceKind}
    (h : (x, c, k) ∈ invariantPositions σ ctx) :
    (∃ ty, (x, ty) ∈ ctx.params ∧ (c ∈ σ.carries ty ∨ ∃ U, σ.referent ty = some U ∧ c ∈ σ.carries U)) ∨
      (ctx.supplied = false ∧ ∃ ty, (x, ty) ∈ ctx.results ∧ c ∈ σ.carries ty) := by
  have hvia : ∀ (ty : σ.Ty) (c : σ.Carried), c ∈ ((σ.referent ty).map σ.carries).getD [] →
      ∃ U, σ.referent ty = some U ∧ c ∈ σ.carries U := by
    intro ty c hc
    cases hr : σ.referent ty with
    | none =>
      simp [hr] at hc
    | some U =>
      rw [hr] at hc
      exact ⟨U, rfl, hc⟩
  dsimp only [invariantPositions] at h
  rcases List.mem_append.1 h with h | h
  · cases hx : ctx.exchange with
    | true =>
      simp [hx] at h
    | false =>
      rw [hx, ite_eq_right Bool.false_ne_true] at h
      obtain ⟨⟨y, ty⟩, hy, h⟩ := List.mem_flatMap.1 h
      obtain ⟨c', hc, he⟩ := List.mem_map.1 h
      obtain ⟨h1, h2⟩ := Prod.mk.inj he
      obtain ⟨h2, -⟩ := Prod.mk.inj h2
      subst h1 h2
      refine Or.inl ⟨ty, hy, ?_⟩
      exact (List.mem_append.1 hc).imp id (hvia ty c')
  · cases hs : ctx.supplied with
    | true =>
      simp [hs] at h
    | false =>
      rw [hs, ite_eq_right Bool.false_ne_true] at h
      rcases List.mem_append.1 h with h | h
      · obtain ⟨⟨y, ty⟩, hy, h⟩ := List.mem_flatMap.1 h
        obtain ⟨c', hc, he⟩ := List.mem_map.1 h
        obtain ⟨h1, h2⟩ := Prod.mk.inj he
        obtain ⟨h2, -⟩ := Prod.mk.inj h2
        subst h1 h2
        exact Or.inr ⟨rfl, ty, hy, hc⟩
      · obtain ⟨⟨y, ty⟩, hy, h⟩ := List.mem_flatMap.1 h
        dsimp only at h
        split at h
        · obtain ⟨c', hc, he⟩ := List.mem_map.1 h
          obtain ⟨h1, h2⟩ := Prod.mk.inj he
          obtain ⟨h2, -⟩ := Prod.mk.inj h2
          subst h1 h2
          exact Or.inl ⟨ty, hy, Or.inr (hvia ty c' hc)⟩
        · simp at h

end CarriedEntry

open CarriedEntry

theorem carryLimitRejectionDecides : CarryLimitRejectionDecides := by
  intro base inp at_ hs hcl hin
  induction at_ with
  | nil => exact ⟨⟨fun _ q hq => (by cases hq), fun _ => rfl⟩, fun r hr => by simp [carryLimitRejection] at hr⟩
  | cons p rest ih =>
    obtain ⟨x, T⟩ := p
    have H := carryLimitDecides base inp T hs hcl (hin (x, T) List.mem_cons_self)
    obtain ⟨ih1, ih2⟩ := ih fun q hq => hin q (List.mem_cons_of_mem _ hq)
    cases h : (CarryLimit.decideCarryLimit inp T).val with
    | none =>
      have hT : WithinCarryLimit base inp T := H.1.1 h
      have heq : carryLimitRejection inp ((x, T) :: rest) = carryLimitRejection inp rest := by
        simp only [carryLimitRejection, h]
      rw [heq]
      refine ⟨ih1.trans ⟨fun hw q hq => ?_, fun hw q hq => hw q (List.mem_cons_of_mem _ hq)⟩, fun r hr => ?_⟩
      · rcases List.mem_cons.1 hq with hq | hq
        · rw [hq]
          exact hT
        · exact hw q hq
      · obtain ⟨before, after, h1, h2, h3⟩ := ih2 r hr
        refine ⟨(x, T) :: before, after, by rw [h1]; rfl, fun q hq => ?_, h3⟩
        rcases List.mem_cons.1 hq with hq | hq
        · rw [hq]
          exact hT
        · exact h2 q hq
    | some r =>
      have heq : carryLimitRejection inp ((x, T) :: rest) =
          some { position := x, carrying := T, refusal := r } := by
        simp only [carryLimitRejection, h]
      rw [heq]
      refine ⟨⟨fun hn => (by cases hn), fun hw => ?_⟩, fun r' hr' => ?_⟩
      · have hn := H.1.2 (hw (x, T) List.mem_cons_self)
        rw [h] at hn
        cases hn
      · cases hr'
        exact ⟨[], rest, rfl, fun q hq => (by cases hq), (H.2 r h).1, (H.2 r h).2.1⟩

theorem boundaryTypesCarry : BoundaryTypesCarry := by
  intro base inp ctx x c k h
  rcases position_type h with ⟨ty, hy, hc | ⟨U, hU, hc⟩⟩ | ⟨hs, ty, hy, hc⟩
  · obtain ⟨hr, hc⟩ := at_position (inp := inp) (T := ty) hc
    exact ⟨ty, limit_position
      (List.mem_append.2 (Or.inl (List.mem_flatMap.2 ⟨(x, ty), hy, List.mem_cons_self⟩))) hr, hc⟩
  · obtain ⟨hr, hc⟩ := at_position (inp := inp) (T := U) hc
    refine ⟨U, limit_position
      (List.mem_append.2 (Or.inl (List.mem_flatMap.2 ⟨(x, ty), hy, List.mem_cons_of_mem _ ?_⟩))) hr, hc⟩
    show (x, U) ∈ ((inp.setting.referent ty).map fun U => (x, U)).toList
    rw [hU]
    exact List.mem_singleton.2 rfl
  · obtain ⟨hr, hc⟩ := at_position (inp := inp) (T := ty) hc
    refine ⟨ty, limit_position (List.mem_append.2 (Or.inr ?_)) hr, hc⟩
    rw [hs]
    exact hy

theorem carriedPositionsDistinct : CarriedPositionsDistinct := by
  intro base inp ctx hp hr hpr href p hpm q hqm h1 h2 h3 h4
  obtain ⟨x, c, k⟩ := p
  obtain ⟨y, d, k'⟩ := q
  dsimp only at h1 h2 h3 h4
  subst h1 h2
  have hT : ∃ T : base.Ty, c ∈ carried base inp T ∧ d ∈ carried base inp T := by
    have hname : ∀ {l : List (String × base.Ty)} {ty : base.Ty}, (x, ty) ∈ l → x ∈ l.map (·.1) :=
      fun h => List.mem_map.2 ⟨_, h, rfl⟩
    rcases position_type hpm with ⟨ty, hy, hc⟩ | ⟨-, ty, hy, hc⟩ <;>
      rcases position_type hqm with ⟨tz, hz, hd⟩ | ⟨-, tz, hz, hd⟩
    · have ht : ty = tz := value_of_name hp hy hz
      subst ht
      rcases hc with hc | ⟨U, hU, hc⟩ <;> rcases hd with hd | ⟨V, hV, hd⟩
      · exact ⟨ty, (at_position (inp := inp) (T := ty) hc).2, (at_position (inp := inp) (T := ty) hd).2⟩
      · have he : c ∈ carried base inp ty := (at_position (inp := inp) (T := ty) hc).2
        rw [href (x, ty) hy V hV] at he
        cases he
      · have he : d ∈ carried base inp ty := (at_position (inp := inp) (T := ty) hd).2
        rw [href (x, ty) hy U hU] at he
        cases he
      · have hUV : U = V := Option.some.inj (hU.symm.trans hV)
        subst hUV
        exact ⟨U, (at_position (inp := inp) (T := U) hc).2, (at_position (inp := inp) (T := U) hd).2⟩
    · exact absurd (hname hz) (hpr x (hname hy))
    · exact absurd (hname hy) (hpr x (hname hz))
    · have ht : ty = tz := value_of_name hr hy hz
      subst ht
      exact ⟨ty, (at_position (inp := inp) (T := ty) hc).2, (at_position (inp := inp) (T := ty) hd).2⟩
  obtain ⟨T, hc, hd⟩ := hT
  rw [carried_key hc hd h3 h4]

end Kernel
