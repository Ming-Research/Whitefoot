import Whitefoot.ObligationProblem.RelProof

/-!
# The measures a relation reads have values

A relation with a truth value forms no read without one, so each measure it
reads has a value (`rel_valued`), and what the setting states of a measure
of the value measured holds in the frame. The relations it states read
measures again; `closure_holds` follows them, so what `measuresOf` gathers
from a true relation is all true.
-/

namespace Kernel.ObligationProblem

open Der (Affine Lit Interp PathVal)
open StateProof

section Reads

variable {τ : RelSetting} {f : RelFrame τ}

/-- Each measure among the reads has a value. -/
def Valued (f : RelFrame τ) (l : List Term) : Prop :=
  ∀ u m, Term.measure u m ∈ l → ∃ z, evalVal τ f (.measure u m) = some (.int z)

theorem Valued.append {l l' : List Term} (h : Valued f l) (h' : Valued f l') : Valued f (l ++ l') :=
  fun u m hm => (List.mem_append.1 hm).elim (h u m) (h' u m)

theorem Valued.nil : Valued f [] := fun _ _ h => by cases h

theorem Valued.one {t : Term} (h : ∀ u m, t ≠ .measure u m) : Valued f [t] :=
  fun u m hm => absurd (List.mem_singleton.1 hm).symm (h u m)

mutual
theorem read_valued : ∀ (t : Term) (r : ReadSoFar τ), readAt τ f false t = some r → Valued f t.formedReads
  | .name x, _, _ => .one fun _ _ h => by cases h
  | .entry t, _, _ => .one fun _ _ h => by cases h
  | .field t fl, r, h => by
    rw [rel_readAt_field] at h
    obtain ⟨r', h1, _⟩ := rel_bind_some h
    exact (read_valued t r' h1).append (.one fun _ _ h => by cases h)
  | .payload t v fl, r, h => by
    rw [rel_readAt_payload] at h
    obtain ⟨r', h1, _⟩ := rel_bind_some h
    exact (read_valued t r' h1).append (.one fun _ _ h => by cases h)
  | .deref t, r, h => by
    rw [rel_readAt_deref] at h
    obtain ⟨r', h1, _⟩ := rel_bind_some h
    exact (read_valued t r' h1).append (.one fun _ _ h => by cases h)
  | .index t i, r, h => by
    cases hz : (evalVal τ f i).bind Val.asInt with
    | none => rw [rel_readAt_index_none τ f hz] at h; cases h
    | some z =>
      rw [rel_readAt_index_some τ f hz] at h
      obtain ⟨r', h1, _⟩ := rel_bind_some h
      obtain ⟨v, hv⟩ := int_of_some hz
      exact ((read_valued t r' h1).append (val_valued i v hv)).append (.one fun _ _ h => by cases h)
  | .lit .., _, _ => .nil
  | .measure .., _, h => by rw [rel_readAt_measure] at h; cases h
  | .row .., _, h => by rw [rel_readAt_row] at h; cases h
  | .add .., _, h => by rw [rel_readAt_add] at h; cases h
  | .sub .., _, h => by rw [rel_readAt_sub] at h; cases h
  | .mul .., _, h => by rw [rel_readAt_mul] at h; cases h

theorem val_valued : ∀ (t : Term) (v : Val), evalVal τ f t = some v → Valued f t.formedReads
  | .name x, _, _ => .one fun _ _ h => by cases h
  | .entry t, _, _ => .one fun _ _ h => by cases h
  | .field t fl, v, h => by
    rw [rel_evalVal_field, rel_readAt_field] at h
    obtain ⟨r, hr⟩ := read_of_value h
    obtain ⟨r', h1, _⟩ := rel_bind_some hr
    exact (read_valued t r' h1).append (.one fun _ _ h => by cases h)
  | .payload t vn fl, v, h => by
    rw [rel_evalVal_payload, rel_readAt_payload] at h
    obtain ⟨r, hr⟩ := read_of_value h
    obtain ⟨r', h1, _⟩ := rel_bind_some hr
    exact (read_valued t r' h1).append (.one fun _ _ h => by cases h)
  | .deref t, v, h => by
    rw [rel_evalVal_deref, rel_readAt_deref] at h
    obtain ⟨r, hr⟩ := read_of_value h
    obtain ⟨r', h1, _⟩ := rel_bind_some hr
    exact (read_valued t r' h1).append (.one fun _ _ h => by cases h)
  | .index t i, v, h => by
    rw [rel_evalVal_index] at h
    obtain ⟨r, hr⟩ := read_of_value h
    cases hz : (evalVal τ f i).bind Val.asInt with
    | none => rw [rel_readAt_index_none τ f hz] at hr; cases hr
    | some z =>
      rw [rel_readAt_index_some τ f hz] at hr
      obtain ⟨r', h1, _⟩ := rel_bind_some hr
      obtain ⟨v', hv⟩ := int_of_some hz
      exact ((read_valued t r' h1).append (val_valued i v' hv)).append (.one fun _ _ h => by cases h)
  | .lit .., _, _ => .nil
  | .measure t m, v, h => by
    have h' := h
    rw [rel_evalVal_measure] at h
    obtain ⟨r, hr⟩ := read_of_measure h
    refine (read_valued t r hr).append fun u k hk => ?_
    cases List.mem_singleton.1 hk
    rw [h']
    obtain ⟨c, ty, e⟩ := r
    rw [hr] at h
    obtain ⟨z, _, hz⟩ := rel_map_some h
    exact ⟨z, by rw [hz]⟩
  | .row r tys args, v, h => by
    simp only [evalVal] at h
    split at h
    · next hvs => exact vals_valued args _ hvs
    · cases h
  | .add a b, v, h => by
    simp only [evalVal] at h
    split at h
    · next h1 h2 =>
      obtain ⟨x, hx⟩ := int_of_some h1
      obtain ⟨y, hy⟩ := int_of_some h2
      exact (val_valued a x hx).append (val_valued b y hy)
    · cases h
  | .sub a b, v, h => by
    simp only [evalVal] at h
    split at h
    · next h1 h2 =>
      obtain ⟨x, hx⟩ := int_of_some h1
      obtain ⟨y, hy⟩ := int_of_some h2
      exact (val_valued a x hx).append (val_valued b y hy)
    · cases h
  | .mul a b, v, h => by
    simp only [evalVal] at h
    split at h
    · next h1 h2 =>
      obtain ⟨x, hx⟩ := int_of_some h1
      obtain ⟨y, hy⟩ := int_of_some h2
      exact (val_valued a x hx).append (val_valued b y hy)
    · cases h

theorem vals_valued : ∀ (ts : Terms) (vs : List Val), evalVals τ f ts = some vs → Valued f ts.formedReads
  | .nil, _, _ => .nil
  | .cons t r, vs, h => by
    simp only [evalVals] at h
    split at h
    · next h1 h2 => exact (val_valued t _ h1).append (vals_valued r _ h2)
    · cases h
end

theorem term_valued {t : Term} {v : Val} (h : evalVal τ f t = some v) : Valued f t.reads :=
  val_valued _ v (rel_evalVal_norm f t v h)

theorem query_valued {q : String} {tys : List τ.Ty} {args : Terms} {b : Bool}
    (h : evalQuery τ f q tys args = some b) : ∃ vs, evalVals τ f args = some vs := by
  unfold evalQuery at h
  split at h
  · next vs _ hvs => exact ⟨vs, hvs⟩
  · cases h

/-- Each measure a relation with a truth value reads has a value. -/
theorem rel_valued : ∀ (r : Rel) (b : Bool), evalRel τ f r = some b → Valued f r.reads
  | .truth1 .bnot a, b, h => by
    simp only [evalRel] at h
    obtain ⟨p, hp, _⟩ := rel_map_some h
    exact rel_valued a p hp
  | .truth1 .band _, _, h => by simp only [evalRel] at h; cases h
  | .truth1 .bor _, _, h => by simp only [evalRel] at h; cases h
  | .truth1 .bxor _, _, h => by simp only [evalRel] at h; cases h
  | .truth2 .band a c, b, h => by
    simp only [evalRel] at h
    split at h
    · next h1 h2 => exact (rel_valued a _ h1).append (rel_valued c _ h2)
    · cases h
  | .truth2 .bor a c, b, h => by
    simp only [evalRel] at h
    split at h
    · next h1 h2 => exact (rel_valued a _ h1).append (rel_valued c _ h2)
    · cases h
  | .truth2 .bxor a c, b, h => by
    simp only [evalRel] at h
    split at h
    · next h1 h2 => exact (rel_valued a _ h1).append (rel_valued c _ h2)
    · cases h
  | .truth2 .bnot _ _, _, h => by simp only [evalRel] at h; cases h
  | .cmp op a c, b, h => by
    simp only [evalRel] at h
    cases h1 : evalVal τ f a with
    | none => simp [h1] at h
    | some u =>
      cases h2 : evalVal τ f c with
      | none => cases u <;> simp [h1, h2] at h
      | some w => exact (term_valued h1).append (term_valued h2)
  | .paired a c, b, h => by
    simp only [evalRel] at h
    cases h1 : evalVal τ f a with
    | none => simp [h1] at h
    | some u =>
      cases h2 : evalVal τ f c with
      | none => cases u <;> simp [h1, h2] at h
      | some w => exact (term_valued h1).append (term_valued h2)
  | .defined q a c, b, h => by
    simp only [evalRel] at h
    split at h
    · obtain ⟨vs, hv⟩ := query_valued h
      simp only [evalVals] at hv
      cases h1 : evalVal τ f a with
      | none => simp [h1] at hv
      | some u =>
        cases h2 : evalVal τ f c with
        | none => simp [h1, h2] at hv
        | some w => exact (term_valued h1).append (term_valued h2)
    · cases h
  | .isV t neg vn, b, h => by
    simp only [evalRel] at h
    split at h
    · next c ty e hr => exact read_valued _ _ (rel_normRead f t false c ty e hr)
    · cases h
  | .unchanged t, b, h => by
    simp only [evalRel] at h
    split at h
    · split at h
      · next h1 h2 =>
        obtain ⟨x, hx⟩ := int_of_some h1
        obtain ⟨y, hy⟩ := int_of_some h2
        exact (term_valued hx).append (term_valued hy)
      · cases h
    · split at h
      · next c ty e c' ty' e' h1 h2 =>
        exact (read_valued _ _ (rel_normRead f t false c ty e h1)).append
          (read_valued _ _ (rel_normRead f t true c' ty' e' h2))
      · cases h
  | .bare (.row q tys args), b, h => by
    simp only [evalRel] at h
    split at h
    · split at h
      · obtain ⟨vs, hv⟩ := query_valued h
        exact vals_valued _ vs (rel_evalVals_norm f args vs hv)
      · cases h
    · cases h
  | .bare (.lit ..), _, h => by simp only [evalRel] at h; cases h
  | .bare (.name _), _, h => by simp only [evalRel] at h; cases h
  | .bare (.entry _), _, h => by simp only [evalRel] at h; cases h
  | .bare (.field ..), _, h => by simp only [evalRel] at h; cases h
  | .bare (.payload ..), _, h => by simp only [evalRel] at h; cases h
  | .bare (.deref _), _, h => by simp only [evalRel] at h; cases h
  | .bare (.index ..), _, h => by simp only [evalRel] at h; cases h
  | .bare (.measure ..), _, h => by simp only [evalRel] at h; cases h
  | .bare (.add ..), _, h => by simp only [evalRel] at h; cases h
  | .bare (.sub ..), _, h => by simp only [evalRel] at h; cases h
  | .bare (.mul ..), _, h => by simp only [evalRel] at h; cases h

/-- A read that takes no referent last is of a value or a place, never of a
range reference's referent. -/
theorem no_through {t : Term} (h1 : ∀ u, t ≠ .deref u) (h2 : ∀ u, t ≠ .entry u) {a e : Bool} {c : Cursor} {ty : τ.Ty}
    (h : readAt τ f a t = some (c, ty, e)) : ∀ s hd, c ≠ .through s hd := by
  have hpart : ∀ {c0 c' : Cursor} {i : Nat} {pre : Path}, c0.part i pre = some c' → ∀ s hd, c' ≠ .through s hd := by
    intro c0 c' i pre hp s hd he
    subst he
    cases c0 with
    | held r h0 =>
      cases h0 with
      | owned v =>
        obtain ⟨_, _, h4⟩ := rel_map_some (show (v.at? (pre ++ [i])).map Cursor.value = _ from hp)
        cases h4
      | ref _ _ => cases hp
      | range _ _ _ => cases hp
    | value v =>
      obtain ⟨_, _, h4⟩ := rel_map_some (show (v.at? (pre ++ [i])).map Cursor.value = _ from hp)
      cases h4
    | place s' p =>
      simp only [Cursor.part] at hp
      split at hp <;> cases hp
    | through _ _ => cases hp
  intro s hd he
  subst he
  cases t with
  | name x =>
    simp only [readAt] at h
    split at h
    · cases h
    · split at h
      · cases h
      · unfold constRead at h
        split at h
        · dsimp only at h
          split at h <;> split at h <;> cases h
        · cases h
  | entry u => exact h2 u rfl
  | deref u => exact h1 u rfl
  | field u fl =>
    rw [rel_readAt_field] at h
    obtain ⟨⟨c0, ty0, e0⟩, _, h4⟩ := rel_bind_some h
    simp only [stepField] at h4
    split at h4
    · obtain ⟨c', h5, h6⟩ := rel_map_some h4
      cases h6
      exact hpart h5 s hd rfl
    · cases h4
  | payload u vn fl =>
    rw [rel_readAt_payload] at h
    obtain ⟨⟨c0, ty0, e0⟩, _, h4⟩ := rel_bind_some h
    simp only [stepPayload] at h4
    split at h4
    · split at h4
      · split at h4
        · obtain ⟨c', h5, h6⟩ := rel_map_some h4
          cases h6
          exact hpart h5 s hd rfl
        · cases h4
      · cases h4
    · cases h4
  | index u i =>
    cases hz : (evalVal τ f i).bind Val.asInt with
    | none => rw [rel_readAt_index_none τ f hz] at h; cases h
    | some z =>
      rw [rel_readAt_index_some τ f hz] at h
      obtain ⟨⟨c0, ty0, e0⟩, _, h4⟩ := rel_bind_some h
      by_cases hc : ∃ s' hd', c0 = .through s' hd'
      · obtain ⟨s', hd', rfl⟩ := hc
        simp only [stepIndex] at h4
        split at h4
        · split at h4 <;> cases h4
        · cases h4
      · rw [RelSubst.stepIndex_plain z c0 ty0 e0 (fun s' hd' he => hc ⟨s', hd', he⟩)] at h4
        simp only [RelSubst.plainIndex] at h4
        split at h4
        · split at h4
          · obtain ⟨c', h5, h6⟩ := rel_map_some h4
            cases h6
            exact hpart h5 s hd rfl
          · cases h4
        · cases h4
  | lit b s z => rw [rel_readAt_lit] at h; cases h
  | measure u m => rw [rel_readAt_measure] at h; cases h
  | row r tys args => rw [rel_readAt_row] at h; cases h
  | add a b => rw [rel_readAt_add] at h; cases h
  | sub a b => rw [rel_readAt_sub] at h; cases h
  | mul a b => rw [rel_readAt_mul] at h; cases h

/-- The value of a read, for each term but one the entry former encloses. -/
theorem val_of_read {t : Term} (h2 : ∀ u, t ≠ .entry u) {e : Bool} {c : Cursor} {ty : τ.Ty}
    {w : Owned} (h : readAt τ f false t = some (c, ty, e)) (hw : c.value? = some w) :
    evalVal τ f t = some (Val.ofOwned w) := by
  have key : relValueOf (readAt τ f false t) = some (Val.ofOwned w) := by
    rw [h]
    simp only [relValueOf, Option.bind_some, hw, Option.map_some]
  cases t with
  | name x =>
    simp only [readAt] at h
    simp only [evalVal]
    cases hb : List.lookup x f.bound with
    | some z =>
      simp only [hb] at h
      cases h
    | none =>
      simp only [hb] at h
      dsimp only
      cases hl : f.lookup x with
      | some e' =>
        simp only [hl, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, _, _⟩ := h
        dsimp only
        cases hh : e'.held with
        | owned v =>
          rw [hh] at hw
          cases hw
          rfl
        | ref _ _ => rw [hh] at hw; cases hw
        | range _ _ _ => rw [hh] at hw; cases hw
      | none =>
        simp only [hl] at h
        dsimp only
        rw [h]
        simp only [hw, Option.map_some]
  | entry u => exact absurd rfl (h2 u)
  | deref u => rw [rel_evalVal_deref]; exact key
  | field u fl => rw [rel_evalVal_field]; exact key
  | payload u vn fl => rw [rel_evalVal_payload]; exact key
  | index u i => rw [rel_evalVal_index]; exact key
  | lit b s z => rw [rel_readAt_lit] at h; cases h
  | measure u m => rw [rel_readAt_measure] at h; cases h
  | row r tys args => rw [rel_readAt_row] at h; cases h
  | add a b => rw [rel_readAt_add] at h; cases h
  | sub a b => rw [rel_readAt_sub] at h; cases h
  | mul a b => rw [rel_readAt_mul] at h; cases h

end Reads

/-! ## What the Measures cells state -/

variable {σ : StateSetting} {f : RelFrame σ.toRelSetting} {T : String → Option σ.Ty}

/-- A measure named with the term it measures has a value. -/
def HasMeasure (f : RelFrame σ.toRelSetting) (p : Term × String) : Prop :=
  ∃ z, evalVal σ.toRelSetting f (.measure p.1 p.2) = some (.int z)

/-- What a measure's cell states of a measure that has a value holds. -/
theorem measureRels_hold (laws : StateLaws σ) (hT : ∀ x a b, f.tyOf x = some a → T x = some b → a = b)
    {p : Term × String} (hp : HasMeasure f p) :
    ∀ r ∈ measureRels σ T p, evalRel σ.toRelSetting f r = some true := by
  obtain ⟨u, m⟩ := p
  obtain ⟨z, hz⟩ := hp
  dsimp only at hz
  intro r hr
  unfold measureRels at hr
  dsimp only at hr
  split at hr
  · cases hr
  · cases hr
  · next ty h1 h2 hty =>
    have hz' := hz
    rw [rel_evalVal_measure] at hz
    obtain ⟨⟨c, ty', e⟩, hrd⟩ := read_of_measure hz
    rw [hrd] at hz
    obtain ⟨z', hm, he⟩ := rel_map_some (show (c.measure σ.toRelSetting ty' m).map Val.int = _ from hz)
    cases he
    have h3 := read_ty hT _ false ty _ hty hrd
    rw [RelSubst.read_type f _ false c ty' e hrd] at h3
    cases h3
    have hth := no_through (fun w he => h1 w he) (fun w he => h2 w he) hrd
    have hv : ∃ w, c.value? = some w ∧ σ.measure ty m w = some z := by
      cases c with
      | through s hd => exact absurd rfl (hth s hd)
      | held rt hd => exact rel_bind_some hm
      | value w => exact rel_bind_some hm
      | place s q => exact rel_bind_some hm
    obtain ⟨w, hw, hmz⟩ := hv
    exact laws.measures ty m _ (.measure _ m) f w z (val_of_read (fun w he => h2 w he) hrd hw) hmz hz' r hr
  · cases hr

theorem measuresIn_mem {l : List Term} {p : Term × String} (h : p ∈ measuresIn l) : Term.measure p.1 p.2 ∈ l := by
  unfold measuresIn at h
  obtain ⟨t, ht, h⟩ := List.mem_filterMap.1 h
  split at h
  · cases h
    exact ht
  · cases h

theorem measures_valued {rs : List Rel} (h : ∀ r ∈ rs, ∃ b, evalRel σ.toRelSetting f r = some b) :
    ∀ p ∈ measuresIn (rs.flatMap Rel.reads), HasMeasure f p := by
  intro p hp
  obtain ⟨r, hr, hm⟩ := List.mem_flatMap.1 (measuresIn_mem hp)
  obtain ⟨b, hb⟩ := h r hr
  exact rel_valued r b hb p.1 p.2 hm

theorem closure_valued (laws : StateLaws σ) (hT : ∀ x a b, f.tyOf x = some a → T x = some b → a = b) :
    ∀ (n : Nat) (seen todo : List (Term × String)), (∀ p ∈ seen, HasMeasure f p) → (∀ p ∈ todo, HasMeasure f p) →
      ∀ p ∈ measureClosure σ T n seen todo, HasMeasure f p
  | 0, seen, _, h1, _ => by
    unfold measureClosure
    exact h1
  | n + 1, seen, [], h1, _ => by
    unfold measureClosure
    exact h1
  | n + 1, seen, q :: todo, h1, h2 => by
    unfold measureClosure
    have h3 : ∀ p ∈ todo, HasMeasure f p := fun p hp => h2 p (List.mem_cons_of_mem _ hp)
    have hq := h2 q List.mem_cons_self
    split
    · exact closure_valued laws hT n seen todo h1 h3
    · refine closure_valued laws hT n _ _ (fun p hp => ?_) fun p hp => ?_
      · rcases List.mem_append.1 hp with hp | hp
        · exact h1 p hp
        · rw [List.mem_singleton.1 hp]
          exact hq
      · rcases List.mem_append.1 hp with hp | hp
        · exact h3 p hp
        · exact measures_valued (fun r hr => ⟨true, measureRels_hold laws hT hq r hr⟩) p hp

/-- What the Measures cells state of the measures a relation with a truth value
reads, and of those they read in turn, holds. -/
theorem closure_holds (laws : StateLaws σ) (hT : ∀ x a b, f.tyOf x = some a → T x = some b → a = b) {r : Rel}
    {b : Bool} (h : evalRel σ.toRelSetting f r = some b) :
    ∀ r' ∈ (measuresOf σ T [r]).flatMap (measureRels σ T), evalRel σ.toRelSetting f r' = some true := by
  intro r' hr'
  obtain ⟨p, hp, hr'⟩ := List.mem_flatMap.1 hr'
  refine measureRels_hold laws hT ?_ r' hr'
  refine closure_valued laws hT 256 [] _ (fun p hp => by cases hp) (measures_valued fun r0 h0 => ?_) p hp
  rw [List.mem_singleton.1 h0]
  exact ⟨b, h⟩

end Kernel.ObligationProblem
