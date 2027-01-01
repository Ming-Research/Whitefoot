module

public import Whitefoot.ObligationProblem.RelProof

/-!
# The measures a relation reads have values

Each read of a relation with a truth value is defined (`rel_valued`), so each
measure it reads has a value, and what the setting states of a measure
of the value measured holds in the frame. The relations it states read
measures again; `closure_holds` follows them, so what `allMeasures` gathers
from a true relation is all true.
-/

@[expose] public section


namespace Kernel.ObligationProblem

open Der (Affine Lit Interp PathVal)
open StateProof

section Reads

variable {τ : RelSetting} {f : RelFrame τ}

/-- Each of the reads is defined. -/
def Valued (f : RelFrame τ) (l : List Term) : Prop := ∀ t ∈ l, t.definedIn τ f = true

theorem Valued.append {l l' : List Term} (h : Valued f l) (h' : Valued f l') : Valued f (l ++ l') :=
  fun t hm => (List.mem_append.1 hm).elim (h t) (h' t)

theorem term_valued {t : Term} {v : Val} (h : evalVal τ f t = some v) : Valued f t.reads :=
  RelSubst.readsDef_val f t v h

/-- A measure that is defined has an integer value. -/
theorem measure_of_defined {u : Term} {m : String} (h : (Term.measure u m).definedIn τ f = true) :
    ∃ z, evalVal τ f (.measure u m) = some (.int z) := by
  simp only [Term.definedIn, Term.hasStep, Term.endsInMeasure, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte] at h
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h
  have h' := hv
  rw [rel_evalVal_measure] at h'
  obtain ⟨⟨c, ty, e⟩, hr⟩ := read_of_measure h'
  rw [hr] at h'
  obtain ⟨z, _, hz⟩ := rel_map_some h'
  exact ⟨z, by rw [hv, hz]⟩

theorem query_valued {q : String} {tys : List τ.Ty} {args : Terms} {b : Bool}
    (h : evalQuery τ f q tys args = some b) : ∃ vs, evalVals τ f args = some vs := by
  unfold evalQuery at h
  split at h
  · next vs _ hvs => exact ⟨vs, hvs⟩
  · cases h

/-- Each read of a relation with a truth value is defined. -/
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
    cases hk : t.isRow with
    | true =>
      cases hv : evalVal τ f t with
      | some x => exact term_valued hv
      | none => cases hty : typeOf τ f.tyOf t <;> simp [evalRel, variantOperand, hk, hty, hv] at h
    | false =>
      rw [RelSubst.evalRel_isV f t neg vn hk] at h
      obtain ⟨r, hr, _⟩ := rel_bind_some h
      exact RelSubst.readsDef_read f t false _ hr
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
        exact Valued.append (RelSubst.readsDef_read f t false _ h1) (RelSubst.readsDef_read f t true _ h2)
      · cases h
  | .bare (.row q tys args), b, h => by
    simp only [evalRel] at h
    split at h
    · split at h
      · obtain ⟨vs, hv⟩ := query_valued h
        exact RelSubst.readsDef_vals f args vs hv
      · cases h
    · cases h
  | .bare (.lit ..), _, h => by simp only [evalRel] at h; cases h
  | .bare (.flt ..), _, h => by simp only [evalRel] at h; cases h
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
  | flt b p => rw [rel_readAt_flt] at h; cases h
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
  | flt b p => rw [rel_readAt_flt] at h; cases h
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

/-- Evidence from a translated measure on the path where its value exists.
Only the translation's typed flag gives the type of the selected content. -/
def ActiveMeasureBasesTyped (f : RelFrame σ.toRelSetting) (T : String → Option σ.Ty)
    (t : Term) (m : String) (z : Int) (typed : Bool) : Prop :=
  ∃ ty w, (∀ a, typeOf σ.toRelSetting T t = some a → ty = a) ∧
    evalVal σ.toRelSetting f t = some (Val.ofOwned w) ∧ σ.measure ty m w = some z ∧
    (typed = true → σ.typed w ty = true) ∧
    ∀ k v, σ.measure ty k w = some v → evalVal σ.toRelSetting f (.measure t k) = some (.int v)

theorem active_measure (laws : StateLaws σ) {E : Env σ} {C : Ctx} {I : Interp}
    (R : RelReading E C f I) {t : Term} {m : String} {r : Res σ}
    (h : termTr E C (.measure t m) = .ok r) {z : Int}
    (hx : evalVal σ.toRelSetting f (.measure t m) = some (.int z)) :
    ActiveMeasureBasesTyped f (E.typeName C) t m z r.typed ∧
    (C.needs = true → r.need.isSome = true → r.typed = true →
      inTypeRange σ (.owned (.int 64 false z)) (σ.int 64 false) = true) := by
  unfold termTr at h
  obtain ⟨r0, hr0, h⟩ := bind_ok h
  have D0 := termTr_den laws R.toReading t r0 hr0
  cases hs : r0.shape with
  | num e => rw [hs] at h; cases h
  | «at» n p ty =>
    rw [hs] at h
    dsimp only at h
    obtain ⟨a, _, h⟩ := bind_ok h
    obtain ⟨need, hneed, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    cases pure_ok h
    have A := D0.part hs
    rw [rel_evalVal_measure] at hx
    obtain ⟨⟨c, ty0, e⟩, hrd⟩ := read_of_measure hx
    rw [hrd] at hx
    obtain ⟨z', hz, he⟩ := rel_map_some (show (c.measure σ.toRelSetting ty0 m).map Val.int = some (.int z) from hx)
    cases he
    obtain ⟨hpl, rfl, hw⟩ := A.read _ _ _ hrd
    have hv : ∃ w, c.value? = some w ∧ σ.measure ty0 m w = some z := by
      rcases hpl with ⟨rt, hd', rfl⟩ | ⟨u, rfl⟩ <;> exact rel_bind_some hz
    obtain ⟨w, hw1, hmz⟩ := hv
    have fit := (hw w hw1).2.2
    refine ⟨⟨ty0, w, ?_, ?_, hmz, fit, ?_⟩, ?_⟩
    · intro b hb
      have eq := read_ty R.agree _ false b _ hb hrd
      rw [RelSubst.read_type f _ false c ty0 e hrd] at eq
      exact Option.some.inj eq
    · rw [A.val, hrd]
      simp only [relValueOf, Option.bind_some, hw1, Option.map_some]
    · intro k v hk
      simp only [evalVal, hrd]
      rcases hpl with ⟨rt, hd', rfl⟩ | ⟨u, rfl⟩ <;>
        simp only [Cursor.measure, hw1, Option.bind_some, hk, Option.map_some]
    · intro hn hd hty
      change r0.typed = true at hty
      change need.isSome = true at hd
      simp only [measureNeed, hn, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hty] at hneed
      cases hneed
      split at hd
      · next declared =>
        obtain ⟨v, hv, range⟩ := laws.measure_present ty0 m w (fit hty) declared
        rw [hmz] at hv
        cases hv
        exact range
      · cases hd

/-- What a measure's cell states of a measure that has a value holds. -/
theorem measureRels_hold (laws : StateLaws σ) (hT : ∀ x a b, f.tyOf x = some a → T x = some b → a = b)
    {p : Term × String} {linked : Bool} (hp : HasMeasure f p)
    (active : linked = true → ∀ z, evalVal σ.toRelSetting f (.measure p.1 p.2) = some (.int z) →
      ActiveMeasureBasesTyped f T p.1 p.2 z true) :
    ∀ r ∈ measureRels σ T p linked, evalRel σ.toRelSetting f r = some true := by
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
    cases linked
    case true =>
      obtain ⟨a, w, eq, val, read, fit, agree⟩ := active rfl z hz
      have same := eq ty hty
      subst a
      exact laws.measures ty m _ (.measure _ m) f w z val read hz (fit rfl) agree r hr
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
    exact laws.literal_measures ty m _ (.measure _ m) f w z (val_of_read (fun w he => h2 w he) hrd hw) hmz hz' r hr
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
  exact measure_of_defined (rel_valued r b hb _ hm)

/-- Every returned visit came from the producer in this scope. An invariant
on the queue is needed only for consumers that assume the seed is defined. -/
theorem closure_valued {visit : MeasureKey → Tr σ (MeasureVisit σ)} (P : MeasureKey → Prop)
    (step : ∀ p v, visit p = .ok v → P p → ∀ q ∈ v.next, P q) :
    ∀ n seen todo visits, measureClosure visit n seen todo = .ok visits →
      (∀ p ∈ todo, P p) → ∀ item ∈ visits, visit item.1 = .ok item.2 ∧ P item.1
  | 0, _, _, _, h, _, _, mem => by cases h; cases mem
  | _ + 1, _, [], _, h, _, _, mem => by cases h; cases mem
  | n + 1, seen, p :: todo, visits, h, seed, item, mem => by
    unfold measureClosure at h
    have rest := fun q (hq : q ∈ todo) => seed q (List.mem_cons_of_mem _ hq)
    split at h
    · exact closure_valued P step n seen todo visits h rest item mem
    · obtain ⟨v, hv, h⟩ := bind_ok h
      obtain ⟨tail, ht, h⟩ := bind_ok h
      cases pure_ok h
      have hp := seed p List.mem_cons_self
      rcases List.mem_cons.mp mem with rfl | later
      · exact ⟨hv, hp⟩
      · exact closure_valued P step n _ _ _ ht
          (fun q hq => (List.mem_append.mp hq).elim (rest q) (step p v hv hp q)) item later

/-- Count the queue entries a list of first visits adds. -/
def enqueued (visits : List (MeasureKey × MeasureVisit σ)) : Nat :=
  (visits.flatMap fun item => item.2.next).length

/-- With room for the seeds and the calls their distinct cells generate,
the result contains every seed and is closed under every further read.
This includes duplicate seeds and cycles back to an already visited cell. -/
theorem closure_complete {visit : MeasureKey → Tr σ (MeasureVisit σ)} :
    ∀ n seen todo visits, measureClosure visit n seen todo = .ok visits →
      todo.length + enqueued visits ≤ n →
      ∀ q ∈ todo ++ visits.flatMap (fun item => item.2.next), q ∈ seen ∨ q ∈ visits.map Prod.fst
  | 0, _, todo, visits, h, bound, q, mem => by
    cases h
    have empty : todo.length = 0 := by omega
    rw [List.length_eq_zero_iff.mp empty] at mem
    cases mem
  | _ + 1, _, [], _, h, _, _, mem => by cases h; cases mem
  | n + 1, seen, p :: todo, visits, h, bound, q, mem => by
    unfold measureClosure at h
    rw [List.length_cons] at bound
    split at h
    · next duplicate =>
      obtain ⟨a, ha, eq⟩ := List.any_eq_true.mp duplicate
      obtain ⟨first, last⟩ := Bool.and_eq_true_iff.mp eq
      have same : a = p := Prod.ext (rel_term_beq_eq _ _ first) (beq_iff_eq.mp last)
      rw [List.cons_append] at mem
      rcases List.mem_cons.mp mem with rfl | later
      · exact .inl (same ▸ ha)
      · exact closure_complete n seen todo visits h (by omega) q later
    · obtain ⟨v, _, h⟩ := bind_ok h
      obtain ⟨tail, ht, h⟩ := bind_ok h
      cases pure_ok h
      have count : enqueued ((p, v) :: tail) = v.next.length + enqueued tail := by
        simp only [enqueued, List.flatMap_cons, List.length_append]
      rw [count] at bound
      rw [List.cons_append, List.flatMap_cons, ← List.append_assoc] at mem
      rw [List.map_cons]
      rcases List.mem_cons.mp mem with rfl | later
      · exact .inr List.mem_cons_self
      · rcases closure_complete n (p :: seen) (todo ++ v.next) tail ht
          (by rw [List.length_append]; omega) q later with old | found
        · rcases List.mem_cons.mp old with rfl | prior
          · exact .inr List.mem_cons_self
          · exact .inl prior
        · exact .inr (List.mem_cons_of_mem _ found)

end Kernel.ObligationProblem
