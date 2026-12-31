module

public import Whitefoot.StateProof.Bounds.Lin

/-!
# The forms a join bounds and carries (piece 7 of part L8's proofs)

`joinBounds_hold` says that each bound a join records and each form it
carries is true in a frame `g` of the join's values, where each candidate
form is formed (`FormOk`) and the greatest supremum of a form bounds it in
`g`. A state form is bounded otherwise where its margin is at most 0: under
the integers that give each joined value the integer its place's value had at
the fork, the form has the value of the fact or carried form it comes from
(`StateGood`), and each place it names moves it by no more than the bound the
join records of that move (`margin_bound`).
-/

@[expose] public section


namespace Kernel
namespace StateProof
namespace Bounds

/-! ## Lists -/

theorem nodup_map_on {α β : Type} {g : α → β} : ∀ {l : List α}, (∀ a ∈ l, ∀ b ∈ l, g a = g b → a = b) →
    l.Nodup → (l.map g).Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, hg, h => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_map_on (fun x hx y hy => hg x (List.mem_cons_of_mem _ hx) y
      (List.mem_cons_of_mem _ hy)) h2⟩
    obtain ⟨b, hb, e⟩ := List.mem_map.1 hm
    have := hg b (List.mem_cons_of_mem _ hb) a List.mem_cons_self e
    exact h1 (this ▸ hb)

theorem apart_unique {b b' : Bounded} : ∀ {bs : List Bounded}, bs.Pairwise (fun a b => a.v ≠ b.v) →
    b ∈ bs → b' ∈ bs → b.v = b'.v → b = b'
  | [], _, h, _, _ => by cases h
  | c :: bs, hp, h, h', e => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hp
    rcases List.mem_cons.1 h with hb | h <;> rcases List.mem_cons.1 h' with hb' | h'
    · rw [hb, hb']
    · exact absurd (hb ▸ e) (h1 b' h')
    · exact absurd (hb' ▸ e).symm (h1 b h)
    · exact apart_unique h2 h h' e

theorem lookup_key {β : Type} {x : String} {t : β} : ∀ {l : List (String × β)}, (x, t) ∈ l →
    ∃ t', l.lookup x = some t'
  | [], h => by cases h
  | (a, b) :: l, h => by
    rw [List.lookup_cons]
    cases hx : x == a with
    | true => exact ⟨b, rfl⟩
    | false =>
      rcases List.mem_cons.1 h with e | h
      · cases e
        simp at hx
      · exact lookup_key h

/-! ## A form with its atoms replaced -/

theorem sumL_map {r : Term → Int} (ρ : Term → Term) : ∀ l : List (Term × Int),
    sumL r (l.map fun p => (ρ p.1, p.2)) = sumL (fun t => r (ρ t)) l
  | [] => rfl
  | p :: l => by simp only [List.map_cons, sumL, sumL_map ρ l]

theorem rename_terms (m : List (String × Term)) (F : Lin) :
    (Lin.rename m F).terms = F.terms.map fun p => (Lin.renameAtom m p.1, p.2) := rfl

variable {τ : RelSetting}

/-- A form with each atom replaced by a term that has in one frame the value
the atom has in another has one value in the two. -/
theorem rename_holds {f g : RelFrame τ} {m : List (String × Term)} {F : Lin} {c : Int}
    (h : ∀ p ∈ F.terms, evalVal τ f (Lin.renameAtom m p.1) = evalVal τ g p.1)
    (ht : evalRel τ f (.cmp .le (Lin.rename m F).toTerm (.lit 128 true c)) = some true) :
    evalRel τ g (.cmp .le F.toTerm (.lit 128 true c)) = some true := by
  rw [holds_le] at ht ⊢
  have hi : ∀ p ∈ F.terms, evalInt τ f (Lin.renameAtom m p.1) = evalInt τ g p.1 := by
    intro p hp
    unfold evalInt
    rw [h p hp]
  refine ⟨fun p hp => ?_, ?_⟩
  · rw [← hi p hp]
    exact ht.1 (Lin.renameAtom m p.1, p.2) (by rw [rename_terms]; exact List.mem_map.2 ⟨p, hp, rfl⟩)
  · have h2 := ht.2
    unfold linVal at h2 ⊢
    rw [rename_terms, sumL_map] at h2
    rw [sumL_congr (r := intOf τ g) (r' := fun t => intOf τ f (Lin.renameAtom m t)) F.terms fun p hp => by
      unfold intOf
      rw [hi p hp]]
    exact h2

/-! ## State forms -/

/-- A state form `F <= k` whose joined values, had they the integers their
places' values had at the fork, would give it a value of at most `k`; or one
of those is no integer. -/
structure StateGood (τ : RelSetting) (g : RelFrame τ) (bs : List Bounded) (F : Lin) (k : Int) : Prop where
  zero : F.k = 0
  moved : ∃ base : Term → Int,
    (∀ t, (∀ b ∈ bs, t ≠ .name b.v) → base t = intOf τ g t) ∧
    (∀ b ∈ bs, ∀ c, (.name b.v, c) ∈ F.terms → ∃ x, b.x0 = some x ∧ (c = 1 ∨ c = -1) ∧
      base (.name b.v) = intOf τ g (.name x)) ∧
    (((∀ p ∈ F.terms, (∀ b ∈ bs, p.1 ≠ .name b.v) → (evalInt τ g p.1).isSome = true) ∧
        sumL base F.terms ≤ k) ∨
      ∃ b ∈ bs, ∃ x c, b.x0 = some x ∧ (.name b.v, c) ∈ F.terms ∧ evalInt τ g (.name x) = none)

theorem StateGood.same {g : RelFrame τ} {bs : List Bounded} {F G : Lin} {k : Int} (h : StateGood τ g bs F k)
    (hz : G.k = 0) (h1 : ∀ p ∈ F.terms, p ∈ G.terms) (h2 : ∀ p ∈ G.terms, p ∈ F.terms)
    (hs : ∀ r : Term → Int, sumL r F.terms = sumL r G.terms) : StateGood τ g bs G k := by
  obtain ⟨base, hb1, hb2, hb3⟩ := h.moved
  refine ⟨hz, base, hb1, fun b hb c hc => hb2 b hb c (h2 _ hc), ?_⟩
  rcases hb3 with ⟨h3, h4⟩ | ⟨b, hb, x, c, hx, hc, hn⟩
  · exact Or.inl ⟨fun p hp => h3 p (h2 p hp), by rw [← hs]; exact h4⟩
  · exact Or.inr ⟨b, hb, x, c, hx, h1 _ hc, hn⟩

/-- The atoms and sums of two forms with the same atoms. -/
theorem same_atoms {a b : Lin} (hd : Distinct a.terms) (h : a.sameAtoms b = true) :
    (∀ p ∈ a.terms, p ∈ b.terms) ∧ (∀ p ∈ b.terms, p ∈ a.terms) ∧
      ∀ r : Term → Int, sumL r a.terms = sumL r b.terms :=
  ⟨(sameAtoms_spec (r := fun _ => 0) hd h).2.1, (sameAtoms_spec (r := fun _ => 0) hd h).2.2,
    fun _ => (sameAtoms_spec hd h).1⟩

/-- The atoms of a comparison that name a bounded place's value at the fork,
each with a place that has it (`stateForms`). -/
def hitsOf (bs : List Bounded) (l : Lin) : List (String × String × Int) :=
  (bs.filterMap fun b => b.x0.map fun x => (x, b.v, l.coeffOf x)).filter (·.2.2 != 0)

theorem hits_mem {bs : List Bounded} {l : Lin} {x v : String} {c : Int} (h : (x, v, c) ∈ hitsOf bs l) :
    ∃ b ∈ bs, b.x0 = some x ∧ b.v = v ∧ c = l.coeffOf x ∧ c ≠ 0 := by
  obtain ⟨h1, h2⟩ := List.mem_filter.1 h
  obtain ⟨b, hb, hx⟩ := List.mem_filterMap.1 h1
  rw [Option.map_eq_some_iff] at hx
  obtain ⟨x', hx', e⟩ := hx
  simp only [Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3⟩ := e
  subst e1
  exact ⟨b, hb, hx', e2, e3.symm, by simpa using h2⟩

/-- The replacement one choice of places gives (`stateChoices`). -/
def renOf (hs : List (String × String × Int)) : List (String × Term) :=
  hs.map fun (x, v, _) => (x, Term.name v)

/-- A choice holds a hit, and nothing but hits. -/
theorem choice_mem {hits hs : List (String × String × Int)} (h : hs ∈ stateChoices hits) :
    hs ≠ [] ∧ ∀ q ∈ hs, q ∈ hits := by
  obtain ⟨q, hq, h⟩ := List.mem_flatMap.1 h
  rcases List.mem_cons.1 h with e | h
  · subst e
    refine ⟨by simp, fun p hp => ?_⟩
    rcases List.mem_cons.1 hp with e | hp
    · rw [e]
      exact hq
    · exact hp
  · rw [List.mem_singleton.1 h]
    refine ⟨by simp, fun p hp => ?_⟩
    rw [List.mem_singleton.1 hp]
    exact hq

theorem ren_lookup {bs : List Bounded} {l : Lin} {hs : List (String × String × Int)}
    (hsub : ∀ q ∈ hs, q ∈ hitsOf bs l) {x : String} {t : Term} (h : (renOf hs).lookup x = some t) :
    ∃ b ∈ bs, b.x0 = some x ∧ t = .name b.v ∧ (x, b.v, l.coeffOf x) ∈ hitsOf bs l := by
  obtain ⟨⟨x', v, c⟩, hm, e⟩ := List.mem_map.1 (mem_of_lookup _ h)
  simp only [Prod.mk.injEq] at e
  obtain ⟨e1, e2⟩ := e
  subst e1
  have hm' := hsub _ hm
  obtain ⟨b, hb, h1, h2, h3, _⟩ := hits_mem hm'
  subst h2
  subst h3
  exact ⟨b, hb, h1, e2.symm, hm'⟩

/-- What an atom of a relation's form becomes in the state form. -/
theorem ren_atom {bs : List Bounded} {l : Lin} {hs : List (String × String × Int)}
    (hsub : ∀ q ∈ hs, q ∈ hitsOf bs l) (t : Term) :
    (∃ x, t = .name x ∧ ∃ b ∈ bs, b.x0 = some x ∧ Lin.renameAtom (renOf hs) t = .name b.v ∧
        (x, b.v, l.coeffOf x) ∈ hitsOf bs l) ∨ Lin.renameAtom (renOf hs) t = t := by
  cases t with
  | name x =>
    cases h : (renOf hs).lookup x with
    | none =>
      right
      simp only [Lin.renameAtom, h, Option.getD_none]
    | some t =>
      obtain ⟨b, hb, h1, h2, h3⟩ := ren_lookup hsub h
      exact Or.inl ⟨x, rfl, b, hb, h1, by simp only [Lin.renameAtom, h, Option.getD_some, h2], h3⟩
  | _ => exact Or.inr rfl

/-- The integers at which a state form has the value of what it comes from. -/
def baseOfForm (τ : RelSetting) (g : RelFrame τ) (bs : List Bounded) (t : Term) : Int :=
  match bs.find? fun b => t.beq (.name b.v) with
  | some b => intOf τ g ((b.x0.map Term.name).getD t)
  | none => intOf τ g t

theorem base_other {g : RelFrame τ} {bs : List Bounded} {t : Term} (h : ∀ b ∈ bs, t ≠ .name b.v) :
    baseOfForm τ g bs t = intOf τ g t := by
  unfold baseOfForm
  rw [List.find?_eq_none.2 fun b hb => by rw [term_beq_false (h b hb)]; simp]

theorem base_place {g : RelFrame τ} {bs : List Bounded} (hp : bs.Pairwise fun a b => a.v ≠ b.v) {b : Bounded}
    (hb : b ∈ bs) {x : String} (hx : b.x0 = some x) :
    baseOfForm τ g bs (.name b.v) = intOf τ g (.name x) := by
  unfold baseOfForm
  cases hf : bs.find? fun b' => (Term.name b.v).beq (.name b'.v) with
  | none =>
    have := List.find?_eq_none.1 hf b hb
    simp [term_beq_refl] at this
  | some b' =>
    have hk := List.find?_some hf
    have e : Term.name b.v = Term.name b'.v := term_beq_iff.1 hk
    have e' : b = b' := apart_unique hp hb (List.mem_of_find?_eq_some hf) (Term.name.inj e)
    subst e'
    dsimp only
    rw [hx]
    rfl

/-- The state form a true relation gives for one choice of places. -/
theorem raw_good {g : RelFrame τ} (hr : ConstantsRead τ g) {bs : List Bounded}
    (hp : bs.Pairwise fun a b => a.v ≠ b.v) {r : Rel} (ht : evalRel τ g r = some true) {l : Lin}
    (hl : l ∈ r.asBounds τ) (hold : ∀ p ∈ l.terms, ∀ b ∈ bs, p.1 ≠ .name b.v)
    {hs : List (String × String × Int)} (hsub : ∀ q ∈ hs, q ∈ hitsOf bs l) (hne : hs ≠ [])
    (hone : ∀ h ∈ hitsOf bs l, h.2.2 = 1 ∨ h.2.2 = -1) :
    Distinct (Lin.rename (renOf hs) { l with k := 0 }).terms ∧
      StateGood τ g bs (Lin.rename (renOf hs) { l with k := 0 }) (-l.k) := by
  have hd := (asBounds_shape hl).1
  have hterms : (Lin.rename (renOf hs) { l with k := 0 }).terms =
      l.terms.map fun p => (Lin.renameAtom (renOf hs) p.1, p.2) := rfl
  -- An atom of the state form named as a joined value is a replaced one.
  have hback : ∀ p ∈ l.terms, ∀ b ∈ bs, Lin.renameAtom (renOf hs) p.1 = .name b.v →
      ∃ x, p.1 = .name x ∧ b.x0 = some x ∧ p.2 = l.coeffOf x ∧ (x, b.v, l.coeffOf x) ∈ hitsOf bs l := by
    intro p hpl b hb e
    rcases ren_atom hsub p.1 with ⟨x, hx, b', hb', h1, h2, h3⟩ | h
    · have e' : b' = b := apart_unique hp hb' hb (Term.name.inj (h2.symm.trans e))
      subst e'
      refine ⟨x, hx, h1, ?_, h3⟩
      have hm : (Term.name x, p.2) ∈ l.terms := by rw [← hx]; exact hpl
      exact (coeffOf_of_mem hd hm).symm
    · rw [h] at e
      exact absurd e (hold p hpl b hb)
  constructor
  · unfold Distinct
    rw [hterms, List.map_map]
    show (l.terms.map ((Lin.renameAtom (renOf hs)) ∘ (·.1))).Nodup
    rw [← List.map_map]
    refine nodup_map_on ?_ hd
    intro s hs t ht' e
    obtain ⟨p, hpl, hps⟩ := List.mem_map.1 hs
    obtain ⟨q, hql, hqt⟩ := List.mem_map.1 ht'
    subst hps
    subst hqt
    rcases ren_atom hsub p.1 with ⟨x, hx, b, hb, h1, h2, _⟩ | h
    · obtain ⟨x', hx', h1', _, _⟩ := hback q hql b hb (e.symm.trans h2)
      rw [h1] at h1'
      rw [hx, hx', Option.some.inj h1']
    · rcases ren_atom hsub q.1 with ⟨x, hx, b, hb, h1, h2, _⟩ | h'
      · obtain ⟨x', hx', h1', _, _⟩ := hback p hpl b hb (e.trans h2)
        rw [h1] at h1'
        rw [hx, hx', Option.some.inj h1']
      · rw [h, h'] at e
        exact e
  · refine ⟨rfl, baseOfForm τ g bs, fun t h => base_other h, ?_, ?_⟩
    · intro b hb c hc
      rw [hterms] at hc
      obtain ⟨p, hpl, e⟩ := List.mem_map.1 hc
      simp only [Prod.mk.injEq] at e
      obtain ⟨x, _, h1, h2, h3⟩ := hback p hpl b hb e.1
      refine ⟨x, h1, ?_, base_place hp hb h1⟩
      rw [← e.2, h2]
      exact hone _ h3
    · rcases asBounds_sound hr hl ht with ⟨hint, hval⟩ | hno
      · left
        refine ⟨fun p hpF hpn => ?_, ?_⟩
        · rw [hterms] at hpF
          obtain ⟨q, hql, e⟩ := List.mem_map.1 hpF
          subst e
          rcases ren_atom hsub q.1 with ⟨_, _, b, hb, _, h2, _⟩ | h
          · exact absurd h2 (hpn b hb)
          · dsimp only
            rw [h]
            exact hint q hql
        · rw [hterms, sumL_map]
          rw [sumL_congr (r' := intOf τ g) l.terms fun p hpl => ?_]
          · unfold linVal at hval
            omega
          · rcases ren_atom hsub p.1 with ⟨x, hx, b, hb, h1, h2, _⟩ | h
            · rw [h2, base_place hp hb h1, hx]
            · rw [h]
              exact base_other (hold p hpl)
      · right
        obtain ⟨⟨x, v, c⟩, hq⟩ := List.exists_mem_of_ne_nil _ hne
        obtain ⟨_, _, _, _, hc, hc0⟩ := hits_mem (hsub _ hq)
        subst hc
        have hm := mem_of_coeffOf hc0
        obtain ⟨t', ht'⟩ := lookup_key (l := renOf hs) (x := x) (t := .name v)
          (List.mem_map.2 ⟨_, hq, rfl⟩)
        obtain ⟨b, hb, h1, h2, _⟩ := ren_lookup hsub ht'
        refine ⟨b, hb, x, l.coeffOf x, h1, ?_, hno _ hm⟩
        rw [hterms]
        refine List.mem_map.2 ⟨_, hm, ?_⟩
        simp only [Lin.renameAtom, ht', Option.getD_some, h2]

/-! ## The margin -/

/-- How a margin adds a place's move. -/
def marginStep (recorded : Lin → Option Int) (F : Lin) (acc : Option Int) (b : Bounded) : Option Int :=
  match b.x0 with
  | none => acc
  | some x =>
    let c := F.coeffOf b.v
    if c == 0 then acc
    else
      let moved : Lin :=
        if c > 0 then { terms := [(.name b.v, 1), (.name x, -1)] } else { terms := [(.name x, 1), (.name b.v, -1)] }
      acc.bind fun m => (recorded moved).map (m + ·)

theorem marginStep_none (recorded : Lin → Option Int) (F : Lin) : ∀ bs : List Bounded,
    bs.foldl (marginStep recorded F) none = none
  | [] => rfl
  | b :: bs => by
    have h : marginStep recorded F none b = none := by
      unfold marginStep
      split
      · rfl
      · dsimp only
        split <;> rfl
    rw [List.foldl_cons, h]
    exact marginStep_none recorded F bs

/-- The integers with one value's changed. -/
def setInt (r : Term → Int) (x : String) (z : Int) (t : Term) : Int := if t.beq (.name x) then z else r t

theorem setInt_self (r : Term → Int) (x : String) (z : Int) : setInt r x z (.name x) = z := by
  unfold setInt
  rw [term_beq_refl]
  rfl

theorem setInt_ne (r : Term → Int) {x : String} (z : Int) {t : Term} (h : t ≠ .name x) :
    setInt r x z t = r t := by
  unfold setInt
  rw [term_beq_false h]
  rfl

theorem coeff_zero {F : Lin} {x : String} (h : ∀ c, (Term.name x, c) ∉ F.terms) : F.coeffOf x = 0 :=
  Decidable.byContradiction fun hc => h _ (mem_of_coeffOf hc)

theorem margin_go {g : RelFrame τ} {F : Lin} (hd : Distinct F.terms) {recorded : Lin → Option Int}
    (hrec : ∀ L d, L.k = 0 → recorded L = some d → AllInt τ g L.terms ∧ linVal (intOf τ g) L ≤ d) :
    ∀ (bs : List Bounded) (r : Term → Int) (a m : Int), bs.Pairwise (fun a b => a.v ≠ b.v) →
      (∀ t, (∀ b ∈ bs, t ≠ .name b.v) → r t = intOf τ g t) →
      (∀ b ∈ bs, ∀ c, (.name b.v, c) ∈ F.terms → ∃ x, b.x0 = some x ∧ (c = 1 ∨ c = -1) ∧
        r (.name b.v) = intOf τ g (.name x)) →
      bs.foldl (marginStep recorded F) (some a) = some m →
      sumL (intOf τ g) F.terms ≤ sumL r F.terms + (m - a) ∧
        ∀ b ∈ bs, ∀ c, (Term.name b.v, c) ∈ F.terms → (evalInt τ g (.name b.v)).isSome = true ∧
          ∀ x, b.x0 = some x → (evalInt τ g (.name x)).isSome = true
  | [], r, a, m, _, hr, _, h => by
    cases h
    rw [sumL_congr (r := intOf τ g) (r' := r) F.terms fun p _ => (hr p.1 fun b hb => by cases hb).symm]
    exact ⟨by omega, fun b hb => by cases hb⟩
  | b :: bs, r, a, m, hp, hr, hx, h => by
    obtain ⟨hp1, hp2⟩ := List.pairwise_cons.1 hp
    rw [List.foldl_cons] at h
    have hr' : ∀ t, (∀ b' ∈ bs, t ≠ .name b'.v) →
        setInt r b.v (intOf τ g (.name b.v)) t = intOf τ g t := by
      intro t ht
      by_cases e : t = .name b.v
      · subst e
        exact setInt_self _ _ _
      · rw [setInt_ne _ _ e]
        refine hr t fun b' hb' => ?_
        rcases List.mem_cons.1 hb' with e' | hb'
        · rw [e']; exact e
        · exact ht b' hb'
    have hx' : ∀ b' ∈ bs, ∀ c, (Term.name b'.v, c) ∈ F.terms → ∃ x, b'.x0 = some x ∧ (c = 1 ∨ c = -1) ∧
        setInt r b.v (intOf τ g (.name b.v)) (.name b'.v) = intOf τ g (.name x) := by
      intro b' hb' c hc
      obtain ⟨x, h1, h2, h3⟩ := hx b' (List.mem_cons_of_mem _ hb') c hc
      refine ⟨x, h1, h2, ?_⟩
      rw [setInt_ne _ _ fun e => hp1 b' hb' (Term.name.inj e).symm]
      exact h3
    have hsum := sumL_update hd b.v r (setInt r b.v (intOf τ g (.name b.v))) fun t ht => setInt_ne _ _ ht
    rw [setInt_self] at hsum
    -- A place the form does not name moves nothing.
    have hzero : F.coeffOf b.v = 0 → marginStep recorded F (some a) b = some a →
        sumL (intOf τ g) F.terms ≤ sumL r F.terms + (m - a) ∧
          ∀ b' ∈ b :: bs, ∀ c, (Term.name b'.v, c) ∈ F.terms → (evalInt τ g (.name b'.v)).isSome = true ∧
            ∀ x, b'.x0 = some x → (evalInt τ g (.name x)).isSome = true := by
      intro hc hs
      rw [hs] at h
      obtain ⟨h1, h2⟩ := margin_go hd hrec bs _ a m hp2 hr' hx' h
      rw [hsum, hc, Int.zero_mul, Int.add_zero] at h1
      refine ⟨h1, fun b' hb' c hm => ?_⟩
      rcases List.mem_cons.1 hb' with e | hb'
      · subst e
        obtain ⟨_, _, hc1, _⟩ := hx b' List.mem_cons_self c hm
        rw [coeffOf_of_mem hd hm] at hc
        omega
      · exact h2 b' hb' c hm
    cases hb0 : b.x0 with
    | none =>
      refine hzero (coeff_zero fun c hc => ?_) (by unfold marginStep; rw [hb0])
      obtain ⟨x, h1, _⟩ := hx b List.mem_cons_self c hc
      rw [hb0] at h1
      cases h1
    | some x =>
      by_cases hc : F.coeffOf b.v = 0
      · refine hzero hc ?_
        unfold marginStep
        rw [hb0]
        dsimp only
        rw [hc]
        rfl
      · have hm := mem_of_coeffOf hc
        obtain ⟨x', h1, h2, h3⟩ := hx b List.mem_cons_self _ hm
        rw [hb0] at h1
        have ex : x = x' := Option.some.inj h1
        subst ex
        have hstep : marginStep recorded F (some a) b = (recorded (if F.coeffOf b.v > 0
            then { terms := [(.name b.v, 1), (.name x, -1)] }
            else { terms := [(.name x, 1), (.name b.v, -1)] })).map (a + ·) := by
          unfold marginStep
          rw [hb0]
          dsimp only
          rw [show (F.coeffOf b.v == 0) = false by simpa using hc]
          rfl
        rw [hstep] at h
        generalize hL : (if F.coeffOf b.v > 0 then ({ terms := [(.name b.v, 1), (.name x, -1)] } : Lin)
          else { terms := [(.name x, 1), (.name b.v, -1)] }) = L at h
        cases hd' : recorded L with
        | none =>
          rw [hd', Option.map_none, marginStep_none] at h
          cases h
        | some d =>
          rw [hd', Option.map_some] at h
          have hk : L.k = 0 := by rw [← hL]; split <;> rfl
          obtain ⟨hint, hle⟩ := hrec L d hk hd'
          obtain ⟨h4, h5⟩ := margin_go hd hrec bs _ (a + d) m hp2 hr' hx' h
          have hboth : (evalInt τ g (.name b.v)).isSome = true ∧ (evalInt τ g (.name x)).isSome = true ∧
              F.coeffOf b.v * (intOf τ g (.name b.v) - intOf τ g (.name x)) ≤ d := by
            rcases h2 with e | e
            · rw [e, ite_eq_left (by decide)] at hL
              subst hL
              refine ⟨hint (.name b.v, 1) (by simp), hint (.name x, -1) (by simp), ?_⟩
              simp only [linVal, sumL] at hle
              rw [e]
              omega
            · rw [e, ite_eq_right (by decide)] at hL
              subst hL
              refine ⟨hint (.name b.v, -1) (by simp), hint (.name x, 1) (by simp), ?_⟩
              simp only [linVal, sumL] at hle
              rw [e]
              omega
          rw [hsum, h3] at h4
          refine ⟨by have := hboth.2.2; omega, fun b' hb' c hm' => ?_⟩
          rcases List.mem_cons.1 hb' with e | hb'
          · subst e
            refine ⟨hboth.1, fun y hy => ?_⟩
            rw [hb0] at hy
            rw [← Option.some.inj hy]
            exact hboth.2.1
          · exact h5 b' hb' c hm'

/-- A state form with a margin is bounded by its constant plus the margin. -/
theorem margin_bound {g : RelFrame τ} {bs : List Bounded} (hp : bs.Pairwise fun a b => a.v ≠ b.v) {F : Lin}
    (hd : Distinct F.terms) {recorded : Lin → Option Int}
    (hrec : ∀ L d, L.k = 0 → recorded L = some d → AllInt τ g L.terms ∧ linVal (intOf τ g) L ≤ d) {k m : Int}
    (hg : StateGood τ g bs F k) (h : bs.foldl (marginStep recorded F) (some 0) = some m) :
    AllInt τ g F.terms ∧ linVal (intOf τ g) F ≤ k + m := by
  obtain ⟨base, h1, h2, h3⟩ := hg.moved
  obtain ⟨h4, h5⟩ := margin_go hd hrec bs base 0 m hp h1 h2 h
  rcases h3 with ⟨hint, hle⟩ | ⟨b, hb, x, c, hx, hc, hn⟩
  · refine ⟨fun p hpF => ?_, ?_⟩
    · by_cases e : ∃ b ∈ bs, p.1 = .name b.v
      · obtain ⟨b, hb, e⟩ := e
        rw [e]
        exact (h5 b hb p.2 (by rw [← e]; exact hpF)).1
      · exact hint p hpF fun b hb e' => e ⟨b, hb, e'⟩
    · unfold linVal
      rw [hg.zero]
      omega
  · have := (h5 b hb c hc).2 x hx
    rw [hn] at this
    cases this

/-! ## The bounds a join records -/

/-- A candidate form as the join takes it: its atoms distinct, its constant
taken out, and where it is a state form, good at its constant. -/
structure FormOk (τ : RelSetting) (g : RelFrame τ) (bs : List Bounded) (f : Form) : Prop where
  distinct : Distinct f.F.terms
  zero : f.F.k = 0
  good : f.state = true → StateGood τ g bs f.F f.const

variable {σ : StateSetting}

theorem recordedBound_some {st : State σ} {F : Lin} {c d : Int} (h : recordedBound σ st F c = some d) : d = c := by
  unfold recordedBound at h
  split at h
  · split at h
    · exact (Option.some.inj h).symm
    · cases h
  · exact (Option.some.inj h).symm

theorem bounds_fold {g : RelFrame σ.toRelSetting} {j : String} (truth : Form → Int → Prop)
    (ht : ∀ f c, truth f c → evalRel σ.toRelSetting g (.cmp .le f.F.toTerm (.lit 128 true c)) = some true) :
    ∀ (l : List ((Form × Option Int × Option Int) × Nat)) (st : State σ),
      (∀ e ∈ l, (∀ c, e.1.2.1 = some c → truth e.1.1 c) ∧ ∀ c, e.1.2.2 = some c → truth e.1.1 c) →
      let st' := l.foldl (fun (st : State σ) ((f, c, k), n) =>
        let st := match c with
          | some c => st.addFact s!"{j} bound {n}" [] (.rel (.cmp .le f.F.toTerm (.lit 128 true c))) .join
          | none => st
        match k with
        | some k => st.carry s!"{j} carries {n}" (.cmp .le f.F.toTerm (.lit 128 true k))
        | none => st) st
      (∀ x ∈ st'.facts, x ∈ st.facts ∨ Holds σ.toRelSetting g x.stated) ∧
        ∀ x ∈ st'.carried, x ∈ st.carried ∨ Holds σ.toRelSetting g (.rel x.rel)
  | [], _, _ => ⟨fun _ h => Or.inl h, fun _ h => Or.inl h⟩
  | ((f, c, k), n) :: l, st, h => by
    have hfact : ∀ (s : State σ) (c : Int), truth f c →
        (∀ x ∈ (s.addFact s!"{j} bound {n}" [] (.rel (.cmp .le f.F.toTerm (.lit 128 true c))) .join).facts,
          x ∈ s.facts ∨ Holds σ.toRelSetting g x.stated) ∧
        (s.addFact s!"{j} bound {n}" [] (.rel (.cmp .le f.F.toTerm (.lit 128 true c))) .join).carried =
          s.carried := by
      intro s c hc
      unfold State.addFact
      split
      · exact ⟨fun _ h => Or.inl h, rfl⟩
      · refine ⟨fun x hx => ?_, rfl⟩
        rcases List.mem_append.1 hx with hx | hx
        · exact Or.inl hx
        · rw [List.mem_singleton.1 hx]
          exact Or.inr (ht f c hc)
    have hcarry : ∀ (s : State σ) (c : Int), truth f c →
        (∀ x ∈ (s.carry s!"{j} carries {n}" (.cmp .le f.F.toTerm (.lit 128 true c))).carried,
          x ∈ s.carried ∨ Holds σ.toRelSetting g (.rel x.rel)) ∧
        (s.carry s!"{j} carries {n}" (.cmp .le f.F.toTerm (.lit 128 true c))).facts = s.facts := by
      intro s c hc
      unfold State.carry
      split
      · exact ⟨fun _ h => Or.inl h, rfl⟩
      · refine ⟨fun x hx => ?_, rfl⟩
        rcases List.mem_append.1 hx with hx | hx
        · exact Or.inl hx
        · rw [List.mem_singleton.1 hx]
          exact Or.inr (ht f c hc)
    obtain ⟨h1, h2⟩ := h _ List.mem_cons_self
    dsimp only at h1 h2
    have ih := fun s => bounds_fold (g := g) (j := j) truth ht l s fun e he => h e (List.mem_cons_of_mem _ he)
    dsimp only at ih ⊢
    rw [List.foldl_cons]
    dsimp only
    cases c with
    | none =>
      cases k with
      | none => exact ih st
      | some k =>
        obtain ⟨c1, c2⟩ := hcarry st k (h2 k rfl)
        obtain ⟨i1, i2⟩ := ih (st.carry s!"{j} carries {n}" (.cmp .le f.F.toTerm (.lit 128 true k)))
        refine ⟨fun x hx => ?_, fun x hx => ?_⟩
        · rcases i1 x hx with h | h
          · exact Or.inl (by rw [← c2]; exact h)
          · exact Or.inr h
        · rcases i2 x hx with h | h
          · exact c1 x h
          · exact Or.inr h
    | some c =>
      obtain ⟨f1, f2⟩ := hfact st c (h1 c rfl)
      cases k with
      | none =>
        obtain ⟨i1, i2⟩ := ih (st.addFact s!"{j} bound {n}" [] (.rel (.cmp .le f.F.toTerm (.lit 128 true c))) .join)
        refine ⟨fun x hx => ?_, fun x hx => ?_⟩
        · rcases i1 x hx with h | h
          · exact f1 x h
          · exact Or.inr h
        · rcases i2 x hx with h | h
          · exact Or.inl (by rw [← f2]; exact h)
          · exact Or.inr h
      | some k =>
        obtain ⟨c1, c2⟩ := hcarry
          (st.addFact s!"{j} bound {n}" [] (.rel (.cmp .le f.F.toTerm (.lit 128 true c))) .join) k (h2 k rfl)
        obtain ⟨i1, i2⟩ := ih ((st.addFact s!"{j} bound {n}" []
          (.rel (.cmp .le f.F.toTerm (.lit 128 true c))) .join).carry s!"{j} carries {n}"
            (.cmp .le f.F.toTerm (.lit 128 true k)))
        refine ⟨fun x hx => ?_, fun x hx => ?_⟩
        · rcases i1 x hx with h | h
          · exact f1 x (by rw [← c2]; exact h)
          · exact Or.inr h
        · rcases i2 x hx with h | h
          · rcases c1 x h with h | h
            · exact Or.inl (by rw [← f2]; exact h)
            · exact Or.inr h
          · exact Or.inr h

/-- Every bound a join records and every form it adds to those carried is
true, where its candidate forms are formed and each form's greatest supremum
bounds it. -/
theorem joinBounds_hold {g : RelFrame σ.toRelSetting} {j : String} {fork : State σ}
    {inputs : List (Nat × State σ)} {bs : List Bounded} (hp : bs.Pairwise fun a b => a.v ≠ b.v)
    {barred : List String} {st : State σ}
    (hok : ∀ f ∈ joinForms σ fork inputs bs barred, FormOk σ.toRelSetting g bs f)
    (hsup : ∀ f ∈ joinForms σ fork inputs bs barred, ∀ c, greatestSup σ inputs bs f = some c →
      evalRel σ.toRelSetting g (.cmp .le f.F.toTerm (.lit 128 true c)) = some true) :
    (∀ x ∈ (joinBounds σ j fork inputs bs barred st).facts, x ∈ st.facts ∨ Holds σ.toRelSetting g x.stated) ∧
      ∀ x ∈ (joinBounds σ j fork inputs bs barred st).carried,
        x ∈ st.carried ∨ Holds σ.toRelSetting g (.rel x.rel) := by
  let bounded : Form → Option Int × Option Int := fun f =>
    match greatestSup σ inputs bs f with
    | some c => (recordedBound σ st f.F c, if f.state && decide (c ≤ f.const) then some c else none)
    | none => (none, none)
  let forms := joinForms σ fork inputs bs barred
  let truth : Form → Int → Prop := fun f c =>
    evalRel σ.toRelSetting g (.cmp .le f.F.toTerm (.lit 128 true c)) = some true
  have hbounded : ∀ f ∈ forms, (∀ c, (bounded f).1 = some c → truth f c) ∧ ∀ c, (bounded f).2 = some c → truth f c := by
    intro f hf
    show (∀ c, (match greatestSup σ inputs bs f with
      | some c => (recordedBound σ st f.F c, if f.state && decide (c ≤ f.const) then some c else none)
      | none => (none, none)).1 = some c → truth f c) ∧ ∀ c, (match greatestSup σ inputs bs f with
      | some c => (recordedBound σ st f.F c, if f.state && decide (c ≤ f.const) then some c else none)
      | none => (none, none)).2 = some c → truth f c
    cases hs : greatestSup σ inputs bs f with
    | none => exact ⟨fun c h => (by cases h), fun c h => (by cases h)⟩
    | some d =>
      have hd := hsup f hf d hs
      refine ⟨fun c h => ?_, fun c h => ?_⟩
      · rw [recordedBound_some h]
        exact hd
      · dsimp only at h
        split at h
        · cases h
          exact hd
        · cases h
  let others := (forms.filter (!·.state)).map fun f => (f, (bounded f).1, (none : Option Int))
  let recorded := fun (l : Lin) => (others.find? fun (g, _, _) => g.F.sameAtoms l).bind (·.2.1)
  have hrec : ∀ L d, L.k = 0 → recorded L = some d →
      AllInt σ.toRelSetting g L.terms ∧ linVal (intOf σ.toRelSetting g) L ≤ d := by
    intro L d hk h
    have h' : (others.find? fun (g, _, _) => g.F.sameAtoms L).bind (·.2.1) = some d := h
    rw [Option.bind_eq_some_iff] at h'
    obtain ⟨⟨f, c, k⟩, hf, hc⟩ := h'
    have hsame := List.find?_some hf
    replace hsame : f.F.sameAtoms L = true := hsame
    obtain ⟨f', hf', e⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hf)
    simp only [Prod.mk.injEq] at e
    obtain ⟨e1, e2, _⟩ := e
    subst e1
    have hm := (List.mem_filter.1 hf').1
    have ht := (hbounded f' hm).1 d (e2.trans hc)
    have hr := holds_le.1 ht
    obtain ⟨_, s2, s3⟩ := same_atoms (hok f' hm).distinct hsame
    refine ⟨fun p hpL => hr.1 p (s2 p hpL), ?_⟩
    have h2 := hr.2
    unfold linVal at h2 ⊢
    rw [(hok f' hm).zero, s3] at h2
    rw [hk]
    exact h2
  have key := bounds_fold (σ := σ) (g := g) (j := j) truth (fun _ _ h => h)
    (((forms.filter fun (f : Form) => f.state).map (fun f =>
      match margin bs recorded f with
      | some m =>
        if m ≤ 0 then (f, (if (f.F.terms.all fun (t, _) => bs.any fun b => t.beq (.name b.v))
          then recordedBound σ st f.F (f.const + m) else none), some f.const)
        else (f, bounded f)
      | none => (f, bounded f)) ++ others).zipIdx) st ?_
  · exact key
  · rintro ⟨⟨f, c, k⟩, n⟩ he
    have he' := List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.1 he)
    dsimp only
    rcases List.mem_append.1 he' with h | h
    · obtain ⟨f', hf', e⟩ := List.mem_map.1 h
      obtain ⟨hm, hst⟩ := List.mem_filter.1 hf'
      have ok := hok f' hm
      cases hmar : margin bs recorded f' with
      | none =>
        rw [hmar] at e
        obtain ⟨e1, e2⟩ := Prod.mk.inj e
        subst e1
        have h := hbounded f' hm
        rw [show bounded f' = (c, k) from e2] at h
        exact h
      | some m =>
        rw [hmar] at e
        dsimp only at e
        split at e
        · rename_i hm0
          have hmb := margin_bound hp ok.distinct hrec (ok.good hst) hmar
          cases e
          refine ⟨fun c' hc' => ?_, fun c' hc' => ?_⟩
          · split at hc'
            · rw [recordedBound_some hc']
              exact holds_le.2 hmb
            · cases hc'
          · cases hc'
            exact holds_le.2 ⟨hmb.1, by have := hmb.2; omega⟩
        · obtain ⟨e1, e2⟩ := Prod.mk.inj e
          subst e1
          have h := hbounded f' hm
          rw [show bounded f' = (c, k) from e2] at h
          exact h
    · obtain ⟨f', hf', e⟩ := List.mem_map.1 h
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      obtain ⟨e3, e4⟩ := Prod.mk.inj e2
      subst e1
      subst e4
      refine ⟨fun d hd => (hbounded f' (List.mem_filter.1 hf').1).1 d (e3.trans hd), fun d hd => ?_⟩
      cases hd

end Bounds
end StateProof
end Kernel
