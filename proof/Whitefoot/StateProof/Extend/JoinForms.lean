module

public import Whitefoot.StateProof.Bounds
public import Whitefoot.StateProof.Extend.Writes

/-!
# The bounds and carried forms of a join keep a state well formed (#1711)

A join's last stage (`joinBounds`) adds facts and carried forms over linear
forms. Each candidate form is made from a relation that the state may read (a
fact of the fork or of an input, or a carried form of the fork), from the
joined values and from the values the bounded places had at the fork. So each
atom of it is a term that follows no reference and reads only values of the
state and named constants (`TermOk`), and so is the comparison the join
records of it (`atMost_ok`).

`FormsOver` is what the stage needs of the state it is given, and
`joinBounds_wf` gives that the stage only adds facts and carried forms and
keeps the state well formed.
-/

@[expose] public section


namespace Kernel
namespace StateProof
namespace Extend

variable {σ : StateSetting}

/-! ## The atoms of a linear form follow no reference -/

theorem atom_stable {t : Term} {l : Lin} (h : some ({ terms := [(t, 1)] } : Lin) = some l)
    (hs : t.stable = true) : ∀ p ∈ l.terms, p.1.stable = true := by
  cases h
  intro p hp
  rw [List.mem_singleton.1 hp]
  exact hs

theorem scale_stable {c : Int} {l : Lin} (h : ∀ p ∈ l.terms, p.1.stable = true) :
    ∀ p ∈ (Lin.scale c l).terms, p.1.stable = true := by
  intro p hp
  obtain ⟨q, hq, e⟩ := List.mem_map.1 (Bounds.scale_atoms hp)
  exact e ▸ h q hq

theorem plus_stable {a b : Lin} (hd : Bounds.Distinct a.terms) (ha : ∀ p ∈ a.terms, p.1.stable = true)
    (hb : ∀ p ∈ b.terms, p.1.stable = true) : ∀ p ∈ (a.plus b).terms, p.1.stable = true := by
  intro p hp
  rcases Bounds.plus_atoms hd hp with hm | hm
  · obtain ⟨q, hq, e⟩ := List.mem_map.1 hm
    exact e ▸ ha q hq
  · obtain ⟨q, hq, e⟩ := List.mem_map.1 hm
    exact e ▸ hb q hq

theorem lin_stable {τ : RelSetting} : ∀ (t : Term) (l : Lin), Term.lin τ t = some l → t.stable = true →
    ∀ p ∈ l.terms, p.1.stable = true
  | .lit .., l, h, _ => by
    simp only [Term.lin] at h
    cases h
    intro p hp
    cases hp
  | .add a b, l, h, hs => by
    simp only [Term.lin] at h
    simp only [Term.stable, Bool.and_eq_true] at hs
    obtain ⟨x, y, hx, hy, rfl⟩ := Bounds.lin_two (g := fun x y => x.plus y) h
    exact plus_stable (Bounds.lin_shape a x hx).1 (lin_stable a x hx hs.1) (lin_stable b y hy hs.2)
  | .sub a b, l, h, hs => by
    simp only [Term.lin] at h
    simp only [Term.stable, Bool.and_eq_true] at hs
    obtain ⟨x, y, hx, hy, rfl⟩ := Bounds.lin_two (g := fun x y => x.plus (Lin.scale (-1) y)) h
    exact plus_stable (Bounds.lin_shape a x hx).1 (lin_stable a x hx hs.1)
      (scale_stable (lin_stable b y hy hs.2))
  | .mul a b, l, h, hs => by
    simp only [Term.stable, Bool.and_eq_true] at hs
    rcases Bounds.lin_mul h with ⟨c, x, _, hx, rfl⟩ | ⟨c, x, _, hx, rfl⟩
    · exact scale_stable (lin_stable b x hx hs.2)
    · exact scale_stable (lin_stable a x hx hs.1)
  | .flt .., l, h, hs => atom_stable (by simpa only [Term.lin] using h) hs
  | .name _, l, h, hs => atom_stable (by simpa only [Term.lin] using h) hs
  | .entry _, l, h, hs => atom_stable (by simpa only [Term.lin] using h) hs
  | .field .., l, h, hs => atom_stable (by simpa only [Term.lin] using h) hs
  | .payload .., l, h, hs => atom_stable (by simpa only [Term.lin] using h) hs
  | .deref _, l, h, hs => atom_stable (by simpa only [Term.lin] using h) hs
  | .index .., l, h, hs => atom_stable (by simpa only [Term.lin] using h) hs
  | .measure .., l, h, hs => atom_stable (by simpa only [Term.lin] using h) hs
  | .row .., l, h, hs => atom_stable (by simpa only [Term.lin] using h) hs

theorem cmpBounds_stable {τ : RelSetting} {op : Cmp} {a b : Term} {l : Lin} (h : l ∈ op.asBounds τ a b)
    (hsa : a.stable = true) (hsb : b.stable = true) : ∀ p ∈ l.terms, p.1.stable = true := by
  simp only [Cmp.asBounds] at h
  cases ha : Term.lin τ a with
  | none => rw [ha] at h; cases h
  | some x =>
    cases hb : Term.lin τ b with
    | none => rw [ha, hb] at h; cases h
    | some y =>
      rw [ha, hb] at h
      have hd : ∀ p ∈ (x.plus (Lin.scale (-1) y)).terms, p.1.stable = true :=
        plus_stable (Bounds.lin_shape a x ha).1 (lin_stable a x ha hsa) (scale_stable (lin_stable b y hb hsb))
      have hn : ∀ p ∈ (Lin.scale (-1) (x.plus (Lin.scale (-1) y))).terms, p.1.stable = true := scale_stable hd
      cases op with
      | ne => cases h
      | eq =>
        rcases List.mem_cons.1 h with e | h
        · rw [e]; exact hd
        · rw [List.mem_singleton.1 h]; exact hn
      | lt => rw [List.mem_singleton.1 h]; exact hd
      | le => rw [List.mem_singleton.1 h]; exact hd
      | gt => rw [List.mem_singleton.1 h]; exact hn
      | ge => rw [List.mem_singleton.1 h]; exact hn

theorem asBounds_stable {τ : RelSetting} {r : Rel} {l : Lin} (h : l ∈ r.asBounds τ) (hs : r.stable = true) :
    ∀ p ∈ l.terms, p.1.stable = true := by
  obtain ⟨op, a, b, hl, _, hab, _⟩ := Bounds.boundsWhere_from r true l h
  exact cmpBounds_stable hl (hab hs).1 (hab hs).2

theorem toTerm_stable {l : Lin} (h : ∀ p ∈ l.terms, p.1.stable = true) : l.toTerm.stable = true := by
  have go : ∀ (L : List (Term × Int)) (acc : Term), acc.stable = true → (∀ p ∈ L, p.1.stable = true) →
      (L.foldl Bounds.termStep acc).stable = true := by
    intro L
    induction L with
    | nil => intro acc ha _; exact ha
    | cons p L ih =>
      intro acc ha hL
      rw [List.foldl_cons]
      refine ih _ ?_ fun q hq => hL q (List.mem_cons_of_mem _ hq)
      have hp := hL p List.mem_cons_self
      unfold Bounds.termStep
      split <;> simp [Term.stable, ha, hp]
  rw [Bounds.toTerm_eq]
  exact go l.terms _ rfl h

/-! ## What a fact of a state may be made of -/

/-- A term a fact of the state may hold. -/
def TermOk (T : State σ) (t : Term) : Prop := t.stable = true ∧ ∀ y ∈ t.names, Bounds.OldName T y

/-- A linear form whose atoms a fact of the state may hold. -/
def LinOk (T : State σ) (F : Lin) : Prop := ∀ p ∈ F.terms, TermOk T p.1

/-- A relation a fact of the state may state. -/
def RelOk (T : State σ) (r : Rel) : Prop := r.stable = true ∧ ∀ y ∈ r.names, Bounds.OldName T y

theorem LinOk.mono {S T : State σ} (hk : NodesKept S T) {F : Lin} (h : LinOk S F) : LinOk T F :=
  fun p hp => ⟨(h p hp).1, fun y hy => ((h p hp).2 y hy).imp_left hk.isVal⟩

theorem termOk_name {T : State σ} {x : String} (h : T.isVal x = true) : TermOk T (.name x) :=
  ⟨rfl, fun y hy => by rw [Bounds.names_name.1 hy]; exact Or.inl h⟩

theorem relOk_of_fact {T : State σ} {f : Fact} (h : FactOk T f) {r : Rel} (e : f.stated = .rel r) : RelOk T r := by
  have h1 := h.stable
  have h2 := h.reads
  rw [e] at h1 h2
  exact ⟨h1, Bounds.old_of_reads h2⟩

theorem relOk_of_carried {T : State σ} {c : CarriedForm} (h : CarriedOk T c) : RelOk T c.rel :=
  ⟨h.1, Bounds.old_of_reads h.2⟩

theorem asBounds_ok {T : State σ} {r : Rel} (h : RelOk T r) {l : Lin} (hl : l ∈ r.asBounds σ.toRelSetting) :
    LinOk T l :=
  fun p hp => ⟨asBounds_stable hl h.1 p hp, fun y hy => h.2 y ((Bounds.asBounds_shape hl).2 p hp y hy)⟩

theorem scale_ok {T : State σ} {c : Int} {l : Lin} (h : LinOk T l) : LinOk T (Lin.scale c l) := by
  intro p hp
  obtain ⟨q, hq, e⟩ := List.mem_map.1 (Bounds.scale_atoms hp)
  exact e ▸ h q hq

theorem plus_ok {T : State σ} {a b : Lin} (hd : Bounds.Distinct a.terms) (ha : LinOk T a) (hb : LinOk T b) :
    LinOk T (a.plus b) := by
  intro p hp
  rcases Bounds.plus_atoms hd hp with hm | hm
  · obtain ⟨q, hq, e⟩ := List.mem_map.1 hm
    exact e ▸ ha q hq
  · obtain ⟨q, hq, e⟩ := List.mem_map.1 hm
    exact e ▸ hb q hq

/-- The comparison a join records of a form is one a fact of the state may
state. -/
theorem atMost_ok {T : State σ} (hn : NoConst T) {F : Lin} (h : LinOk T F) (c : Int) :
    (Rel.cmp .le F.toTerm (.lit 128 true c)).stable = true ∧
      T.readsValues (.rel (.cmp .le F.toTerm (.lit 128 true c))) = true := by
  constructor
  · show (F.toTerm.stable && (Term.lit 128 true c).stable) = true
    rw [toTerm_stable fun p hp => (h p hp).1]
    rfl
  · unfold State.readsValues
    rw [List.all_eq_true]
    intro y hy
    have hy' : y ∈ (Rel.cmp .le F.toTerm (.lit 128 true c)).names := hy
    rcases Bounds.names_cmp.1 hy' with hy | hy
    · obtain ⟨p, hp, hyp⟩ := Bounds.toTerm_names hy
      rw [Bool.or_eq_true, Bool.and_eq_true]
      rcases (h p hp).2 y hyp with hv | hc
      · exact Or.inl hv
      · refine Or.inr ⟨hc, ?_⟩
        cases hh : T.has y with
        | false => rfl
        | true =>
          obtain ⟨n, hm, he⟩ := has_iff.1 hh
          have h1 := hn n hm
          rw [he, Option.isNone_iff_eq_none] at h1
          rw [h1] at hc
          cases hc
    · exact absurd hy (Bounds.names_lit _ _ _ _)

/-! ## The candidate forms -/

/-- What the bounds of a join need of the state they are added to: the facts
and carried forms they are made from are ones it may hold, and the joined
values and the places' values at the fork are values of it. -/
structure FormsOver (T fork : State σ) (rem : List (Nat × State σ)) (bs : List Bounded) : Prop where
  forkFacts : ∀ f ∈ fork.facts, FactOk T f
  forkCarried : ∀ c ∈ fork.carried, CarriedOk T c
  facts : ∀ i s, (i, s) ∈ rem → ∀ f ∈ s.facts, FactOk T f
  joined : ∀ b ∈ bs, T.isVal b.v = true
  x0 : ∀ b ∈ bs, ∀ x, b.x0 = some x → T.isVal x = true

theorem raw_ok {T : State σ} {bs : List Bounded} (hv : ∀ b ∈ bs, T.isVal b.v = true) {r : Rel} (hr : RelOk T r)
    {sources : List Rel} {barred : List String} {f : Form}
    (hf : f ∈ (r.asBounds σ.toRelSetting).flatMap fun l =>
      let named := bs.filterMap fun b => b.x0.map fun x => (x, b.v, l.coeffOf x)
      let hits := named.filter (·.2.2 != 0)
      if hits.any (fun (_, _, c) => c != 1 && c != -1) || barred.any (fun x => l.coeffOf x != 0) then []
      else (stateChoices hits).map fun choice =>
        ({ F := Lin.rename (choice.map fun (x, v, _) => (x, Term.name v)) { l with k := 0 },
           state := true, const := -l.k, sources } : Form)) : LinOk T f.F := by
  obtain ⟨l, hl, he⟩ := List.mem_flatMap.1 hf
  dsimp only at he
  split at he
  · cases he
  · have hlo := asBounds_ok hr hl
    obtain ⟨hs, hc, he⟩ := List.mem_map.1 he
    have hsub : ∀ q ∈ hs, q ∈ Bounds.hitsOf bs l := (Bounds.choice_mem hc).2
    rw [← he]
    intro p hp
    have hp' : p ∈ l.terms.map fun p => (Lin.renameAtom (Bounds.renOf hs) p.1, p.2) := hp
    obtain ⟨q, hq, e⟩ := List.mem_map.1 hp'
    rw [← e]
    show TermOk T (Lin.renameAtom (Bounds.renOf hs) q.1)
    rcases Bounds.ren_atom hsub q.1 with ⟨_, _, b, hb, _, h3, _⟩ | h3
    · rw [h3]
      exact termOk_name (hv b hb)
    · rw [h3]
      exact hlo q hq

theorem stateForms_ok {T fork : State σ} {rem : List (Nat × State σ)} {bs : List Bounded}
    (h : FormsOver T fork rem bs) {barred : List String} {f : Form} (hf : f ∈ stateForms σ fork bs barred) :
    LinOk T f.F := by
  unfold stateForms at hf
  dsimp only at hf
  rcases List.mem_append.1 hf with hf | hf
  · obtain ⟨x, hx, hf⟩ := List.mem_flatMap.1 hf
    have hx1 := (List.mem_filter.1 hx).1
    cases hs : x.stated with
    | range c => rw [hs] at hf; cases hf
    | rel r =>
      rw [hs] at hf
      exact raw_ok h.joined (relOk_of_fact (h.forkFacts x hx1) hs) hf
  · obtain ⟨c, hc, hf⟩ := List.mem_flatMap.1 hf
    exact raw_ok h.joined (relOk_of_carried (h.forkCarried c hc)) hf

theorem merge_ok {T : State σ} : ∀ (l acc : List Form), (∀ f ∈ l, LinOk T f.F) → (∀ f ∈ acc, LinOk T f.F) →
    ∀ f ∈ l.foldl (fun (acc : List Form) f =>
      if acc.any (·.F.sameAtoms f.F) then
        (acc.map fun g =>
          if g.F.sameAtoms f.F then { g with const := min g.const f.const, sources := g.sources ++ f.sources }
          else g)
      else acc ++ [f]) acc, LinOk T f.F
  | [], _, _, h => h
  | e :: l, acc, hl, ha => by
    rw [List.foldl_cons]
    refine merge_ok l _ (fun f hf => hl f (List.mem_cons_of_mem _ hf)) ?_
    split
    · intro f hf
      obtain ⟨d, hd, hdf⟩ := List.mem_map.1 hf
      split at hdf
      · rw [← hdf]
        exact ha d hd
      · rw [← hdf]
        exact ha d hd
    · intro f hf
      rcases List.mem_append.1 hf with hf | hf
      · exact ha f hf
      · rw [List.mem_singleton.1 hf]
        exact hl e List.mem_cons_self

/-- A form of two values of the state. -/
theorem two_ok {T : State σ} {x y : String} (hx : T.isVal x = true) (hy : T.isVal y = true) (c d : Int) :
    LinOk T { terms := [(.name x, c), (.name y, d)] } := by
  intro p hp
  rcases List.mem_cons.1 hp with e | hp
  · rw [e]
    exact termOk_name hx
  · rw [List.mem_singleton.1 hp]
    exact termOk_name hy

theorem one_ok {T : State σ} {x : String} (hx : T.isVal x = true) (c : Int) :
    LinOk T { terms := [(.name x, c)] } := by
  intro p hp
  rw [List.mem_singleton.1 hp]
  exact termOk_name hx

theorem transitionForms_ok {T fork : State σ} {rem : List (Nat × State σ)} {bs : List Bounded}
    (h : FormsOver T fork rem bs) {f : Form} (hf : f ∈ transitionForms σ fork rem bs) : LinOk T f.F := by
  unfold transitionForms at hf
  obtain ⟨b, hb, hf⟩ := List.mem_flatMap.1 hf
  have hbv := h.joined b hb
  cases hx : b.x0 with
  | none => rw [hx] at hf; cases hf
  | some x =>
    rw [hx] at hf
    dsimp only at hf
    have hxv := h.x0 b hb x hx
    rcases List.mem_append.1 hf with hf | hf
    · rcases List.mem_cons.1 hf with e | hf
      · rw [e]
        exact two_ok hbv hxv _ _
      · rw [List.mem_singleton.1 hf]
        exact two_ok hxv hbv _ _
    · obtain ⟨⟨i, e⟩, _, hf⟩ := List.mem_flatMap.1 hf
      dsimp only at hf
      cases hl : rem.lookup i with
      | none => rw [hl] at hf; cases hf
      | some s =>
        rw [hl] at hf
        have hs := Bounds.lookup_nat hl
        dsimp only at hf
        obtain ⟨f', hf', e'⟩ := List.mem_map.1 hf
        obtain ⟨L, hL, hfL⟩ := List.mem_flatten.1 hf'
        obtain ⟨r, hr, hrL⟩ := List.mem_filterMap.1 hL
        obtain ⟨x', hx', hxr⟩ := List.mem_filterMap.1 hr
        have hx1 := (List.mem_filter.1 hx').1
        have hrel : RelOk T r := by
          cases hst : x'.stated with
          | range c => rw [hst] at hxr; cases hxr
          | rel r' =>
            rw [hst] at hxr
            have er : r' = r := Option.some.inj hxr
            subst er
            exact relOk_of_fact (h.facts i s hs x' hx1) hst
        split at hrL
        · rename_i y t
          split at hrL
          · split at hrL
            · rename_i l hlin
              split at hrL
              · obtain ⟨hld, hln⟩ := Bounds.lin_shape t l hlin
                have hts : ((Term.name y).stable && t.stable) = true := hrel.1
                rw [Bool.and_eq_true] at hts
                have hlo : LinOk T l := fun p hp =>
                  ⟨lin_stable t l hlin hts.2 p hp, fun z hz =>
                    hrel.2 z (Bounds.names_cmp.2 (Or.inr (hln p hp z hz)))⟩
                have hd1 : Bounds.Distinct ({ terms := [(.name b.v, 1)] } : Lin).terms := by simp [Bounds.Distinct]
                have eL := Option.some.inj hrL
                subst eL
                subst e'
                rcases List.mem_cons.1 hfL with e1 | hfL
                · rw [e1]
                  exact plus_ok hd1 (one_ok hbv 1) (scale_ok hlo)
                · rw [List.mem_singleton.1 hfL]
                  exact plus_ok hld hlo (one_ok hbv (-1))
              · cases hrL
            · cases hrL
          · cases hrL
        · cases hrL

theorem intervalForms_ok {T : State σ} {bs : List Bounded} (hv : ∀ b ∈ bs, T.isVal b.v = true) {f : Form}
    (hf : f ∈ intervalForms bs) : LinOk T f.F := by
  unfold intervalForms at hf
  obtain ⟨b, hb, hf⟩ := List.mem_flatMap.1 hf
  rcases List.mem_cons.1 hf with e | hf
  · rw [e]
    exact one_ok (hv b hb) _
  · rw [List.mem_singleton.1 hf]
    exact one_ok (hv b hb) _

theorem armForms_ok {T fork : State σ} {rem : List (Nat × State σ)} {bs : List Bounded}
    (h : FormsOver T fork rem bs) {f : Form} (hf : f ∈ armForms σ fork rem) : LinOk T f.F := by
  unfold armForms at hf
  obtain ⟨⟨i, s⟩, hs, hf⟩ := List.mem_flatMap.1 hf
  dsimp only at hf
  obtain ⟨x, hx, hf⟩ := List.mem_flatMap.1 hf
  have hx1 := (List.mem_filter.1 hx).1
  cases hsx : x.stated with
  | range c => rw [hsx] at hf; cases hf
  | rel r =>
    rw [hsx] at hf
    dsimp only at hf
    split at hf
    · obtain ⟨l, hl, e⟩ := List.mem_map.1 hf
      rw [← e]
      intro p hp
      exact asBounds_ok (relOk_of_fact (h.facts i s hs x hx1) hsx) hl p hp
    · cases hf

theorem joinForms_ok {T fork : State σ} {rem : List (Nat × State σ)} {bs : List Bounded}
    (h : FormsOver T fork rem bs) {barred : List String} {f : Form} (hf : f ∈ joinForms σ fork rem bs barred) :
    LinOk T f.F := by
  unfold joinForms at hf
  dsimp only at hf
  rcases List.mem_append.1 hf with hf | hf
  · exact merge_ok _ [] (fun e he => stateForms_ok h he) (fun _ h => by cases h) f hf
  · rcases Bounds.once_mem _ [] f hf with hf | hf
    · cases hf
    · rcases List.mem_append.1 (List.mem_filter.1 hf).1 with hf | hf
      · rcases List.mem_append.1 hf with hf | hf
        · exact transitionForms_ok h hf
        · exact intervalForms_ok h.joined hf
      · exact armForms_ok h hf

/-! ## The last stage of a join -/

theorem joinBounds_wf {T fork : State σ} (w : WF T) {rem : List (Nat × State σ)} {bs : List Bounded}
    (h : FormsOver T fork rem bs) (j : String) (barred : List String) :
    Adds T (joinBounds σ j fork rem bs barred T) ∧ WF (joinBounds σ j fork rem bs barred T) := by
  unfold Kernel.joinBounds
  dsimp only
  refine foldl_inv (fun s => Adds T s ∧ WF s) _ ?_ T ⟨Adds.refl T, w⟩
  rintro s ⟨⟨f, c, k⟩, n⟩ he ⟨ha, ws⟩
  have hf : LinOk T f.F := by
    have he' := List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.1 he)
    rcases List.mem_append.1 he' with h1 | h1
    · obtain ⟨f', hf', e⟩ := List.mem_map.1 h1
      have e' : f' = f := by
        revert e
        repeat' split
        all_goals
          intro e
          exact congrArg Prod.fst e
      rw [← e']
      exact joinForms_ok h (List.mem_filter.1 hf').1
    · obtain ⟨f', hf', e⟩ := List.mem_map.1 h1
      have e' : f' = f := congrArg Prod.fst e
      rw [← e']
      exact joinForms_ok h (List.mem_filter.1 hf').1
  have hfact : ∀ c, FactsWF s (s.addFact s!"{j} bound {n}" [] (.rel (.cmp .le f.F.toTerm (.lit 128 true c))) .join) :=
    fun c =>
      have hc := atMost_ok ws.noConst (hf.mono ha.kept) c
      addFact_wf ws _ _ _ _ none ⟨hc.2, rfl, rfl, hc.1, rfl⟩
  have hcarry : ∀ s', Adds T s' → WF s' → ∀ c,
      Adds s' (s'.carry s!"{j} carries {n}" (.cmp .le f.F.toTerm (.lit 128 true c))) ∧
        WF (s'.carry s!"{j} carries {n}" (.cmp .le f.F.toTerm (.lit 128 true c))) :=
    fun s' ha' w' c =>
      have hc := atMost_ok w'.noConst (hf.mono ha'.kept) c
      carry_wf w' _ hc.1 hc.2
  cases c with
  | none =>
    cases k with
    | none => exact ⟨ha, ws⟩
    | some k =>
      have h2 := hcarry s ha ws k
      exact ⟨ha.trans h2.1, h2.2⟩
  | some c =>
    have h1 := hfact c
    have ha1 := ha.trans h1.1.quiet.adds
    cases k with
    | none => exact ⟨ha1, h1.2⟩
    | some k =>
      have h2 := hcarry _ ha1 h1.2 k
      exact ⟨ha1.trans h2.1, h2.2⟩

end Extend
end StateProof
end Kernel
