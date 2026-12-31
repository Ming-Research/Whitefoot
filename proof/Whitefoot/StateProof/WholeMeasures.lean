module

public import Whitefoot.StateProof.BoundReads

/-! # Sources of whole-value join bounds and carried forms -/

@[expose] public section


namespace Kernel.StateProof.BoundReads
open Extend Bounds ObligationProblem

variable {τ : RelSetting} {σ : StateSetting} {st fork : State σ}
  {bs : List Bounded} {rem : List (Nat × State σ)} {f : Form} {barred : List String}
  {x m : String}

private theorem cmp_reads {op : Cmp} {a b : Term} {l : Lin} (h : l ∈ op.asBounds τ a b) :
    ∀ p ∈ l.terms, p.1.reads ⊆ a.reads ++ b.reads := by
  unfold Cmp.asBounds at h
  split at h
  · rename_i u v hu hv
    have base : ∀ p ∈ (u.plus (Lin.scale (-1) v)).terms, p.1.reads ⊆ a.reads ++ b.reads := by
      intro p hp
      rcases plus_atoms (lin_shape a u hu).1 hp with hm | hm
      · obtain ⟨q,hq,e⟩ := List.mem_map.mp hm
        rw [← e]
        exact fun _ r => List.mem_append_left _ (linear _ _ hu q hq r)
      · obtain ⟨q,hq,e⟩ := List.mem_map.mp hm
        obtain ⟨s,hs,d⟩ := List.mem_map.mp (scale_atoms hq)
        rw [← e, ← d]
        exact fun _ r => List.mem_append_right _ (linear _ _ hv s hs r)
    have neg : ∀ p ∈ (Lin.scale (-1) (u.plus (Lin.scale (-1) v))).terms,
        p.1.reads ⊆ a.reads ++ b.reads := by
      intro p hp
      obtain ⟨q,hq,e⟩ := List.mem_map.mp (scale_atoms hp)
      rw [← e]
      exact base q hq
    cases op <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    all_goals first | contradiction | (rcases h with rfl | rfl <;> assumption) | (subst l; first | exact base | exact neg)
  · cases h

private theorem rel_reads {r : Rel} {l : Lin} {b : Bool} (h : l ∈ r.boundsWhere τ b) :
    ∀ p ∈ l.terms, p.1.reads ⊆ r.reads := by
  induction r generalizing b with
  | cmp op a c => cases b <;> simp only [Rel.boundsWhere] at h <;> exact cmp_reads h
  | truth1 op a ih =>
    cases op <;> cases b <;> simp only [Rel.boundsWhere] at h
    all_goals first | cases h | exact ih h
  | truth2 op a c ha hc =>
    cases op <;> cases b <;> simp only [Rel.boundsWhere] at h
    all_goals first | (exact False.elim (List.not_mem_nil h)) |
      (rcases List.mem_append.mp h with h | h
       · exact fun p hp _ m => List.mem_append_left _ (ha h p hp m)
       · exact fun p hp _ m => List.mem_append_right _ (hc h p hp m))
  | _ => cases b <;> cases h

/-- A carried inequality can supply a later state form even though it is
not itself a fact. Keep its measured names alongside the plain ones. -/
def Demand (st : State σ) (p : String × String) : Prop :=
  PlainlyRead st p ∨ ∃ c ∈ st.carried, p ∈ c.rel.valueMeasures

def Supported (st : State σ) (l : Lin) : Prop :=
  ∀ x m, Term.measure (.name x) m ∈ l.toTerm.reads → Demand st (x,m)

private theorem raw_supported {r : Rel} {sources : List Rel}
    (src : ∀ p ∈ r.valueMeasures, Demand st p)
    (hf : f ∈ (r.asBounds σ.toRelSetting).flatMap fun l =>
      let named := bs.filterMap fun b => b.x0.map fun x => (x, b.v, l.coeffOf x)
      let hits := named.filter (·.2.2 != 0)
      if hits.any (fun (_, _, c) => c != 1 && c != -1) || barred.any (fun x => l.coeffOf x != 0) then []
      else (stateChoices hits).map fun choice =>
        ({ F := Lin.rename (choice.map fun (x, v, _) => (x, Term.name v)) { l with k := 0 },
           state := true, const := -l.k, sources } : Form)) : Supported st f.F := by
    obtain ⟨l,hl,hf⟩ := List.mem_flatMap.mp hf
    try dsimp only at hf
    split at hf
    · cases hf
    obtain ⟨hs,hhs,rfl⟩ := List.mem_map.mp hf
    intro x m h
    obtain ⟨p,hp,read⟩ := term_reads.mp h
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    have ha := ren_atom (bs := bs) (l := l) (choice_mem hhs).2 q.1
    change Term.measure (.name x) m ∈ (Lin.renameAtom (renOf hs) q.1).reads at read
    rcases ha with ⟨_,_,_,_,_,e,_⟩ | e
    · rw [e] at read
      simp [Term.reads,Term.norm,Term.normAt,Term.formedReads] at read
    rw [e] at read
    exact src _ (measure_mem (rel_reads (r := r) (b := true) hl q hq read))

private theorem state_supported (facts : fork.facts ⊆ st.facts) (forms : fork.carried ⊆ st.carried)
    (hf : f ∈ stateForms σ fork bs barred) : Supported st f.F := by
  unfold stateForms at hf
  dsimp only at hf
  rcases List.mem_append.mp hf with hf | hf
  · obtain ⟨g,hg,hf⟩ := List.mem_flatMap.mp hf
    obtain ⟨mem,plain⟩ := List.mem_filter.mp hg
    cases eq : g.stated with
    | range _ => rw [eq] at hf; cases hf
    | rel r =>
      rw [eq] at hf
      exact raw_supported (r := r) (bs := bs) (barred := barred) (sources := [])
        (fun _ hm => .inl ⟨g,facts mem,(Bool.and_eq_true_iff.mp plain).2,r,eq,hm⟩) hf
  · obtain ⟨c,hc,hf⟩ := List.mem_flatMap.mp hf
    exact raw_supported (r := c.rel) (bs := bs) (barred := barred) (sources := [c.rel])
      (fun _ hm => .inr ⟨c,forms hc,hm⟩) hf

private theorem input_supported (theory : σ.theorySup = sup σ.toRelSetting)
    {i : Nat} {d : Int} (hs : f.sources = []) (ok : inputSup σ st i bs f = some d) :
    Supported st f.F := by
  intro x m h
  obtain ⟨p,hp,read⟩ := term_reads.mp h
  have kept : ∀ mapping, Lin.renameAtom mapping p.1 = p.1 := by
    intro mapping
    obtain ⟨t,c⟩ := p
    cases t <;> first | rfl | simp [Term.reads,Term.norm,Term.normAt,Term.formedReads] at read
  have used : ∀ mapping, Term.measure (.name x) m ∈ (Lin.rename mapping f.F).toTerm.reads := by
    intro mapping
    refine term_reads.mpr ⟨_, List.mem_map.mpr ⟨p,hp,rfl⟩,?_⟩
    dsimp only
    rw [kept]
    exact read
  unfold inputSup at ok
  dsimp only at ok
  rw [theory, hs, List.append_nil] at ok
  obtain ⟨r,hr,hm⟩ := sup_read ok (used _)
  rcases List.mem_append.mp hr with hr | hr
  · left
    rcases (connected_spec (P := fun _ => True) (fun _ _ => trivial)
      (fun _ _ _ _ => trivial)).2 r hr with hr | hr
    all_goals
      obtain ⟨g,hg,plain,eq⟩ := plainWhere_mem hr
      exact ⟨g,hg,plain,r,eq,measure_mem hm⟩
  · exact False.elim (not_range hr (measure_mem hm))

private theorem other {f : Form}
    (hf : f ∈ transitionForms σ fork rem bs ++ intervalForms bs ++ armForms σ fork rem) :
    f.state = false ∧ f.sources = [] := by
  rcases List.mem_append.mp hf with hf | hf
  · rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨b,_,hf⟩ := List.mem_flatMap.mp hf
      split at hf
      · cases hf
      dsimp only at hf
      rcases List.mem_append.mp hf with h | h
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl | rfl <;> exact ⟨rfl,rfl⟩
      obtain ⟨⟨i,e⟩,_,h⟩ := List.mem_flatMap.mp h
      dsimp only at h
      split at h
      · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp h
        obtain ⟨l,hl,hg⟩ := List.mem_flatten.mp hg
        obtain ⟨r,_,hr⟩ := List.mem_filterMap.mp hl
        repeat' first | (split at hr) | (cases hr; done)
        all_goals
          have eq := Option.some.inj hr
          subst l
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
          rcases hg with rfl | rfl <;> exact ⟨rfl,rfl⟩
      · cases h
    · obtain ⟨b,_,h⟩ := List.mem_flatMap.mp hf
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl <;> exact ⟨rfl,rfl⟩
  · obtain ⟨⟨_,s⟩,_,hf⟩ := List.mem_flatMap.mp hf
    obtain ⟨g,_,h⟩ := List.mem_flatMap.mp hf
    split at h
    · split at h
      · obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
        exact ⟨rfl,rfl⟩
      · cases h
    · cases h

theorem form_supported (theory : σ.theorySup = sup σ.toRelSetting)
    (facts : fork.facts ⊆ st.facts) (forms : fork.carried ⊆ st.carried)
    {i : Nat} (mem : (i,st) ∈ rem) (hf : f ∈ joinForms σ fork rem bs barred)
    (recorded : f.state = true ∨ ∃ d, greatestSup σ rem bs f = some d) :
    Supported st f.F := by
  unfold joinForms at hf
  dsimp only at hf
  rcases List.mem_append.mp hf with h | h
  · suffices ∀ g ∈ (stateForms σ fork bs barred).foldl (fun (acc : List Form) e =>
        if acc.any (·.F.sameAtoms e.F) then
          acc.map fun g => if g.F.sameAtoms e.F then
            { g with const := min g.const e.const, sources := g.sources ++ e.sources } else g
        else acc ++ [e]) [], Supported st g.F from this f h
    refine foldl_inv (fun acc : List Form => ∀ g ∈ acc, Supported st g.F) _ ?_ _ (fun _ h => by cases h)
    intro acc e he ih g hg
    split at hg
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hg
      split <;> exact ih q hq
    rcases List.mem_append.mp hg with h | h
    · exact ih g h
    obtain rfl := List.mem_singleton.mp h
    exact state_supported facts forms he
  · rcases once_mem _ [] f h with bad | h
    · cases bad
    obtain ⟨off,empty⟩ := other (List.mem_filter.mp h).1
    rcases recorded with on | ⟨_,ok⟩
    · rw [off] at on
      cases on
    obtain ⟨_,hs,_⟩ := greatest_ge ok mem
    exact input_supported theory empty hs

private theorem add_supported {T : State σ} (j : String) (n : Nat) (c k : Option Int)
    (h : c ≠ none ∨ k ≠ none → Supported st f.F) (prior : ∀ p, Demand T p → Demand st p) :
    let S := match c with
      | some z => T.addFact s!"{j} bound {n}" [] (.rel (.cmp .le f.F.toTerm (.lit 128 true z))) .join
      | none => T
    let U := match k with
      | some z => S.carry s!"{j} carries {n}" (.cmp .le f.F.toTerm (.lit 128 true z))
      | none => S
    ∀ p, Demand U p → Demand st p := by
  have support : ∀ z, Supported st f.F → ∀ p ∈ (Rel.cmp .le f.F.toTerm (.lit 128 true z)).valueMeasures,
      Demand st p := by
    rintro z good ⟨x,m⟩ hp
    exact good x m (term_reads.mpr (bound_atom hp))
  dsimp only
  have extendCarry : ∀ (S : State σ) (z : Int), Supported st f.F →
      (∀ p, Demand S p → Demand st p) →
      ∀ p, Demand (S.carry s!"{j} carries {n}" (.cmp .le f.F.toTerm (.lit 128 true z))) p → Demand st p := by
    intro S z good old
    unfold State.carry
    split
    · exact old
    rintro p (plain | ⟨d,hd,read⟩)
    · exact old p (.inl plain)
    rcases List.mem_append.mp hd with hd | hd
    · exact old p (.inr ⟨d,hd,read⟩)
    obtain rfl := List.mem_singleton.mp hd
    exact support z good p read
  cases k
  case' some z => apply extendCarry _ z (h (.inr (by simp)))
  all_goals
    cases c with
    | none => exact prior
    | some z =>
      try dsimp only
      unfold State.addFact
      split
      · exact prior
      rintro p (⟨g,hg,plain,r,eq,hm⟩ | old)
      · rcases List.mem_append.mp hg with hg | hg
        · exact prior p (.inl ⟨g,hg,plain,r,eq,hm⟩)
        obtain rfl := List.mem_singleton.mp hg
        cases eq
        exact support z (h (.inl (by simp))) p hm
      · exact prior p (.inr old)

theorem bounds_supported (theory : σ.theorySup = sup σ.toRelSetting)
    (facts : fork.facts ⊆ st.facts) (forms : fork.carried ⊆ st.carried)
    {i : Nat} (mem : (i,st) ∈ rem) (j : String) (bs : List Bounded) (barred : List String)
    (T : State σ) (prior : ∀ p, Demand T p → Demand st p) :
    ∀ p, Demand (joinBounds σ j fork rem bs barred T) p → Demand st p := by
  unfold joinBounds
  dsimp only
  refine foldl_inv (fun S => ∀ p, Demand S p → Demand st p) _ ?_ T prior
  rintro S ⟨⟨g,c,k⟩,n⟩ hm old
  apply add_supported (f := g) j n c k _ old
  intro active
  have hit := List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp hm)
  rcases List.mem_append.mp hit with hit | hit
  · obtain ⟨a,ha,eq⟩ := List.mem_map.mp hit
    obtain ⟨inside,on⟩ := List.mem_filter.mp ha
    have same : a = g := by
      split at eq
      · split at eq <;> exact (Prod.mk.inj eq).1
      · exact (Prod.mk.inj eq).1
    subst g
    exact form_supported theory facts forms mem inside (.inl on)
  · obtain ⟨a,ha,eq⟩ := List.mem_map.mp hit
    have same := (Prod.mk.inj eq).1
    subst g
    refine form_supported theory facts forms mem (List.mem_filter.mp ha).1 (.inr ?_)
    cases hs : greatestSup σ rem bs a with
    | some d => exact ⟨d,rfl⟩
    | none =>
      rw [hs] at eq
      cases eq
      simp at active

end Kernel.StateProof.BoundReads
