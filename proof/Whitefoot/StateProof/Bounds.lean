module

public import Whitefoot.StateProof.Bounds.Forms
public import Whitefoot.StateProof.Bounds.Join

/-!
# Piece 7 of part L8's proofs: the bounds a join records (#900)

`wholeBoundsHold_of` proves the part of `JoinBoundsHold` that `joinWhole`
gives, from that stage's own extension (`WholeExtends`): each
bound a join records and each form it carries is true at an arrival that took
an input the basis keeps, which that input's state covers.

The candidate forms are over the joined values and over values of the inputs
(`candidate`). A form's supremum in the input taken is read off that input's
own facts, the carried forms the form comes from and the ranges of the types
of its values, all true there, so it bounds the form with the input's values
in place of the joined ones; each joined value has the content of the input's
(`joinPlaces_of`), so it bounds the form in the join's frame too
(`Arrived.sup`). A state form whose margin is at most 0 is bounded by what it
comes from (`joinBounds_hold`).
-/

@[expose] public section


namespace Kernel
namespace StateProof
namespace Bounds

variable {σ : StateSetting}

/-- A name a fact of a state may read: a value of it or a named const. -/
def OldName (st : State σ) (y : String) : Prop := st.isVal y = true ∨ (σ.constant y).isSome = true

/-- A form's atoms: joined values, and terms over values of the input. -/
def AtomsOk (st : State σ) (bs : List Bounded) (F : Lin) : Prop :=
  ∀ p ∈ F.terms, (∃ b ∈ bs, p.1 = .name b.v) ∨ ∀ y ∈ p.1.names, OldName st y

/-- An input that the join keeps, at an arrival that took it. -/
structure Arrived (st J : State σ) (v : SValuation) (entry now : Store) (history : σ.History)
    (bs : List Bounded) : Prop where
  wf : st.WellFormed = true
  wfJ : J.WellFormed = true
  sub : ∀ n ∈ st.nodes, n ∈ J.nodes
  facts : FactsHold σ st v entry now history
  carried : CarriedHold σ st v entry now history
  stores : ConstantsInStore σ.toRelSetting (frameOf σ st (evalAll σ v st) entry now history)
  apart : bs.Pairwise fun a b => a.v ≠ b.v
  joined : ∀ b ∈ bs, J.has b.v = true ∧ st.has b.v = false

section

variable {st J : State σ} {v : SValuation} {entry now : Store} {history : σ.History} {bs : List Bounded}

local notation "fr" => frameOf σ st (evalAll σ v st) entry now history
local notation "frJ" => frameOf σ J (evalAll σ v J) entry now history

theorem no_const {s : State σ} (hw : s.WellFormed = true) {y : String} (h : (σ.constant y).isSome = true) :
    s.has y = false := by
  cases hh : s.has y
  · rfl
  · obtain ⟨n, hn, e⟩ := node_of_has hh
    have h1 := (wf_parts hw).2.2.1 n hn
    rw [e] at h1
    rw [Option.isNone_iff_eq_none.1 h1] at h
    cases h

theorem constants_read {s : State σ} (hw : s.WellFormed = true)
    (hc : ConstantsInStore σ.toRelSetting (frameOf σ s (evalAll σ v s) entry now history)) :
    ConstantsRead σ.toRelSetting (frameOf σ s (evalAll σ v s) entry now history) := by
  refine ⟨hc, fun x hx => ⟨rfl, ?_⟩⟩
  rw [frame_lookup _ _ _ _ (wf_parts hw).1, node?_none_of_has (no_const hw hx)]
  rfl

theorem old_of_reads {s : State σ} {r : Rel} (h : s.readsValues (.rel r) = true) :
    ∀ y ∈ r.names, OldName s y := by
  intro y hy
  have h1 := List.all_eq_true.1 h y hy
  rw [Bool.or_eq_true, Bool.and_eq_true] at h1
  rcases h1 with h | h
  · exact Or.inl h
  · exact Or.inr h.1

theorem fact_reads {s : State σ} (hw : s.WellFormed = true) {x : Fact} (hx : x ∈ s.facts) {r : Rel}
    (h : x.stated = .rel r) : s.readsValues (.rel r) = true := by
  rw [← h]
  exact ((wf_parts hw).2.2.2 x hx).1

theorem carried_reads {s : State σ} (hw : s.WellFormed = true) {c : CarriedForm} (hc : c ∈ s.carried) :
    s.readsValues (.rel c.rel) = true := by
  unfold State.WellFormed at hw
  simp only [Bool.and_eq_true] at hw
  have h := List.all_eq_true.1 hw.2.2.1.1 c hc
  rw [Bool.and_eq_true] at h
  exact h.2

theorem Arrived.eval (h : Arrived st J v entry now history bs) {t : Term} (ht : ∀ y ∈ t.names, OldName st y) :
    evalVal σ.toRelSetting fr t = evalVal σ.toRelSetting frJ t := by
  refine evalVal_roots fr (RelFrame.roots frJ) t fun y hy _ => ?_
  refine lookup_sub v h.wf h.wfJ h.sub entry now history y ?_
  rcases ht y (Frames.occ_names hy) with h1 | h1
  · exact Or.inl (has_of_isVal h1)
  · exact Or.inr (no_const h.wfJ h1)

/-- A term over values of the input is no joined value. -/
theorem Arrived.other (h : Arrived st J v entry now history bs) {t : Term} (ht : ∀ y ∈ t.names, OldName st y)
    {b : Bounded} (hb : b ∈ bs) : t ≠ .name b.v := by
  intro e
  obtain ⟨h1, h2⟩ := h.joined b hb
  rcases ht b.v (by rw [e]; exact names_name.2 rfl) with h3 | h3
  · rw [has_of_isVal h3] at h2
    cases h2
  · rw [no_const h.wfJ h3] at h1
    cases h1

theorem Arrived.fact (h : Arrived st J v entry now history bs) {x : Fact} (hx : x ∈ st.facts)
    (hp : x.plain = true) :
    Holds σ.toRelSetting fr x.stated ∧
      (x.source = .type → ∀ y ∈ x.stated.names, st.isVal y = true → (contentIn (evalAll σ v st) y).isSome = true) := by
  unfold Fact.plain at hp
  rw [Bool.and_eq_true] at hp
  have hc : v.holds x.cond = true := by
    rw [List.isEmpty_iff.1 hp.1]
    rfl
  obtain ⟨h1, h2⟩ := h.facts x hx hc
  refine ⟨h1 ?_, h2.1⟩
  unfold Fact.Selected
  rw [Option.isNone_iff_eq_none.1 hp.2]
  trivial

/-- A relation over the input's values is true in the join's frame where it
is in the input's. -/
theorem Arrived.move (h : Arrived st J v entry now history bs) {r : Rel} (hr : st.readsValues (.rel r) = true)
    (ht : evalRel σ.toRelSetting fr r = some true) : evalRel σ.toRelSetting frJ r = some true :=
  (holds_sub v h.wf h.wfJ h.sub entry now history (.rel r) hr rfl).1 ht

/-! ## The candidate forms -/

/-- What the join takes of a candidate form. -/
structure Candidate (σ : StateSetting) (fork st : State σ) (g : RelFrame σ.toRelSetting) (bs : List Bounded)
    (f : Form) : Prop where
  ok : FormOk σ.toRelSetting g bs f
  atoms : AtomsOk st bs f.F
  sources : ∀ r ∈ f.sources, ∃ c ∈ fork.carried, c.rel = r

theorem Arrived.raw (h : Arrived st J v entry now history bs) {fork : State σ} {r : Rel} {sources : List Rel}
    (hr : st.readsValues (.rel r) = true) (ht : evalRel σ.toRelSetting fr r = some true)
    (hs : ∀ r ∈ sources, ∃ c ∈ fork.carried, c.rel = r) {barred : List String} {f : Form}
    (hf : f ∈ (r.asBounds σ.toRelSetting).flatMap fun l =>
      let named := bs.filterMap fun b => b.x0.map fun x => (x, b.v, l.coeffOf x)
      let hits := named.filter (·.2.2 != 0)
      if hits.any (fun (_, _, c) => c != 1 && c != -1) || barred.any (fun x => l.coeffOf x != 0) then []
      else (stateChoices hits).map fun choice =>
        ({ F := Lin.rename (choice.map fun (x, v, _) => (x, Term.name v)) { l with k := 0 },
           state := true, const := -l.k, sources } : Form)) :
    f.state = true ∧ Candidate σ fork st frJ bs f := by
  obtain ⟨l, hl, he⟩ := List.mem_flatMap.1 hf
  dsimp only at he
  split at he
  · cases he
  · rename_i hno
    have hno' : ((hitsOf bs l).any (fun (_, _, c) => c != 1 && c != -1) ||
        barred.any (fun x => l.coeffOf x != 0)) = false := Bool.eq_false_iff.2 hno
    rw [Bool.or_eq_false_iff] at hno'
    obtain ⟨hs', hc, he'⟩ := List.mem_map.1 he
    replace he' : ({ F := Lin.rename (renOf hs') { l with k := 0 }, state := true, const := -l.k, sources } : Form) =
        f := he'
    obtain ⟨hne, hsub⟩ : hs' ≠ [] ∧ ∀ q ∈ hs', q ∈ hitsOf bs l := choice_mem hc
    have hold : ∀ p ∈ l.terms, ∀ y ∈ p.1.names, OldName st y :=
      fun p hp y hy => old_of_reads hr y ((asBounds_shape hl).2 p hp y hy)
    have hstJ : ConstantsInStore σ.toRelSetting frJ := h.stores
    obtain ⟨h1, h2⟩ := raw_good (constants_read h.wfJ hstJ) h.apart (h.move hr ht) hl
      (fun p hp b hb => h.other (hold p hp) hb) hsub hne (by
        intro q hq
        have h3 := List.any_eq_false.1 hno'.1 q hq
        obtain ⟨x, w, c⟩ := q
        dsimp only at h3 ⊢
        by_cases e : c = 1
        · exact Or.inl e
        · by_cases e' : c = -1
          · exact Or.inr e'
          · exact absurd (by simp [e, e']) h3)
    rw [← he']
    refine ⟨rfl, ⟨h1, h2.zero, fun _ => h2⟩, fun p hp => ?_, hs⟩
    have hp' : p ∈ l.terms.map fun p => (Lin.renameAtom (renOf hs') p.1, p.2) := hp
    obtain ⟨q, hq, e⟩ := List.mem_map.1 hp'
    rw [← e]
    rcases ren_atom hsub q.1 with ⟨_, _, b, hb, _, h3, _⟩ | h3
    · exact Or.inl ⟨b, hb, h3⟩
    · right
      dsimp only
      rw [h3]
      exact hold q hq

theorem Arrived.states (h : Arrived st J v entry now history bs) {fork : State σ} (hff : fork.facts ⊆ st.facts)
    (hfc : fork.carried ⊆ st.carried) {barred : List String} {f : Form} (hf : f ∈ stateForms σ fork bs barred) :
    f.state = true ∧ Candidate σ fork st frJ bs f := by
  unfold stateForms at hf
  dsimp only at hf
  rcases List.mem_append.1 hf with hf | hf
  · obtain ⟨x, hx, hf⟩ := List.mem_flatMap.1 hf
    obtain ⟨hx1, hx2⟩ := List.mem_filter.1 hx
    rw [Bool.and_eq_true] at hx2
    cases hs : x.stated with
    | range c => rw [hs] at hf; cases hf
    | rel r =>
      rw [hs] at hf
      have ht := (h.fact (hff hx1) hx2.2).1
      rw [hs] at ht
      exact h.raw (fact_reads h.wf (hff hx1) hs) ht (fun _ h => by cases h) hf
  · obtain ⟨c, hc, hf⟩ := List.mem_flatMap.1 hf
    exact h.raw (carried_reads h.wf (hfc hc)) (h.carried c (hfc hc))
      (fun r hr => ⟨c, hc, (List.mem_singleton.1 hr).symm⟩) hf

/-- State forms with the same atoms become one, of the least constant. -/
theorem merge_states {fork st : State σ} {g : RelFrame σ.toRelSetting} : ∀ (l acc : List Form),
    (∀ f ∈ l, f.state = true ∧ Candidate σ fork st g bs f) →
    (∀ f ∈ acc, f.state = true ∧ Candidate σ fork st g bs f) →
    ∀ f ∈ l.foldl (fun (acc : List Form) f =>
      if acc.any (·.F.sameAtoms f.F) then
        (acc.map fun g =>
          if g.F.sameAtoms f.F then { g with const := min g.const f.const, sources := g.sources ++ f.sources }
          else g)
      else acc ++ [f]) acc, f.state = true ∧ Candidate σ fork st g bs f
  | [], _, _, h => h
  | e :: l, acc, hl, ha => by
    rw [List.foldl_cons]
    refine merge_states l _ (fun f hf => hl f (List.mem_cons_of_mem _ hf)) ?_
    have he := hl e List.mem_cons_self
    split
    · intro f hf
      obtain ⟨d, hd, hdf⟩ := List.mem_map.1 hf
      have hd' := ha d hd
      split at hdf
      · rename_i hs
        rw [← hdf]
        obtain ⟨h1, h2, h3⟩ := same_atoms hd'.2.ok.distinct hs
        have hg := (he.2.ok.good he.1).same hd'.2.ok.zero h2 h1 fun r => (h3 r).symm
        refine ⟨hd'.1, ⟨hd'.2.ok.distinct, hd'.2.ok.zero, fun _ => ?_⟩, hd'.2.atoms, fun r hr => ?_⟩
        · dsimp only
          rcases Int.le_total d.const e.const with hle | hle
          · rw [Int.min_eq_left hle]
            exact hd'.2.ok.good hd'.1
          · rw [Int.min_eq_right hle]
            exact hg
        · rcases List.mem_append.1 hr with hr | hr
          · exact hd'.2.sources r hr
          · exact he.2.sources r hr
      · rw [← hdf]
        exact hd'
    · intro f hf
      rcases List.mem_append.1 hf with hf | hf
      · exact ha f hf
      · rw [List.mem_singleton.1 hf]
        exact he

/-- A form that is no state form, over the joined values and the input's. -/
structure Plain (st : State σ) (bs : List Bounded) (f : Form) : Prop where
  state : f.state = false
  distinct : Distinct f.F.terms
  zero : f.F.k = 0
  atoms : AtomsOk st bs f.F
  sources : f.sources = []

theorem Plain.candidate {fork : State σ} {g : RelFrame σ.toRelSetting} {f : Form} (h : Plain st bs f) :
    Candidate σ fork st g bs f :=
  ⟨⟨h.distinct, h.zero, fun hs => by rw [h.state] at hs; cases hs⟩, h.atoms, fun r hr => by
    rw [h.sources] at hr
    cases hr⟩

theorem lookup_nat {α : Type} {i : Nat} {a : α} : ∀ {l : List (Nat × α)}, l.lookup i = some a → (i, a) ∈ l
  | [], h => by cases h
  | (k, b) :: l, h => by
    rw [List.lookup_cons] at h
    cases hx : i == k with
    | true =>
      rw [hx] at h
      cases h
      rw [beq_iff_eq.1 hx]
      exact List.mem_cons_self
    | false =>
      rw [hx] at h
      exact List.mem_cons_of_mem _ (lookup_nat h)

/-- A name a fact of any input reads that is a node of the fork is a name the
input taken may read. -/
theorem old_of_fork {fork s : State σ} (hw : s.WellFormed = true) (hws : st.WellFormed = true)
    (hs : ∀ n ∈ fork.nodes, n ∈ s.nodes) (hst : ∀ n ∈ fork.nodes, n ∈ st.nodes) {r : Rel}
    (hr : s.readsValues (.rel r) = true) {y : String} (hy : y ∈ r.names) (hf : fork.has y = true) :
    OldName st y := by
  rcases old_of_reads hr y hy with h | h
  · left
    obtain ⟨n, hn, e⟩ := node_of_has hf
    obtain ⟨m, hm, hmy, sv, hk⟩ := isVal_mem h
    have e' := node_unique hw (hs n hn) hm (e.trans hmy.symm)
    subst e'
    rw [← e]
    exact isVal_of_node (wf_parts hws).1 (hst n hn) hk
  · exact Or.inr h

theorem two_distinct {a b : String} (h : a ≠ b) (c d : Int) :
    Distinct [(Term.name a, c), (Term.name b, d)] := by
  unfold Distinct
  simp [h]

theorem Arrived.plains (h : Arrived st J v entry now history bs) {fork : State σ} {inputs : List (Nat × State σ)}
    (hwf : ∀ i s, (i, s) ∈ inputs → s.WellFormed = true)
    (hnodes : ∀ i s, (i, s) ∈ inputs → ∀ n ∈ fork.nodes, n ∈ s.nodes) (hst : ∀ n ∈ fork.nodes, n ∈ st.nodes)
    (hx0 : ∀ b ∈ bs, ∀ x, b.x0 = some x → st.isVal x = true) {f : Form}
    (hf : f ∈ transitionForms σ fork inputs bs ++ intervalForms bs ++ armForms σ fork inputs) :
    Plain st bs f := by
  rcases List.mem_append.1 hf with hf | hf
  · rcases List.mem_append.1 hf with hf | hf
    · unfold transitionForms at hf
      obtain ⟨b, hb, hf⟩ := List.mem_flatMap.1 hf
      cases hx : b.x0 with
      | none => rw [hx] at hf; cases hf
      | some x =>
        rw [hx] at hf
        dsimp only at hf
        have hxv := hx0 b hb x hx
        have hbx : b.v ≠ x := by
          intro e
          have h1 := (h.joined b hb).2
          rw [e, has_of_isVal hxv] at h1
          cases h1
        have hxold : ∀ y ∈ (Term.name x).names, OldName st y := by
          intro y hy
          rw [names_name.1 hy]
          exact Or.inl hxv
        rcases List.mem_append.1 hf with hf | hf
        · rcases List.mem_cons.1 hf with e | hf
          · rw [e]
            refine ⟨rfl, two_distinct hbx _ _, rfl, fun p hp => ?_, rfl⟩
            rcases List.mem_cons.1 hp with e | hp
            · exact Or.inl ⟨b, hb, by rw [e]⟩
            · rw [List.mem_singleton.1 hp]
              exact Or.inr hxold
          · rw [List.mem_singleton.1 hf]
            refine ⟨rfl, two_distinct (Ne.symm hbx) _ _, rfl, fun p hp => ?_, rfl⟩
            rcases List.mem_cons.1 hp with e | hp
            · rw [e]
              exact Or.inr hxold
            · exact Or.inl ⟨b, hb, by rw [List.mem_singleton.1 hp]⟩
        · obtain ⟨⟨i, e⟩, _, hf⟩ := List.mem_flatMap.1 hf
          dsimp only at hf
          cases hl : inputs.lookup i with
          | none => rw [hl] at hf; cases hf
          | some s =>
            rw [hl] at hf
            have hs := lookup_nat hl
            dsimp only at hf
            obtain ⟨f', hf', e'⟩ := List.mem_map.1 hf
            obtain ⟨L, hL, hfL⟩ := List.mem_flatten.1 hf'
            obtain ⟨r, hr, hrL⟩ := List.mem_filterMap.1 hL
            obtain ⟨x', hx', hxr⟩ := List.mem_filterMap.1 hr
            have hx1 := (List.mem_filter.1 hx').1
            have hreads : s.readsValues (.rel r) = true := by
              cases hst' : x'.stated with
              | range c => rw [hst'] at hxr; cases hxr
              | rel r' =>
                rw [hst'] at hxr
                have er : r' = r := Option.some.inj hxr
                subst er
                exact fact_reads (hwf i s hs) hx1 hst'
            split at hrL
            · rename_i y t
              split at hrL
              · split at hrL
                · rename_i l hlin
                  split at hrL
                  · rename_i hcond
                    rw [Bool.and_eq_true] at hcond
                    obtain ⟨hld, hln⟩ := lin_shape t l hlin
                    have hold : ∀ p ∈ l.terms, ∀ z ∈ p.1.names, OldName st z := by
                      intro p hp z hz
                      have h1 := List.all_eq_true.1 hcond.2 p hp
                      exact old_of_fork (hwf i s hs) h.wf (hnodes i s hs) hst hreads
                        (names_cmp.2 (Or.inr (hln p hp z hz))) (List.all_eq_true.1 h1 z hz)
                    have eL := Option.some.inj hrL
                    subst eL
                    subst e'
                    rcases List.mem_cons.1 hfL with e1 | hfL
                    · rw [e1]
                      have hd1 : Distinct ({ terms := [(.name b.v, 1)] } : Lin).terms := by simp [Distinct]
                      refine ⟨rfl, plus_distinct _ hd1, rfl, fun p hp => ?_, rfl⟩
                      rcases plus_atoms hd1 hp with hm | hm
                      · exact Or.inl ⟨b, hb, by simpa using hm⟩
                      · obtain ⟨q', hq', eq'⟩ := List.mem_map.1 hm
                        obtain ⟨q, hq, eq⟩ := List.mem_map.1 (scale_atoms hq')
                        right
                        rw [← eq', ← eq]
                        exact hold q hq
                    · rw [List.mem_singleton.1 hfL]
                      refine ⟨rfl, plus_distinct _ hld, rfl, fun p hp => ?_, rfl⟩
                      rcases plus_atoms hld hp with hm | hm
                      · obtain ⟨q, hq, eq⟩ := List.mem_map.1 hm
                        right
                        rw [← eq]
                        exact hold q hq
                      · exact Or.inl ⟨b, hb, by simpa using hm⟩
                  · cases hrL
                · cases hrL
              · cases hrL
            · cases hrL
    · unfold intervalForms at hf
      obtain ⟨b, hb, hf⟩ := List.mem_flatMap.1 hf
      rcases List.mem_cons.1 hf with e | hf
      · rw [e]
        exact ⟨rfl, by simp [Distinct], rfl, fun p hp => Or.inl ⟨b, hb, by rw [List.mem_singleton.1 hp]⟩, rfl⟩
      · rw [List.mem_singleton.1 hf]
        exact ⟨rfl, by simp [Distinct], rfl, fun p hp => Or.inl ⟨b, hb, by rw [List.mem_singleton.1 hp]⟩, rfl⟩
  · unfold armForms at hf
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
      · rename_i hall
        obtain ⟨l, hl, e⟩ := List.mem_map.1 hf
        rw [← e]
        obtain ⟨hd, hn⟩ := asBounds_shape hl
        refine ⟨rfl, hd, rfl, fun p hp => Or.inr fun y hy => ?_, rfl⟩
        have hyr := hn p hp y hy
        exact old_of_fork (hwf i s hs) h.wf (hnodes i s hs) hst (fact_reads (hwf i s hs) hx1 hsx) hyr
          (List.all_eq_true.1 hall y hyr)
      · cases hf

theorem once_mem : ∀ (l acc : List Form) (f : Form),
    f ∈ l.foldl (fun (acc : List Form) f => if acc.any (·.F.sameAtoms f.F) then acc else acc ++ [f]) acc →
      f ∈ acc ∨ f ∈ l
  | [], _, _, h => Or.inl h
  | e :: l, acc, f, h => by
    rw [List.foldl_cons] at h
    rcases once_mem l _ f h with h | h
    · split at h
      · exact Or.inl h
      · rcases List.mem_append.1 h with h | h
        · exact Or.inl h
        · exact Or.inr (by rw [List.mem_singleton.1 h]; exact List.mem_cons_self)
    · exact Or.inr (List.mem_cons_of_mem _ h)

/-- Each candidate form of the join. -/
theorem Arrived.candidate (h : Arrived st J v entry now history bs) {fork : State σ}
    {inputs : List (Nat × State σ)} (hff : fork.facts ⊆ st.facts) (hfc : fork.carried ⊆ st.carried)
    (hwf : ∀ i s, (i, s) ∈ inputs → s.WellFormed = true)
    (hnodes : ∀ i s, (i, s) ∈ inputs → ∀ n ∈ fork.nodes, n ∈ s.nodes) (hst : ∀ n ∈ fork.nodes, n ∈ st.nodes)
    (hx0 : ∀ b ∈ bs, ∀ x, b.x0 = some x → st.isVal x = true) {barred : List String} {f : Form}
    (hf : f ∈ joinForms σ fork inputs bs barred) : Candidate σ fork st frJ bs f := by
  unfold joinForms at hf
  dsimp only at hf
  rcases List.mem_append.1 hf with hf | hf
  · exact (merge_states _ [] (fun e he => h.states hff hfc he) (fun _ h => by cases h) f hf).2
  · rcases once_mem _ [] f hf with hf | hf
    · cases hf
    · exact (h.plains hwf hnodes hst hx0 (List.mem_filter.1 hf).1).candidate

/-! ## An input's supremum -/

theorem connected_go {P : String → Prop} (facts : List Rel) (hf : ∀ r ∈ facts, ∀ y ∈ r.names, P y) :
    ∀ (n : Nat) (names : List String), (∀ y ∈ names, P y) → ∀ y ∈ connected.go facts n names, P y
  | 0, _, h => h
  | n + 1, names, h => by
    unfold connected.go
    dsimp only
    split
    · exact h
    · refine connected_go facts hf n _ fun y hy => ?_
      rcases List.mem_append.1 hy with hy | hy
      · exact h y hy
      · rw [List.mem_eraseDups] at hy
        obtain ⟨r, hr, hy⟩ := List.mem_flatMap.1 (List.mem_filter.1 hy).1
        exact hf r (List.mem_filter.1 hr).1 y hy

theorem connected_spec {P : String → Prop} {facts bounds : List Rel} {start : List String}
    (hs : ∀ y ∈ start, P y) (hf : ∀ r ∈ facts, ∀ y ∈ r.names, P y) :
    (∀ y ∈ (connected facts bounds start).1, P y) ∧
      ∀ r ∈ (connected facts bounds start).2, r ∈ facts ∨ r ∈ bounds := by
  unfold connected
  dsimp only
  refine ⟨connected_go facts hf _ _ fun y hy => hs y (by rwa [List.mem_eraseDups] at hy), fun r hr => ?_⟩
  exact List.mem_append.1 (List.mem_filter.1 hr).1

theorem plainWhere_mem {keep : Fact → Bool} {r : Rel} (h : r ∈ st.plainRelsWhere keep) :
    ∃ x ∈ st.facts, x.plain = true ∧ x.stated = .rel r := by
  unfold State.plainRelsWhere at h
  obtain ⟨x, hx, hr⟩ := List.mem_filterMap.1 h
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hx
  rw [Bool.and_eq_true] at h2
  refine ⟨x, h1, h2.1, ?_⟩
  cases hs : x.stated with
  | range c => rw [hs] at hr; cases hr
  | rel r' =>
    rw [hs] at hr
    rw [Option.some.inj hr]

/-- The supremum an input has of a form bounds it in the join's frame. -/
theorem Arrived.sup (h : Arrived st J v entry now history bs) (laws : StateLaws σ) {fork : State σ} {i : Nat}
    (hfc : fork.carried ⊆ st.carried)
    (hends : ∀ b ∈ bs, ∃ e, b.ends.lookup i = some e ∧ st.readPlain e = true ∧ Same v st J e b.v)
    {f : Form} (hf : Candidate σ fork st frJ bs f) {c : Int} (hc : inputSup σ st i bs f = some c) :
    evalRel σ.toRelSetting frJ (.cmp .le f.F.toTerm (.lit 128 true c)) = some true := by
  obtain ⟨m, hm⟩ : ∃ m, (bs.filterMap fun b => (b.ends.lookup i).map fun e => (b.v, st.termOf e)) = m := ⟨_, rfl⟩
  -- What the replacement gives a joined value and leaves alone.
  have hplace : ∀ b ∈ bs, ∃ e, Lin.renameAtom m (.name b.v) = st.termOf e ∧ st.readPlain e = true ∧
      Same v st J e b.v := by
    intro b hb
    obtain ⟨e, he, hr, hs⟩ := hends b hb
    refine ⟨e, ?_, hr, hs⟩
    have hmem : (b.v, st.termOf e) ∈ m := by
      rw [← hm]
      exact List.mem_filterMap.2 ⟨b, hb, by rw [he]; rfl⟩
    obtain ⟨t, ht⟩ := lookup_key hmem
    have hmem' := mem_of_lookup _ ht
    rw [← hm] at hmem'
    obtain ⟨b', hb', e'⟩ := List.mem_filterMap.1 hmem'
    rw [Option.map_eq_some_iff] at e'
    obtain ⟨e2, he2, heq⟩ := e'
    obtain ⟨h1, h2⟩ := Prod.mk.inj heq
    have hbb := apart_unique h.apart hb' hb h1
    subst hbb
    rw [he] at he2
    have h3 := Option.some.inj he2
    subst h3
    simp only [Lin.renameAtom, ht, Option.getD_some]
    exact h2.symm
  have hother : ∀ {t : Term}, (∀ y ∈ t.names, OldName st y) → Lin.renameAtom m t = t := by
    intro t ht
    cases t with
    | name x =>
      have hn : m.lookup x = none := by
        cases hl : m.lookup x with
        | none => rfl
        | some t' =>
          exfalso
          have hmem := mem_of_lookup _ hl
          rw [← hm] at hmem
          obtain ⟨b, hb, e⟩ := List.mem_filterMap.1 hmem
          rw [Option.map_eq_some_iff] at e
          obtain ⟨_, _, heq⟩ := e
          exact h.other ht hb (by rw [(Prod.mk.inj heq).1])
      simp only [Lin.renameAtom, hn, Option.getD_none]
    | _ => rfl
  have hcontent : ∀ {e x : String}, st.readPlain e = true → Same v st J e x →
      (contentIn (evalAll σ v st) e).isSome = true := by
    intro e x hr hs
    obtain ⟨n, hn, _, _, hne, _, ⟨sv, hk⟩, _⟩ := hs
    obtain ⟨y, hy, hp⟩ := List.any_eq_true.1 hr
    simp only [Bool.and_eq_true] at hp
    refine (h.fact hy hp.1.2).2 (by simpa using hp.1.1) e (by simpa using hp.2) ?_
    rw [← hne]
    exact isVal_of_node (wf_parts h.wf).1 hn hk
  have heval : ∀ p ∈ f.F.terms, evalVal σ.toRelSetting fr (Lin.renameAtom m p.1) =
      evalVal σ.toRelSetting frJ p.1 := by
    intro p hp
    rcases hf.atoms p hp with ⟨b, hb, e⟩ | hold
    · obtain ⟨e', h1, h2, h3⟩ := hplace b hb
      rw [e, h1]
      exact same_eval v h.wf h.wfJ h3 (hcontent h2 h3) entry now history
    · rw [hother hold]
      exact h.eval hold
  have hnames : ∀ y ∈ (Lin.rename m f.F).toTerm.names, OldName st y := by
    intro y hy
    obtain ⟨p, hp, hyp⟩ := toTerm_names hy
    rw [rename_terms] at hp
    obtain ⟨q, hq, e⟩ := List.mem_map.1 hp
    rw [← e] at hyp
    dsimp only at hyp
    rcases hf.atoms q hq with ⟨b, hb, e'⟩ | hold
    · obtain ⟨e2, h1, _, n, hn, _, _, hne, _, ⟨sv, hk⟩, _⟩ := hplace b hb
      rw [e', h1] at hyp
      unfold State.termOf at hyp
      split at hyp
      · exact absurd hyp (names_lit _ _ _ _)
      · left
        rw [names_name.1 hyp, ← hne, Growing.canon_of_has h.wf (has_of_mem hn)]
        exact isVal_of_node (wf_parts h.wf).1 hn hk
    · rw [hother hold] at hyp
      exact hold y hyp
  have hrel : ∀ {keep : Fact → Bool} {r : Rel}, r ∈ st.plainRelsWhere keep →
      evalRel σ.toRelSetting fr r = some true ∧ ∀ y ∈ r.names, OldName st y := by
    intro keep r hr
    obtain ⟨x, hx, hp, hs⟩ := plainWhere_mem hr
    have ht := (h.fact hx hp).1
    rw [hs] at ht
    exact ⟨ht, old_of_reads (fact_reads h.wf hx hs)⟩
  have hsrc : ∀ {r : Rel}, r ∈ f.sources →
      evalRel σ.toRelSetting fr r = some true ∧ ∀ y ∈ r.names, OldName st y := by
    intro r hr
    obtain ⟨d, hd, e⟩ := hf.sources r hr
    subst e
    exact ⟨h.carried d (hfc hd), old_of_reads (carried_reads h.wf (hfc hd))⟩
  have hc' : σ.theorySup ((connected (st.plainRelsWhere (fun g => g.source != FactSource.join) ++ f.sources)
      (st.plainRelsWhere fun g => g.source == FactSource.join) (Lin.rename m f.F).toTerm.names).2 ++
      rangeRels σ st (connected (st.plainRelsWhere (fun g => g.source != FactSource.join) ++ f.sources)
        (st.plainRelsWhere fun g => g.source == FactSource.join) (Lin.rename m f.F).toTerm.names).1)
      (Lin.rename m f.F).toTerm = some c := by
    rw [← hm]
    exact hc
  obtain ⟨hn1, hn2⟩ := connected_spec (P := OldName st)
    (facts := st.plainRelsWhere (fun g => g.source != FactSource.join) ++ f.sources)
    (bounds := st.plainRelsWhere fun g => g.source == FactSource.join) hnames (by
      intro r hr
      rcases List.mem_append.1 hr with hr | hr
      · exact (hrel hr).2
      · exact (hsrc hr).2)
  refine rename_holds heval (laws.sup_holds _ _ c fr (constants_read h.wf h.stores) hc' fun r hr => ?_)
  rcases List.mem_append.1 hr with hr | hr
  · rcases hn2 r hr with hr | hr
    · rcases List.mem_append.1 hr with hr | hr
      · exact (hrel hr).1
      · exact (hsrc hr).1
    · exact (hrel hr).1
  · unfold rangeRels at hr
    obtain ⟨y, hy, hr⟩ := List.mem_flatMap.1 hr
    cases hty : st.tyOf y with
    | none => rw [hty] at hr; cases hr
    | some ty =>
      rw [hty] at hr
      obtain ⟨s, hs, hsr⟩ := List.mem_filterMap.1 hr
      have hval : st.isVal y = true := by
        rcases hn1 y hy with h1 | h1
        · exact h1
        · unfold State.tyOf at hty
          rw [node?_none_of_has (no_const h.wf h1)] at hty
          cases hty
      obtain ⟨n, hn, hny, sv, hk⟩ := isVal_mem hval
      have ht : n.ty = ty := by
        have h1 := tyOf_of_mem (wf_parts h.wf).1 hn
        rw [hny, hty] at h1
        exact (Option.some.inj h1).symm
      have hh := typeFacts_hold laws h.wf v entry now history hn hk s (by rw [hny, ht]; exact hs)
      cases s with
      | range c => cases hsr
      | rel r' =>
        have e : r' = r := Option.some.inj hsr
        subst e
        exact hh

theorem mapM_mem {α : Type} : ∀ (l : List (Option α)) (r : List α), l.mapM id = some r →
    ∀ o ∈ l, ∃ x ∈ r, o = some x
  | [], _, _, _, h => by cases h
  | a :: l, r, h, o, ho => by
    rw [List.mapM_cons] at h
    cases a with
    | none => cases h
    | some x =>
      cases hl : l.mapM id with
      | none =>
        simp [hl] at h
      | some r' =>
        have hr : x :: r' = r := by simpa [hl] using h
        subst hr
        rcases List.mem_cons.1 ho with e | ho
        · exact ⟨x, List.mem_cons_self, e⟩
        · obtain ⟨y, hy, e⟩ := mapM_mem l r' hl o ho
          exact ⟨y, List.mem_cons_of_mem _ hy, e⟩

theorem foldl_max : ∀ (l : List Int) (a : Int), a ≤ l.foldl max a ∧ ∀ x ∈ l, x ≤ l.foldl max a
  | [], a => ⟨Int.le_refl a, fun _ h => by cases h⟩
  | b :: l, a => by
    rw [List.foldl_cons]
    obtain ⟨h1, h2⟩ := foldl_max l (max a b)
    have ha : a ≤ max a b := Int.le_max_left a b
    have hb : b ≤ max a b := Int.le_max_right a b
    refine ⟨Int.le_trans ha h1, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with e | hx
    · rw [e]
      exact Int.le_trans hb h1
    · exact h2 x hx

/-- The greatest supremum is at least each input's. -/
theorem greatest_ge {inputs : List (Nat × State σ)} {f : Form} {c : Int}
    (h : greatestSup σ inputs bs f = some c) {i : Nat} (hs : (i, st) ∈ inputs) :
    ∃ d, inputSup σ st i bs f = some d ∧ d ≤ c := by
  unfold greatestSup at h
  split at h
  · rename_i a l hm
    obtain ⟨d, hd, e⟩ := mapM_mem _ _ hm _ (List.mem_map.2 ⟨(i, st), hs, rfl⟩)
    dsimp only at e
    refine ⟨d, e, ?_⟩
    rw [← Option.some.inj h]
    rcases List.mem_cons.1 hd with e' | hd
    · rw [e']
      exact (foldl_max l a).1
    · exact (foldl_max l a).2 d hd
  · cases h

end

end Bounds

/-- `JoinExtends` of a join before it bounds the parts of its joined values. -/
def WholeExtends (σ : StateSetting) : Prop :=
  StateLaws σ →
    ∀ (j : String) (fork : State σ) (inputs : List (State σ)), joinFormed j fork inputs = true →
      (∀ s ∈ inputs, s.WellFormed = true) →
      (joinWhole σ j fork inputs).WellFormed = true ∧
      ∀ i s, inputs[i]? = some s →
        (basisContradictory σ s = false ∨ inputs.all (basisContradictory σ ·) = true) →
        State.ExtendsWhere (fun v => v.took j = some i) s (joinWhole σ j fork inputs)

/-- `JoinBoundsHold` of a join before it bounds the parts of its joined
values, whose bounds have no route. -/
def WholeBoundsHold (σ : StateSetting) : Prop :=
  ∀ (j : String) (fork : State σ) (inputs : List (State σ)) (i : Nat) (st : State σ)
    (a : ArrivalAt σ) (v : SValuation),
    StateLaws σ → joinFormed j fork inputs = true → (∀ s ∈ inputs, s.WellFormed = true) →
    inputs[i]? = some st → a.took j = some i → CoversUnder σ st a v →
    fork.facts ⊆ st.facts → fork.carried ⊆ st.carried → CarriedHold σ st v a.entry a.store a.history →
    ConstantsInStore σ.toRelSetting (frameOf σ st (evalAll σ v st) a.entry a.store a.history) →
    basisContradictory σ st = false →
    (∀ fact ∈ (joinWhole σ j fork inputs).facts, fact.source = .join →
      (∀ s ∈ inputs, s.facts.all (·.id != fact.id) = true) →
      Holds σ.toRelSetting
        (frameOf σ (joinWhole σ j fork inputs) (evalAll σ v (joinWhole σ j fork inputs)) a.entry a.store a.history)
        fact.stated) ∧
      CarriedHold σ (joinWhole σ j fork inputs) v a.entry a.store a.history

open Bounds in
open JoinStages (mem_joinRemaining) in
/-- STATE-4: each bound a join records and each form it carries holds, before
the bounds of parts. -/
theorem wholeBoundsHold_of {σ : StateSetting} (hE : WholeExtends σ) : WholeBoundsHold σ := by
  intro j fork inputs i st a v laws hjf hin hi htook hcov hff hfc hcar hstores hkept
  obtain ⟨hJ, hext⟩ := hE laws j fork inputs hjf hin
  have F := formed_of laws hjf
  have hst := mem_joinRemaining.2 ⟨hi, hkept⟩
  have hstin := List.mem_of_getElem? hi
  have hkeep : ∀ i s, (i, s) ∈ joinRemaining σ inputs → ∀ n ∈ s.nodes, n ∈ (joinWhole σ j fork inputs).nodes :=
    fun i s hs => (hext i s (mem_joinRemaining.1 hs).1 (Or.inl (mem_joinRemaining.1 hs).2)).1
  have hvt : v.took j = some i := by rw [hcov.1]; exact htook
  obtain ⟨T, bs, barred, P⟩ := joinPlaces_of laws F hin hJ hkeep hst hvt
  have hforkin : ∀ s ∈ inputs, ∀ n ∈ fork.nodes, n ∈ s.nodes := by
    intro s hs n hn
    rw [F.forkNodes s hs] at hn
    exact List.mem_of_mem_drop hn
  have hinp : ∀ {i : Nat} {s : State σ}, (i, s) ∈ joinRemaining σ inputs → s ∈ inputs :=
    fun h => List.mem_of_getElem? (mem_joinRemaining.1 h).1
  have hw := hin st hstin
  have A : Arrived st (joinWhole σ j fork inputs) v a.entry a.store a.history bs :=
    { wf := hw, wfJ := hJ, sub := hkeep i st hst, facts := hcov.2.2.2.2, carried := hcar, stores := hstores,
      apart := P.apart, joined := P.joined }
  have hcand : ∀ f ∈ joinForms σ fork (joinRemaining σ inputs) bs barred, Bounds.Candidate σ fork st
      (frameOf σ (joinWhole σ j fork inputs) (evalAll σ v (joinWhole σ j fork inputs)) a.entry a.store a.history) bs f :=
    fun f hf => A.candidate hff hfc (fun _ s hs => hin s (hinp hs)) (fun _ s hs => hforkin s (hinp hs))
      (hforkin st hstin) P.x0 hf
  have key := joinBounds_hold (st := T) (j := j) P.apart (fun f hf => (hcand f hf).ok) fun f hf c hc => by
    obtain ⟨d, hd, hle⟩ := greatest_ge hc hst
    have h := holds_le.1 (A.sup laws hfc P.ends (hcand f hf) hd)
    exact holds_le.2 ⟨h.1, Int.le_trans h.2 hle⟩
  refine ⟨fun fact hfact hsrc hnone => ?_, fun c hc => ?_⟩
  · rw [P.eq] at hfact
    rcases key.1 fact hfact with h | h
    · obtain ⟨s, hs, y, hy, e⟩ := P.facts fact h hsrc
      have h1 := List.all_eq_true.1 (hnone s hs) y hy
      rw [e] at h1
      simp at h1
    · exact h
  · rw [P.eq] at hc
    rcases key.2 c hc with h | h
    · obtain ⟨d, hd, e⟩ := P.carried c h
      rw [← e]
      exact A.move (carried_reads hw hd) (hcar d hd)
    · exact h

end StateProof
end Kernel
