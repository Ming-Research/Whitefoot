import Whitefoot.StateProof.Basics

/-!
# Piece 11 of part L8's proofs: local invariants, and the states that have no arrival (#904)

`uninhabitedBodyDerivesAll_of` proves `UninhabitedBodyDerivesAll` from
`TransfersExtend`: every transfer extends the state it is applied to, so a
contradictory state stays contradictory (`contradictory_of_extends`), and a
join of contradictory inputs is contradictory because a valuation that
chooses among its joins takes an input the basis did not leave out, which
the join extends.

`localInvariantHolds_of` proves `LocalInvariantHolds` from
`TransfersExtend`, `ValuesForCovered` and `ReadMapMeans`: where the
invariant's obligations are derived, the derivation's soundness makes the
relation true in the point frame of the covering valuation supplied with the
reads' fresh inputs, the read map carries it to the frame of the state's
values, and the state with that fact covers the arrival under the same
valuation, which keeps every node of the state before it.

Each reads the lemmas of `StateProof/Basics.lean` directly and the other
pieces' statements only as premises
(`research/investigations/spec-redesign/LEAN-L8.md`, "The pieces of the
proofs"). Only the accessor lemmas below read the conjuncts of
`TransfersExtend`, and the conclusions of `ValuesForCovered` are used only
as coverage and `ReadMapAgrees`.
-/

namespace Kernel
namespace StateProof
namespace Piece11

variable {σ : StateSetting}

/-! ## What `TransfersExtend` gives this piece -/

private theorem te_perform (hT : TransfersExtend) (laws : StateLaws σ) {st : State σ} {act : Act σ}
    (hw : st.WellFormed = true) (hf : act.formedIn st = true) :
    st.Extends (st.perform act) ∧ (st.perform act).WellFormed = true :=
  (hT σ (fun _ _ => false) laws).2.1 st act hw hf

private theorem te_header (hT : TransfersExtend) (laws : StateLaws σ) (derives : State σ → Obligation → Bool)
    {st : State σ} {h : HeaderInfo} {nexts : List (State σ)} (hw : st.WellFormed = true)
    (hf : h.formedIn st nexts = true) :
    st.Extends (header σ derives st h) ∧ (header σ derives st h).WellFormed = true :=
  (hT σ derives laws).2.2.2.1 st h nexts hw hf

private theorem te_call (hT : TransfersExtend) (laws : StateLaws σ) {st : State σ} {info : CallInfo σ}
    (hw : st.WellFormed = true) (hf : info.formedIn st = true) :
    st.Extends (callContinuation σ st info) ∧ (callContinuation σ st info).WellFormed = true :=
  (hT σ (fun _ _ => false) laws).2.2.2.2.1 st info hw hf

private theorem te_localInvariant (hT : TransfersExtend) (laws : StateLaws σ)
    (derives : State σ → Obligation → Bool) {st : State σ} (hw : st.WellFormed = true)
    (inv : LocalInvariant) (site : String) :
    st.Extends (st.localInvariant derives inv site) ∧ (st.localInvariant derives inv site).WellFormed = true :=
  (hT σ derives laws).2.2.2.2.2.1 st inv site hw

private theorem te_join (hT : TransfersExtend) (laws : StateLaws σ) {j : String} {fork : State σ}
    {inputs : List (State σ)} (hjf : joinFormed j fork inputs = true)
    (hin : ∀ s ∈ inputs, s.WellFormed = true) :
    (join σ j fork inputs).WellFormed = true ∧
      ∀ i s, inputs[i]? = some s →
        (basisContradictory σ s = false ∨ inputs.all (basisContradictory σ ·) = true) →
        State.ExtendsWhere (fun v => v.took j = some i) s (join σ j fork inputs) :=
  (hT σ (fun _ _ => false) laws).2.2.2.2.2.2 j fork inputs hjf hin

/-- The reads `valuesFor` makes are of names no node of the state has. -/
private theorem te_valuesFor (hT : TransfersExtend) (laws : StateLaws σ) {st : State σ} {xs : List String}
    {ev : String → Option String} {us : Option (List ReadUse)} (hw : st.WellFormed = true)
    (hev : ∀ r ver, ev r = some ver → st.isVer ver = true) {t : State σ} {m : ReadMap}
    (hp : st.valuesFor xs ev us = (t, m)) : ∀ i ∈ m.inputs, st.has i.name = false := by
  have h := (hT σ (fun _ _ => false) laws).2.2.1 st xs ev us hw hev
  rw [hp] at h
  try dsimp only at h
  obtain ⟨-, -, -, -, hin⟩ := h
  exact hin

/-! ## Contradiction through the acts and at a join -/

private theorem acts_contradictory (hT : TransfersExtend) (laws : StateLaws σ) :
    ∀ (acts : List (Act σ)) (st : State σ), st.WellFormed = true → Contradictory σ st →
      st.actsFormed acts = true → Contradictory σ (st.applyAll acts)
  | [], _, _, hc, _ => hc
  | a :: as, st, hw, hc, hf => by
    simp only [State.actsFormed, Bool.and_eq_true] at hf
    obtain ⟨hx, hw'⟩ := te_perform hT laws hw hf.1
    show Contradictory σ ((st.perform a).applyAll as)
    exact acts_contradictory hT laws as (st.perform a) hw' (contradictory_of_extends hw hw' hx hc) hf.2

/-- A fold whose step keeps the joins of the state its accumulator holds
keeps them. -/
private theorem foldl_fst_joins {α β : Type} (g : State σ × β → α → State σ × β)
    (hg : ∀ b a, (g b a).1.joins = b.1.joins) :
    ∀ (l : List α) (b : State σ × β), (l.foldl g b).1.joins = b.1.joins
  | [], _ => rfl
  | a :: l, b => by rw [List.foldl_cons, foldl_fst_joins g hg l (g b a), hg]

private theorem alias_joins' (st : State σ) (name x : String) : (st.alias name x).joins = st.joins := by
  unfold State.alias
  split <;> rfl

private theorem addTypeFacts_joins (st : State σ) (site value : String) (ty : σ.Ty) :
    (st.addTypeFacts site value ty).joins = st.joins := by
  unfold State.addTypeFacts
  rw [foldl_preserves State.joins]
  intro st' a
  obtain ⟨s, i⟩ := a
  exact addFact_joins _ _ _ _ _

private theorem addValue_joins' (st : State σ) (name : String) (v : SVal) (ty : σ.Ty) :
    (st.addValue name v ty).joins = st.joins := by
  unfold State.addValue
  split
  · rfl
  · rw [addTypeFacts_joins, addNode_joins]

private theorem readVer_joins (st : State σ) (name ver : String) (path : SPath) :
    (st.readVer name ver path).joins = st.joins := by
  unfold State.readVer
  try dsimp only
  split
  all_goals (try split)
  all_goals (first
    | (rw [addTypeFacts_joins, alias_joins'])
    | exact addValue_joins' _ _ _ _
    | rfl)

private theorem readInto_joins (st : State σ) (name root : String) (path : SPath) :
    (st.readInto name root path).joins = st.joins := by
  unfold State.readInto
  repeat' split
  all_goals (first | exact readVer_joins _ _ _ _ | exact addValue_joins' _ _ _ _ | rfl)

private theorem measureRead_joins (st : State σ) (name x m : String) :
    (st.measureRead name x m).joins = st.joins := by
  unfold State.measureRead
  try dsimp only
  split
  · rw [foldl_preserves State.joins, addValue_joins']
    intro st' a
    obtain ⟨f, i⟩ := a
    exact addFact_joins _ _ _ _ _
  · rfl

private theorem carry_joins (st : State σ) (id : String) (r : Rel) : (st.carry id r).joins = st.joins := by
  unfold State.carry
  split <;> rfl

private theorem joinBounds_joins (j : String) (fork : State σ) (inputs : List (Nat × State σ))
    (bs : List Bounded) (barred : List String) (st : State σ) :
    (joinBounds σ j fork inputs bs barred st).joins = st.joins := by
  unfold Kernel.joinBounds
  try dsimp only
  rw [foldl_preserves State.joins]
  intro st' a
  obtain ⟨⟨f, c, k⟩, n⟩ := a
  try dsimp only
  repeat' split
  all_goals (first | simp only [carry_joins, addFact_joins] | rfl)

private theorem mem_of_cons_eq {α : Type} {a : α} {l l' : List α} (h : a :: l = l') : a ∈ l' := by
  rw [← h]
  exact List.mem_cons.2 (Or.inl rfl)

private theorem zipIdx_mem_inv {α : Type} : ∀ {l : List α} {n i : Nat} {a : α},
    (a, i) ∈ l.zipIdx n → n ≤ i ∧ l[i - n]? = some a
  | [], _, _, _, h => by simp at h
  | _ :: _, n, i, a, h => by
    rw [List.zipIdx_cons, List.mem_cons] at h
    rcases h with h | h
    · cases h; simp
    · obtain ⟨le, he⟩ := zipIdx_mem_inv h
      rw [show i - n = i - (n + 1) + 1 by omega, List.getElem?_cons_succ]
      exact ⟨by omega, he⟩

private theorem zipIdx_get_inv {α : Type} {l : List α} {i : Nat} {a : α} (h : (a, i) ∈ l.zipIdx) :
    l[i]? = some a := by
  simpa using (zipIdx_mem_inv h).2

/-- An index among the inputs the basis did not leave out names an input of
the join that the basis did not find contradictory. -/
private theorem remaining_mem {inputs : List (State σ)} {i : Nat}
    (f : State σ × Nat → Nat × State σ) (hf : ∀ p, f p = (p.2, p.1))
    (q : Nat × State σ → Bool) (hq : ∀ p, q p = !basisContradictory σ p.2)
    (h : i ∈ ((inputs.zipIdx.map f).filter q).map (·.1)) :
    ∃ s, inputs[i]? = some s ∧ basisContradictory σ s = false := by
  obtain ⟨⟨k, s⟩, hm, hki⟩ := List.mem_map.1 h
  obtain ⟨hm1, hm2⟩ := List.mem_filter.1 hm
  obtain ⟨⟨s', k'⟩, hz, hfe⟩ := List.mem_map.1 hm1
  rw [hf] at hfe
  simp only [Prod.mk.injEq] at hfe
  obtain ⟨hk, hs⟩ := hfe
  refine ⟨s, ?_, ?_⟩
  · have hki' : k = i := hki
    rw [← hki', ← hk, ← hs]
    exact zipIdx_get_inv hz
  · rw [hq] at hm2
    simpa using hm2

/-- The join a join's state records first is the join itself, over the
inputs the basis did not leave out. -/
private theorem join_head {j : String} {fork : State σ} {inputs : List (State σ)} (hne : inputs ≠ []) :
    ∃ R : List Nat, ([], j, R) ∈ (join σ j fork inputs).joins ∧
      ∀ i ∈ R, ∃ s, inputs[i]? = some s ∧ basisContradictory σ s = false := by
  unfold Kernel.join
  try dsimp only
  split
  · rename_i hlive
    exfalso
    split at hlive
    · cases inputs with
      | nil => exact hne rfl
      | cons x xs => simp [List.zipIdx_cons] at hlive
    · rename_i hrem
      rw [hlive] at hrem
      exact hrem rfl
  · split
    rename_i st bs barred hb
    have h1 := congrArg (fun p : State σ × List Bounded × List String => p.1.joins) hb
    try dsimp only at h1
    rw [foldl_fst_joins _ ?hg] at h1
    try dsimp only at h1
    rw [foldl_preserves State.joins ?hg2] at h1
    try dsimp only at h1
    have hmem := mem_of_cons_eq h1
    split
    · refine ⟨_, hmem, fun i hi => remaining_mem _ ?_ _ ?_ hi⟩
      · intro p; obtain ⟨a, b⟩ := p; rfl
      · intro p; obtain ⟨a, b⟩ := p; rfl
    · rw [joinBounds_joins]
      refine ⟨_, hmem, fun i hi => remaining_mem _ ?_ _ ?_ hi⟩
      · intro p; obtain ⟨a, b⟩ := p; rfl
      · intro p; obtain ⟨a, b⟩ := p; rfl
    case hg2 =>
      intro st' x
      obtain ⟨r, ver⟩ := x
      try dsimp only
      split
      · rw [setRoot_joins, addNode_joins]
      · rfl
    case hg =>
      intro b x
      obtain ⟨st', bs', barred'⟩ := b
      obtain ⟨r, ver⟩ := x
      try dsimp only
      split
      · split
        rename_i st2 bs2 barred2 heq2
        rw [foldl_fst_joins _ ?hg3]
        · try dsimp only
          have h2 := congrArg (fun p : State σ × List Bounded × List String => p.1.joins) heq2
          try dsimp only at h2
          split at h2 <;> (try split at h2) <;> (try dsimp only at h2) <;>
            (first
              | (rw [readInto_joins] at h2; first | exact h2.symm | exact h2)
              | exact h2.symm
              | exact h2)
        · intro b' y
          obtain ⟨st3, bs3, barred3⟩ := b'
          obtain ⟨p, m⟩ := y
          try dsimp only
          split
          all_goals (try dsimp only)
          all_goals (first
            | (rw [measureRead_joins, readInto_joins])
            | simp only [measureRead_joins, readInto_joins]
            | rfl)
      · rfl

/-- A valuation that chooses among a join's joins takes an input the basis
did not leave out. -/
private theorem join_took {j : String} {fork : State σ} {inputs : List (State σ)} (hne : inputs ≠ [])
    {v : SValuation} (hch : v.choosesIn (join σ j fork inputs)) :
    ∃ i s, v.took j = some i ∧ inputs[i]? = some s ∧ basisContradictory σ s = false := by
  obtain ⟨R, hmem, hR⟩ := join_head (σ := σ) (j := j) (fork := fork) hne
  obtain ⟨i, hi, ht⟩ := hch _ hmem rfl
  obtain ⟨s, hs, hb⟩ := hR i hi
  exact ⟨i, s, ht, hs, hb⟩

private theorem join_contradictory (hT : TransfersExtend) (laws : StateLaws σ) {j : String}
    {fork : State σ} {inputs : List (State σ)} (hjf : joinFormed j fork inputs = true)
    (hin : ∀ i ∈ inputs, i.WellFormed = true ∧ Contradictory σ i) :
    Contradictory σ (join σ j fork inputs) := by
  have hne : inputs ≠ [] := by
    intro h
    subst h
    simp [joinFormed] at hjf
  obtain ⟨hjw, hext⟩ := te_join hT laws hjf (fun s hs => (hin s hs).1)
  intro v entry now history hch hfacts
  obtain ⟨i, s, hti, hs, hb⟩ := join_took hne hch
  have hmem : s ∈ inputs := by
    first
      | exact List.mem_of_getElem? hs
      | exact List.mem_iff_getElem?.2 ⟨i, hs⟩
      | (obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.1 hs
         exact heq ▸ List.getElem_mem hlt)
  obtain ⟨hws, hcs⟩ := hin s hmem
  have hx := hext i s hs (Or.inl hb)
  exact hcs v entry now history (choosesIn_of_extends hx hti hch)
    (factsHold_of_extends hws hjw hx hti hfacts)

/-! ## The reads of a local invariant -/

private theorem has_of_mem_nodes {st : State σ} {n : SNode σ} (hn : n ∈ st.nodes) : st.has n.name = true := by
  unfold State.has State.node?
  cases hf : st.nodes.find? (·.name == n.name) with
  | none =>
    have hno := List.find?_eq_none.1 hf n hn
    simp at hno
  | some m => rfl

private theorem lookup_map_none {st : State σ} (f : RelFrame σ.toRelSetting) {x : String}
    (hx : st.has x = true) :
    ∀ (l : List ReadInput), (∀ i ∈ l, st.has i.name = false) →
      (l.map fun i => (i.name, i.content σ f)).lookup x = none
  | [], _ => rfl
  | i :: l, h => by
    have hi := h i (List.mem_cons.2 (Or.inl rfl))
    have hne : (x == i.name) = false := by
      cases hb : x == i.name
      · rfl
      · have hxi : x = i.name := beq_iff_eq.1 hb
        rw [hxi] at hx
        rw [hx] at hi
        cases hi
    have ih := lookup_map_none f hx l (fun k hk => h k (List.mem_cons_of_mem _ hk))
    rw [List.map_cons]
    first
      | (simp only [List.lookup, hne]; exact ih)
      | simp [List.lookup, hne, ih]

/-- The fresh inputs a read map supplies are of names no node of the state
has. -/
private theorem batch_lookup_none {st : State σ} {m : ReadMap} (f : RelFrame σ.toRelSetting)
    (hin : ∀ i ∈ m.inputs, st.has i.name = false) :
    ∀ n ∈ st.nodes, (m.batch σ f).lookup n.name = none := fun n hn =>
  lookup_map_none f (has_of_mem_nodes hn) m.inputs hin

/-- A valuation supplied with fresh inputs finds the same read sources. -/
private theorem readSources_supply {st : State σ} {v : SValuation} {a : ArrivalAt σ}
    {us us' : List ReadUse} (batch : List (String × Option Held))
    (hfresh : ∀ n ∈ st.nodes, batch.lookup n.name = none) (hsub : ∀ u ∈ us', u ∈ us)
    (h : ReadSources σ st v a us) : ReadSources σ st (v.supply batch) a us' := by
  have hf : pointFrame σ st (v.supply batch) a = pointFrame σ st v a := pointFrame_supply v st a batch hfresh
  have he : evalAll σ (v.supply batch) st = evalAll σ v st := evalAll_supply v st batch hfresh
  dsimp only [ReadSources] at h ⊢
  rw [hf]
  intro u hu
  obtain ⟨h1, h2⟩ := h u (hsub u hu)
  refine ⟨h1, fun atEntry hsel r ver hl hr hrt => ?_⟩
  obtain ⟨e, ty, he1, hty, hss⟩ := h2 atEntry hsel r ver hl hr hrt
  refine ⟨e, ty, he1, hty, ?_⟩
  unfold SelectedSource at hss ⊢
  obtain ⟨t, hft, hat⟩ := hss
  refine ⟨t, ?_, ?_⟩
  · rw [he]
    exact hft
  · unfold targetAt at hat ⊢
    rw [he]
    exact hat

/-- A read map's reads of `valuesFor` over names are among its reads over
any list holding those names. -/
private theorem valueReads_sub {st : State σ} {xs ys : List String} (h : ∀ x ∈ xs, x ∈ ys) {t : Term}
    (ht : t ∈ st.valueReads xs) : t ∈ st.valueReads ys := by
  unfold State.valueReads at ht ⊢
  obtain ⟨x, hx, htx⟩ := List.mem_flatMap.1 ht
  exact List.mem_flatMap.2 ⟨x, h x hx, htx⟩

/-- A referent selection's use reads a root its read reaches, or the
operand of the selection. -/
private theorem usesIn_deref (bs : List Binder) (w T : Term) {u : ReadUse}
    (h : u ∈ Term.usesIn bs w (.deref T)) :
    u ∈ Term.usesIn bs w T ∨ (Term.deref T).root? = some u.root := by
  cases T
  case name x =>
    right
    have h' : u ∈ [(⟨bs, x, w, some false⟩ : ReadUse)] := h
    rw [List.mem_singleton] at h'
    subst h'
    rfl
  case entry T' =>
    cases T'
    case name x =>
      right
      have h' : u ∈ [(⟨bs, x, w, some true⟩ : ReadUse)] := h
      rw [List.mem_singleton] at h'
      subst h'
      rfl
    all_goals exact Or.inl h
  all_goals exact Or.inl h

mutual
/-- Each use a term in formation's form makes reads the root of one of the
reads it forms. -/
private theorem usesIn_normAt_root : ∀ (e : Bool) (t w : Term) (u : ReadUse),
    u ∈ Term.usesIn [] w (Term.normAt e t) → ∃ r ∈ (Term.normAt e t).formedReads, r.root? = some u.root
  | _, .lit _ _ _, _, u, h => by
    have h' : u ∈ ([] : List ReadUse) := h
    simp at h'
  | false, .name x, w, u, h => by
    have h' : u ∈ [(⟨[], x, w, none⟩ : ReadUse)] := h
    rw [List.mem_singleton] at h'
    subst h'
    exact ⟨.name x, List.mem_cons.2 (Or.inl rfl), rfl⟩
  | true, .name x, w, u, h => by
    have h' : u ∈ [(⟨[], x, w, none⟩ : ReadUse)] := h
    rw [List.mem_singleton] at h'
    subst h'
    exact ⟨.entry (.name x), List.mem_cons.2 (Or.inl rfl), rfl⟩
  | _, .entry t, w, u, h => usesIn_normAt_root true t w u h
  | e, .field t _, w, u, h => by
    obtain ⟨r, hr, hroot⟩ := usesIn_normAt_root e t w u h
    exact ⟨r, List.mem_append.2 (Or.inl hr), hroot⟩
  | e, .payload t _ _, w, u, h => by
    obtain ⟨r, hr, hroot⟩ := usesIn_normAt_root e t w u h
    exact ⟨r, List.mem_append.2 (Or.inl hr), hroot⟩
  | e, .measure t _, w, u, h => by
    obtain ⟨r, hr, hroot⟩ := usesIn_normAt_root e t w u h
    exact ⟨r, List.mem_append.2 (Or.inl hr), hroot⟩
  | e, .deref t, w, u, h => by
    rcases usesIn_deref [] w (Term.normAt e t) h with h' | h'
    · obtain ⟨r, hr, hroot⟩ := usesIn_normAt_root e t w u h'
      exact ⟨r, List.mem_append.2 (Or.inl hr), hroot⟩
    · exact ⟨.deref (Term.normAt e t), List.mem_append.2 (Or.inr (List.mem_cons.2 (Or.inl rfl))), h'⟩
  | e, .index t i, w, u, h => by
    have h' : u ∈ Term.usesIn [] w (Term.normAt e t) ++
        Term.usesIn [] (Term.normAt false i) (Term.normAt false i) := h
    rcases List.mem_append.1 h' with h1 | h1
    · obtain ⟨r, hr, hroot⟩ := usesIn_normAt_root e t w u h1
      exact ⟨r, List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl hr))), hroot⟩
    · obtain ⟨r, hr, hroot⟩ := usesIn_normAt_root false i (Term.normAt false i) u h1
      exact ⟨r, List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr hr))), hroot⟩
  | _, .row _ _ args, _, u, h => usesIn_normsAt_root args u h
  | e, .add a b, _, u, h => by
    have h' : u ∈ Term.usesIn [] (Term.normAt e a) (Term.normAt e a) ++
        Term.usesIn [] (Term.normAt e b) (Term.normAt e b) := h
    rcases List.mem_append.1 h' with h1 | h1
    · obtain ⟨r, hr, hroot⟩ := usesIn_normAt_root e a (Term.normAt e a) u h1
      exact ⟨r, List.mem_append.2 (Or.inl hr), hroot⟩
    · obtain ⟨r, hr, hroot⟩ := usesIn_normAt_root e b (Term.normAt e b) u h1
      exact ⟨r, List.mem_append.2 (Or.inr hr), hroot⟩
  | e, .sub a b, _, u, h => by
    have h' : u ∈ Term.usesIn [] (Term.normAt e a) (Term.normAt e a) ++
        Term.usesIn [] (Term.normAt e b) (Term.normAt e b) := h
    rcases List.mem_append.1 h' with h1 | h1
    · obtain ⟨r, hr, hroot⟩ := usesIn_normAt_root e a (Term.normAt e a) u h1
      exact ⟨r, List.mem_append.2 (Or.inl hr), hroot⟩
    · obtain ⟨r, hr, hroot⟩ := usesIn_normAt_root e b (Term.normAt e b) u h1
      exact ⟨r, List.mem_append.2 (Or.inr hr), hroot⟩
  | e, .mul a b, _, u, h => by
    have h' : u ∈ Term.usesIn [] (Term.normAt e a) (Term.normAt e a) ++
        Term.usesIn [] (Term.normAt e b) (Term.normAt e b) := h
    rcases List.mem_append.1 h' with h1 | h1
    · obtain ⟨r, hr, hroot⟩ := usesIn_normAt_root e a (Term.normAt e a) u h1
      exact ⟨r, List.mem_append.2 (Or.inl hr), hroot⟩
    · obtain ⟨r, hr, hroot⟩ := usesIn_normAt_root e b (Term.normAt e b) u h1
      exact ⟨r, List.mem_append.2 (Or.inr hr), hroot⟩

/-- The same for a row's operands. -/
private theorem usesIn_normsAt_root : ∀ (ts : Terms) (u : ReadUse),
    u ∈ Terms.usesIn [] (Terms.normAt ts) → ∃ r ∈ (Terms.normAt ts).formedReads, r.root? = some u.root
  | .nil, u, h => by
    have h' : u ∈ ([] : List ReadUse) := h
    simp at h'
  | .cons t rest, u, h => by
    have h' : u ∈ Term.usesIn [] (Term.normAt false t) (Term.normAt false t) ++
        Terms.usesIn [] (Terms.normAt rest) := h
    rcases List.mem_append.1 h' with h1 | h1
    · obtain ⟨r, hr, hroot⟩ := usesIn_normAt_root false t (Term.normAt false t) u h1
      exact ⟨r, List.mem_append.2 (Or.inl hr), hroot⟩
    · obtain ⟨r, hr, hroot⟩ := usesIn_normsAt_root rest u h1
      exact ⟨r, List.mem_append.2 (Or.inr hr), hroot⟩
end

private theorem term_readUses_root (t : Term) {u : ReadUse} (h : u ∈ Term.readUses [] t) :
    ∃ x ∈ t.reads, x.root? = some u.root :=
  usesIn_normAt_root false t (Term.norm t) u h

private theorem terms2_readUses_root (a b : Term) {u : ReadUse}
    (h : u ∈ Term.readUses [] a ++ Term.readUses [] b) :
    ∃ x ∈ a.reads ++ b.reads, x.root? = some u.root := by
  rcases List.mem_append.1 h with h1 | h1
  · obtain ⟨x, hx, hr⟩ := term_readUses_root a h1
    exact ⟨x, List.mem_append.2 (Or.inl hx), hr⟩
  · obtain ⟨x, hx, hr⟩ := term_readUses_root b h1
    exact ⟨x, List.mem_append.2 (Or.inr hx), hr⟩

/-- Each use a relation makes reads the root of one of the reads it forms. -/
private theorem rel_readUses_root : ∀ (r : Rel) (u : ReadUse),
    u ∈ Rel.readUses [] r → ∃ x ∈ r.reads, x.root? = some u.root
  | .truth1 _ a, u, h => rel_readUses_root a u h
  | .truth2 _ a b, u, h => by
    have h' : u ∈ Rel.readUses [] a ++ Rel.readUses [] b := h
    rcases List.mem_append.1 h' with h1 | h1
    · obtain ⟨x, hx, hr⟩ := rel_readUses_root a u h1
      exact ⟨x, List.mem_append.2 (Or.inl hx), hr⟩
    · obtain ⟨x, hx, hr⟩ := rel_readUses_root b u h1
      exact ⟨x, List.mem_append.2 (Or.inr hx), hr⟩
  | .cmp _ a b, _, h => terms2_readUses_root a b h
  | .defined _ a b, _, h => terms2_readUses_root a b h
  | .paired a b, _, h => terms2_readUses_root a b h
  | .isV t _ _, _, h => term_readUses_root t h
  | .unchanged t, _, h => terms2_readUses_root t (Term.entry t) h
  | .bare t, _, h => term_readUses_root t h

/-- The state with a fact that holds under a covering valuation covers the
arrival under it. -/
private theorem coversUnder_addFact {t : State σ} {a : ArrivalAt σ} {w : SValuation} {id : String}
    {body : Stated} {route : Option (String × String)} (hc : CoversUnder σ t a w)
    (hb : Holds σ.toRelSetting (frameOf σ t (evalAll σ w t) a.entry a.store a.history) body) :
    CoversUnder σ (t.addFact id [] body .invariant route) a w := by
  unfold State.addFact
  split
  · exact hc
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hc
    refine ⟨h1, h2, h3, h4, ?_⟩
    intro fact hf hcond
    rcases List.mem_append.1 hf with hf | hf
    · exact h5 fact hf hcond
    · rw [List.mem_singleton] at hf
      subst hf
      refine ⟨fun _ => hb, ?_⟩
      intro hsrc
      cases hsrc

end Piece11
end StateProof

/-- STATE-1, third sentence, from piece 3's statement that every transfer
extends the state it is applied to: a contradictory state stays
contradictory through the acts, a header, a call's continuation and a local
invariant, and a join of contradictory inputs is contradictory. -/
theorem uninhabitedBodyDerivesAll_of (hT : TransfersExtend) : UninhabitedBodyDerivesAll := by
  intro σ derives st laws hw hc
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro acts hf
    exact StateProof.Piece11.acts_contradictory hT laws acts st hw hc hf
  · intro h nexts hf
    obtain ⟨hx, hw'⟩ := StateProof.Piece11.te_header hT laws derives hw hf
    exact StateProof.contradictory_of_extends hw hw' hx hc
  · intro info hf
    obtain ⟨hx, hw'⟩ := StateProof.Piece11.te_call hT laws hw hf
    exact StateProof.contradictory_of_extends hw hw' hx hc
  · intro inv site
    obtain ⟨hx, hw'⟩ := StateProof.Piece11.te_localInvariant hT laws derives hw inv site
    exact StateProof.contradictory_of_extends hw hw' hx hc
  · intro j fork inputs hjf hin
    exact StateProof.Piece11.join_contradictory hT laws hjf hin

/-- STATE-2's local invariant row, from piece 3's `TransfersExtend` and piece
4's `ValuesForCovered` and `ReadMapMeans`. -/
theorem localInvariantHolds_of (hT : TransfersExtend) (hV : ValuesForCovered) (hR : ReadMapMeans) :
    LocalInvariantHolds := by
  intro σ derives st inv site a out laws hsound hw hapart havail hheld v hout hcov
  obtain ⟨havail1, havail2⟩ := havail
  unfold State.localInvariant
  split
  · rename_i hder
    try dsimp only
    have hVc := hV σ st (Stated.rel inv.rel).names (fun _ => none) (Stated.rel inv.rel).readUses a
    generalize hp : st.valuesFor (Stated.rel inv.rel).names (fun _ => none)
      (some (Stated.rel inv.rel).readUses) = p at hVc ⊢
    obtain ⟨t, m⟩ := p
    try dsimp only at hVc
    try dsimp only
    have hin := StateProof.Piece11.te_valuesFor hT laws hw
      (fun r ver (h : (fun _ => (none : Option String)) r = some ver) => by cases h) hp
    have hfresh := StateProof.Piece11.batch_lookup_none (pointFrame σ st v a) hin
    obtain ⟨hcw, hown⟩ := StateProof.prepare_inputs m hcov hfresh
    have hkeep : KeepsInputs st v (v.supply (m.batch σ (pointFrame σ st v a))) := by
      intro n _
      rw [StateProof.evalAll_supply v st _ hfresh]
    have hRS : ReadSources σ st (v.supply (m.batch σ (pointFrame σ st v a))) a
        (Stated.rel inv.rel).readUses :=
      StateProof.Piece11.readSources_supply _ hfresh
        (fun u hu => List.mem_flatMap.2 ⟨_, List.mem_cons.2 (Or.inl rfl), hu⟩) (havail2 v hout hcov)
    generalize hwd : v.supply (m.batch σ (pointFrame σ st v a)) = w at hcw hown hkeep hRS
    have hfrw := hheld w hcw
    have hvr : frameReads σ (pointFrame σ st w a) (st.valueReads (Stated.rel inv.rel).names) = true := by
      unfold frameReads at hfrw ⊢
      rw [List.all_eq_true] at hfrw ⊢
      intro t' ht'
      apply hfrw
      unfold State.readsFor
      exact List.mem_append.2 (Or.inl (StateProof.Piece11.valueReads_sub
        (fun x hx => List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨_, List.mem_cons.2 (Or.inl rfl), hx⟩)) ht'))
    have hheldAt := StateProof.heldAt_of_readsHeld hcw (StateProof.constant_none_of_bindingsApart hapart) hvr
    have hroots : ∀ u ∈ (Stated.rel inv.rel).readUses, u.root ∈ (Stated.rel inv.rel).names := by
      intro u hu
      obtain ⟨x, hx, hr⟩ := StateProof.Piece11.rel_readUses_root inv.rel u hu
      show u.root ∈ (inv.rel.reads.filterMap Term.root?).eraseDups
      exact List.mem_eraseDups.2 (List.mem_filterMap.2 ⟨x, hx, hr⟩)
    obtain ⟨hct, -, -, hagree⟩ := hVc w laws hw hapart
      (fun r ver (h : (fun _ => (none : Option String)) r = some ver) => by cases h)
      hroots hcw hheldAt hRS hown
    refine ⟨w, ?_, hkeep⟩
    unfold State.addMapped
    split
    · rename_i body hbody
      unfold State.addRead
      split
      · apply StateProof.Piece11.coversUnder_addFact hct
        obtain ⟨ctx, k, hsf⟩ := havail1 (Stated.rel inv.rel) (List.mem_cons.2 (Or.inl rfl))
        have hag := hagree (Stated.rel inv.rel) body _ (by intro u hu; exact hu) hbody
        have hiff := hR σ ctx k m (Stated.rel inv.rel) body _ (pointFrame σ st w a)
          (frameOf σ t (evalAll σ w t) a.entry a.store a.history) laws (Or.inl hsf) hbody hag
        apply hiff.1
        have ho : Obligation.holds .localInvariant 0 (Stated.rel inv.rel) inv.certificate ∈
            owedAtInvariant inv := by
          first
            | exact List.mem_append.2 (Or.inr (List.mem_cons.2 (Or.inl rfl)))
            | simp [owedAtInvariant]
        have hdo := List.all_eq_true.1 hder _ ho
        have hfo : frameReads σ (pointFrame σ st w a) (Stated.rel inv.rel).rootReads = true := by
          unfold frameReads at hfrw ⊢
          rw [List.all_eq_true] at hfrw ⊢
          intro t' ht'
          apply hfrw
          unfold State.readsFor
          exact List.mem_append.2 (Or.inr (List.mem_flatMap.2 ⟨_, List.mem_cons.2 (Or.inl rfl), ht'⟩))
        exact hsound st _ (pointFrame σ st w a) hdo ⟨w, StateProof.coversUnder_models hcw⟩ hfo
      · exact hct
    · exact hct
  · exact ⟨v, hcov, fun _ _ => rfl⟩

end Kernel
