module

public import Whitefoot.ObligationProblem.ClauseProof
public import Whitefoot.ObligationProblem.SlotProof
public import Whitefoot.DerivationProof.Compose

/-!
# What is derived over a state's values holds there

The values of a state at an arrival are a model of the problem of a clause
over them (`Base.model`), and where the problem's goal holds in that model the
clause does (`Base.goal_holds`). So the soundness of the one derivation
(`derOutcomesHold`) gives that of `derivesValues`
(`derivesValues_sound`).
-/

@[expose] public section


namespace Kernel.ObligationProblem

open Der (Affine Lit Interp Goal Problem)
open StateProof

variable {σ : StateSetting}

/-! ## The lists keep the state -/

/-- Two environments of one state and the same names known to hold values. -/
def Same (E E' : Env σ) : Prop := E'.st = E.st ∧ E'.typed = E.typed ∧ E'.made = E.made

theorem Same.refl (E : Env σ) : Same E E := ⟨rfl, rfl, rfl⟩

theorem Same.trans {A B C : Env σ} (h : Same A B) (h' : Same B C) : Same A C :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.trans h.2.2⟩

theorem add_same (E : Env σ) (m : Miss σ) : Same E (E.add m) := by
  cases m <;> exact ⟨rfl, rfl, rfl⟩

theorem settle_same {α : Type} (tr : Env σ → Tr σ α) : ∀ (n : Nat) (E : Env σ), Same E (settle tr n E)
  | 0, E => Same.refl E
  | n + 1, E => by
    unfold settle
    split
    · exact Same.refl E
    · exact Same.refl E
    · exact Same.refl E
    · exact (add_same E _).trans (settle_same tr n _)

theorem settleEach_same {α β : Type} (tr : Env σ → α → Tr σ β) : ∀ (xs : List α) (E : Env σ),
    Same E (settleEach tr xs E)
  | [], E => Same.refl E
  | x :: xs, E => (settle_same (tr · x) 4096 E).trans (settleEach_same tr xs _)

theorem fill_same (facts : List Fact) (held : List Stated) (shown : Bool) (goal : Stated) (E : Env σ) :
    Same E (E.fill facts held shown goal) := by
  unfold Env.fill
  refine Same.trans ?_ (settleEach_same _ _ _)
  refine Same.trans ?_ (settleEach_same _ _ _)
  refine Same.trans ?_ (settleEach_same _ _ _)
  refine Same.trans ?_ (settleEach_same _ _ _)
  refine Same.trans ?_ (settleEach_same _ _ _)
  refine Same.trans ?_ (settleEach_same _ _ _)
  refine Same.trans ?_ (settleEach_same _ _ _)
  refine Same.trans ?_ (settleEach_same _ _ _)
  refine Same.trans ?_ (settleEach_same _ _ _)
  refine Same.trans ?_ (settleEach_same _ _ _)
  refine Same.trans ?_ (settleEach_same _ _ _)
  refine Same.trans ?_ (settleEach_same _ _ _)
  refine Same.trans ?_ (settleEach_same _ _ _)
  refine Same.trans ?_ (settleEach_same _ _ _)
  refine Same.trans ?_ (settleEach_same _ _ _)
  refine Same.trans ?_ (settleEach_same _ _ _)
  refine Same.trans ?_ (settleEach_same _ _ _)
  exact (settle_same _ _ E).trans (settle_same _ _ _)

theorem envOf_same (st : State σ) (typed made : List String) (facts : List Fact) (held : List Stated) (shown : Bool)
    (goal : Stated) : Same { st, typed, made } (envOf st typed made facts held shown goal) := by
  unfold envOf
  refine Same.trans ?_ (fill_same facts held shown goal _)
  refine Same.trans ?_ (fill_same facts held shown goal _)
  refine Same.trans ?_ (fill_same facts held shown goal _)
  exact ⟨rfl, rfl, rfl⟩

/-! ## Members of a problem's lists -/

theorem reached_fold : ∀ (ns : List (SNode σ)) (acc : List String × List (SNode σ)) (n : SNode σ),
    n ∈ (ns.foldl (fun (acc : List String × List (SNode σ)) n =>
      if acc.1.contains n.name then (acc.1 ++ n.reads, acc.2 ++ [n]) else acc) acc).2 → n ∈ acc.2 ∨ n ∈ ns
  | [], _, _, h => Or.inl h
  | m :: ns, acc, n, h => by
    rw [List.foldl_cons] at h
    rcases reached_fold ns _ n h with h1 | h1
    · split at h1
      · rcases List.mem_append.1 h1 with h2 | h2
        · exact Or.inl h2
        · exact Or.inr (List.mem_cons.2 (Or.inl (List.mem_singleton.1 h2)))
      · exact Or.inl h1
    · exact Or.inr (List.mem_cons_of_mem _ h1)

theorem reached_mem {E : Env σ} {n : SNode σ} (h : n ∈ E.reached) : n ∈ E.st.nodes := by
  unfold Env.reached at h
  rcases reached_fold _ _ n h with h1 | h1
  · cases h1
  · exact h1

theorem orNone_mem {α : Type} {t : Tr σ (List α)} {x : α} (h : x ∈ orNone t) : ∃ l, t = .ok l ∧ x ∈ l := by
  cases t with
  | ok l => exact ⟨l, rfl, h⟩
  | error m => cases h

theorem ok_of_toOption {α : Type} {t : Tr σ α} {x : α} (h : t.toOption = some x) : t = .ok x := by
  cases t with
  | ok y => cases h; rfl
  | error m => cases h

theorem ok_of_join {α : Type} {t : Tr σ (Option α)} {x : α} (h : t.toOption.join = some x) : t = .ok (some x) := by
  cases t with
  | ok y =>
    have h1 : y = some x := h
    rw [h1]
  | error m => cases h

/-! ## The model -/

/-- What a clause owes: that it holds, its conclusions' reads defined at each
tuple its guards hold at. -/
def StatedOwed (τ : RelSetting) (f : RelFrame τ) : Stated → Prop
  | .rel r => Holds τ f (.rel r)
  | .range c => ReadMapProof.Owed τ f c

section Model

variable {E : Env σ} {v : SValuation} {entry now : Store} {hist : σ.History}

/-- What each fact of a list states where its condition holds and its route is
taken. -/
def FactsTrue (E : Env σ) (v : SValuation) (entry now : Store) (hist : σ.History) (facts : List Fact) : Prop :=
  ∀ fact ∈ facts, v.holds fact.cond = true → fact.Selected (frameOf σ E.st (evalAll σ v E.st) entry now hist) →
    Holds σ.toRelSetting (frameOf σ E.st (evalAll σ v E.st) entry now hist) fact.stated

theorem typeSaid_mem {f : Fact} {l : Lit} (h : l ∈ E.typeSaid f) :
    ∃ ls, factTr E f = .ok ([], ls) ∧ l ∈ ls := by
  unfold Env.typeSaid at h
  split at h
  · split at h
    · next ls ho => exact ⟨ls, ho, h⟩
    · cases h
  · cases h

theorem joinBound_mem {f : Fact} {l : Lit} (h : l ∈ E.joinBound f) :
    ∃ ls, factTr E f = .ok ([], ls) ∧ l ∈ ls := by
  unfold Env.joinBound at h
  split at h
  · split at h
    · next ls ho => exact ⟨ls, ho, (List.mem_filter.1 h).1⟩
    · cases h
  · cases h

theorem saidTr_ok {rs : List (Der.Atom × Int × Int)} {f : Fact} {c ls : List Lit}
    (h : E.saidTr rs f = .ok (c, ls)) : ∃ ls', factTr E f = .ok (c, ls') ∧ ∀ l ∈ ls, l ∈ ls' := by
  unfold Env.saidTr at h
  split at h
  · next c' ls' ho =>
    cases h
    refine ⟨ls', ho, fun l hl => ?_⟩
    split at hl <;> exact (List.mem_filter.1 hl).1
  · cases h

/-- Each definition of the problem passes the content it says. -/
theorem Base.defs_pass (B : Base E v entry now hist) {f : RelFrame σ.toRelSetting} {J : Interp}
    (hJ : Below E f v (evalAll σ v E.st) J) : ∀ d ∈ E.defs, Passes J d := by
  intro d hd
  obtain ⟨n, hn, h⟩ := List.mem_flatMap.1 (show d ∈ E.reached.flatMap (fun n => orNone (verTr E n)) from hd)
  obtain ⟨ds, ho, h⟩ := orNone_mem h
  exact B.passes hJ (reached_mem hn) ho d h

theorem Base.originDefs_pass (B : Base E v entry now hist) {f : RelFrame σ.toRelSetting} {J : Interp}
    (hJ : Below E f v (evalAll σ v E.st) J) : ∀ d ∈ E.originDefs, Passes J d := by
  intro d hd
  unfold Env.originDefs at hd
  obtain ⟨n, hn, h⟩ := List.mem_flatMap.1 hd
  rcases List.mem_append.1 h with frame | ordinary
  · obtain ⟨_, ok, mem⟩ := orNone_mem frame
    exact B.slot_pass hJ (reached_mem hn) ok d mem
  · apply B.defs_pass hJ d
    unfold Env.defs
    exact List.mem_flatMap.2 ⟨n, hn, ordinary⟩

theorem Base.operandOrigin_val (B : Base E v entry now hist) {f : RelFrame σ.toRelSetting} {J : Interp}
    (hJ : Below E f v (evalAll σ v E.st) J) (a : Der.Atom) :
    (E.operandOrigin E.originDefs a).eval J.val = J.val a := by
  unfold Env.operandOrigin
  split
  · next u p ha =>
    dsimp only
    split
    · next b hb =>
      rw [Affine.eval_var]
      have h₁ : J.val a = partOf J (u, p) := by
        unfold partOf
        rw [hJ.mem]
        exact B.key_at hJ ha
      rw [h₁, leftOrigin_mem (B.originDefs_pass hJ) E.originDefs.length]
      unfold partOf
      rw [hJ.mem]
      exact B.key_val hJ hb
    · exact Affine.eval_var _ _
  · exact Affine.eval_var _ _

theorem Base.application_holds (B : Base E v entry now hist) {f : RelFrame σ.toRelSetting} {J : Interp}
    (hJ : Below E f v (evalAll σ v E.st) J) {k : Key} {ls : List Lit}
    (h : applicationTr E E.originDefs k = .ok ls) : ∀ l ∈ ls, l.holds J := by
  intro l hl
  cases k with
  | read u p =>
    rw [applicationTr] at h
    by_cases ha : (!E.isApplication u) = true
    · rw [ite_eq_left ha] at h
      cases h
      cases hl
    rw [ite_eq_right ha] at h
    dsimp only at h
    split at h
    · cases h
      cases hl
    obtain ⟨a, ha, h⟩ := bind_ok h
    obtain ⟨b, hb, h⟩ := bind_ok h
    cases pure_ok h
    rw [List.mem_singleton.1 hl]
    refine eq_holds ?_
    rw [Affine.eval_var, Affine.eval_var, B.key_val hJ ha, B.key_val hJ hb]
    have same : Der.Step.val J.val ∘ Der.Step.mapSub (Affine.bind (E.operandOrigin E.originDefs)) =
        Der.Step.val J.val := by
      funext s
      cases s with
      | sel => rfl
      | sub e =>
        simp only [Function.comp_apply, Der.Step.mapSub, Der.Step.val, Affine.eval_bind, B.operandOrigin_val hJ]
    simp only [keyVal, List.map_map, same]
  | _ => unfold applicationTr at h; cases h; cases hl

/-- What a problem states of the parts versions left as they were holds. -/
theorem Base.left_facts (B : Base E v entry now hist) {f : RelFrame σ.toRelSetting} {J : Interp}
    (hJ : Below E f v (evalAll σ v E.st) J) : ∀ l ∈ E.leftFacts, l.holds J := by
  intro l hl
  unfold Env.leftFacts at hl
  obtain ⟨k, _, hl⟩ := List.mem_flatMap.1 hl
  rcases List.mem_append.1 hl with hl | hl
  · obtain ⟨ls, ho, hl⟩ := orNone_mem hl
    exact B.left_holds hJ (B.originDefs_pass hJ) ho l hl
  · obtain ⟨ls, ho, hl⟩ := orNone_mem hl
    exact B.application_holds hJ ho l hl

/-- The facts of a problem hold. -/
theorem Base.problem_facts (B : Base E v entry now hist) {J : Interp}
    (hJ : Below E (frameOf σ E.st (evalAll σ v E.st) entry now hist) v (evalAll σ v E.st) J) {facts : List Fact}
    (hfacts : FactsTrue E v entry now hist facts) {more : List Lit} (hmore : ∀ l ∈ more, l.holds J)
    {rs : List (Der.Atom × Int × Int)} : ∀ g ∈ E.facts rs facts more, (∀ c ∈ g.1, Lit.holds J c) → Lit.holds J g.2 := by
  intro g hg hc
  unfold Env.facts at hg
  rcases List.mem_append.1 (Der.Elaborate.mem_dedup hg) with h | h
  · rcases List.mem_append.1 h with h | h
    case inr => exact B.link_holds hJ (fun _ => reached_mem) g h hc
    rcases List.mem_append.1 h with h | h
    · obtain ⟨p, hp, h⟩ := List.mem_flatMap.1 h
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 h
      obtain ⟨c, ls⟩ := p
      rcases List.mem_append.1 hp with hp | hp
      case inr =>
        obtain ⟨e, _, ho⟩ := List.mem_filterMap.1 hp
        exact B.joined_holds hJ (ok_of_toOption ho) hc l hl
      rcases List.mem_append.1 hp with hp | hp
      · rcases List.mem_append.1 hp with hp | hp
        · obtain ⟨fact, hf, ho⟩ := List.mem_filterMap.1 hp
          obtain ⟨ls', ho, hs⟩ := saidTr_ok (ok_of_toOption ho)
          exact B.fact_holds hJ (hfacts fact hf) ho hc l (hs l hl)
        · obtain ⟨fact, hf, ho⟩ := List.mem_filterMap.1 hp
          exact B.present_holds hJ hf (ok_of_toOption ho) hc l hl
      · obtain ⟨fact, hf, ho⟩ := List.mem_filterMap.1 hp
        exact B.copied_holds hJ hf (ok_of_toOption ho) hc l hl
    · obtain ⟨n, hn, h⟩ := List.mem_flatMap.1 h
      obtain ⟨fs, ho, h⟩ := orNone_mem h
      exact B.ex_facts hJ (reached_mem hn) ho g h hc
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 h
    rcases List.mem_append.1 (List.mem_filter.1 hl).1 with hl | hl
    · rcases List.mem_append.1 hl with hl | hl
      · rcases List.mem_append.1 hl with hl | hl
        · exact hmore l hl
        · obtain ⟨ls, ho, hl⟩ := orNone_mem hl
          exact B.typed_facts hJ ho l hl
      · exact B.left_facts hJ l hl
    · obtain ⟨n, hn, hl⟩ := List.mem_flatMap.1 hl
      rcases List.mem_append.1 hl with hl | hl
      · obtain ⟨ls, ho, hl⟩ := orNone_mem hl
        exact B.node_facts hJ (reached_mem hn) ho l hl
      · obtain ⟨ls, ho, hl⟩ := orNone_mem hl
        exact B.row_facts hJ (reached_mem hn) ho l hl

/-- What the types of the parts a clause reads state holds. -/
theorem Base.part_lits (B : Base E v entry now hist) {J : Interp}
    (hJ : Below E (frameOf σ E.st (evalAll σ v E.st) entry now hist) v (evalAll σ v E.st) J) {s : Stated} :
    ∀ l ∈ E.partLits s, l.holds J := by
  intro l hl
  unfold Env.partLits at hl
  rcases List.mem_append.1 hl with hl | hl
  · obtain ⟨r, _, hl⟩ := List.mem_flatMap.1 hl
    exact comparedLits_hold B.laws (B.reading hJ (c := []) rfl true).toReading r l hl
  obtain ⟨t, _, hl⟩ := List.mem_flatMap.1 hl
  split at hl
  · next r ho => exact (termTr_den B.laws (B.reading hJ (c := []) rfl true).toReading t r ho).2 l hl
  · cases hl

/-- What the types state with no condition holds. -/
theorem Base.type_lits (B : Base E v entry now hist) {J : Interp}
    (hJ : Below E (frameOf σ E.st (evalAll σ v E.st) entry now hist) v (evalAll σ v E.st) J) {facts : List Fact}
    (hfacts : FactsTrue E v entry now hist facts) {more : List Lit} (hmore : ∀ l ∈ more, l.holds J)
    {asked : Stated} : ∀ l ∈ E.typeLits facts asked more, l.holds J := by
  intro l hl
  unfold Env.typeLits at hl
  rcases List.mem_append.1 hl with hl | hl
  · rcases List.mem_append.1 hl with hl | hl
    · rcases List.mem_append.1 hl with hl | hl
      · rcases List.mem_append.1 hl with hl | hl
        · obtain ⟨fact, hf, hl⟩ := List.mem_flatMap.1 hl
          obtain ⟨ls, ho, hl⟩ := typeSaid_mem hl
          exact B.fact_holds hJ (hfacts fact hf) ho (fun _ hc => by cases hc) l hl
        · obtain ⟨ls, ho, hl⟩ := orNone_mem hl
          exact B.typed_facts hJ ho l hl
      · obtain ⟨s, _, hl⟩ := List.mem_flatMap.1 hl
        exact B.part_lits hJ l hl
    · obtain ⟨n, _, hl⟩ := List.mem_flatMap.1 hl
      exact comparedLits_hold B.laws (B.reading hJ (c := []) rfl true).toReading _ l hl
  · split at hl
    · exact hmore l (List.mem_filter.1 hl).1
    · cases hl

theorem anyVariant_range {J : Interp} {a : Der.Atom} : ∀ n : Nat, (anyVariant a n).holds J →
    0 ≤ J.val a ∧ J.val a ≤ (n : Int)
  | 0, h => by
    simp only [anyVariant, Der.variantLit, ↓reduceIte, Lit.holds, Der.Affine.sub_def, Der.Affine.eval_sub,
      Der.Affine.eval_var, Der.Affine.eval_ofConst] at h
    omega
  | n + 1, h => by
    rcases (show (anyVariant a n).holds J ∨ (Der.variantLit a (n + 1) true).holds J from h) with h | h
    · have h1 := anyVariant_range n h
      omega
    · simp only [Der.variantLit, ↓reduceIte, Lit.holds, Der.Affine.sub_def, Der.Affine.eval_sub,
        Der.Affine.eval_var, Der.Affine.eval_ofConst] at h
      omega

theorem leastOf_mem {ls : List Lit} {a : Der.Atom} {k : Int} (h : leastOf ls a = some k) :
    Lit.le (Affine.ofConst k - Affine.var a) ∈ ls :=
  of_decide_eq_true (List.find?_some (p := fun k => decide (Lit.le (Affine.ofConst k - Affine.var a) ∈ ls)) h)

theorem greatestOf_mem {ls : List Lit} {a : Der.Atom} {k : Int} (h : greatestOf ls a = some k) :
    Lit.le (Affine.var a - Affine.ofConst k) ∈ ls :=
  of_decide_eq_true (List.find?_some (p := fun k => decide (Lit.le (Affine.var a - Affine.ofConst k) ∈ ls)) h)

theorem variantsOf_mem {ls : List Lit} {a : Der.Atom} {n : Nat} (h : variantsOf ls a = some n) :
    anyVariant a n ∈ ls :=
  of_decide_eq_true (List.find?_some (p := fun n => decide (anyVariant a n ∈ ls)) h)

/-- An atom lies in the range that literals which hold give it. -/
theorem rangeOf_holds {J : Interp} {ls : List Lit} (hls : ∀ l ∈ ls, l.holds J) {a : Der.Atom} {r : Int × Int}
    (h : rangeOf ls a = some r) : r.1 ≤ J.val a ∧ J.val a ≤ r.2 := by
  have tag : (variantsOf ls a).map (fun n => ((0 : Int), Int.ofNat n)) = some r →
      r.1 ≤ J.val a ∧ J.val a ≤ r.2 := by
    intro h
    cases hv : variantsOf ls a with
    | none => rw [hv] at h; cases h
    | some n =>
      rw [hv] at h
      cases h
      exact anyVariant_range n (hls _ (variantsOf_mem hv))
  unfold rangeOf at h
  cases h1 : leastOf ls a with
  | none => rw [h1] at h; exact tag h
  | some lo =>
    cases h2 : greatestOf ls a with
    | none => rw [h1, h2] at h; exact tag h
    | some hi =>
      rw [h1, h2] at h
      cases h
      have h5 := hls _ (leastOf_mem h1)
      have h6 := hls _ (greatestOf_mem h2)
      simp only [Lit.holds, Der.Affine.sub_def, Der.Affine.eval_sub, Der.Affine.eval_var,
        Der.Affine.eval_ofConst] at h5 h6
      show lo ≤ J.val a ∧ J.val a ≤ hi
      omega

/-- Each atom of the problem lies in its range. -/
theorem Base.range_holds (B : Base E v entry now hist) {J : Interp}
    (hJ : Below E (frameOf σ E.st (evalAll σ v E.st) entry now hist) v (evalAll σ v E.st) J) {ls : List Lit}
    (hls : ∀ l ∈ ls, l.holds J) : ∀ r ∈ E.ranges ls, r.2.1 ≤ J.val r.1 ∧ J.val r.1 ≤ r.2.2 := by
  intro r hr
  unfold Env.ranges at hr
  obtain ⟨⟨k, i⟩, hm, h⟩ := List.mem_filterMap.1 hr
  cases k with
  | holds l =>
    cases h
    have h1 := B.key_at hJ (List.mk_mem_zipIdx_iff_getElem?.1 hm)
    simp only [keyVal] at h1
    show 0 ≤ J.val i ∧ J.val i ≤ 1
    rw [h1]
    split <;> decide
  | read n p =>
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 h
    exact rangeOf_holds (fun l hl => hls l (List.mem_filter.1 hl).1) hq
  | _ => cases h

/-- The values of a state at an arrival make the problem's state true. -/
theorem Base.model (B : Base E v entry now hist) {J : Interp}
    (hJ : Below E (frameOf σ E.st (evalAll σ v E.st) entry now hist) v (evalAll σ v E.st) J) {facts : List Fact}
    (hfacts : FactsTrue E v entry now hist facts) {held : List Stated}
    (hheld : ∀ s ∈ held, StatedOwed σ.toRelSetting (frameOf σ E.st (evalAll σ v E.st) entry now hist) s)
    {more : List Lit} (hmore : ∀ l ∈ more, l.holds J) {asked : Stated}
    {g : Goal} (hw : (E.problem facts held asked g more).WellFormed) : Der.Model (E.problem facts held asked g more) J where
  facts := B.problem_facts hJ hfacts hmore
  bounds := by
    intro l hl
    obtain ⟨fact, hf, hl⟩ := List.mem_flatMap.1 (Der.Elaborate.mem_dedup
      (show l ∈ Der.dedup (facts.flatMap E.joinBound) from hl))
    obtain ⟨ls, ho, hl⟩ := joinBound_mem hl
    exact B.fact_holds hJ (hfacts fact hf) ho (fun _ hc => by cases hc) l hl
  ranges := B.range_holds hJ (B.type_lits hJ hfacts hmore)
  schemas := by
    intro s hs
    have hnd := hw.2.1 s (List.mem_append_left _ hs)
    rcases List.mem_append.1 (show s ∈ (((facts.filterMap fun f => (schemaTr E f E.defs).toOption) ++
        held.filterMap fun s => (heldTr E s).toOption).map (originSchema E.defs)) ++ leftSchemas E.defs _ from hs)
      with hs | hs
    case inr => exact leftSchemas_hold hJ (fun _ hJ => B.defs_pass hJ) hs hnd
    obtain ⟨s, hm, rfl⟩ := List.mem_map.1
      (show s ∈ ((facts.filterMap fun f => (schemaTr E f E.defs).toOption) ++
        held.filterMap fun s => (heldTr E s).toOption).map (originSchema E.defs) from hs)
    rw [originSchema_atoms] at hnd
    refine (originSchema_holds hJ (fun _ hJ => B.defs_pass hJ) s).2 ?_
    rcases List.mem_append.1 hm with hs | hs
    · obtain ⟨fact, hf, ho⟩ := List.mem_filterMap.1 hs
      exact B.schema_holds hJ (hfacts fact hf) (ok_of_toOption ho) hnd
    · obtain ⟨c, hc, ho⟩ := List.mem_filterMap.1 hs
      cases c with
      | rel r => cases ho
      | range c => exact B.held_holds hJ (hheld _ hc) (ok_of_toOption ho) hnd
  reads := by
    intro r hr
    obtain ⟨⟨k, i⟩, hm, h⟩ := List.mem_filterMap.1
      (show r ∈ E.keys.zipIdx.filterMap (fun (k, i) => match k with
        | .read v p => some (⟨i, v, p⟩ : Der.Read)
        | _ => none) from hr)
    have hk := List.mk_mem_zipIdx_iff_getElem?.1 hm
    cases k with
    | read n p =>
      cases h
      rw [hJ.mem]
      exact B.key_at hJ hk
    | _ => cases h
  vers := by
    intro d hd
    obtain ⟨n, hn, h⟩ := List.mem_flatMap.1
      (show d ∈ E.reached.flatMap (fun n => orNone (verTr E n)) from hd)
    obtain ⟨ds, ho, h⟩ := orNone_mem h
    refine B.vers_hold hJ (fun jn hj => ?_) (reached_mem hn) ho d h
    obtain ⟨⟨k, i⟩, _, h1⟩ := List.mem_filterMap.1
      (show jn ∈ E.keys.zipIdx.filterMap (fun (k, i) =>
        ((joinTr E (namedUnder (E.facts (E.ranges (E.typeLits facts asked more)) facts more)
          (((facts.filterMap fun f => (schemaTr E f E.defs).toOption) ++
            held.filterMap fun s => (heldTr E s).toOption).map (originSchema E.defs)))
          (E.facts (E.ranges (E.typeLits facts asked more)) facts more) i k).toOption).join) from hj)
    exact joinTr_id (ok_of_join h1)
  truths := by
    intro t ht
    obtain ⟨n, _, h⟩ := List.mem_flatMap.1
      (show t ∈ E.reached.flatMap (fun n => distinctTruths (orNone (truthTr E n))) from ht)
    unfold distinctTruths at h
    obtain ⟨pair, hp, rfl⟩ := List.mem_map.mp h
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hp)
    obtain ⟨ts, ho, h⟩ := orNone_mem hu
    exact B.truth_holds hJ ho u h
  joins := by
    intro jn hj
    obtain ⟨⟨k, i⟩, hm, h1⟩ := List.mem_filterMap.1
      (show jn ∈ E.keys.zipIdx.filterMap (fun (k, i) =>
        ((joinTr E (namedUnder (E.facts (E.ranges (E.typeLits facts asked more)) facts more)
          (((facts.filterMap fun f => (schemaTr E f E.defs).toOption) ++
            held.filterMap fun s => (heldTr E s).toOption).map (originSchema E.defs)))
          (E.facts (E.ranges (E.typeLits facts asked more)) facts more) i k).toOption).join) from hj)
    exact B.join_holds hJ (B.problem_facts hJ hfacts hmore) (List.mk_mem_zipIdx_iff_getElem?.1 hm) (ok_of_join h1)
  domains := by
    intro k g zs b h hb
    have h : (E.doms.map fun d zs => some (d.holds zs))[k]? = some g := h
    rw [List.getElem?_map] at h
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 h
    cases hb
    rw [hJ.dom]
    show E.domHolds k zs = d.holds zs
    unfold Env.domHolds
    rw [hd]

/-! ## The goal -/

theorem StatedOwed.holds {τ : RelSetting} {f : RelFrame τ} {s : Stated} (h : StatedOwed τ f s) : Holds τ f s := by
  cases s with
  | rel r => exact h
  | range c => exact ReadMapProof.Owed.holds h

/-- The facts a goal brings hold. -/
theorem Base.goal_more (B : Base E v entry now hist) {J : Interp}
    (hJ : Below E (frameOf σ E.st (evalAll σ v E.st) entry now hist) v (evalAll σ v E.st) J) {goal : Stated} {g : Goal}
    {more : List Lit} {shown : Bool} (h : goalTr E shown goal = .ok (g, more)) : ∀ l ∈ more, l.holds J := by
  cases goal with
  | rel r =>
    unfold goalTr at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    obtain ⟨ds, _, h⟩ := bind_ok h
    obtain ⟨ms, hms, h⟩ := bind_ok h
    cases pure_ok h
    intro l hl
    rcases List.mem_append.1 hl with hl | hl
    · exact (relTr_den B.laws (B.reading hJ (c := []) rfl true) r x hx).facts l hl
    · exact B.measure_facts hJ hms l hl
  | range c =>
    unfold goalTr at h
    obtain ⟨s, _, h⟩ := bind_ok h
    obtain ⟨ms, hms, h⟩ := bind_ok h
    split at h
    · cases pure_ok h
      exact B.measure_facts hJ hms
    · cases h

/-- That each range of a clause has a value, under the ranges before it. -/
def RangesValued (τ : RelSetting) (f : RelFrame τ) : Stated → Prop
  | .rel _ => True
  | .range c => ReadMapProof.eachTuple τ (fun _ => True) f c.binders

/-- A clause holds where its goal does. -/
theorem Base.goal_holds (B : Base E v entry now hist) {J : Interp}
    (hJ : Below E (frameOf σ E.st (evalAll σ v E.st) entry now hist) v (evalAll σ v E.st) J) {goal : Stated} {g : Goal}
    {more : List Lit} {shown : Bool} (h : goalTr E shown goal = .ok (g, more))
    (hends : shown = true → RangesValued σ.toRelSetting (frameOf σ E.st (evalAll σ v E.st) entry now hist) goal)
    (hnd : ∀ s, g = .clause s → (s.vars.map (·.atom) ++ s.reads.map (·.atom)).Nodup) (hg : g.holds J) :
    StatedOwed σ.toRelSetting (frameOf σ E.st (evalAll σ v E.st) entry now hist) goal := by
  cases goal with
  | rel r =>
    unfold goalTr at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    obtain ⟨ds, hds, h⟩ := bind_ok h
    obtain ⟨ms, _, h⟩ := bind_ok h
    cases pure_ok h
    have D := relTr_den B.laws (B.reading hJ (c := []) rfl true) r x hx
    have h1 := holds_and.1 (show (Der.bandAll (ds ++ [x.lit])).holds J from hg)
    have hn : x.need = some ds := by
      unfold needOf at hds
      split at hds
      · next hn => cases hds; exact hn
      · cases hds
    obtain ⟨b, hb⟩ := D.need rfl ds hn fun d hd => h1 d (List.mem_append_left _ hd)
    have h2 := (D.truth (.inr ⟨ds, hn, fun d hd => h1 d (List.mem_append_left _ hd)⟩) b hb).1.1 (h1 x.lit (List.mem_append_right _ (List.mem_singleton.2 rfl)))
    show evalRel _ _ r = some true
    rw [hb, h2]
  | range c =>
    unfold goalTr at h
    obtain ⟨s, hs, h⟩ := bind_ok h
    obtain ⟨ms, _, h⟩ := bind_ok h
    split at h
    · next hord =>
      cases pure_ok h
      exact B.clause_holds hJ hs hends hord (hnd s rfl) hg
    · cases h

end Model

/-- What a problem that is proved asks holds at every arrival the state
describes at which the premises hold. -/
theorem problem_sound (laws : StateLaws σ) {st : State σ} {typed made : List String} {ps : List Stated}
    {goal : Stated} {held : List Stated} {shown : Bool} {p : Problem}
    (hp : problemOf st typed ps shown goal held made = some p)
    (h : proves p = true) {v : SValuation} {entry now : Store}
    {hist : σ.History} (hw : st.WellFormed = true) (hch : v.choosesIn st) (hf : FactsHold σ st v entry now hist)
    (hc : ConstantsInStore σ.toRelSetting (frameOf σ st (evalAll σ v st) entry now hist))
    (ht : ∀ x ∈ typed, ∀ n, st.node? x = some n → (∃ sv, n.kind = .val sv) →
      ∃ w, contentValue (evalAll σ v st) x = some w ∧ σ.typed w n.ty = true)
    (hmade : ∀ x ∈ made, ∃ w, contentValue (evalAll σ v st) x = some w)
    (hps : ∀ p ∈ ps, Holds σ.toRelSetting (frameOf σ st (evalAll σ v st) entry now hist) p)
    (hheld : ∀ s ∈ held, StatedOwed σ.toRelSetting (frameOf σ st (evalAll σ v st) entry now hist) s)
    (hends : shown = true → RangesValued σ.toRelSetting (frameOf σ st (evalAll σ v st) entry now hist) goal) :
    StatedOwed σ.toRelSetting (frameOf σ st (evalAll σ v st) entry now hist) goal := by
  unfold proves at h
  rw [Bool.and_eq_true] at h
  have hwf := of_decide_eq_true h.1
  have hd := Der.proved_of_provedBy h.2
  unfold problemOf at hp
  dsimp only at hp
  obtain ⟨h1, h2, h3⟩ := envOf_same st typed made (st.facts ++ (ps ++ held.filter Stated.isRel).map premise) held shown goal
  generalize envOf st typed made (st.facts ++ (ps ++ held.filter Stated.isRel).map premise) held shown goal = E at hp h1 h2 h3
  dsimp only at h1 h2 h3
  subst h1
  subst h2
  subst h3
  split at hp
  · next g more hgoal =>
    split at hp
    · next hs =>
      cases hp
      have B : Base E v entry now hist := ⟨laws, hw, hs, hch, hf, hc, ht, hmade⟩
      have hJ := below_interp E (frameOf σ E.st (evalAll σ v E.st) entry now hist) v (evalAll σ v E.st)
      have hfacts : FactsTrue E v entry now hist (E.st.facts ++ (ps ++ held.filter Stated.isRel).map premise) := by
        intro fact hm hcond hsel
        rcases List.mem_append.1 hm with hm | hm
        · exact (hf fact hm hcond).1 hsel
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hm
          rcases List.mem_append.1 hq with hq | hq
          · exact hps q hq
          · exact (hheld q (List.mem_filter.1 hq).1).holds
      have M := B.model hJ hfacts hheld (B.goal_more hJ hgoal) hwf
      have hg : (originGoal E.defs g).holds (E.interp (frameOf σ E.st (evalAll σ v E.st) entry now hist) v (evalAll σ v E.st)) :=
        (derOutcomesHold Der.Strategy.canon _ hwf).1 hd _ M
      refine B.goal_holds hJ hgoal hends (fun s hs' => ?_) ?_
      · subst hs'
        rw [← originSchema_atoms E.defs s]
        exact hwf.2.1 _ (List.mem_append_right _ (List.mem_singleton.2 rfl))
      · cases g with
        | rel l => exact hg
        | clause s => exact (originSchema_holds hJ (fun _ hJ => B.defs_pass hJ) s).1 hg
    · cases hp
  · cases hp

theorem proved_of {o : Option Problem} (h : o.any proves = true) : ∃ p, o = some p ∧ proves p = true := by
  cases o with
  | none => cases h
  | some p => exact ⟨p, rfl, h⟩

/-- A term that compares with itself is an integer. -/
theorem int_of_le {τ : RelSetting} {g : RelFrame τ} {a : Term} (h : evalRel τ g (.cmp .le a a) = some true) :
    ∃ z, evalInt τ g a = some z := by
  unfold evalInt
  simp only [evalRel] at h
  cases ha : evalVal τ g a with
  | none => rw [ha] at h; cases h
  | some x =>
    cases x with
    | int z => exact ⟨z, rfl⟩
    | other w => rw [ha] at h; cases h

theorem each_snoc {τ : RelSetting} {b : Binder} : ∀ (bs : List Binder) (f : RelFrame τ),
    ReadMapProof.eachTuple τ (fun g => (∃ z, evalInt τ g b.lo = some z) ∧ ∃ z, evalInt τ g b.hi = some z) f bs →
      ReadMapProof.eachTuple τ (fun _ => True) f (bs ++ [b])
  | [], _, ⟨⟨z0, h0⟩, ⟨z1, h1⟩⟩ => ⟨z0, z1, h0, h1, fun _ _ _ => trivial⟩
  | _ :: bs, _, ⟨lo, hi, h1, h2, h3⟩ => ⟨lo, hi, h1, h2, fun z h4 h5 => each_snoc bs _ (h3 z h4 h5)⟩

/-- The ranges of a clause have values where each has one under those before
it. -/
theorem ranges_valued {τ : RelSetting} {f : RelFrame τ} {c : RangeClause}
    (h : ∀ k, k < c.binders.length → ReadMapProof.eachTuple τ (fun _ => True) f (c.binders.take k) →
      StatedOwed τ f (rangeOwed c k)) :
    ∀ k, k ≤ c.binders.length → ReadMapProof.eachTuple τ (fun _ => True) f (c.binders.take k)
  | 0, _ => by
    rw [List.take_zero]
    trivial
  | k + 1, hk => by
    have hb := List.getElem?_eq_getElem hk
    have h1 := h k hk (ranges_valued h k (Nat.le_of_succ_le hk))
    have h2 : ReadMapProof.Owed τ f
        { name := "", binders := c.binders.take k, guards := [],
          concl := match c.binders[k]? with
            | some b => [.cmp .le b.lo b.lo, .cmp .le b.hi b.hi]
            | none => [] } := h1
    rw [hb] at h2
    rw [List.take_add_one, hb]
    refine each_snoc _ _ (ReadMapProof.eachTuple_mono (fun g hg => ?_) _ _ h2)
    exact ⟨int_of_le (hg _ List.mem_cons_self fun x hx => by cases hx),
      int_of_le (hg _ (List.mem_cons_of_mem _ List.mem_cons_self) fun x hx => by cases hx)⟩

/-- A clause derived over a state's values, from premises over them, holds at
every arrival the state describes at which the premises hold. -/
theorem derivesValues_sound (laws : StateLaws σ) {st : State σ} {typed made : List String} {ps : List Stated}
    {goal : Stated} {held : List Stated} (h : derivesValues st typed ps goal held made = true) {v : SValuation}
    {entry now : Store}
    {hist : σ.History} (hw : st.WellFormed = true) (hch : v.choosesIn st) (hf : FactsHold σ st v entry now hist)
    (hc : ConstantsInStore σ.toRelSetting (frameOf σ st (evalAll σ v st) entry now hist))
    (ht : ∀ x ∈ typed, ∀ n, st.node? x = some n → (∃ sv, n.kind = .val sv) →
      ∃ w, contentValue (evalAll σ v st) x = some w ∧ σ.typed w n.ty = true)
    (hmade : ∀ x ∈ made, ∃ w, contentValue (evalAll σ v st) x = some w)
    (hps : ∀ p ∈ ps, Holds σ.toRelSetting (frameOf σ st (evalAll σ v st) entry now hist) p)
    (hheld : ∀ s ∈ held, StatedOwed σ.toRelSetting (frameOf σ st (evalAll σ v st) entry now hist) s) :
    StatedOwed σ.toRelSetting (frameOf σ st (evalAll σ v st) entry now hist) goal := by
  unfold derivesValues at h
  cases hp : problemOf st typed ps false goal held made with
  | some p =>
    rw [hp] at h
    exact problem_sound laws hp h hw hch hf hc ht hmade hps hheld fun hs => by cases hs
  | none =>
    rw [hp] at h
    cases goal with
    | rel r => cases h
    | range c =>
      dsimp only at h
      rw [Bool.and_eq_true] at h
      obtain ⟨p, hq, hpr⟩ := proved_of h.2
      refine problem_sound laws hq hpr hw hch hf hc ht hmade hps hheld fun _ => ?_
      have h1 := ranges_valued (c := c) (f := frameOf σ st (evalAll σ v st) entry now hist) (fun k hk hr => by
        obtain ⟨p', hq', hpr'⟩ := proved_of (List.all_eq_true.1 h.1 k (List.mem_range.2 hk))
        exact problem_sound laws hq' hpr' hw hch hf hc ht hmade hps hheld fun _ => hr) c.binders.length (Nat.le_refl _)
      rw [List.take_length] at h1
      exact h1

end Kernel.ObligationProblem
