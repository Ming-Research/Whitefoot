module

public import Whitefoot.StateProof.Writes.Observations
public import Whitefoot.ObligationProblem.TermProof

/-! # Parents of ordinary observations [STATE-5]

Track the path from the root, including support words and failed lookups.
Beyond a vacancy there can be no further sparse parent.
-/

@[expose] public section

namespace Kernel.StateProof.OrdinaryParents

open Writes

variable {σ : StateSetting}

theorem vacant {w : Owned} {p q : Path} (clear : w.unmapped p = true)
    (empty : w.at? p = none) (pre : p <+: q) : w.unmapped q = true := by
  obtain ⟨tail, rfl⟩ := pre
  refine unmapped_iff.2 fun x r eq _ m held => ?_
  rcases List.append_eq_append_iff.1 eq with ⟨s, rfl, _⟩ | ⟨s, rfl, _⟩
  · rw [rel_at?_append, empty] at held
    cases held
  · cases s with
    | nil => rw [List.append_nil, held] at empty; cases empty
    | cons i s => exact unmapped_iff.1 clear x (i :: s) rfl (List.cons_ne_nil _ _) m held

theorem whole (laws : StateLaws σ) (idx : String → Option Int) (w : Owned)
    (o : ObservationPath) (base : Path) (ty : σ.Ty) (a : Owned)
    (above : w.unmapped base = true) (here : w.at? base = some a) (typed : σ.typed a ty = true) :
    ∀ x ∈ observePath σ idx o base ty (some a) false, w.unmapped x.path = true := by
  induction o generalizing base ty a with
  | nil =>
    intro x hx
    rw [observe_nil, List.mem_singleton] at hx
    subst x
    exact above
  | cons step rest ih =>
    have words : ∀ q, ∀ x ∈ layoutWords σ false base ty (some a) q, w.unmapped x.path = true := by
      intro q x hx
      rw [layoutWords_list] at hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      exact clear_join above here (layout_clear laws typed hp)
    have under : ∀ (p : Path) (el : σ.Ty), a.unmapped p = true →
        (∀ c, a.at? p = some c → σ.typed c el = true) →
        ∀ x ∈ observePath σ idx rest (base ++ p) el (a.at? p) false, w.unmapped x.path = true := by
      intro p el clear child x hx
      have nextClear := clear_join above here clear
      have atNext : w.at? (base ++ p) = a.at? p := by rw [rel_at?_append, here, Option.bind_some]
      cases hc : a.at? p with
      | none => exact vacant nextClear (atNext.trans hc) (observe_prefix idx rest _ _ _ x hx)
      | some c =>
        rw [hc] at hx
        exact ih _ _ c nextClear (atNext.trans hc) (child c hc) x hx
    have part : ∀ (s : ObservationStep) (p : Path) (el : σ.Ty), s.part σ a ty = some (p, el) →
        ∀ x ∈ observePath σ idx rest (base ++ p) el (a.at? p) false, w.unmapped x.path = true :=
      fun _ p el hp => under p el (step_clear laws typed hp)
        (fun _ hc => ObligationProblem.part_typed laws typed hp hc)
    have index : ∀ z, ∀ x ∈ observePath σ idx (.index z :: rest) base ty (some a) false,
        w.unmapped x.path = true := by
      intro z x hx
      cases he : σ.element ty with
      | none =>
        rw [step_index_none idx z rest base ty _ _ he, List.mem_singleton] at hx
        subst x
        exact above
      | some el =>
        rw [observe_index idx z rest base ty el a he] at hx
        rcases List.mem_append.1 hx with hx | hx
        · exact words (.slot z) x hx
        cases hs : σ.slot ty a z with
        | none =>
          rw [hs] at hx
          obtain rfl := List.mem_singleton.1 hx
          exact above
        | some k =>
          rw [hs] at hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact above
          exact part (.index z) (σ.toRelSetting.slotPath ty k) el
            (by simp only [ObservationStep.part, he, hs]) x hx
    intro x hx
    cases step with
    | missing =>
      rw [observePath, List.mem_singleton] at hx
      subst x
      exact above
    | field f =>
      cases hf : σ.field ty f with
      | none =>
        rw [step_field_none idx f rest base ty _ _ hf, List.mem_singleton] at hx
        subst x
        exact above
      | some e =>
        obtain ⟨k, el⟩ := e
        rw [step_field idx f rest base ty el k _ _ hf] at hx
        exact part (.field f) [k] el (by simp [ObservationStep.part, hf]) x hx
    | payload v f =>
      rw [step_payload] at hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact above
      split at hx
      · next vs k el hv hf =>
        split at hx
        · next tag =>
          have selected : ObservationStep.part σ a ty (.payload v f) = some ([k], el) := by
            simp only [ObservationStep.part, hv, hf]
            exact ite_eq_left tag
          exact part (.payload v f) [k] el selected x hx
        · exact (List.not_mem_nil hx).elim
      · exact (List.not_mem_nil hx).elim
    | measure m =>
      rw [observe_measure] at hx
      rcases List.mem_append.1 hx with hx | hx
      · exact words (.measure m) x hx
      obtain rfl := List.mem_singleton.1 hx
      change w.unmapped (base ++ (σ.measurePath ty a m).getD []) = true
      cases hm : σ.measurePath ty a m with
      | none => simpa using above
      | some p =>
        exact clear_join above here (layout_clear laws (q := .measure m) (p := p) typed
          (by simp [layoutPaths, hm]))
    | index z => exact index z x hx
    | every =>
      rw [observe_every] at hx
      rcases List.mem_append.1 hx with hx | hx
      · exact words (.measure "len") x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact above
      obtain ⟨j, _, hx⟩ := List.mem_flatMap.1 hx
      exact index _ x hx
    | group g =>
      by_cases hs : ∃ lo hi, g = .interval lo hi
      · obtain ⟨lo, hi, rfl⟩ := hs
        rw [observe_interval] at hx
        cases hk : intervalOffsets idx lo hi with
        | none =>
          rw [hk, offsetsPart, List.mem_singleton] at hx
          subst x
          exact above
        | some ks =>
          rw [hk, offsetsPart] at hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact above
          obtain ⟨j, _, hx⟩ := List.mem_flatMap.1 hx
          exact index _ x hx
      · rw [observe_group idx g rest base ty a (fun lo hi e => hs ⟨lo, hi, e⟩)] at hx
        rcases List.mem_append.1 hx with hx | hx
        · exact words (.group idx g) x hx
        cases hk : σ.rowSlots ty a g idx with
        | none =>
          rw [hk, slotsPart, List.mem_singleton] at hx
          subst x
          exact above
        | some ks =>
          rw [hk, slotsPart] at hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact above
          obtain ⟨k, _, hx⟩ := List.mem_flatMap.1 hx
          cases he : σ.element ty with
          | none =>
            rw [stored_none idx rest base ty _ _ k he, List.mem_singleton] at hx
            subst x
            exact above
          | some el =>
            rw [stored_whole idx rest base ty el a k he] at hx
            rcases List.mem_cons.1 hx with rfl | hx
            · exact above
            exact under _ el ((laws.parts_unmapped ty a typed).2 el k he)
              (fun c hc => laws.slots_typed ty el a c k typed he hc) x hx

theorem projected (laws : StateLaws σ) (idx : String → Option Int) {o : ObservationPath} {ty el : σ.Ty}
    (he : σ.element ty = some el) {b : Owned}
    (elements : ∀ i < b.partCount, ∃ c, b.at? [i] = some c ∧ σ.typed c el = true) (plain : ∀ s, b ≠ .keyed s) :
    ∀ x ∈ observePath σ idx o [] ty (some b) true, b.unmapped x.path = true := by
  have index : ∀ rest, ∀ (z : Int),
      ∀ x ∈ observePath σ idx (.index z :: rest) [] ty (some b) true, b.unmapped x.path = true := by
    intro rest z x hx
    rw [observe_slot idx z rest [] ty el b he] at hx
    by_cases hc : 0 ≤ z ∧ z.toNat < b.partCount
    · rw [ite_eq_left hc] at hx
      dsimp only at hx
      rcases List.mem_cons.1 hx with rfl | hx
      · rfl
      obtain ⟨c, at_, typed⟩ := elements _ hc.2
      rw [at_] at hx
      exact whole laws idx b rest [z.toNat] el c (WindowChanges.unmapped_one plain _) at_ typed x hx
    · rw [ite_eq_right hc] at hx
      obtain rfl := List.mem_singleton.1 hx
      rfl
  have offsets : ∀ rest, ∀ ks : Option (List Nat),
      ∀ x ∈ offsetsPart σ idx rest [] ty b true ks, b.unmapped x.path = true := by
    intro rest ks x hx
    cases ks with
    | none =>
      rw [offsetsPart, List.mem_singleton] at hx
      subst x
      rfl
    | some ks =>
      rcases List.mem_cons.1 hx with rfl | hx
      · rfl
      obtain ⟨j, _, hx⟩ := List.mem_flatMap.1 hx
      exact index rest _ x hx
  obtain ⟨noField, noPayload⟩ := range_steps laws he
  intro x hx
  cases o with
  | nil =>
    rw [observe_elements idx [] ty el b he] at hx
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 hx
    exact WindowChanges.unmapped_one plain k
  | cons s o =>
    cases s with
    | missing =>
      rw [observePath, List.mem_singleton] at hx
      subst x
      rfl
    | field f =>
      rw [step_field_none idx f o [] ty _ _ (noField f)] at hx
      obtain rfl := List.mem_singleton.1 hx
      rfl
    | payload u f =>
      rw [step_payload] at hx
      rcases List.mem_cons.1 hx with rfl | hx
      · rfl
      cases hv : σ.variants ty with
      | none =>
        rw [hv] at hx
        exact (List.not_mem_nil hx).elim
      | some vs =>
        cases hf : σ.payloadField ty u f with
        | none =>
          rw [hv, hf] at hx
          exact (List.not_mem_nil hx).elim
        | some e =>
          obtain ⟨k, t⟩ := e
          rw [hv, hf] at hx
          dsimp only at hx
          split at hx
          · next hc =>
            have no := noPayload b u f vs k t hv hf
            rw [Option.bind_some, no] at hc
            cases hc
          · exact (List.not_mem_nil hx).elim
    | measure m =>
      rw [observe_measure_range] at hx
      obtain rfl := List.mem_singleton.1 hx
      rfl
    | index z => exact index o z x hx
    | every =>
      rw [observe_every_range] at hx
      rcases List.mem_cons.1 hx with rfl | hx
      · rfl
      obtain ⟨j, _, hx⟩ := List.mem_flatMap.1 hx
      exact index o _ x hx
    | group g =>
      by_cases hs : ∃ lo hi, g = .interval lo hi
      · obtain ⟨lo, hi, rfl⟩ := hs
        rw [observe_interval] at hx
        exact offsets o _ x hx
      · have hs : ∀ lo hi, g ≠ .interval lo hi := fun lo hi e => hs ⟨lo, hi, e⟩
        rw [observe_group_range idx g o [] ty _ hs] at hx
        exact offsets o _ x hx

/-- The check is local to the captured value, even for an entry projection. -/
theorem capture (laws : StateLaws σ) {st : State σ} {d : FormalReads}
    {memo : List (String × Option Held)} {entry store : Store} {ty : σ.Ty} {p : Place} {h : Held}
    (typed : captureTyped σ ty d.mode store p h = true) (includeEntry : Bool) :
    ordinaryParents (captureContents store h)
      (observedEach st d memo entry ty (captureContents store h) includeEntry) = true := by
  unfold ordinaryParents
  cases hw : captureContents store h with
  | none => rfl
  | some w =>
    rw [Option.all_some, List.all_eq_true]
    intro parts mem
    obtain ⟨o, _, rfl⟩ := List.mem_map.1 mem
    rw [List.all_eq_true]
    cases h with
    | owned _ => cases typed
    | ref q ks =>
      simp only [captureTyped, Bool.and_eq_true, beq_iff_eq] at typed
      obtain ⟨⟨mode, rfl⟩, value⟩ := typed
      change ownedAt store _ = some w at hw
      rw [hw] at value
      have plain : d.mode.isSome = false := by rw [Option.isNone_iff_eq_none.1 mode]; rfl
      rw [plain]
      exact whole laws _ w o [] ty w rfl (by simp [Owned.at?]) (Bool.and_eq_true_iff.1 value).2
    | range b es ks =>
      change some (projectRange store es) = some w at hw
      cases hw
      simp only [captureTyped, Bool.and_eq_true] at typed
      obtain ⟨⟨⟨⟨mode, _⟩, _⟩, _⟩, elems⟩ := typed
      rw [mode]
      cases he : σ.element ty with
      | none => rw [he] at elems; cases elems
      | some el =>
        rw [he] at elems
        refine projected laws _ he ?_ (by simp [projectRange])
        intro i hi
        simp only [projectRange, Owned.partCount, projectSlots_length] at hi
        have one := List.all_eq_true.1 elems es[i] (List.getElem_mem hi)
        have value := (Bool.and_eq_true_iff.1 one).2
        rw [projectRange_get, List.getElem?_eq_getElem hi, Option.bind_some]
        cases hv : ownedAt store es[i] with
        | none => rw [hv] at value; cases value
        | some c =>
          rw [hv] at value
          exact ⟨c, rfl, (Bool.and_eq_true_iff.1 value).2⟩

/-- Equality at entry suffices after checking the parents of the capture. -/
theorem entry_agreement (laws : StateLaws σ) {st : State σ} {d : FormalReads}
    {memo : List (String × Option Held)} {entry : Store} {ty : σ.Ty} {p : Place} {h : Held}
    {version : Option Owned} (typed : captureTyped σ ty d.mode entry p h = true)
    (eq : version = captureContents entry h) :
    ordinaryAgreement (captureContents entry h) version
      (observedEach st d memo entry ty (captureContents entry h))
      (observedEach st d memo entry ty version) = true := by
  rw [eq]
  have parents := capture laws (st := st) (d := d) (memo := memo) (entry := entry) typed false
  simp only [ordinaryAgreement, decide_true, parents, Bool.and_self]

end Kernel.StateProof.OrdinaryParents
