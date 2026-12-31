module

public import Whitefoot.DescribeProof.ReferencesSelect.Leads
public import Whitefoot.DescribeProof.ReferentVersions.Writes

/-!
# The type of an edited version from its own observations (#2199)

A step writes a parameter's referent only at or below a part a write row of
the parameter observes. Coverage after the write says that this part has its
type, in the store and in the version alike. The steps of the row lead to the
part in the old version, so putting the typed part back keeps the type of the
whole. No typing of the written value at its own place is used, and a run, a
subrange and an element are treated as an ordinary referent is.
-/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof StateProof.Writes StateProof.Growing
open DescribeProof.ReferencesSelect (typeStep_of_part typeStep_ne_nil leads_first)

variable {σ : StateSetting}

/-! ## A terminal part before and after a write -/

/-- The tag of the value at each path of a content. -/
def tagsOf (w : Option Owned) : Path → Option Nat := fun p => (w.bind fun a => a.at? p).bind Owned.tag?

/-- What a content holds at a path has the type `t`, or there is nothing there. -/
def PartTyped (σ : StateSetting) (w : Option Owned) (r : Path) (t : σ.Ty) : Prop :=
  (w.bind fun a => a.at? r).all (fun z => typedHeld σ (.owned z) t) = true

theorem partAt_step {a : Owned} {ty el : σ.Ty} {t : Path} (h : PartAt σ a ty t el) :
    TypeStep σ (tagsOf (some a) []) ty t el := by
  cases h with
  | step h => exact typeStep_of_part h
  | slot he _ _ => exact .slot _ _ he

theorem tags_below (a : Owned) (t : Path) : (fun r => tagsOf (some a) (t ++ r)) = tagsOf (a.at? t) := by
  funext r
  show (a.at? (t ++ r)).bind Owned.tag? = _
  rw [rel_at?_append]
  rfl

theorem partAt_layout (laws : StateLaws σ) {a a' : Owned} {ty el : σ.Ty} {t : Path} (h : PartAt σ a ty t el)
    (K : Keeps σ ty t a a') (q : LayoutQuery) : SameLayout σ ty a a' q :=
  K.layout q ((part_apart laws h).2.1 q)

/-- Steps of the type lead to each content an observation ends at, and an
observation of the content after a write at or below it shows what is there. -/
theorem terminal_shown (laws : StateLaws σ) (i : String → Option Int) : ∀ (o : ObservationPath) (base : Path)
    (ty : σ.Ty) (w : Option Owned), (∀ m, ObservationStep.measure m ∉ o) →
    ∀ x ∈ observePath σ i o base ty w false, x.support = false →
      ∃ r t, x.path = base ++ r ∧ TypeLeads σ (tagsOf w) ty r t ∧
        ∀ s y w', Put (r ++ s) y w w' → (∀ x' ∈ observePath σ i o base ty w' false, x'.typed = true) →
          PartTyped σ w' r t
  | [], base, ty, w, _, x, hx, _ => by
    rw [observe_nil, List.mem_singleton] at hx
    refine ⟨[], ty, by rw [hx]; exact (List.append_nil _).symm, .nil _ _, fun _ _ w' _ all => ?_⟩
    unfold PartTyped
    rw [bind_at_nil]
    exact all { path := base, value := w', typed := w'.all fun x => typedHeld σ (.owned x) ty }
      (by rw [observe_nil]; exact List.mem_cons_self)
  | s :: o, base, ty, w, hm, x, hx, hsup => by
    have ih := fun base ty w => terminal_shown laws i o base ty w fun m h => hm m (List.mem_cons_of_mem _ h)
    have hno : ∀ y : ObservedPart, y.support = true → x = y → False := by
      intro y hy he
      rw [he, hy] at hsup
      cases hsup
    have hbelow : ∀ (a : Owned) (whole : Owned → List ObservedPart) (t : Path) (el : σ.Ty), PartAt σ a ty t el →
        x ∈ observePath σ i o (base ++ t) el (a.at? t) false →
        (∀ a', Keeps σ ty t a a' → ∀ x' ∈ observePath σ i o (base ++ t) el (a'.at? t) false, x' ∈ whole a') →
        ∃ r t', x.path = base ++ r ∧ TypeLeads σ (tagsOf (some a)) ty r t' ∧
          ∀ s y w', Put (r ++ s) y (some a) w' → (∀ a', w' = some a' → ∀ x' ∈ whole a', x'.typed = true) →
            PartTyped σ w' r t' := by
      intro a whole t el hp hin lift
      obtain ⟨r, t', h1, h2, h3⟩ := ih _ _ _ x hin hsup
      have ne := partAt_ne_nil hp
      refine ⟨t ++ r, t', by rw [h1, List.append_assoc], .cons t r el t' (partAt_step hp) ?_, ?_⟩
      · show TypeLeads σ (fun r => tagsOf (some a) (t ++ r)) el r t'
        rw [tags_below]
        exact h2
      · intro s y w' put all
        rw [List.append_assoc] at put
        rcases put with ⟨e, _⟩ | ⟨a0, a', e, rfl, _, set⟩
        · exact absurd (List.append_eq_nil_iff.1 e).1 ne
        cases e
        have part := h3 s y _ (put_child ne set) fun x' hx' =>
          all a' rfl x' (lift a' (keeps_of_setAt laws ty ne set) x' hx')
        unfold PartTyped at part ⊢
        rw [Option.bind_some, rel_at?_append]
        exact part
    have hindex : ∀ (z : Int) (a : Owned) (whole : Owned → List ObservedPart),
        x ∈ observePath σ i (.index z :: o) base ty (some a) false →
        (∀ t el, PartAt σ a ty t el → ∀ a', Keeps σ ty t a a' →
          ∀ x' ∈ observePath σ i (.index z :: o) base ty (some a') false, x' ∈ whole a') →
        ∃ r t', x.path = base ++ r ∧ TypeLeads σ (tagsOf (some a)) ty r t' ∧
          ∀ s y w', Put (r ++ s) y (some a) w' → (∀ a', w' = some a' → ∀ x' ∈ whole a', x'.typed = true) →
            PartTyped σ w' r t' := by
      intro z a whole hy lift
      cases he : σ.element ty with
      | none =>
        rw [step_index_none i z o base ty _ _ he, List.mem_singleton] at hy
        exact (hno _ rfl hy).elim
      | some el =>
        rw [observe_index i z o base ty el a he] at hy
        rcases List.mem_append.1 hy with h | h
        · exact (hno x (layoutWords_marks base ty a (.slot z) x h).2 rfl).elim
        · cases hk : σ.slot ty a z with
          | none =>
            rw [hk] at h
            exact (hno _ rfl (List.mem_singleton.1 h)).elim
          | some k =>
            rw [hk] at h
            rcases List.mem_cons.1 h with h | h
            · exact (hno _ rfl h).elim
            · have hp : PartAt σ a ty (σ.toRelSetting.slotPath ty k) el :=
                .step (s := .index z) (by simp only [ObservationStep.part, he, hk])
              refine hbelow a whole _ el hp h fun a' K x' hx' => lift _ el hp a' K x' ?_
              have same : σ.slot ty a z = σ.slot ty a' z := (partAt_layout laws hp K (.slot z)).2
              rw [observe_index i z o base ty el a' he, ← same, hk]
              exact List.mem_append_right _ (List.mem_cons_of_mem _ hx')
    -- The observation of the new content is the one the write leaves.
    have closed : ∀ (a : Owned),
        (∃ r t', x.path = base ++ r ∧ TypeLeads σ (tagsOf (some a)) ty r t' ∧
          ∀ s' y w', Put (r ++ s') y (some a) w' →
            (∀ a', w' = some a' → ∀ x' ∈ observePath σ i (s :: o) base ty (some a') false, x'.typed = true) →
              PartTyped σ w' r t') →
        ∃ r t', x.path = base ++ r ∧ TypeLeads σ (tagsOf (some a)) ty r t' ∧
          ∀ s' y w', Put (r ++ s') y (some a) w' →
            (∀ x' ∈ observePath σ i (s :: o) base ty w' false, x'.typed = true) → PartTyped σ w' r t' := by
      rintro a ⟨r, t', h1, h2, h3⟩
      refine ⟨r, t', h1, h2, fun s' y w' put all => h3 s' y w' put fun a' e => ?_⟩
      subst e
      exact all
    cases s with
    | missing =>
      rw [observe_missing, List.mem_singleton] at hx
      exact (hno _ rfl hx).elim
    | field f =>
      cases hf : σ.field ty f with
      | none =>
        rw [observePath] at hx
        simp only [hf, List.mem_singleton] at hx
        exact (hno _ rfl hx).elim
      | some e =>
        rw [observe_field i f o base ty e.2 e.1 w hf] at hx
        cases w with
        | none => exact (hno _ rfl (List.mem_singleton.1 hx)).elim
        | some a =>
          refine closed a (hbelow a _ _ e.2
            (.step (s := .field f) (by simp only [ObservationStep.part, hf, Option.map_some])) hx
            fun a' _ x' hx' => ?_)
          rw [observe_field i f o base ty e.2 e.1 (some a') hf]
          exact hx'
    | payload u f =>
      cases hv : σ.variants ty with
      | none =>
        rw [observePath] at hx
        simp only [hv, List.mem_singleton] at hx
        exact (hno _ rfl hx).elim
      | some vs =>
        cases hf : σ.payloadField ty u f with
        | none =>
          rw [observePath] at hx
          simp only [hv, hf, List.mem_singleton] at hx
          exact (hno _ rfl hx).elim
        | some e =>
          rw [observe_payload i u f o base ty e.2 e.1 vs w hv hf] at hx
          rcases List.mem_cons.1 hx with h | h
          · exact (hno _ rfl h).elim
          · split at h
            · next hc =>
              cases w with
              | none => cases hc
              | some a =>
                have hc' : (a.tag?.isSome && indexIn u vs == a.tag?) = true := hc
                refine closed a (hbelow a _ _ e.2 (.step (s := .payload u f) ?_) h fun a' K x' hx' => ?_)
                · simp only [ObservationStep.part, hv, hf]
                  exact ite_eq_left hc'
                · rw [observe_payload i u f o base ty e.2 e.1 vs (some a') hv hf]
                  have hc'' : (((some a').bind Owned.tag?).isSome && indexIn u vs == (some a').bind Owned.tag?) = true := by
                    show (a'.tag?.isSome && indexIn u vs == a'.tag?) = true
                    rw [K.tag]
                    exact hc'
                  rw [ite_eq_left hc'']
                  exact List.mem_cons_of_mem _ hx'
            · cases h
    | index z =>
      cases w with
      | none =>
        rw [observe_index_none, List.mem_singleton] at hx
        exact (hno _ rfl hx).elim
      | some a => exact closed a (hindex z a _ hx fun _ _ _ _ _ _ h => h)
    | measure m => exact absurd List.mem_cons_self (hm m)
    | every =>
      cases w with
      | none =>
        simp only [observePath] at hx
        rcases List.mem_cons.1 (show x ∈ _ :: List.flatMap _ (List.range 0) from hx) with h | h
        · exact (hno _ rfl h).elim
        · cases h
      | some a =>
        rw [observe_every] at hx
        rcases List.mem_append.1 hx with h | h
        · exact (hno x (layoutWords_marks base ty a _ x h).2 rfl).elim
        · rcases List.mem_cons.1 h with h | h
          · exact (hno _ rfl h).elim
          · obtain ⟨j, hjl, hj⟩ := List.mem_flatMap.1 h
            refine closed a (hindex _ a _ hj fun _ _ hp a' K x' hx' => ?_)
            have both : σ.measurePath ty a "len" = σ.measurePath ty a' "len" ∧
                σ.measure ty "len" a = σ.measure ty "len" a' := (partAt_layout laws hp K (.measure "len")).2
            have same := both.2
            rw [observe_every, ← same]
            exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨j, hjl, hx'⟩))
    | group sel picks =>
      cases w with
      | none =>
        rw [observe_group_none, List.mem_singleton] at hx
        exact (hno _ rfl hx).elim
      | some a =>
        by_cases hs : ∃ lo hi, sel = .interval lo hi
        · obtain ⟨lo, hi, rfl⟩ := hs
          rw [observe_interval] at hx
          cases hoff : (intervalOffsets i lo hi).bind (pickRun picks) with
          | none =>
            rw [hoff] at hx
            exact (hno _ rfl (List.mem_singleton.1 hx)).elim
          | some l =>
            rw [hoff] at hx
            rcases List.mem_cons.1 hx with h | h
            · exact (hno _ rfl h).elim
            · obtain ⟨j, hjl, hj⟩ := List.mem_flatMap.1 h
              refine closed a (hindex _ a _ hj fun _ _ _ a' _ x' hx' => ?_)
              rw [observe_interval, hoff]
              exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨j, hjl, hx'⟩)
        · have hs' : ∀ lo hi, sel ≠ .interval lo hi := fun lo hi h => hs ⟨lo, hi, h⟩
          rw [observe_group i sel picks o base ty a hs'] at hx
          rcases List.mem_append.1 hx with h | h
          · exact (hno x (layoutWords_marks base ty a _ x h).2 rfl).elim
          · cases hks : (σ.rowSlots ty a sel i).bind (pickRun picks) with
            | none =>
              rw [hks] at h
              exact (hno _ rfl (List.mem_singleton.1 h)).elim
            | some l =>
              rw [hks] at h
              rcases List.mem_cons.1 h with h | h
              · exact (hno _ rfl h).elim
              · obtain ⟨k, hkl, hk⟩ := List.mem_flatMap.1 h
                cases he : σ.element ty with
                | none =>
                  rw [stored_none i o base ty _ _ _ he, List.mem_singleton] at hk
                  exact (hno _ rfl hk).elim
                | some el =>
                  rw [stored_whole i o base ty el a k he] at hk
                  rcases List.mem_cons.1 hk with h | h
                  · exact (hno _ rfl h).elim
                  · obtain ⟨ks, slots, among⟩ := picked_from hks
                    have hp : PartAt σ a ty (σ.toRelSetting.slotPath ty k) el := .slot he slots (among k hkl)
                    refine closed a (hbelow a _ _ el hp h fun a' K x' hx' => ?_)
                    have same : σ.rowSlots ty a sel i = σ.rowSlots ty a' sel i :=
                      group_slots (partAt_layout laws hp K (.group i sel))
                    rw [observe_group i sel picks o base ty a' hs', ← same, hks]
                    refine List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨k, hkl, ?_⟩))
                    rw [stored_whole i o base ty el a' k he]
                    exact List.mem_cons_of_mem _ hx'

/-- `terminal_shown` for a run, whose first step selects an element. -/
theorem range_shown (laws : StateLaws σ) (i : String → Option Int) {ty e : σ.Ty} (he : σ.element ty = some e)
    (a : Owned) (o : ObservationPath) (hm : ∀ m, ObservationStep.measure m ∉ o) :
    ∀ x ∈ observePath σ i o [] ty (some a) true, x.support = false →
      ∃ n r t, x.path = n :: r ∧ TypeLeads σ (tagsOf (a.at? [n])) e r t ∧
        ∀ s y a', a.setAt (n :: (r ++ s)) y = some a' →
          (∀ x' ∈ observePath σ i o [] ty (some a') true, x'.typed = true) → PartTyped σ (a'.at? [n]) r t := by
  intro x hx hsup
  have hno : ∀ y : ObservedPart, y.support = true → x = y → False := by
    intro y hy he
    rw [he, hy] at hsup
    cases hsup
  have hindex : ∀ (o : ObservationPath) (z : Int) (whole : Owned → List ObservedPart),
      (∀ m, ObservationStep.measure m ∉ o) → x ∈ observePath σ i (.index z :: o) [] ty (some a) true →
      (∀ n a', Slots n a a' → ∀ x' ∈ observePath σ i (.index z :: o) [] ty (some a') true, x' ∈ whole a') →
      ∃ n r t, x.path = n :: r ∧ TypeLeads σ (tagsOf (a.at? [n])) e r t ∧
        ∀ s y a', a.setAt (n :: (r ++ s)) y = some a' →
          (∀ x' ∈ whole a', x'.typed = true) → PartTyped σ (a'.at? [n]) r t := by
    intro o z whole ho hy lift
    rw [observe_slot i z o [] ty e a he] at hy
    by_cases hc : 0 ≤ z ∧ z.toNat < a.partCount
    · rw [ite_eq_left hc] at hy
      rcases List.mem_cons.1 hy with h | h
      · exact (hno _ rfl h).elim
      · obtain ⟨r, t, h1, h2, h3⟩ := terminal_shown laws i o _ _ _ ho x h hsup
        refine ⟨z.toNat, r, t, h1, h2, fun s y a' set all => ?_⟩
        have S := slots_of_setAt set
        refine h3 s y _ (put_child (t := [z.toNat]) (List.cons_ne_nil _ _) set) fun x' hx' =>
          all x' (lift _ a' S x' ?_)
        have hc' : 0 ≤ z ∧ z.toNat < a'.partCount := by rw [S.count]; exact hc
        rw [observe_slot i z o [] ty e a' he, ite_eq_left hc']
        exact List.mem_cons_of_mem _ hx'
    · rw [ite_eq_right hc] at hy
      exact (hno _ rfl (List.mem_singleton.1 hy)).elim
  obtain ⟨hfield, hpay⟩ := range_steps laws he
  cases o with
  | nil =>
    rw [observe_elements i [] ty e a he] at hx
    obtain ⟨n, hnl, hn⟩ := List.mem_map.1 hx
    refine ⟨n, [], e, congrArg ObservedPart.path hn.symm, .nil _ _, fun _ _ a' set all => ?_⟩
    have S := slots_of_setAt set
    unfold PartTyped
    rw [bind_at_nil]
    rw [observe_elements i [] ty e a' he, S.count] at all
    exact all _ (List.mem_map_of_mem hnl)
  | cons s' o =>
    have ho : ∀ m, ObservationStep.measure m ∉ o := fun m h => hm m (List.mem_cons_of_mem _ h)
    have hoff : ∀ (off : Option (List Nat × Option Nat)) (whole : Owned → List ObservedPart), x ∈ offsetsPart σ i o [] ty a true off →
        (∀ n a', Slots n a a' → ∀ x' ∈ offsetsPart σ i o [] ty a' true off, x' ∈ whole a') →
        ∃ n r t, x.path = n :: r ∧ TypeLeads σ (tagsOf (a.at? [n])) e r t ∧
          ∀ s y a', a.setAt (n :: (r ++ s)) y = some a' →
            (∀ x' ∈ whole a', x'.typed = true) → PartTyped σ (a'.at? [n]) r t := by
      intro off whole hy lift
      cases off with
      | none => exact (hno _ rfl (List.mem_singleton.1 hy)).elim
      | some l =>
        rcases List.mem_cons.1 hy with h | h
        · exact (hno _ rfl h).elim
        · obtain ⟨j, hjl, hj⟩ := List.mem_flatMap.1 h
          exact hindex o _ whole ho hj fun n a' S x' hx' =>
            lift n a' S x' (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨j, hjl, hx'⟩))
    cases s' with
    | missing =>
      rw [observe_missing, List.mem_singleton] at hx
      exact (hno _ rfl hx).elim
    | field f =>
      rw [observePath] at hx
      simp only [hfield f, List.mem_singleton] at hx
      exact (hno _ rfl hx).elim
    | payload u f =>
      cases hv : σ.variants ty with
      | none =>
        rw [observePath] at hx
        simp only [hv, List.mem_singleton] at hx
        exact (hno _ rfl hx).elim
      | some vs =>
        cases hf : σ.payloadField ty u f with
        | none =>
          rw [observePath] at hx
          simp only [hv, hf, List.mem_singleton] at hx
          exact (hno _ rfl hx).elim
        | some y =>
          obtain ⟨k, el⟩ := y
          have hp : (((some a).bind Owned.tag?).isSome && indexIn u vs == (some a).bind Owned.tag?) = false :=
            hpay a u f vs k el hv hf
          rw [observePath] at hx
          simp only [hv, hf, hp, Bool.false_eq_true, ite_false, List.mem_singleton] at hx
          exact (hno _ rfl hx).elim
    | measure m => exact absurd List.mem_cons_self (hm m)
    | index z => exact hindex o z _ ho hx fun _ _ _ _ h => h
    | every =>
      rw [observe_every_range] at hx
      rcases List.mem_cons.1 hx with h | h
      · exact (hno _ rfl h).elim
      · obtain ⟨j, hjl, hj⟩ := List.mem_flatMap.1 h
        refine hindex o _ _ ho hj fun _ _ S x' hx' => ?_
        rw [observe_every_range, S.count]
        exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨j, hjl, hx'⟩)
    | group sel picks =>
      by_cases hs : ∃ lo hi, sel = .interval lo hi
      · obtain ⟨lo, hi, rfl⟩ := hs
        rw [observe_interval] at hx
        refine hoff _ _ hx fun _ _ _ x' hx' => ?_
        rw [observe_interval]
        exact hx'
      · have hs' : ∀ lo hi, sel ≠ .interval lo hi := fun lo hi h => hs ⟨lo, hi, h⟩
        rw [observe_group_range i sel picks o [] ty a hs'] at hx
        refine hoff _ _ hx fun _ a' S x' hx' => ?_
        rw [observe_group_range i sel picks o [] ty a' hs', laws.projection_row_slots ty e a' a sel i he S.count]
        exact hx'

/-! ## Putting the shown part back -/

/-- The converse of `setAt_cons`. -/
theorem setAt_join {o c c' z : Owned} {i k : Nat} {ks : Path} {v : Option Owned} (child : o.at? [i] = some c)
    (below : c.setAt (k :: ks) v = some c') (set : o.setAt [i] (some c') = some z) :
    o.setAt (i :: k :: ks) v = some z := by
  cases o
  case agg hp t ps =>
    have inside : ps.get? i = some (some c) := by
      simp only [Owned.at?] at child
      split at child
      next w hw =>
        cases child
        exact hw
      next => cases child
    rw [WinFacts.setAt_single] at set
    simp only [Owned.setAt, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, inside, below]
    exact set
  case keyed m =>
    have inside : m.get i = some c := by
      simp only [Owned.at?] at child
      split at child
      next w hw =>
        cases child
        exact hw
      next => cases child
    simp only [Owned.setAt, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, inside, below]
    exact set
  all_goals simp [Owned.at?] at child

/-- A write below a part is a write of the whole changed part. -/
theorem setAt_whole : ∀ (P : Path) (s : Path) {o z : Owned} {y : Option Owned}, P ≠ [] →
    o.setAt (P ++ s) y = some z → o.setAt P (z.at? P) = some z
  | [], _, _, _, _, ne, _ => absurd rfl ne
  | [i], [], o, z, y, _, set => by
    rw [(setAt_reads [] i o z y set).1]
    exact set
  | [i], k :: ks, o, z, y, _, set => by
    obtain ⟨_, c', _, _, one⟩ := setAt_cons (show o.setAt (i :: k :: ks) y = some z from set)
    rw [(setAt_reads [] i o z _ one).1]
    exact one
  | i :: j :: P, s, o, z, y, _, set => by
    obtain ⟨c, c', child, below, one⟩ := setAt_cons (show o.setAt (i :: j :: (P ++ s)) y = some z from set)
    have ih := setAt_whole (j :: P) s (List.cons_ne_nil _ _) below
    have eq : z.at? (i :: j :: P) = c'.at? (j :: P) := by
      simp only [at_cons z i (j :: P), (setAt_reads [] i o z _ one).1, Option.bind_some]
    rw [eq]
    exact setAt_join child ih one

/-- A content of its type is still of it after a write at or below a part
that steps of the type lead to, where that part then has its type. -/
theorem put_typed (laws : StateLaws σ) {w w' : Option Owned} {ty t : σ.Ty} {r s : Path} {y : Owned}
    (leads : TypeLeads σ (tagsOf w) ty r t) (put : Put (r ++ s) (some y) w w')
    (present : s = [] → r ≠ [] → (w.bind fun a => a.at? r).isSome = true) (part : PartTyped σ w' r t)
    (typed : ∀ a, w = some a → σ.typed a ty = true) : ∀ a, w' = some a → σ.typed a ty = true := by
  intro b eq
  subst eq
  have shown : ∀ z, b.at? r = some z → σ.typed z t = true := by
    intro z at_
    unfold PartTyped at part
    rw [Option.bind_some, at_] at part
    exact (Bool.and_eq_true_iff.1 (show (inTypeRange σ (.owned z) t && σ.typed z t) = true from part)).2
  by_cases empty : r = []
  · subst empty
    have same : ty = t := by
      rcases leads_first leads with ⟨_, e⟩ | ⟨p, _, _, e, step, _⟩
      · exact e
      · exact absurd (List.append_eq_nil_iff.1 e.symm).1 (typeStep_ne_nil step)
    rw [same]
    exact shown b (at_nil b)
  rcases put with ⟨e, _⟩ | ⟨a, b', rfl, e, _, set⟩
  · exact absurd (List.append_eq_nil_iff.1 e).1 empty
  cases e
  have child := put_child empty set
  have whole := setAt_whole r s empty set
  have both : (a.at? r).isSome = true ∧ ∃ z, b.at? r = some z := by
    rcases child with ⟨e, now⟩ | ⟨c, d, was, now, _, _⟩
    · exact ⟨present e empty, y, now⟩
    · exact ⟨by rw [was]; rfl, d, now⟩
  obtain ⟨was, z, now⟩ := both
  rw [now] at whole
  exact laws.part_replaced a z b ty t r (typed a rfl) leads was (shown z now) whole

/-- The same for the elements of a run. -/
theorem slot_typed (laws : StateLaws σ) {a b : Owned} {ty e t : σ.Ty} {n : Nat} {r s : Path} {y : Owned}
    (elem : σ.element ty = some e) (leads : TypeLeads σ (tagsOf (a.at? [n])) e r t)
    (set : a.setAt (n :: (r ++ s)) (some y) = some b)
    (present : s = [] → r ≠ [] → ((a.at? [n]).bind fun c => c.at? r).isSome = true)
    (part : PartTyped σ (b.at? [n]) r t) (base : ReadBase σ ty (some a) true) : ReadBase σ ty (some b) true := by
  obtain ⟨e', a', elem', eq, each⟩ := base
  cases eq
  cases elem.symm.trans elem'
  refine ⟨e, b, elem, rfl, fun j x has => ?_⟩
  by_cases same : j = n
  · subst same
    exact put_typed laws leads (put_child (t := [j]) (List.cons_ne_nil _ _) set) present part (each j) x has
  · rw [(slots_of_setAt set).other j same] at has
    exact each j x has

/-! ## An edit of a parameter's version -/

variable {st T : State σ} {a b : ArrivalAt σ} {u : SValuation} {root old new : String} {d : FormalReads}
  {ty : σ.Ty} {p0 p : Place} {q : Path} {y : Owned}

/-- The place written holds a value before the write, which puts an owned one
there. Then the parameter's new version has a content of its type where the
old one had. -/
theorem edit_typed (laws : StateLaws σ) (rooted : st.formalsRooted = true)
    (cover : CoversUnder σ st a u) (after : CoversUnder σ T b u) (formal : st.formal? root = some d)
    (W : Wrote st T a u root old ty p0 p q (some (.owned y))) (root' : (root, new) ∈ T.roots)
    (same : a.sameBut b) (attr : attributedWrite st a root p true = true)
    (present : (ownedAt a.store p).isSome = true)
    (base : ReadBase σ ty (contentValue (evalAll σ u st) old) d.mode.isSome) :
    (contentValue (evalAll σ u T) new).isSome = true ∧
      ReadBase σ ty (contentValue (evalAll σ u T) new) d.mode.isSome := by
  have hmem := mem_of_lookup _ W.rootVer
  obtain ⟨p1, hp1, hag⟩ := cover.2.2.2.1 (root, old) hmem
  have hp1 : a.place root = some p1 := hp1
  rw [W.place] at hp1
  cases hp1
  dsimp only at hag
  unfold RootAgreement at hag
  rw [formal] at hag
  obtain ⟨c, ty', F⟩ := Iterations.formalParts_of laws hag
  have hty : ty' = ty := Option.some.inj (F.verTy.symm.trans W.oldTy)
  rw [hty] at F
  have hpar := parameters_held cover rooted hmem formal
  have hcap : a.capture d = some c := (hpar d.parameter List.mem_cons_self).2.trans F.parameter
  have hmode := capture_mode F.held
  have hidx : frozenIndex st a.entry (a.inputs d) d = frozenIndex st a.entry (evalAll σ u st) d :=
    frozenIndex_eq (st := st) (st' := st) (d := d) a.entry fun x hx => ⟨rfl,
      StateProof.inputs_content (fun y hy => (hpar y (List.mem_cons_of_mem _ hy)).2) x hx⟩
  obtain ⟨o, ho, hm, part, hpart, hsup, _, z, hz, hcov⟩ :=
    attributed_part formal hcap W.rootVer W.oldTy hidx hmode attr
  have hpart' := hpart
  rw [(region_agrees ho F.agree F.typed).1] at hpart'
  -- What coverage shows of the new version at that row.
  have formal' : T.formal? root = some d := (formal?_of_eq W.rooted.known W.rooted.names root).trans formal
  obtain ⟨newTy, written⟩ := W.mine (root, new) root' rfl
  obtain ⟨p2, _, hag'⟩ := after.2.2.2.1 (root, new) root'
  dsimp only at hag' newTy written
  unfold RootAgreement at hag'
  rw [formal'] at hag'
  obtain ⟨c', ty', F'⟩ := Iterations.formalParts_of laws hag'
  have hty' : ty' = ty := Option.some.inj (F'.verTy.symm.trans newTy)
  rw [hty'] at F'
  have hidx' : frozenIndex T b.entry (evalAll σ u T) d = frozenIndex st a.entry (evalAll σ u st) d := by
    rw [same.1]
    exact frozenIndex_eq (st := T) (st' := st) (d := d) a.entry fun x hx =>
      ⟨W.same.types _ (hpar x (List.mem_cons_of_mem _ hx)).1, W.same.content _ (hpar x (List.mem_cons_of_mem _ hx)).1⟩
  have shown : ∀ x' ∈ observePath σ (fun x => frozenIndex st a.entry (evalAll σ u st) d (.name x)) o [] ty
      (contentValue (evalAll σ u T) new) d.mode.isSome, x'.typed = true := by
    have ho' : o ∈ d.regions σ (frozenIndex T b.entry (evalAll σ u T) d) false := by rw [hidx']; exact ho
    obtain ⟨eq, all⟩ := region_agrees ho' F'.agree F'.typed
    rw [eq, hidx'] at all
    exact all
  have put : Put q (some y) (contentValue (evalAll σ u st) old) (contentValue (evalAll σ u T) new) := by
    rw [contentValue_eq, contentValue_eq]
    exact written_put written
  have whereAt := (FollowsProof.lands_below formal W.lands F.capture F.held).1
  cases c with
  | owned _ => cases whereAt
  | ref z0 ks =>
    have mode : d.mode.isSome = false := hmode.symm
    rw [mode] at hpart hpart' shown base ⊢
    have whereAt : (⟨z0.root, z0.path ++ q⟩ : Place) = p := Option.some.inj whereAt
    have hz : (⟨z0.root, z0.path ++ part.path⟩ : Place) = z := Option.some.inj hz
    subst whereAt
    subst hz
    obtain ⟨r1, h1, _, val1, _⟩ := observe_terminal _ o [] ty _ hm part hpart hsup
    obtain ⟨r2, h2, _, val2, _⟩ := observe_terminal _ o [] ty _ hm part hpart' hsup
    obtain ⟨r, t, h3, leads, back⟩ := terminal_shown laws _ o [] ty _ hm part hpart' hsup
    rw [List.nil_append] at h1 h2 h3
    rw [h1.symm.trans h3] at val1
    rw [h2.symm.trans h3] at val2
    have pre : r <+: q := by
      rw [h3] at hcov
      exact (List.prefix_append_right_inj z0.path).1 (covers_iff.1 hcov).2
    obtain ⟨s, rfl⟩ := pre
    have now : (contentValue (evalAll σ u T) new).isSome = true := by
      rcases put with ⟨_, e⟩ | ⟨_, _, _, e, _, _⟩ <;> (rw [e]; rfl)
    have was : s = [] → r ≠ [] → ((contentValue (evalAll σ u st) old).bind fun a => a.at? r).isSome = true := by
      intro empty _
      rw [empty, List.append_nil] at present
      rw [← val2, val1]
      show ((ownedAt a.store z0).bind fun w => w.at? r).isSome = true
      rw [← ownedAt_suffix]
      exact present
    have out := put_typed laws leads put was (back s _ _ put shown) base
    exact ⟨now, out⟩
  | range z0 es ks =>
    have mode : d.mode.isSome = true := hmode.symm
    rw [mode] at hpart hpart' shown base ⊢
    obtain ⟨e, x, elem, content, _⟩ := id base
    rw [content] at hpart' put base
    have held := F.held
    simp only [captureTyped, Bool.and_eq_true] at held
    have distinct := held.1.1.2
    cases q with
    | nil => cases whereAt
    | cons j tail =>
      obtain ⟨ej, hej, whereAt⟩ := Option.map_eq_some_iff.1
        (show es[j]?.map (fun v => (⟨v.root, v.path ++ tail⟩ : Place)) = some p from whereAt)
      have whereAt : (⟨ej.root, ej.path ++ tail⟩ : Place) = p := whereAt
      subst whereAt
      have hpart1 : part ∈ observePath σ _ o [] ty (some (projectRange a.store es)) true := hpart
      obtain ⟨n1, r1, h1, _, val1⟩ := range_terminal laws _ elem _ o hm part hpart1 hsup
      obtain ⟨n2, r2, h2, _, val2⟩ := range_terminal laws _ elem _ o hm part hpart' hsup
      obtain ⟨n, r, t, h3, leads, back⟩ := range_shown laws _ elem x o hm part hpart' hsup
      obtain ⟨n1n, r1r⟩ := List.cons.inj (h1.symm.trans h3)
      obtain ⟨n2n, r2r⟩ := List.cons.inj (h2.symm.trans h3)
      rw [n1n, r1r] at val1
      rw [n2n, r2r] at val2
      have hz : es[n]?.map (fun p => (⟨p.root, p.path ++ r⟩ : Place)) = some z := by
        unfold physicalObservation at hz
        rw [h3] at hz
        exact hz
      obtain ⟨en, hen, hz⟩ := Option.map_eq_some_iff.1 hz
      have hz : (⟨en.root, en.path ++ r⟩ : Place) = z := hz
      subst hz
      have one : n = j := by
        by_cases one : n = j
        · exact one
        · have apart := placesApart_get distinct hen hej one
          have off := ov_apart_of_covers apart (covers_append en r) (covers_append ej tail)
          unfold Place.overlaps at off
          rw [hcov, Bool.true_or] at off
          cases off
      subst one
      cases hen.symm.trans hej
      have pre : r <+: tail := (List.prefix_append_right_inj _).1 (covers_iff.1 hcov).2
      obtain ⟨s, rfl⟩ := pre
      rcases put with ⟨e, _⟩ | ⟨x0, x', e, now, _, set⟩
      · cases e
      cases e
      rw [now] at shown ⊢
      refine ⟨rfl, slot_typed laws elem leads set (fun empty _ => ?_) (back s _ x' set shown) base⟩
      rw [empty, List.append_nil] at present
      rw [← val2, val1, projectRange_get, hen, Option.bind_some, ← ownedAt_suffix]
      exact present

end Kernel.ReferentVersions
