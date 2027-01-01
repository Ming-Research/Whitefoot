module

public import Whitefoot.StateProof.Writes.Observations

/-! # Observations exposed by a write [STATE-3]

A write may expose a new path below the part to which the write was
attributed. Everywhere else a property of the old paths still suffices.
-/

@[expose] public section

namespace Kernel.StateProof.Writes

variable {σ : StateSetting} {P : Path → Prop}

/-- Transfer a property of the paths, even if the terminal values change. -/
def Pass (P : Path → Prop) (xs ys : List ObservedPart) : Prop :=
  (∀ x ∈ xs, P x.path) → ∀ y ∈ ys, P y.path

theorem Pass.same (xs : List ObservedPart) : Pass P xs xs := id

theorem Pass.cons {xs ys : List ObservedPart} {x : ObservedPart} (h : Pass P xs ys) :
    Pass P (x :: xs) (x :: ys) := by
  intro before y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact before _ List.mem_cons_self
  exact h (fun z hz => before z (List.mem_cons_of_mem _ hz)) y hy

theorem Pass.append {xs ys : List ObservedPart} (h : Pass P xs ys) (zs : List ObservedPart) :
    Pass P (zs ++ xs) (zs ++ ys) := by
  intro before y hy
  rcases List.mem_append.mp hy with hy | hy
  · exact before _ (List.mem_append_left _ hy)
  exact h (fun z hz => before z (List.mem_append_right _ hz)) y hy

theorem Pass.flat {f g : Nat → List ObservedPart} (ks : List Nat) (h : ∀ k, Pass P (f k) (g k)) :
    Pass P (ks.flatMap f) (ks.flatMap g) := by
  intro before y hy
  obtain ⟨k, hk, hy⟩ := List.mem_flatMap.mp hy
  exact h k (fun z hz => before z (List.mem_flatMap.mpr ⟨k, hk, hz⟩)) y hy

theorem visible_step (laws : StateLaws σ) {ty el : σ.Ty} {a b : Owned} {t : Path}
    (part : PartAt σ a ty t el) (keep : Keeps σ ty t a b)
    (i : String → Option Int) (base : Path)
    (child : ∀ o, Pass P (observePath σ i o (base ++ t) el (a.at? t) false)
      (observePath σ i o (base ++ t) el (b.at? t) false)) (o : ObservationPath) :
    Pass P (observePath σ i o base ty (some a) false) (observePath σ i o base ty (some b) false) := by
  have layout := fun q => keep.layout q ((part_apart laws part).2.1 q)
  have words : ∀ q, layoutWords σ false base ty (some b) q = layoutWords σ false base ty (some a) q := by
    intro q
    rw [layoutWords_list, layoutWords_list, ← (layout q).1]
    apply List.map_congr_left
    intro p hp
    have eq := keep.other p ((part_apart laws part).2.1 q p hp)
    rw [listedValue_same laws ty b a q p eq, lookupOf_same laws ty b a q p eq]
  have under : ∀ (r : Path) (e : σ.Ty), (t = r ∧ el = e) ∨ pathsApart t r = true →
      ∀ rest, Pass P (observePath σ i rest (base ++ r) e (a.at? r) false)
        (observePath σ i rest (base ++ r) e (b.at? r) false) := by
    rintro r e (⟨rfl, rfl⟩ | apart) rest
    · exact child rest
    · rw [keep.other _ apart]
      exact Pass.same _
  have slot : ∀ e, σ.element ty = some e → ∀ k rest,
      Pass P (observePath σ i rest (base ++ σ.toRelSetting.slotPath ty k) e
        (a.at? (σ.toRelSetting.slotPath ty k)) false)
        (observePath σ i rest (base ++ σ.toRelSetting.slotPath ty k) e
          (b.at? (σ.toRelSetting.slotPath ty k)) false) := by
    intro e he k rest
    obtain ⟨j, ht, hj⟩ := (part_apart laws part).2.2 (by rw [he]; rfl)
    apply under
    rw [ht]
    by_cases same : j = k
    · exact .inl ⟨by rw [same], Option.some.inj (hj.symm.trans he)⟩
    exact .inr (slotPath_apart ty same)
  have index : ∀ z rest, Pass P (observePath σ i (.index z :: rest) base ty (some a) false)
      (observePath σ i (.index z :: rest) base ty (some b) false) := by
    intro z rest
    cases he : σ.element ty with
    | none =>
      rw [step_index_none i z rest base ty _ _ he, step_index_none i z rest base ty _ _ he]
      exact Pass.same _
    | some e =>
      rw [observe_index i z rest base ty e a he, observe_index i z rest base ty e b he,
        show σ.slot ty b z = σ.slot ty a z from Eq.symm (layout (.slot z)).2]
      have eq : slotWords σ base ty b z = slotWords σ base ty a z := words (.slot z)
      rw [eq]
      apply Pass.append
      cases σ.slot ty a z with
      | none => exact Pass.same _
      | some k => exact (slot e he k rest).cons
  cases o with
  | nil =>
    rw [observe_nil, observe_nil]
    intro before y hy
    obtain rfl := List.mem_singleton.mp hy
    have prior := before _ List.mem_cons_self
    exact prior
  | cons s rest =>
    cases s with
    | missing =>
      rw [observe_missing, observe_missing]
      exact Pass.same _
    | field f =>
      cases hf : σ.field ty f with
      | none =>
        rw [step_field_none i f rest base ty _ _ hf, step_field_none i f rest base ty _ _ hf]
        exact Pass.same _
      | some e =>
        rw [observe_field i f rest base ty e.2 e.1 _ hf, observe_field i f rest base ty e.2 e.1 _ hf]
        exact under [e.1] e.2 ((part_apart laws part).1 (.field f) _ _
          (by simp only [ObservationStep.part, hf, Option.map_some])) rest
    | payload v f =>
      rw [step_payload, step_payload]
      simp only [Option.bind_some, keep.tag]
      apply Pass.cons
      split
      · next vs k e hv hf =>
        split
        · next tag =>
          exact under [k] e ((part_apart laws part).1 (.payload v f) _ _ (by
            simp only [ObservationStep.part, hv, hf]
            exact ite_eq_left tag)) rest
        · exact Pass.same _
      · exact Pass.same _
    | measure m =>
      have eq : σ.measurePath ty a m = σ.measurePath ty b m ∧ σ.measure ty m a = σ.measure ty m b :=
        (layout (.measure m)).2
      rw [observe_measure, observe_measure, words, ← eq.1, ← eq.2]
      exact Pass.same _
    | index z => exact index z rest
    | every =>
      have eq : σ.measure ty "len" a = σ.measure ty "len" b := (layout (.measure "len")).2.2
      rw [observe_every, observe_every, words, ← eq]
      apply Pass.append
      apply Pass.cons
      apply Pass.flat
      intro k
      exact index _ rest
    | group g =>
      by_cases interval : ∃ lo hi, g = .interval lo hi
      · obtain ⟨lo, hi, rfl⟩ := interval
        rw [observe_interval, observe_interval]
        cases intervalOffsets i lo hi with
        | none => exact Pass.same _
        | some ks =>
          rw [offsetsPart, offsetsPart]
          apply Pass.cons
          apply Pass.flat
          intro k
          exact index _ rest
      · have other : ∀ lo hi, g ≠ .interval lo hi := fun lo hi h => interval ⟨lo, hi, h⟩
        rw [observe_group i g rest base ty a other, observe_group i g rest base ty b other,
          words, ← group_slots (layout (.group i g))]
        apply Pass.append
        cases σ.rowSlots ty a g i with
        | none => exact Pass.same _
        | some ks =>
          rw [slotsPart, slotsPart]
          apply Pass.cons
          apply Pass.flat
          intro k
          cases he : σ.element ty with
          | none =>
            rw [stored_none i rest base ty _ _ k he, stored_none i rest base ty _ _ k he]
            exact Pass.same _
          | some e =>
            rw [stored_whole i rest base ty e a k he, stored_whole i rest base ty e b k he]
            exact (slot e he k rest).cons

theorem visible_put (laws : StateLaws σ) {w : Option Owned} {ty : σ.Ty} {r : Path} (reach : Reach σ w ty r)
    {q : Path} {y w' : Option Owned} (pre : r <+: q) (put : Put q y w w')
    (i : String → Option Int) (base : Path) (o : ObservationPath)
    (below : ∀ x ∈ observePath σ i o base ty w' false, base ++ r <+: x.path → P x.path) :
    Pass P (observePath σ i o base ty w false) (observePath σ i o base ty w' false) := by
  let Q := fun p : Path => base ++ r <+: p ∨ P p
  suffices transfer : Pass Q (observePath σ i o base ty w false) (observePath σ i o base ty w' false) by
    intro before x hx
    exact (transfer (fun a ha => .inr (before a ha)) x hx).elim (below x hx) id
  suffices general : ∀ R : Path → Prop, (∀ p, base ++ r <+: p → R p) →
      Pass R (observePath σ i o base ty w false) (observePath σ i o base ty w' false) from
    general Q (fun _ h => .inl h)
  clear below Q
  induction reach generalizing base o q w' with
  | here w ty =>
    intro R all _ x hx
    rw [List.append_nil] at all
    exact all _ (observe_prefix i o base ty w' x hx)
  | @step a ty el t r part _ ih =>
    obtain ⟨tail, rfl⟩ := pre
    rw [List.append_assoc] at put
    have ne := partAt_ne_nil part
    rcases put with ⟨eq, _⟩ | ⟨a0, b, h1, h2, _, set⟩
    · exact absurd (List.append_eq_nil_iff.mp eq).1 ne
    cases h1
    subst w'
    intro R all
    refine visible_step (P := R) laws part (keeps_of_setAt laws ty ne set) i base ?_ o
    intro rest
    refine ih (List.prefix_append r tail) (put_child ne set) (base ++ t) rest R ?_
    rw [List.append_assoc]
    exact all

/-- A projected element is identified by its captured ordinal. Changes to
one element do not change the ordinals of a group or the sequence length. -/
theorem visible_range (laws : StateLaws σ) {ty e : σ.Ty} (he : σ.element ty = some e)
    {n : Nat} {a b : Owned} (slots : Slots n a b) (i : String → Option Int)
    (child : ∀ o, Pass P (observePath σ i o [n] e (a.at? [n]) false)
      (observePath σ i o [n] e (b.at? [n]) false)) (o : ObservationPath) :
    Pass P (observePath σ i o [] ty (some a) true) (observePath σ i o [] ty (some b) true) := by
  have index : ∀ z rest, Pass P (observePath σ i (.index z :: rest) [] ty (some a) true)
      (observePath σ i (.index z :: rest) [] ty (some b) true) := by
    intro z rest
    rw [observe_slot i z rest [] ty e a he, observe_slot i z rest [] ty e b he, slots.count]
    generalize (if 0 ≤ z ∧ z.toNat < a.partCount then some z.toNat else none) = k
    cases k with
    | none => exact Pass.same _
    | some k =>
      dsimp only
      apply Pass.cons
      by_cases eq : k = n
      · subst k
        exact child rest
      rw [slots.other k eq]
      exact Pass.same _
  have offsets : ∀ rest ks, Pass P (offsetsPart σ i rest [] ty a true ks)
      (offsetsPart σ i rest [] ty b true ks) := by
    intro rest ks
    cases ks with
    | none => exact Pass.same _
    | some ks =>
      rw [offsetsPart, offsetsPart]
      apply Pass.cons
      apply Pass.flat
      intro j
      exact index _ rest
  obtain ⟨fields, payload⟩ := range_steps laws he
  cases o with
  | nil =>
    rw [observe_elements i [] ty e a he, observe_elements i [] ty e b he, slots.count]
    intro before x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    have prior := before _ (List.mem_map_of_mem hk)
    exact prior
  | cons s rest =>
    cases s with
    | missing =>
      rw [observe_missing, observe_missing]
      exact Pass.same _
    | field f =>
      rw [step_field_none i f rest [] ty _ _ (fields f), step_field_none i f rest [] ty _ _ (fields f)]
      exact Pass.same _
    | payload v f =>
      rw [step_payload, step_payload]
      simp only [Option.bind_some, slots.tag]
      apply Pass.cons
      split
      · next vs k el hv hf =>
        simp only [payload a v f vs k el hv hf, Bool.false_eq_true, ite_false]
        exact Pass.same _
      · exact Pass.same _
    | measure m =>
      rw [observe_measure_range, observe_measure_range, slots.count]
      exact Pass.same _
    | index z => exact index z rest
    | every =>
      rw [observe_every_range, observe_every_range, slots.count]
      apply Pass.cons
      apply Pass.flat
      intro j
      exact index _ rest
    | group g =>
      by_cases interval : ∃ lo hi, g = .interval lo hi
      · obtain ⟨lo, hi, rfl⟩ := interval
        rw [observe_interval, observe_interval]
        exact offsets rest _
      · have other : ∀ lo hi, g ≠ .interval lo hi := fun lo hi h => interval ⟨lo, hi, h⟩
        rw [observe_group_range i g rest [] ty a other, observe_group_range i g rest [] ty b other,
          laws.projection_row_slots ty e b a g i he slots.count]
        exact offsets rest _

/-- A paired update preserves equality of the entire attributed subtree. -/
theorem put_equal_below {w W a A y : Option Owned} {q r : Path} (pre : r <+: q)
    (old : w.bind (·.at? r) = a.bind (·.at? r)) (left : Put q y w W) (right : Put q y a A) :
    W.bind (·.at? r) = A.bind (·.at? r) := by
  obtain ⟨tail, rfl⟩ := pre
  have restrict : ∀ {b c}, Put (r ++ tail) y b c → Put tail y (b.bind (·.at? r)) (c.bind (·.at? r)) := by
    intro b c set
    by_cases empty : r = []
    · subst r
      rw [bind_at_nil, bind_at_nil]
      exact set
    rcases set with ⟨eq, _⟩ | ⟨x, z, rfl, rfl, _, h⟩
    · exact absurd (List.append_eq_nil_iff.mp eq).1 empty
    exact put_child empty h
  have l := restrict left
  have h := restrict right
  rw [old] at l
  rcases l with ⟨eq, hl⟩ | ⟨x, z, hx, hz, ne, set⟩
  · rcases h with ⟨_, hr⟩ | ⟨_, _, _, _, ne, _⟩
    · exact hl.trans hr.symm
    · exact absurd eq ne
  rcases h with ⟨eq, _⟩ | ⟨x', z', hx', hz', _, set'⟩
  · exact absurd eq ne
  obtain rfl := Option.some.inj (hx.symm.trans hx')
  exact hz.trans ((set.symm.trans set').trans hz'.symm)

/-- To exclude a sparse parent, use the store below the common part
and the old version everywhere else, including strict ancestors. -/
theorem clear_after {w W A y : Option Owned} {q r p : Path} (pre : r <+: q)
    (set : Put q y w W) (same : W.bind (·.at? r) = A.bind (·.at? r))
    (ancestor : w.all (·.unmapped r) = true)
    (old : r <+: p ∨ w.all (·.unmapped p) = true) (actual : A.all (·.unmapped p) = true) :
    W.all (·.unmapped p) = true := by
  cases W with
  | none => rfl
  | some z =>
    refine unmapped_iff.mpr fun x s eq ne m hm => ?_
    by_cases under : r <+: x
    · obtain ⟨tail, rfl⟩ := under
      rw [rel_at?_append] at hm
      rw [Option.bind_some] at same
      rw [same] at hm
      cases A with
      | none => cases hm
      | some b =>
        rw [Option.bind_some, ← rel_at?_append] at hm
        exact unmapped_iff.mp actual _ _ eq ne m hm
    have off : ¬ q <+: x := fun h => under (pre.trans h)
    rcases set with ⟨nil, _⟩ | ⟨b, c, rfl, hc, nq, put⟩
    · subst q
      exact off List.nil_prefix
    cases hc
    have clear : ∀ k, b.at? x ≠ some (.keyed k) := by
      intro k
      rcases old with below | before
      · have xp : x <+: p := ⟨s, eq.symm⟩
        obtain ⟨t, ht⟩ := (List.prefix_or_prefix_of_prefix xp below).resolve_right under
        exact unmapped_iff.mp ancestor x t ht.symm (by
          intro nil
          subst t
          rw [List.append_nil] at ht
          exact under (ht ▸ List.prefix_refl _)) k
      · exact unmapped_iff.mp before x s eq ne k
    by_cases above : x <+: q
    · obtain ⟨t, rfl⟩ := above
      cases t with
      | nil => exact off (by rw [List.append_nil]; exact List.prefix_refl _)
      | cons j t =>
        obtain ⟨a, c, ha, hc, update⟩ := setAt_above x j t b z y put
        rw [hm] at hc
        cases hc
        rcases setAt_tag update with ⟨_, _, tag⟩ | ⟨_, _, rfl, _⟩
        · cases tag
        · exact clear _ ha
    obtain ⟨i, rest, rfl⟩ := List.exists_cons_of_ne_nil nq
    exact clear m (((setAt_reads rest i b z y put).2 x off above).symm.trans hm)

theorem version_clear (laws : StateLaws σ) {w W a A y : Option Owned} {ty : σ.Ty} {r q : Path}
    (reach : Reach σ w ty r) (pre : r <+: q) (old : w.bind (·.at? r) = a.bind (·.at? r))
    (version : Put q y w W) (store : Put q y a A) (ancestor : w.all (·.unmapped r) = true)
    (i : String → Option Int) (o : ObservationPath)
    (before : ∀ x ∈ observePath σ i o [] ty w false, w.all (·.unmapped x.path) = true)
    (actual : ∀ x ∈ observePath σ i o [] ty W false, A.all (·.unmapped x.path) = true) :
    ∀ x ∈ observePath σ i o [] ty W false, W.all (·.unmapped x.path) = true := by
  intro x hx
  refine clear_after pre version (put_equal_below pre old version store) ancestor ?_ (actual x hx)
  exact visible_put (P := fun p => r <+: p ∨ w.all (·.unmapped p) = true) laws reach pre version i [] o
    (fun _ _ h => .inl h) (fun z hz => .inr (before z hz)) x hx

theorem projected_clear (laws : StateLaws σ) {ty e : σ.Ty} (he : σ.element ty = some e)
    {n : Nat} {w W A : Owned} {y : Option Owned} {r q : Path}
    (reach : Reach σ (w.at? [n]) e r) (pre : r <+: q) (set : w.setAt (n :: q) y = some W)
    (same : W.at? (n :: r) = A.at? (n :: r)) (ancestor : w.unmapped (n :: r) = true)
    (i : String → Option Int) (o : ObservationPath)
    (before : ∀ x ∈ observePath σ i o [] ty (some w) true, w.unmapped x.path = true)
    (actual : ∀ x ∈ observePath σ i o [] ty (some W) true, A.unmapped x.path = true) :
    ∀ x ∈ observePath σ i o [] ty (some W) true, W.unmapped x.path = true := by
  intro x hx
  have prefix_ : n :: r <+: n :: q := by
    obtain ⟨tail, rfl⟩ := pre
    exact ⟨tail, rfl⟩
  refine clear_after (w := some w) (W := some W) (A := some A) (y := y) prefix_
    (.inr ⟨w, W, rfl, rfl, List.cons_ne_nil _ _, set⟩) same ancestor ?_ (actual x hx)
  let R := fun p => n :: r <+: p ∨ w.unmapped p = true
  have transfer := visible_range (P := R) laws he (slots_of_setAt set) i
    (fun rest => visible_put (P := R) laws reach pre (put_child (t := [n]) (List.cons_ne_nil _ _) set)
      i [n] rest (fun _ _ h => .inl h)) o
  exact transfer (fun z hz => .inr (before z hz)) x hx

end Kernel.StateProof.Writes
