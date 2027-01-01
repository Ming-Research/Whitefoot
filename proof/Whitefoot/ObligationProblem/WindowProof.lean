module

public import Whitefoot.ObligationProblem.ZoneProof
public import Whitefoot.StateProof.Header.RowWindow

/-!
# What a call keeps of the windows it changes

An entry of an effect row writes a word of a window or some of its slots
(`RowPart`). Each is at the part of the window that `rowPart` names
(`rowPart_hit`): a new length bears on the offsets one of the two lengths does
not admit, and `next`, `last` and `free` hold no element below the length but
their own. What an operation table row leaves in a window differs from what the
window held at those parts alone (`window_leaf`). The versions of one call are
followed from the version before it (`CallKeeps`), so each holds what that one
holds along every path that touches no part the call writes (`CallKeeps.kept`).
-/

@[expose] public section


namespace Kernel.ObligationProblem

open Der (PathVal)
open StateProof

variable {σ : StateSetting} {L : Labels} {val : ZBound → Int}

/-! ## Lengths and slots -/

/-- Each offset below `z` is below the length of `c`. -/
def LenBound (σ : StateSetting) (ty : σ.Ty) (c : Owned) (z : Int) : Prop :=
  ∀ x, 0 ≤ x → x < z → ∃ n, σ.measure ty "len" c = some n ∧ x < n

theorem slot_within (laws : StateLaws σ) {ty el : σ.Ty} (he : σ.element ty = some el) {a : Owned} {x : Int} {k : Nat}
    (h : σ.slot ty a x = some k) : ∃ n, σ.measure ty "len" a = some n ∧ 0 ≤ x ∧ x < n := by
  refine Classical.byContradiction fun hn => ?_
  have h1 := (laws.slot_outside ty el a x he fun n hm hx => hn ⟨n, hm, hx⟩).1
  rw [h] at h1
  cases h1

theorem admits_neg (w : Option Owned) {x : Int} (h : x < 0) : lengthAdmits w x = false := by
  unfold lengthAdmits
  split
  · exact decide_eq_false fun h1 => by omega
  · rfl

/-- An offset below both lengths selects one slot in two contents that find
their slots by the same words. -/
theorem slot_back (laws : StateLaws σ) {ty el : σ.Ty} (he : σ.element ty = some el) {a o : Owned}
    (hw : SameWindow σ ty a o) {x n : Int} {k : Nat} (h : σ.slot ty o x = some k)
    (hn : σ.measure ty "len" a = some n) (hx : x < n) : σ.slot ty a x = some k := by
  obtain ⟨n', hn', _, hx'⟩ := slot_within laws he h
  exact (laws.slot_within_both ty a o x n n' hw.tag hw.count (hw.support x) hn hn' hx hx').trans h

/-! ## The parts an entry writes -/

/-- The parts an entry writes, from the container its path leads to. -/
def RowPart (σ : StateSetting) (idx : String → Option Int) (ty : σ.Ty) (a : Owned) (row : RowRegion) (r : Path) : Prop :=
  match row.selection with
  | .whole => True
  | .measure m => σ.measurePath ty a m = some r
  | sel => ∃ k el r', σ.element ty = some el ∧ r = (σ.slotsPath ty ++ [k]) ++ r' ∧
      (∀ t e, fieldsAt σ el (fieldSteps row.suffix) = some (t, e) → t <+: r') ∧
      ∀ part, sel = .window part → ∃ ks, σ.rowSlots ty a sel idx = some ks ∧ k ∈ ks

/-- An observation below some fields is one of the value they lead to. -/
theorem observe_into (idx : String → Option Int) (m : ObservationPath)
    (hm : ∀ base (ty : σ.Ty), ∀ x ∈ observePath σ idx m base ty none false, x.support = true) :
    ∀ (fs : List String) (base : Path) (ty : σ.Ty) (w : Option Owned),
      ∀ x ∈ observePath σ idx (fs.map ObservationStep.field ++ m) base ty w false, x.support = false →
        ∃ t el a, fieldsAt σ ty fs = some (t, el) ∧ (w.bind fun y => y.at? t) = some a ∧
          x ∈ observePath σ idx m (base ++ t) el (some a) false
  | [], base, ty, w, x, hx, hs => by
    cases w with
    | none =>
      have h := hm base ty x hx
      rw [hs] at h
      cases h
    | some a => exact ⟨[], ty, a, rfl, Writes.at_nil a, by rw [List.append_nil]; exact hx⟩
  | f :: fs, base, ty, w, x, hx, hs => by
    rw [List.map_cons, List.cons_append] at hx
    cases hf : σ.field ty f with
    | none =>
      rw [step_field_none idx f _ base ty w false hf, List.mem_singleton] at hx
      rw [hx] at hs
      cases hs
    | some e =>
      obtain ⟨i, el⟩ := e
      rw [observe_field idx f _ base ty el i w hf] at hx
      split at hx
      · obtain ⟨t, el', a, h1, h2, h3⟩ := observe_into idx m hm fs (base ++ [i]) el _ x hx hs
        refine ⟨i :: t, el', a, ?_, ?_, by rw [List.append_assoc] at h3; exact h3⟩
        · unfold fieldsAt
          rw [hf]
          show (fieldsAt σ el fs).map _ = _
          rw [h1]
          rfl
        · rw [← h2]
          cases w with
          | none => rfl
          | some w => exact rel_at?_append w [i] t
      · rw [List.mem_singleton.1 hx] at hs
        cases hs

/-- What an entry whose path is fields observes and is not support is the part it
writes in the value the path leads to. -/
theorem region_part {idx : String → Option Int} (ev : Term → Option Int) {row : RowRegion}
    (hpath : row.path.all isField = true) (hsel : row.selection ≠ .whole) {ty : σ.Ty} {a : Owned} {x : ObservedPart}
    (hx : x ∈ observePath σ idx (row.region ev) [] ty (some a) false) (hs : x.support = false) :
    ∃ t cty b r, fieldsAt σ ty (fieldSteps row.path) = some (t, cty) ∧ a.at? t = some b ∧ x.path = t ++ r ∧
      RowPart σ idx cty b row r := by
  obtain ⟨path, sel, suffix⟩ := row
  dsimp only at hpath hsel ⊢
  have hfields : ∀ (F : SStep → ObservationStep), (∀ f, F (.field f) = .field f) → ∀ p : SPath, p.all isField = true →
      p.map F = (fieldSteps p).map ObservationStep.field := by
    intro F hF p
    induction p with
    | nil => intro _; rfl
    | cons s p ih =>
      intro hp
      cases s with
      | field f =>
        show F (.field f) :: p.map F = .field f :: (fieldSteps p).map ObservationStep.field
        rw [hF, ih (by simpa [isField] using hp)]
      | payload _ _ => exact Bool.noConfusion (show false = true from hp)
      | index _ => exact Bool.noConfusion (show false = true from hp)
  -- below a slot the suffix's fields lie first
  have below : ∀ (F : SStep → ObservationStep), (∀ f, F (.field f) = .field f) →
      ∀ {base : Path} {el : σ.Ty} {w : Option Owned}, x ∈ observePath σ idx (suffix.map F) base el w false →
        ∃ r', x.path = base ++ r' ∧ ∀ t e, fieldsAt σ el (fieldSteps suffix) = some (t, e) → t <+: r' := by
    intro F hF base el w h
    obtain ⟨r', hr⟩ := Writes.observe_prefix idx _ base el w x h
    refine ⟨r', hr.symm, fun t e ht => ?_⟩
    obtain ⟨m, hm⟩ := steps_fields hF suffix
    rw [hm] at h
    have h1 := observe_fields idx m _ base el e t w ht x h hs
    rw [← hr] at h1
    exact (List.prefix_append_right_inj base).1 h1
  have hgroup : (∀ m, sel ≠ .measure m) → ∀ (F : SStep → ObservationStep), (∀ f, F (.field f) = .field f) →
      x ∈ observePath σ idx (path.map F ++ [.group sel] ++ suffix.map F) [] ty (some a) false →
      ∃ t cty b r, fieldsAt σ ty (fieldSteps path) = some (t, cty) ∧ a.at? t = some b ∧ x.path = t ++ r ∧
        ∃ k el r', σ.element cty = some el ∧ r = (σ.slotsPath cty ++ [k]) ++ r' ∧
          (∀ t e, fieldsAt σ el (fieldSteps suffix) = some (t, e) → t <+: r') ∧
          ∀ part, sel = .window part → ∃ ks, σ.rowSlots cty b sel idx = some ks ∧ k ∈ ks := by
    intro _ F hF hx
    rw [hfields F hF path hpath, List.append_assoc] at hx
    obtain ⟨t, cty, b, h1, h2, h3⟩ := observe_into idx _ (fun base ty y hy => by
      rw [List.singleton_append, Writes.observe_group_none, List.mem_singleton] at hy
      subst hy
      rfl) _ _ _ _ x hx hs
    rw [List.nil_append, List.singleton_append] at h3
    have habs : ∀ y : ObservedPart, y.support = true → x ≠ y := by
      intro y hy he
      rw [he, hy] at hs
      cases hs
    by_cases hint : ∃ lo hi, sel = .interval lo hi
    · obtain ⟨lo, hi, rfl⟩ := hint
      rw [Writes.observe_interval] at h3
      unfold Writes.offsetsPart at h3
      split at h3
      · exact absurd (List.mem_singleton.1 h3) (habs _ rfl)
      · rcases List.mem_cons.1 h3 with h3 | h3
        · exact absurd h3 (habs _ rfl)
        · obtain ⟨j, _, h3⟩ := List.mem_flatMap.1 h3
          cases he : σ.element cty with
          | none =>
            rw [step_index_none idx _ _ _ _ _ _ he, List.mem_singleton] at h3
            exact absurd h3 (habs _ rfl)
          | some el =>
            rw [observe_index idx _ _ _ _ el b he] at h3
            rcases List.mem_append.1 h3 with h3 | h3
            · obtain ⟨_, _, h3⟩ := List.mem_map.1 h3
              exact absurd h3.symm (habs _ rfl)
            · split at h3
              · next k _ =>
                rcases List.mem_cons.1 h3 with h3 | h3
                · exact absurd h3 (habs _ rfl)
                · obtain ⟨r', hr, hf⟩ := below F hF h3
                  exact ⟨t, cty, b, (σ.slotsPath cty ++ [k]) ++ r', h1, h2, by rw [hr, List.append_assoc]; rfl, k, el, r',
                    he, rfl, hf, fun _ h => by cases h⟩
              · exact absurd (List.mem_singleton.1 h3) (habs _ rfl)
    · have hint : ∀ lo hi, sel ≠ .interval lo hi := fun lo hi h => hint ⟨lo, hi, h⟩
      rw [Writes.observe_group idx sel _ _ _ b hint] at h3
      rcases List.mem_append.1 h3 with h3 | h3
      · exact absurd rfl (habs x (Writes.layoutWords_marks _ _ _ _ x h3).2)
      · cases hks : σ.rowSlots cty b sel idx with
        | none =>
          rw [hks] at h3
          exact absurd (List.mem_singleton.1 h3) (habs _ rfl)
        | some ks =>
          rw [hks] at h3
          rcases List.mem_cons.1 h3 with h3 | h3
          · exact absurd h3 (habs _ rfl)
          · obtain ⟨k, hk, h3⟩ := List.mem_flatMap.1 h3
            cases he : σ.element cty with
            | none =>
              rw [stored_none idx _ _ _ _ _ _ he, List.mem_singleton] at h3
              exact absurd h3 (habs _ rfl)
            | some el =>
              rw [stored_whole idx _ _ _ el b k he] at h3
              rcases List.mem_cons.1 h3 with h3 | h3
              · exact absurd h3 (habs _ rfl)
              · obtain ⟨r', hr, hf⟩ := below F hF h3
                exact ⟨t, cty, b, (σ.slotsPath cty ++ [k]) ++ r', h1, h2, by rw [hr, List.append_assoc]; rfl, k, el, r',
                  he, rfl, hf, fun _ _ => ⟨ks, hks, hk⟩⟩
  unfold RowRegion.region at hx
  unfold RowPart
  dsimp only at hx ⊢
  cases sel with
  | whole => exact absurd rfl hsel
  | measure m =>
    dsimp only at hx ⊢
    rw [hfields _ (fun _ => rfl) path hpath, List.append_assoc] at hx
    obtain ⟨t, cty, b, h1, h2, h3⟩ := observe_into idx _ (fun base ty y hy => by
      rw [List.singleton_append, step_measure] at hy
      rcases List.mem_append.1 hy with hy | hy
      · cases (show y ∈ ([] : List ObservedPart) from hy)
      · cases List.mem_singleton.1 hy
        rfl) _ _ _ _ x hx hs
    rw [List.nil_append, List.singleton_append, Writes.observe_measure] at h3
    rcases List.mem_append.1 h3 with h3 | h3
    · have h4 := (Writes.layoutWords_marks _ _ _ _ x h3).2
      rw [hs] at h4
      cases h4
    · have h4 := List.mem_singleton.1 h3
      cases hd : σ.measurePath cty b m with
      | none =>
        rw [h4, hd] at hs
        cases hs
      | some r => exact ⟨t, cty, b, r, h1, h2, by rw [h4, hd]; rfl, hd⟩
  | _ =>
    refine hgroup (fun _ h => by cases h) _ ?_ hx
    exact fun _ => rfl

/-! ## Where the parts an entry writes lie -/

theorem val_off (g : String → Mem) (b : ZBound) (n : Int) :
    ZBound.val L g { b with off := b.off - n } = ZBound.val L g b - n := by
  unfold ZBound.val
  dsimp only
  rw [Int.sub_eq_add_neg, ← Int.add_assoc, foldr_add (fun x => g x []) _ (-n) b.names, Int.sub_eq_add_neg]

/-- The part an entry writes is, in the content before and the one after it, at
the place `rowPart` gives. The entry selects its part in the content `a`. -/
theorem rowPart_hit (laws : StateLaws σ) (hoff : ∀ b : ZBound, val { b with off := b.off - 1 } = val b - 1)
    {idx : String → Option Int} {ty : σ.Ty} {a o z : Owned} {row : RowRegion} {r : Path} (h : RowPart σ idx ty a row r)
    (hsel : row.selection ≠ .whole) {len : Option ZBound} {ends : List ZBound}
    (hword : ∀ m, row.selection = .measure m → σ.measurePath ty a m = some r → σ.measurePath ty o m = some r)
    (hends : (row.selection = .measure "len") → ∀ x, 0 ≤ x → (∀ b ∈ ends, x < val b) →
      (∃ n, σ.measure ty "len" o = some n ∧ x < n) ∧ ∃ n, σ.measure ty "len" z = some n ∧ x < n)
    (hlen : ∀ b, len = some b → SameWindow σ ty a o ∧ LenBound σ ty a (val b)) :
    Hit σ o z ty ((rowPart σ ty len ends row).steps.map (·.sem val)) ((rowPart σ ty len ends row).wordAt val) false r := by
  obtain ⟨path, sel, suffix⟩ := row
  have group : (∀ m, sel ≠ .measure m) → (∃ k el r', σ.element ty = some el ∧ r = (σ.slotsPath ty ++ [k]) ++ r' ∧
      (∀ t e, fieldsAt σ el (fieldSteps suffix) = some (t, e) → t <+: r') ∧
      ∀ part, sel = .window part → ∃ ks, σ.rowSlots ty a sel idx = some ks ∧ k ∈ ks) →
      Hit σ o z ty (((match (generalizing := false) len, sel with
        | some b, .window part =>
          if part == "next" || part == "free" then ZoneStep.span b none
          else if part == "last" then .span { b with off := b.off - 1 } none
          else .any
        | _, _ => .any) :: match σ.element ty with
          | some el => fieldsBelow σ el (some el) suffix
          | none => []).map (·.sem val)) none false r := by
    intro _ hp
    obtain ⟨k, el, r', he, rfl, hf, hks⟩ := hp
    have hb := fieldsBelow_hit (val := val) laws (e := el) (elTy := some el) (more := suffix) (r := r')
      fun e' h1 t u ht => by cases h1; exact hf t u ht
    rw [he]
    dsimp only
    rw [List.map_cons]
    have key : ∀ st : ZoneStep, (∃ I, st.sem val = .elems I ∧ ∀ x, σ.slot ty o x = some k → I x) →
        Hit σ o z ty (st.sem val :: (fieldsBelow σ el (some el) suffix).map (·.sem val)) none false
          ((σ.slotsPath ty ++ [k]) ++ r') := by
      rintro st ⟨I, hI, hx⟩
      rw [hI]
      exact Hit.step (st := .elems I) ⟨StateSetting.wild_of_element he, k, rfl, hx⟩ (fun o' z' _ _ => hb.1 o' z')
        fun h0 => ⟨by rw [hb.2 h0]; rfl, rfl, rfl⟩
    have any : ∃ I, ZoneStep.any.sem val = .elems I ∧ ∀ x, σ.slot ty o x = some k → I x := ⟨_, rfl, fun _ _ => trivial⟩
    cases len with
    | none =>
      refine key _ ?_
      exact any
    | some b =>
      cases sel with
      | window part =>
        obtain ⟨hwin, hbound⟩ := hlen b rfl
        obtain ⟨ks, hrow, hk⟩ := hks part rfl
        -- an offset below the older length that has the slot is the slot's in `a`
        have low : ∀ x, σ.slot ty o x = some k → x < val b → ∃ n, σ.measure ty "len" a = some n ∧ x < n ∧
            part ≠ "next" ∧ part ≠ "free" ∧ (part = "last" → x = n - 1) := by
          intro x hx hlt
          obtain ⟨_, _, h0, _⟩ := slot_within laws he hx
          obtain ⟨n, hn, hxn⟩ := hbound x h0 hlt
          exact ⟨n, hn, hxn, laws.window_parts ty a part idx ks x n k hrow hn (slot_back laws he hwin hx hn hxn) hk⟩
        refine key (if part == "next" || part == "free" then ZoneStep.span b none
          else if part == "last" then .span { b with off := b.off - 1 } none else .any) ?_
        split
        · next hpart =>
          refine ⟨_, rfl, fun x hx => ⟨Int.not_lt.1 fun hlt => ?_, fun _ h => by cases h⟩⟩
          obtain ⟨_, _, _, h1, h2, _⟩ := low x hx hlt
          simp only [Bool.or_eq_true, beq_iff_eq] at hpart
          rcases hpart with hpart | hpart
          · exact h1 hpart
          · exact h2 hpart
        · split
          · next hpart =>
            refine ⟨_, rfl, fun x hx => ⟨Int.not_lt.1 fun hlt => ?_, fun _ h => by cases h⟩⟩
            rw [hoff b] at hlt
            obtain ⟨n, hn, _, _, _, h3⟩ := low x hx (by omega)
            have h4 := h3 (beq_iff_eq.1 hpart)
            obtain ⟨_, _, h0, _⟩ := slot_within laws he hx
            obtain ⟨n', hn', hlt'⟩ := hbound (x + 1) (by omega) (by omega)
            rw [hn] at hn'
            cases hn'
            omega
          · exact any
      | _ =>
        refine key _ ?_
        exact any
  unfold RowPart at h
  unfold rowPart
  dsimp only at h hsel hword hends ⊢
  cases sel with
  | whole => exact absurd rfl hsel
  | measure m =>
    dsimp only at h ⊢
    have hp := hword m rfl h
    by_cases hm : m = "len"
    · rw [ite_eq_left (beq_iff_eq.2 hm)]
      subst hm
      show Hit σ o z ty [] (some ("len", fun x => ∀ bs, some ends = some bs → ∃ b ∈ bs, val b ≤ x)) false r
      refine .len hp fun x hx => ?_
      have hx : ∀ b ∈ ends, x < val b := fun b hb => Int.not_le.1 fun hle => hx fun bs he => by
        cases he
        exact ⟨b, hb, hle⟩
      by_cases h0 : 0 ≤ x
      · obtain ⟨⟨n, hn, h1⟩, n', hn', h2⟩ := hends rfl x h0 hx
        exact .inr ⟨n, n', hn, hn', h1, h2⟩
      · exact .inl (by rw [admits_neg _ (Int.not_le.1 h0), admits_neg _ (Int.not_le.1 h0)])
    · rw [ite_eq_right fun he => hm (beq_iff_eq.1 he)]
      show Hit σ o z ty [] (some (m, fun x => ∀ bs, (none : Option (List ZBound)) = some bs → ∃ b ∈ bs, val b ≤ x)) false r
      exact .word hp fun _ _ h => by cases h
  | _ => exact group (fun _ h => by cases h) h

/-- A place below some fields leads to a part below theirs. -/
theorem fields_below : ∀ (fs : List String) (o z : Owned) (ty el : σ.Ty) (t p : Path) (S : List ZStep) (w : Option ZWord),
    fieldsAt σ ty fs = some (t, el) → (∀ o' z', o.at? t = some o' → z.at? t = some z' → Hit σ o' z' el S w false p) →
    (p = [] → S = [] ∧ w = none) → Hit σ o z ty (fs.map .field ++ S) w false (t ++ p)
  | [], o, z, _, _, _, p, S, w, h, hh, _ => by
    cases h
    exact hh o z (Writes.at_nil o) (Writes.at_nil z)
  | f :: fs, o, z, ty, el, _, p, S, w, h, hh, hn => by
    obtain ⟨i, el1, t', h1, h2, rfl⟩ := fieldsAt_cons h
    refine Hit.step (t := [i]) (p := t' ++ p) (st := .field f) (field_part h1) (fun o' z' ho hz => ?_) fun he => ?_
    · refine fields_below fs o' z' el1 el t' p S w h2 (fun o2 z2 ho2 hz2 => hh o2 z2 ?_ ?_) hn
      · show o.at? ([i] ++ t') = _
        rw [rel_at?_append, ho]
        exact ho2
      · show z.at? ([i] ++ t') = _
        rw [rel_at?_append, hz]
        exact hz2
    · obtain ⟨h3, h4⟩ := List.append_eq_nil_iff.1 he
      obtain ⟨rfl, rfl⟩ := hn h4
      cases fs with
      | nil => exact ⟨rfl, rfl, rfl⟩
      | cons g fs =>
        obtain ⟨_, _, _, _, _, h5⟩ := fieldsAt_cons h2
        rw [h3] at h5
        cases h5

theorem under_steps (fs : List String) (z : Zone) :
    (z.under fs).steps.map (·.sem val) = fs.map .field ++ z.steps.map (·.sem val) := by
  unfold Zone.under
  rw [List.map_append, List.map_map]
  rfl

theorem rowPart_ne (laws : StateLaws σ) {idx : String → Option Int} {ty : σ.Ty} {a : Owned} {row : RowRegion} {r : Path}
    (h : RowPart σ idx ty a row r) (hsel : row.selection ≠ .whole) : r ≠ [] := by
  obtain ⟨path, sel, suffix⟩ := row
  have group : (∃ k el r', σ.element ty = some el ∧ r = (σ.slotsPath ty ++ [k]) ++ r' ∧
      (∀ t e, fieldsAt σ el (fieldSteps suffix) = some (t, e) → t <+: r') ∧
      ∀ part, sel = .window part → ∃ ks, σ.rowSlots ty a sel idx = some ks ∧ k ∈ ks) → r ≠ [] := by
    rintro ⟨k, _, r', _, rfl, _⟩
    simp
  unfold RowPart at h
  dsimp only at h hsel
  cases sel with
  | whole => exact absurd rfl hsel
  | measure m =>
    intro he
    rw [he] at h
    exact laws.measure_inside _ _ _ h
  | _ => exact group h

/-! ## A path below some fields -/

/-- A path that takes some fields holds in each content what its rest holds
below them, and touches there what lies below them. -/
theorem fields_split : ∀ (fs : List String) (ty el : σ.Ty) (t : Path) (q : List PathVal), fieldsAt σ ty fs = some (t, el) →
    Touches σ L ty (fs.map ZStep.field) none q → ∃ q', (∀ w : Owned, leaf σ L q w ty =
      match w.at? t with
      | some w' => leaf σ L q' w' el
      | none => 0) ∧ ∀ S x, Touches σ L el S x q' → Touches σ L ty (fs.map .field ++ S) x q
  | [], ty, _, _, q, h, _ => by
    cases h
    exact ⟨q, fun w => by simp only [Writes.at_nil], fun _ _ h => h⟩
  | f :: fs, ty, el, _, [], _, ht => by simp [Touches] at ht
  | f :: fs, ty, el, _, s :: q, h, ht => by
    obtain ⟨i, el1, t', h1, h2, rfl⟩ := fieldsAt_cons h
    simp only [List.map_cons, Touches] at ht
    obtain ⟨hm, el2, he, ht⟩ := ht
    have he' : el2 = el1 := by
      have h3 : (σ.field ty f).map (·.2) = some el2 := he
      rw [h1] at h3
      exact (Option.some.inj h3).symm
    subst he'
    obtain ⟨q', h3, h4⟩ := fields_split fs el2 el t' q h2 ht
    refine ⟨q', fun w => ?_, fun S x hx => ?_⟩
    · have hs : partStep L s = some (.field f) := hm
      have hat : w.at? (i :: t') = (w.at? [i]).bind fun y => y.at? t' := rel_at?_append w [i] t'
      rw [hat]
      cases ha : w.at? [i] with
      | none => simp only [leaf, hs, field_part (o := w) h1, ha, Option.bind_none]
      | some w' =>
        rw [leaf_step hs (field_part h1) ha]
        exact h3 w'
    · show Touches σ L ty (ZStep.field f :: (fs.map ZStep.field ++ S)) x (s :: q)
      simp only [Touches]
      exact ⟨hm, el2, he, h4 S x hx⟩

/-! ## What an operation table row leaves in a window -/

/-- What `StateLaws.row_keeps` says of a window `a` that a row leaves as `b`,
the row writing the entries `rows` of it. -/
structure RowKept (σ : StateSetting) (rows : List RowRegion) (ty : σ.Ty) (a b : Owned) : Prop where
  agg : a.tag?.isSome = true
  tag : a.tag? = b.tag?
  count : a.partCount = b.partCount
  words : ∀ (c : Owned) (q : LayoutQuery), c.tag? = a.tag? → c.partCount = a.partCount → ∀ d ∈ layoutPaths σ ty c q,
    rowsSpare σ rows ty a d = true → a.at? d = b.at? d
  parts : ∀ (s : ObservationStep) (p q : Path) (el el' : σ.Ty), s.part σ a ty = some (p, el) →
    s.part σ b ty = some (q, el') → rowsSpare σ rows ty a p = true → a.at? p = b.at? q
  slots : ∀ (z n n' : Int), (σ.element ty).isSome = true → σ.measure ty "len" a = some n →
    σ.measure ty "len" b = some n' → 0 ≤ z → z < n → z < n' → (σ.slot ty a z).isSome = true ∧ (σ.slot ty b z).isSome = true

/-- What an entry observes of the window it names has values of its types. -/
def Observed (σ : StateSetting) (idx : String → Option Int) (ty : σ.Ty) (a : Owned) (row : RowRegion) : Prop :=
  (row.parts σ idx ty (some a) false).all (fun part => part.typed && part.backed) = true

theorem writesPart_spec {row : RowRegion} (h : writesPart row = true) :
    row.path = [] ∧ row.suffix = [] ∧ row.selection ≠ .whole := by
  unfold writesPart at h
  simp only [Bool.and_eq_true, List.isEmpty_iff, bne_iff_ne, ne_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩

/-- A part apart from each part the entries write is spared. -/
theorem rows_spare {rows : List RowRegion} {ty : σ.Ty} {a : Owned} {p : Path}
    (hrows : ∀ row ∈ rows, writesPart row = true ∧ Observed σ (fun _ => none) ty a row)
    (h : ∀ row ∈ rows, ∀ r, RowPart σ (fun _ => none) ty a row r → pathsApart r p = true) :
    rowsSpare σ rows ty a p = true := by
  refine List.all_eq_true.2 fun row hr => List.all_eq_true.2 fun part hp => ?_
  obtain ⟨hw, ho⟩ := hrows row hr
  obtain ⟨hpath, _, hsel⟩ := writesPart_spec hw
  have h1 : (part.typed && part.backed) = true := List.all_eq_true.1 ho part hp
  show (part.typed && part.backed && (part.support || pathsApart part.path p)) = true
  rw [h1, Bool.true_and, Bool.or_eq_true]
  cases hs : part.support with
  | true => exact .inl rfl
  | false =>
    obtain ⟨t, cty, b, r, h2, h3, h4, h5⟩ := region_part _ (by rw [hpath]; rfl) hsel hp hs
    rw [hpath] at h2
    cases h2
    rw [Writes.at_nil] at h3
    cases h3
    rw [h4]
    exact .inr (h row hr r h5)

/-- A part of an entry that writes slots lies at or below one. -/
theorem rowPart_slots {idx : String → Option Int} {ty : σ.Ty} {a : Owned} {row : RowRegion} {r : Path}
    (h : RowPart σ idx ty a row r) (hsel : row.selection ≠ .whole) (hm : ∀ m, row.selection ≠ .measure m) :
    ∃ k el r', σ.element ty = some el ∧ r = (σ.slotsPath ty ++ [k]) ++ r' := by
  obtain ⟨path, sel, suffix⟩ := row
  unfold RowPart at h
  dsimp only at h hsel hm
  cases sel with
  | whole => exact absurd rfl hsel
  | measure m => exact absurd rfl (hm m)
  | _ =>
    obtain ⟨k, el, r', he, h, _⟩ := h
    exact ⟨k, el, r', he, h⟩

theorem rowPart_word {idx : String → Option Int} {ty : σ.Ty} {a : Owned} {row : RowRegion} {r : Path} {m : String}
    (h : RowPart σ idx ty a row r) (hm : row.selection = .measure m) : σ.measurePath ty a m = some r := by
  unfold RowPart at h
  rw [hm] at h
  exact h

theorem writesPart_positions {row : RowRegion} (h : writesPart row = true) : row.positions = [] := by
  unfold writesPart at h
  exact List.isEmpty_iff.1 (Bool.and_eq_true_iff.1 h).2

/-- The words that find a slot, in any content, are apart from the parts of
entries that write elements or the length. -/
theorem support_spared (laws : StateLaws σ) {rows : List RowRegion} {ty : σ.Ty} {a : Owned}
    (hrows : ∀ row ∈ rows, writesPart row = true ∧ Observed σ (fun _ => none) ty a row)
    (hm : ∀ row ∈ rows, ∀ m, row.selection = .measure m → m = "len") (c : Owned) (z : Int) {d : Path}
    (hd : d ∈ σ.layoutSupport ty c (.slot z)) : rowsSpare σ rows ty a d = true := by
  refine rows_spare hrows fun row hr r hp => ?_
  by_cases hs : ∃ m, row.selection = .measure m
  · obtain ⟨m, hs⟩ := hs
    have h1 := rowPart_word hp hs
    rw [hm row hr m hs] at h1
    exact laws.support_beside_len ty c z r ((laws.measure_path ty "len" c a).trans h1) d hd
  · obtain ⟨k, el, r', he, rfl⟩ := rowPart_slots hp (writesPart_spec (hrows row hr).1).2.2 fun m h => hs ⟨m, h⟩
    exact apart_extend r' (apart_extend [k] (laws.slots_beside ty el c none z he d (List.mem_append_right _ hd)))

/-- The one step of the place of a part that is some slots. -/
theorem rowPart_elems (laws : StateLaws σ) (hoff : ∀ b : ZBound, val { b with off := b.off - 1 } = val b - 1)
    {idx : String → Option Int} {ty el : σ.Ty} (he : σ.element ty = some el) {a : Owned} {row : RowRegion} {k : Nat}
    {r' : Path} (h : RowPart σ idx ty a row ((σ.slotsPath ty ++ [k]) ++ r')) (hw : writesPart row = true)
    (hsel : ∀ m, row.selection ≠ .measure m) {len : ZBound} {ends : List ZBound} (hlen : LenBound σ ty a (val len))
    {x : Int} (hx : σ.slot ty a x = some k) {q : List PathVal} :
    Touches σ L ty ((rowPart σ ty (some len) ends row).steps.map (·.sem val))
      ((rowPart σ ty (some len) ends row).wordAt val) (.sub x :: q) := by
  have hh := rowPart_hit (len := some len) (ends := ends) laws hoff h (writesPart_spec hw).2.2 (o := a) (z := a)
    (fun m hm _ => absurd hm (hsel m)) (fun hm => absurd hm (hsel _)) fun b hb => by
      cases hb
      exact ⟨.refl ty a, hlen⟩
  -- a hit of the slot at a place of one step holds the offset among the step's
  have key : ∀ {S : List ZStep} {w : Option ZWord} {p : Path}, Hit σ a a ty S w false p → ∀ I, S = [.elems I] →
      p = (σ.slotsPath ty ++ [k]) ++ r' → I x := by
    intro S w p h I hS hp
    cases h with
    | here => cases hS
    | word => cases hS
    | len => cases hS
    | slots _ hI =>
      cases hS
      exact hI x
    | @step _ _ _ _ st _ _ _ t p h1 _ _ =>
      cases hS
      obtain ⟨_, j, rfl, hI⟩ := h1
      refine hI x ?_
      rw [List.append_assoc, List.append_assoc] at hp
      have hj : j = k := (List.cons.inj (List.append_cancel_left hp)).1
      rw [hj]
      exact hx
  have hsteps : ∃ st : ZoneStep, (rowPart σ ty (some len) ends row).steps = [st] ∧
      (rowPart σ ty (some len) ends row).word = none ∧ ∃ I, st.sem val = .elems I := by
    obtain ⟨path, sel, suffix⟩ := row
    obtain ⟨_, hsuf, hwhole⟩ := writesPart_spec hw
    dsimp only at hsuf hwhole hsel
    subst hsuf
    have hbelow : fieldsBelow σ el (some el) [] = [] := by
      unfold fieldsBelow
      split <;> rfl
    unfold rowPart
    rw [he]
    dsimp only
    cases sel with
    | whole => exact absurd rfl hwhole
    | measure m => exact absurd rfl (hsel m)
    | window part =>
      dsimp only
      rw [hbelow]
      refine ⟨_, rfl, rfl, ?_⟩
      split
      · exact ⟨_, rfl⟩
      · split
        · exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
    | _ =>
      dsimp only
      rw [hbelow]
      exact ⟨_, rfl, rfl, _, rfl⟩
  obtain ⟨st, h1, h2, I, hI⟩ := hsteps
  have hI' : (rowPart σ ty (some len) ends row).steps.map (·.sem val) = [.elems I] := by
    rw [h1, List.map_cons, hI]
    rfl
  have h3 := key hh I hI' rfl
  unfold Zone.wordAt
  rw [hI', h2]
  exact ⟨⟨x, rfl, h3⟩, el, he, touches_here _ _⟩

/-- What an operation table row leaves in a window holds what the window held
along each path that touches no part the row writes. -/
theorem window_leaf (laws : StateLaws σ) (hoff : ∀ b : ZBound, val { b with off := b.off - 1 } = val b - 1)
    {rows : List RowRegion} {ty : σ.Ty} {a b : Owned} (K : RowKept σ rows ty a b)
    (hrows : ∀ row ∈ rows, writesPart row = true ∧ Observed σ (fun _ => none) ty a row) {len new : ZBound}
    (hlen : LenBound σ ty a (val len)) (hnew : LenBound σ ty b (val new)) {q : List PathVal}
    (hq : ∀ row ∈ rows, ¬ Touches σ L ty ((rowPart σ ty (some len) [len, new] row).steps.map (·.sem val))
      ((rowPart σ ty (some len) [len, new] row).wordAt val) q) : leaf σ L q b ty = leaf σ L q a ty := by
  have htop : topOf b = topOf a := by
    have h1 := K.agg
    have h2 := K.tag
    cases a with
    | agg ha t ps =>
      cases b with
      | agg hb t' ps' =>
        cases (Option.some.inj h2)
        rfl
      | _ => cases (show some t = none from h2)
    | _ => exact Bool.noConfusion (show false = true from h1)
  cases q with
  | nil =>
    show intLeaf b = intLeaf a
    rw [← topOf_int b, ← topOf_int a, htop]
  | cons s q =>
    -- a word the row writes is apart from what the path's first step reads, or is
    -- the length, below both values of which the step's offset lies
    have words : ∀ (k : Option String) (x : Int), (∀ m, readsWord σ L ty m s = σ.lookupReads ty k m) →
        (∀ d ∈ layoutPaths σ ty a (.lookup x k), rowsSpare σ rows ty a d = true) ∨
          ∃ y, s = .sub y ∧ y < val len ∧ y < val new := by
      intro k x hk
      by_cases hl : ∃ y, s = .sub y ∧ y < val len ∧ y < val new
      · exact .inr hl
      refine .inl fun d hd => rows_spare hrows fun row hr r hp => ?_
      have hnt := hq row hr
      obtain ⟨_, _, hsel⟩ := writesPart_spec (hrows row hr).1
      obtain ⟨path, sel, suffix⟩ := row
      have group : (∃ j el r', σ.element ty = some el ∧ r = (σ.slotsPath ty ++ [j]) ++ r' ∧
          (∀ t e, fieldsAt σ el (fieldSteps suffix) = some (t, e) → t <+: r') ∧
          ∀ part, sel = .window part → ∃ ks, σ.rowSlots ty a sel (fun _ => none) = some ks ∧ j ∈ ks) →
          pathsApart r d = true := by
        rintro ⟨j, el, r', he, rfl, _⟩
        exact apart_extend r' (apart_extend [j] (laws.slots_beside ty el a k x he d hd))
      unfold RowPart at hp
      unfold rowPart at hnt
      dsimp only at hp hsel hnt
      cases sel with
      | whole => exact absurd rfl hsel
      | measure m =>
        refine laws.lookup_reads ty a k x m r (Bool.eq_false_iff.2 fun h1 => ?_) hp d hd
        have hread : readsWord σ L ty m s = true := (hk m).trans h1
        refine hnt (show Touches σ L ty [] (some (m, fun x => ∀ bs, (if m == "len" then some [len, new] else none) =
          some bs → ∃ b ∈ bs, val b ≤ x)) (s :: q) from ⟨hread, fun y hy bs hbs => ?_⟩)
        by_cases hm : m = "len"
        · rw [ite_eq_left (beq_iff_eq.2 hm)] at hbs
          cases hbs
          refine Classical.byContradiction fun hno => hl ⟨y, hy, ?_, ?_⟩
          · exact Int.not_le.1 fun hle => hno ⟨len, List.mem_cons_self, hle⟩
          · exact Int.not_le.1 fun hle => hno ⟨new, List.mem_cons_of_mem _ List.mem_cons_self, hle⟩
        · rw [ite_eq_right fun he => hm (beq_iff_eq.1 he)] at hbs
          cases hbs
      | _ => exact group hp
    have layout : ∀ (k : Option String) (x : Int), (∀ d ∈ layoutPaths σ ty a (.lookup x k), rowsSpare σ rows ty a d = true) →
        SameLayout σ ty a b (.lookup x k) := fun k x h =>
      laws.layout_stable ty a b _ K.tag K.count fun d hd => K.words a (.lookup x k) rfl rfl d hd (h d hd)
    have sel : ∀ {n : Nat}, s = .sel n → ∀ (k : Option String), (∀ m, readsWord σ L ty m s = σ.lookupReads ty k m) →
        SameLayout σ ty a b (.lookup 0 k) := by
      intro n hs k hk
      rcases words k 0 hk with h | ⟨y, hy, _⟩
      · exact layout k 0 h
      · rw [hs] at hy
        cases hy
    -- a part both contents have at a step is spared, and holds one value
    have below : ∀ {os : ObservationStep} {t t' : Path} {el el' : σ.Ty}, os.part σ a ty = some (t, el) →
        os.part σ b ty = some (t', el') → el = el' → partStep L s = some os → rowsSpare σ rows ty a t = true →
        leaf σ L (s :: q) b ty = leaf σ L (s :: q) a ty := by
      intro os t t' el el' ha hb he hs hsp
      subst he
      simp only [leaf, hs, ha, hb]
      rw [K.parts os t t' el el ha hb hsp]
    cases hst : partStep L s with
    | none =>
      have hend : endLeaf σ L b ty s = endLeaf σ L a ty s := by
        cases s with
        | sub x => rfl
        | sel n =>
          have hm : ∀ m, (∀ m', readsWord σ L ty m' (.sel n) = σ.lookupReads ty (some m) m') →
              σ.measure ty m b = σ.measure ty m a := fun m h => by
            have h1 : SameLayout σ ty a b (.measure m) := sel rfl (some m) h
            exact h1.2.2.symm
          simp only [endLeaf]
          split
          · next m h => rw [hm m fun m' => by simp only [readsWord, h]]
          · rw [K.tag]
          · rw [← topOf_range b, ← topOf_range a, htop]
          · rw [← topOf_floatAt b, ← topOf_floatAt a, htop]
          · next m h => rw [hm m fun m' => by simp only [readsWord, h]]
          · rfl
      simp only [leaf, hst, hend]
    | some os =>
      -- a part of a step that is no subscript is beside each word and each slot
      have fixed : (∀ x, os ≠ .index x) → os.part σ b ty = os.part σ a ty →
          leaf σ L (s :: q) b ty = leaf σ L (s :: q) a ty := by
        intro hne hpart
        cases hp : os.part σ a ty with
        | none =>
          rw [hp] at hpart
          simp only [leaf, hst, hp, hpart]
        | some e =>
          obtain ⟨t, el⟩ := e
          rw [hp] at hpart
          refine below hp hpart rfl hst (rows_spare hrows fun row hr r hr' => ?_)
          have hnone : σ.element ty = none := Option.eq_none_iff_forall_ne_some.2 fun el' he => by
            obtain ⟨x, hx⟩ := (Writes.step_apart laws hp).2.2 (by rw [he]; rfl)
            exact hne x hx
          obtain ⟨_, _, hsel⟩ := writesPart_spec (hrows row hr).1
          obtain ⟨path, sl, suffix⟩ := row
          unfold RowPart at hr'
          dsimp only at hr' hsel
          cases sl with
          | whole => exact absurd rfl hsel
          | measure m =>
            have h1 := (Writes.step_apart laws hp).2.1 (.measure m) r
              (List.mem_append_left _ (by rw [hr']; exact List.mem_singleton.2 rfl))
            obtain ⟨h2, h3⟩ := Writes.pathsApart_iff.1 h1
            exact Writes.pathsApart_iff.2 ⟨h3, h2⟩
          | _ =>
            obtain ⟨_, _, _, he, _⟩ := hr'
            rw [hnone] at he
            cases he
      cases os with
      | index x =>
        have hs := partStep_index hst
        cases he : σ.element ty with
        | none => simp only [leaf, hst, ObservationStep.part, he]
        | some el =>
          have key : (σ.slot ty a x = none ∧ σ.slot ty b x = none) ∨
              ∃ i j, σ.slot ty a x = some i ∧ σ.slot ty b x = some j := by
            rcases words none x (fun m => by subst hs; rfl) with h | ⟨y, hy, h1, h2⟩
            · have h3 : SameLayout σ ty a b (.slot x) := layout none x h
              have h3 : σ.slot ty a x = σ.slot ty b x := h3.2
              cases ha : σ.slot ty a x with
              | none => exact .inl ⟨rfl, by rw [← h3, ha]⟩
              | some i => exact .inr ⟨i, i, rfl, by rw [← h3, ha]⟩
            · rw [hs] at hy
              cases hy
              by_cases h0 : 0 ≤ x
              · obtain ⟨n, hn, h3⟩ := hlen x h0 h1
                obtain ⟨n', hn', h4⟩ := hnew x h0 h2
                obtain ⟨h5, h6⟩ := K.slots x n n' (by rw [he]; rfl) hn hn' h0 h3 h4
                obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 h5
                obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 h6
                exact .inr ⟨i, j, hi, hj⟩
              · exact .inl ⟨(laws.slot_outside ty el a x he fun _ _ h => h0 h.1).1,
                  (laws.slot_outside ty el b x he fun _ _ h => h0 h.1).1⟩
          rcases key with ⟨ha, hb⟩ | ⟨i, j, ha, hb⟩
          · simp only [leaf, hst, ObservationStep.part, he, ha, hb]
          · have h1 : (ObservationStep.index x).part σ a ty = some (σ.slotsPath ty ++ [i], el) := by
              simp only [ObservationStep.part, he, ha]
              rfl
            have h2 : (ObservationStep.index x).part σ b ty = some (σ.slotsPath ty ++ [j], el) := by
              simp only [ObservationStep.part, he, hb]
              rfl
            refine below h1 h2 rfl hst (rows_spare hrows fun row hr r hr' => ?_)
            have hnt := hq row hr
            obtain ⟨hw, _⟩ := hrows row hr
            by_cases hm : ∃ m, row.selection = .measure m
            · obtain ⟨m, hm⟩ := hm
              have hr' := rowPart_word hr' hm
              have h3 := laws.slots_beside ty el a (some m) x he r
                (List.mem_append_left _ (by
                  show r ∈ (σ.measurePath ty a m).toList
                  rw [hr']
                  exact List.mem_singleton.2 rfl))
              obtain ⟨h4, h5⟩ := Writes.pathsApart_iff.1 (apart_extend [i] h3)
              exact Writes.pathsApart_iff.2 ⟨h5, h4⟩
            · have hm : ∀ m, row.selection ≠ .measure m := fun m h => hm ⟨m, h⟩
              obtain ⟨k, _, r', _, rfl⟩ := rowPart_slots hr' (writesPart_spec hw).2.2 hm
              by_cases hki : k = i
              · subst hki
                rw [hs] at hnt
                exact absurd (rowPart_elems laws hoff he hr' hw hm hlen ha) hnt
              · exact apart_extend r' (Writes.slotPath_apart ty hki)
      | payload u f =>
        exact fixed (fun _ h => by cases h) (by simp only [ObservationStep.part, K.tag])
      | _ => exact fixed (fun _ h => by cases h) rfl

/-- Parts entries write, replaced, leave the integers along each path that
touches none of them. -/
theorem region_leaf (laws : StateLaws σ) (hoff : ∀ b : ZBound, val { b with off := b.off - 1 } = val b - 1)
    {idx : String → Option Int} {R : RowRegion → Prop} {ty : σ.Ty} (hs : SlotsBeside σ ty) {a c : Owned}
    (h : Changed (fun r => ∃ row, R row ∧ RowPart σ idx ty a row r) a c)
    (hsel : ∀ row, R row → row.selection ≠ .whole) {len new : ZBound} (hlen : LenBound σ ty a (val len))
    (hnew : LenBound σ ty c (val new)) {q : List PathVal}
    (hq : ∀ row, R row → ¬ Touches σ L ty ((rowPart σ ty (some len) [len, new] row).steps.map (·.sem val))
      ((rowPart σ ty (some len) [len, new] row).wordAt val) q) : leaf σ L q c ty = leaf σ L q a ty := by
  refine hit_leaf laws hs h fun p hp => ?_
  obtain ⟨row, hr, hp⟩ := hp
  refine ⟨_, _, rowPart_hit (len := some len) (ends := [len, new]) laws hoff hp (hsel row hr) (fun _ _ h => h)
    (fun _ x h0 hx => ⟨hlen x h0 (hx _ List.mem_cons_self),
      hnew x h0 (hx _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩) (fun b hb => ?_), hq row hr⟩
  cases hb
  exact ⟨.refl ty a, hlen⟩

/-! ## A value whose window changes -/

/-- Changes below a part change what the part holds, and it still holds a
value. -/
theorem changed_child {t : Path} {R : Path → Prop} (hR : ∀ r, R r → r ≠ []) {o w : Owned}
    (h : Changed (fun p => ∃ r, p = t ++ r ∧ R r) o w) : ∀ {c : Owned}, o.at? t = some c →
      ∃ c', w.at? t = some c' ∧ Changed R c c' := by
  induction h with
  | refl => exact fun hc => ⟨_, hc, .refl _⟩
  | whole hp _ _ =>
    obtain ⟨r, he, hr⟩ := hp
    exact absurd (List.append_eq_nil_iff.1 he.symm).2 (hR r hr)
  | set hp _ hw _ ih =>
    intro c hc
    obtain ⟨r, rfl, hr⟩ := hp
    by_cases ht : t = []
    · subst ht
      rw [Writes.at_nil] at hc
      cases hc
      obtain ⟨c', h1, h2⟩ := ih (Writes.at_nil _)
      exact ⟨c', h1, .set hr (hR r hr) hw h2⟩
    · rcases Writes.put_child ht hw with ⟨h1, _⟩ | ⟨x, d, h1, h2, h3, h4⟩
      · exact absurd h1 (hR r hr)
      · rw [hc] at h1
        cases h1
        obtain ⟨c', h5, h6⟩ := ih h2
        exact ⟨c', h5, .set hr h3 h4 h6⟩

/-- Changes below a part leave each part apart from it. -/
theorem changed_apart {t u : Path} (hu : pathsApart t u = true) {o w : Owned}
    (h : Changed (fun p => ∃ r, p = t ++ r) o w) : w.at? u = o.at? u := by
  refine h.beside.beside u (fun p hp => ?_) fun _ h => h.elim
  obtain ⟨r, rfl⟩ := hp
  exact Writes.pathsApart_iff.1 (apart_extend r hu)

/-- Changes below the part some fields lead to leave the integers along each
path that does not take the fields. -/
theorem below_leaf (laws : StateLaws σ) {T cty : σ.Ty} (hs : SlotsBeside σ T) {P : List String} {t : Path}
    (hf : fieldsAt σ T P = some (t, cty)) {o w : Owned} (h : Changed (fun p => ∃ r, p = t ++ r) o w)
    {q : List PathVal} (hq : ¬ Touches σ L T (P.map ZStep.field) none q) : leaf σ L q w T = leaf σ L q o T := by
  refine hit_leaf laws hs h fun p hp => ?_
  obtain ⟨r, rfl⟩ := hp
  refine ⟨_, _, fields_below P o w T cty t r [] none hf (fun o' z' _ _ => .here o' z' cty r) fun _ => ⟨rfl, rfl⟩, ?_⟩
  rwa [List.append_nil]

/-- Fields that lead neither to nor below one another lead to parts apart. -/
theorem fields_apart (laws : StateLaws σ) (o : Owned) : ∀ {P Q : List String} {T cty cty' : σ.Ty} {t u : Path},
    fieldsApart P Q = true → fieldsAt σ T P = some (t, cty) → fieldsAt σ T Q = some (u, cty') → pathsApart t u = true
  | f :: P, g :: Q, T, _, _, _, _, h, hp, hq => by
    obtain ⟨i, el, t', h1, h2, rfl⟩ := fieldsAt_cons hp
    obtain ⟨j, el', u', h3, h4, rfl⟩ := fieldsAt_cons hq
    by_cases hfg : f = g
    · subst hfg
      rw [h1] at h3
      cases h3
      have h5 : fieldsApart P Q = true := by simpa [fieldsApart] using h
      obtain ⟨h6, h7⟩ := Writes.pathsApart_iff.1 (fields_apart laws o h5 h2 h4)
      exact Writes.pathsApart_iff.2 ⟨fun h => h6 (List.cons_prefix_cons.1 h).2, fun h => h7 (List.cons_prefix_cons.1 h).2⟩
    · have hij : i ≠ j := by
        rintro rfl
        exact hfg (ObservationStep.field.inj
          (laws.parts_distinct T o (.field f) (.field g) [i] el el' (field_part h1) (field_part h3)))
      exact Writes.pathsApart_iff.2 ⟨fun h => hij (List.cons_prefix_cons.1 h).1,
        fun h => hij (List.cons_prefix_cons.1 h).1.symm⟩
  | [], [], _, _, _, _, _, h, _, _ => Bool.noConfusion (show false = true from h)
  | [], _ :: _, _, _, _, _, _, h, _, _ => Bool.noConfusion (show false = true from h)
  | _ :: _, [], _, _, _, _, _, h, _, _ => Bool.noConfusion (show false = true from h)

theorem fields_append : ∀ {P Q : List String} {T ty el : σ.Ty} {t u : Path}, fieldsAt σ T P = some (t, ty) →
    fieldsAt σ ty Q = some (u, el) → fieldsAt σ T (P ++ Q) = some (t ++ u, el)
  | [], Q, _, _, _, _, _, h, h' => by
    cases h
    exact h'
  | f :: P, Q, T, ty, el, _, u, h, h' => by
    obtain ⟨i, el1, t', h1, h2, rfl⟩ := fieldsAt_cons h
    show fieldsAt σ T (f :: (P ++ Q)) = _
    unfold fieldsAt
    rw [h1]
    show (fieldsAt σ el1 (P ++ Q)).map _ = _
    rw [fields_append h2 h']
    rfl

theorem label_past : L[L.length]? = none := List.getElem?_eq_none (Nat.le_refl _)

/-- A step no label is listed for makes no step into a part. -/
theorem partStep_past : partStep L (.sel L.length) = none := by
  simp only [partStep, label_past]

theorem leaf_stop {s : PathVal} {q : List PathVal} {w : Owned} {ty : σ.Ty} (h : partStep L s = none)
    (hq : q.isEmpty = false) : leaf σ L (s :: q) w ty = 0 := by
  simp only [leaf, h, hq] <;> rfl

/-- The length a problem reads at the container some fields lead to bounds the
offsets the content there admits. -/
theorem len_bound {g : String → Mem} : ∀ (P : List String) (T cty : σ.Ty) (t : Path) (w c : Owned),
    fieldsAt σ T P = some (t, cty) → w.at? t = some c → LenBound σ cty c
      (leaf σ L (stepsOf L g (P.map .field) ++ [.sel ((labelAt L (.measure "len")).getD L.length)]) w T)
  | [], T, _, _, w, c, h, hc => by
    cases h
    rw [Writes.at_nil] at hc
    cases hc
    intro x h0 hx
    have hx : x < leaf σ L [.sel ((labelAt L (.measure "len")).getD L.length)] w T := hx
    cases hl : labelAt L (.measure "len") with
    | none =>
      rw [hl, Option.getD_none] at hx
      rw [leaf_end _ partStep_past] at hx
      simp only [endLeaf, label_past] at hx
      omega
    | some n =>
      rw [hl, Option.getD_some] at hx
      have h1 := labelAt_spec hl
      rw [leaf_end _ (by simp only [partStep, h1])] at hx
      simp only [endLeaf, h1] at hx
      cases hm : σ.measure T "len" w with
      | none =>
        rw [hm, Option.getD_none] at hx
        omega
      | some k =>
        rw [hm, Option.getD_some] at hx
        exact ⟨k, rfl, hx⟩
  | f :: P, T, cty, _, w, c, h, hc => by
    obtain ⟨i, el, t', h1, h2, rfl⟩ := fieldsAt_cons h
    have hat : w.at? (i :: t') = (w.at? [i]).bind fun y => y.at? t' := rel_at?_append w [i] t'
    rw [hat] at hc
    obtain ⟨w', hw, hc⟩ := Option.bind_eq_some_iff.1 hc
    have ih := len_bound (g := g) P el cty t' w' c h2 hc
    intro x h0 hx
    have hx : x < leaf σ L ((labelStep L (.field f)).getD (.sel L.length) ::
        (stepsOf L g (P.map .field) ++ [.sel ((labelAt L (.measure "len")).getD L.length)])) w T := hx
    cases hl : labelAt L (.field f) with
    | none =>
      have h3 : (labelStep L (.field f)).getD (.sel L.length) = .sel L.length := by
        simp only [labelStep, Label.ofStep, Option.bind_some, hl, Option.map_none, Option.getD_none]
      have hne : (stepsOf L g (P.map .field) ++
          [PathVal.sel ((labelAt L (.measure "len")).getD L.length)]).isEmpty = false := by
        cases stepsOf L g (P.map .field) <;> rfl
      rw [h3, leaf_stop partStep_past hne] at hx
      omega
    | some n =>
      have h3 : (labelStep L (.field f)).getD (.sel L.length) = .sel n := by
        simp only [labelStep, Label.ofStep, Option.bind_some, hl, Option.map_some, Option.getD_some]
      have h4 : partStep L (.sel n) = some (.field f) := by
        simp only [partStep, labelAt_spec hl]
      rw [h3, leaf_step h4 (field_part h1) hw] at hx
      exact ih x h0 hx

/-! ## The versions of one call -/

/-- What the version `w` holds, made from the version `w0` before the call by
the entries `ls`, and where `K` holds by what operation table rows leave: apart
from the entries' places, what `w0` holds, and at each place that is one of
theirs or apart from them all, the window `w0` holds there with the entries'
parts replaced, or as a row leaves it. -/
structure CallKeeps (σ : StateSetting) (L : Labels) (T : σ.Ty) (K : Prop) (w0 : Owned) (ls : List RowLink)
    (w : Owned) : Prop where
  rows : ∀ l ∈ ls, writesPart l.row = true ∧ ∃ t ty a, fieldsAt σ T l.place = some (t, ty) ∧ SlotsBeside σ ty ∧
    w0.at? t = some a ∧ Observed σ (fun _ => none) ty a l.row
  far : ∀ q, (∀ l ∈ ls, ¬ Touches σ L T (l.place.map ZStep.field) none q) → leaf σ L q w T = leaf σ L q w0 T
  held : ∀ P t ty a, fieldsAt σ T P = some (t, ty) → (∀ l ∈ ls, l.place = P ∨ fieldsApart l.place P = true) →
    w0.at? t = some a → ∃ c, w.at? t = some c ∧
      (Changed (fun r => ∃ row, (∃ l ∈ ls, l.place = P ∧ l.row = row) ∧ RowPart σ (fun _ => none) ty a row r) a c ∨
        K ∧ ∃ rows : List RowRegion, (∀ row ∈ rows, ∃ l ∈ ls, l.place = P ∧ l.row = row) ∧ RowKept σ rows ty a c)

theorem CallKeeps.start (T : σ.Ty) (K : Prop) (w0 : Owned) : CallKeeps σ L T K w0 [] w0 where
  rows := fun _ h => by cases h
  far := fun _ _ => rfl
  held := fun _ _ _ a _ _ ha => ⟨a, ha, .inl (.refl a)⟩

theorem CallKeeps.weaken {T : σ.Ty} {w0 w : Owned} {ls : List RowLink} (C : CallKeeps σ L T False w0 ls w) :
    CallKeeps σ L T True w0 ls w where
  rows := C.rows
  far := C.far
  held := fun P t ty a h1 h2 h3 => by
    obtain ⟨c, h4, h5⟩ := C.held P t ty a h1 h2 h3
    exact ⟨c, h4, h5.imp_right fun h => h.1.elim⟩

/-- An entry replaces its parts of its window. -/
theorem CallKeeps.region (laws : StateLaws σ) {T : σ.Ty} (hs : SlotsBeside σ T) {w0 w z : Owned} {ls : List RowLink}
    (C : CallKeeps σ L T False w0 ls w) {l : RowLink} (hw : writesPart l.row = true) {t : Path} {ty : σ.Ty} {a : Owned}
    (hf : fieldsAt σ T l.place = some (t, ty)) (hty : SlotsBeside σ ty) (ha : w0.at? t = some a)
    (ho : Observed σ (fun _ => none) ty a l.row)
    (h : Changed (fun p => ∃ r, p = t ++ r ∧ RowPart σ (fun _ => none) ty a l.row r) w z) :
    CallKeeps σ L T False w0 (l :: ls) z := by
  have hb : Changed (fun p => ∃ r, p = t ++ r) w z := h.mono fun p hp => by
    obtain ⟨r, he, _⟩ := hp
    exact ⟨r, he⟩
  refine ⟨fun l' hl => ?_, fun q hq => ?_, fun P t' ty' a' hP hl ha' => ?_⟩
  · rcases List.mem_cons.1 hl with rfl | hl
    · exact ⟨hw, t, ty, a, hf, hty, ha, ho⟩
    · exact C.rows l' hl
  · exact (below_leaf laws hs hf hb (hq l List.mem_cons_self)).trans
      (C.far q fun l' hl => hq l' (List.mem_cons_of_mem _ hl))
  · obtain ⟨c, hc, hch⟩ := C.held P t' ty' a' hP (fun l' h => hl l' (List.mem_cons_of_mem _ h)) ha'
    have hch := hch.resolve_right fun h => h.1
    have more : ∀ r, (∃ row, (∃ l ∈ ls, l.place = P ∧ l.row = row) ∧ RowPart σ (fun _ => none) ty' a' row r) →
        ∃ row, (∃ l' ∈ l :: ls, l'.place = P ∧ l'.row = row) ∧ RowPart σ (fun _ => none) ty' a' row r := by
      rintro r ⟨row, ⟨l', h1, h2⟩, h3⟩
      exact ⟨row, ⟨l', List.mem_cons_of_mem _ h1, h2⟩, h3⟩
    rcases hl l List.mem_cons_self with he | hap
    · subst he
      rw [hf] at hP
      cases hP
      rw [ha] at ha'
      cases ha'
      obtain ⟨c', h1, h2⟩ := changed_child (fun r hr => rowPart_ne laws hr (writesPart_spec hw).2.2) h hc
      exact ⟨c', h1, .inl ((hch.mono more).trans (h2.mono fun r hr => ⟨l.row, ⟨l, List.mem_cons_self, rfl, rfl⟩, hr⟩))⟩
    · refine ⟨c, ?_, .inl (hch.mono more)⟩
      rw [changed_apart (fields_apart laws w0 hap hf hP) hb]
      exact hc

/-- What `Owned.putPart` leaves. -/
theorem putPart_spec {b w z : Owned} {t : Path} (h : b.putPart t w = some z) :
    z.at? t = some b ∧ Changed (fun p => ∃ r, p = t ++ r) w z := by
  unfold Owned.putPart at h
  split at h
  · next hb =>
    cases h
    exact ⟨hb, .refl _⟩
  · split at h
    · next he =>
      cases h
      rw [List.isEmpty_iff.1 he]
      exact ⟨Writes.at_nil _, .whole ⟨[], rfl⟩ (.refl _)⟩
    · next he =>
      obtain ⟨i, rest, rfl⟩ := List.exists_cons_of_ne_nil fun h0 : t = [] => he (by rw [h0]; rfl)
      exact ⟨(setAt_reads rest i _ _ _ h).1, .set ⟨[], (List.append_nil _).symm⟩ (List.cons_ne_nil _ _) h (.refl _)⟩

/-- An operation table row leaves a window as the setting says. -/
theorem CallKeeps.stored (laws : StateLaws σ) {T : σ.Ty} (hs : SlotsBeside σ T) {w0 w z : Owned} {ls : List RowLink}
    (C : CallKeeps σ L T True w0 ls w) {P : List String} {t : Path} {ty : σ.Ty} {a b : Owned} {rows : List RowRegion}
    (hf : fieldsAt σ T P = some (t, ty)) (hl : ∃ l ∈ ls, l.place = P)
    (hrows : ∀ row ∈ rows, ∃ l ∈ ls, l.place = P ∧ l.row = row) (ha : w0.at? t = some a) (hk : RowKept σ rows ty a b)
    (hput : b.putPart t w = some z) : CallKeeps σ L T True w0 ls z := by
  obtain ⟨hat, hb⟩ := putPart_spec hput
  obtain ⟨l0, hl0, he0⟩ := hl
  refine ⟨C.rows, fun q hq => ?_, fun P' t' ty' a' hP hl ha' => ?_⟩
  · refine (below_leaf laws hs hf hb ?_).trans (C.far q hq)
    rw [← he0]
    exact hq l0 hl0
  · rcases hl l0 hl0 with he | hap
    · rw [he0] at he
      subst he
      rw [hf] at hP
      cases hP
      rw [ha] at ha'
      cases ha'
      exact ⟨b, hat, .inr ⟨trivial, rows, hrows, hk⟩⟩
    · rw [he0] at hap
      rw [changed_apart (fields_apart laws w0 hap hf hP) hb]
      exact C.held P' t' ty' a' hP hl ha'

/-- A version of a call holds what the version before it holds along each path
that touches no part the call's entries write. -/
theorem CallKeeps.kept (laws : StateLaws σ) (hoff : ∀ b : ZBound, val { b with off := b.off - 1 } = val b - 1)
    {T : σ.Ty} {K : Prop} {w0 w : Owned} {ls : List RowLink} (C : CallKeeps σ L T K w0 ls w)
    (hap : ∀ l ∈ ls, ∀ l' ∈ ls, l.place = l'.place ∨ fieldsApart l.place l'.place = true)
    {len new : List String → ZBound}
    (hlen : ∀ P t ty c, fieldsAt σ T P = some (t, ty) → w0.at? t = some c → LenBound σ ty c (val (len P)))
    (hnew : ∀ P t ty c, fieldsAt σ T P = some (t, ty) → w.at? t = some c → LenBound σ ty c (val (new P)))
    {q : List PathVal} (hq : ∀ l ∈ ls, ∀ t ty, fieldsAt σ T l.place = some (t, ty) → ¬ Zone.touched σ L val T
      ((rowPart σ ty (some (len l.place)) [len l.place, new l.place] l.row).under l.place) q) :
    leaf σ L q w T = leaf σ L q w0 T := by
  by_cases hex : ∃ l ∈ ls, Touches σ L T (l.place.map ZStep.field) none q
  · obtain ⟨l, hl, ht⟩ := hex
    obtain ⟨_, t, ty, a, hf, hty, ha, _⟩ := C.rows l hl
    obtain ⟨c, hc, hch⟩ := C.held l.place t ty a hf (fun l' h => hap l' h l hl) ha
    obtain ⟨q', h1, h2⟩ := fields_split l.place T ty t q hf ht
    rw [h1 w, h1 w0, hc, ha]
    dsimp only
    -- the entries of the window, none of whose parts the rest of the path touches
    have hq' : ∀ row, (∃ l' ∈ ls, l'.place = l.place ∧ l'.row = row) →
        (writesPart row = true ∧ Observed σ (fun _ => none) ty a row) ∧ ¬ Touches σ L ty
          ((rowPart σ ty (some (len l.place)) [len l.place, new l.place] row).steps.map (·.sem val))
          ((rowPart σ ty (some (len l.place)) [len l.place, new l.place] row).wordAt val) q' := by
      rintro row ⟨l', hl', he, rfl⟩
      obtain ⟨hw, t2, ty2, a2, hf2, _, ha2, ho⟩ := C.rows l' hl'
      have h3 := hq l' hl' t ty (by rw [he]; exact hf)
      rw [he] at hf2 h3
      rw [hf] at hf2
      cases hf2
      rw [ha] at ha2
      cases ha2
      refine ⟨⟨hw, ho⟩, fun h => h3 ?_⟩
      unfold Zone.touched
      rw [under_steps]
      exact h2 _ _ h
    rcases hch with hch | ⟨_, rows, hrows, hk⟩
    · exact region_leaf laws hoff hty hch (fun row hr => (writesPart_spec (hq' row hr).1.1).2.2)
        (hlen l.place t ty a hf ha) (hnew l.place t ty c hf hc) fun row hr => (hq' row hr).2
    · exact window_leaf laws hoff hk (fun row hr => (hq' row (hrows row hr)).1) (hlen l.place t ty a hf ha)
        (hnew l.place t ty c hf hc) fun row hr => (hq' row (hrows row hr)).2
  · exact C.far q fun l hl ht => hex ⟨l, hl, ht⟩

/-! ## A window below a path that leads to one place -/

section Steady

/-- Whether concrete steps are the ones a symbolic path takes. -/
def Takes (L : Labels) (sub : String → Int) : SPath → List PathVal → Prop
  | [], p => p = []
  | s :: P, pv :: p => partStep L pv = some (obsStep sub s) ∧ Takes L sub P p
  | _ :: _, [] => False

variable {sub : String → Int}

theorem exact_takes : ∀ (P : SPath) (ty : σ.Ty) (q : List PathVal), Touches σ L ty (P.map (exactStep sub)) none q →
    ∃ p q', q = p ++ q' ∧ Takes L sub P p
  | [], _, q, _ => ⟨[], q, rfl, rfl⟩
  | _ :: _, _, [], h => by simp [Touches] at h
  | s :: P, ty, pv :: q, h => by
    simp only [List.map_cons, Touches] at h
    obtain ⟨hm, el, _, h⟩ := h
    obtain ⟨p, q', rfl, hp⟩ := exact_takes P el q h
    refine ⟨pv :: p, q', rfl, ?_, hp⟩
    cases s with
    | field f => exact hm
    | payload u f => exact hm
    | index x =>
      obtain ⟨z, rfl, hz⟩ := hm
      have hz : z = sub x := hz
      rw [hz]
      rfl

/-- A step of such a path finds the same part in every content, or none. -/
theorem steady_part (laws : StateLaws σ) {s : SStep} {P : SPath} {a : Option Owned} {ty el : σ.Ty} {t : Path}
    (ha : steady σ ty (s :: P) = true) (h : stepPart σ sub a ty s = some (t, el)) : steady σ el P = true ∧
      ∀ (o : Owned) (e : Path × σ.Ty), (obsStep sub s).part σ o ty = some e → e = (t, el) := by
  cases s with
  | field f =>
    obtain ⟨i, hf, rfl⟩ := stepPart_lies h
    refine ⟨steady_cons ha (.inl ⟨f, i, rfl, hf⟩), fun o e he => ?_⟩
    have h3 : (ObservationStep.field f).part σ o ty = some e := he
    rw [field_part hf] at h3
    exact (Option.some.inj h3).symm
  | payload u f => cases ha
  | index x =>
    have hoff : slotIsOffset σ ty = true := by
      unfold steady at ha
      exact (Bool.and_eq_true_iff.1 ha).1
    obtain ⟨a', rfl, h3⟩ := Option.bind_eq_some_iff.1 h
    have h3 : (ObservationStep.index (sub x)).part σ a' ty = some (t, el) := h3
    simp only [ObservationStep.part] at h3
    split at h3
    · next el' k he hk =>
      cases h3
      refine ⟨steady_cons ha (.inr ⟨x, rfl, he⟩), fun o e hp => ?_⟩
      have hp : (ObservationStep.index (sub x)).part σ o ty = some e := hp
      simp only [ObservationStep.part] at hp
      split at hp
      · next el2 k2 he2 hk2 =>
        cases hp
        have h4 := (offset_slot laws hoff hk2).trans (offset_slot laws hoff hk).symm
        have h5 : k2 = k := Int.ofNat.inj h4
        rw [he] at he2
        cases he2
        rw [h5]
      · cases hp
    · cases h3

/-- The same after a change below the part. -/
theorem steady_same (laws : StateLaws σ) {s : SStep} {P : SPath} {a : Option Owned} {ty el : σ.Ty} {t r : Path}
    {o m : Owned} {y : Option Owned} (ha : steady σ ty (s :: P) = true) (h : stepPart σ sub a ty s = some (t, el))
    (hw : o.setAt (t ++ r) y = some m) : (obsStep sub s).part σ m ty = (obsStep sub s).part σ o ty := by
  cases s with
  | field f => rfl
  | payload u f => cases ha
  | index x =>
    have hne := stepLies_ne (stepPart_lies h)
    obtain ⟨he, k, rfl⟩ := stepPart_lies h
    have hk := Writes.keeps_of_setAt laws ty hne hw
    have h5 : σ.slot ty o (sub x) = σ.slot ty m (sub x) :=
      (hk.layout (.slot (sub x)) fun d hd => apart_extend [k] (laws.wild_slots_beside ty el o none (sub x) he d hd)).2
    simp only [obsStep, ObservationStep.part, h5]

/-- A change below the part such a path leads to leaves what the path reaches. -/
theorem steady_reach (laws : StateLaws σ) : ∀ (P : SPath) (p : List PathVal) (a : Option Owned) (o m : Owned)
    (y : Option Owned) (ty el : σ.Ty) (t r : Path), Takes L sub P p → steady σ ty P = true →
    leadPath σ sub a ty P = some (t, el) → o.setAt (t ++ r) y = some m → reach σ L p m ty = reach σ L p o ty
  | [], p, _, _, _, _, _, _, _, _, hp, _, _, _ => by
    have hp : p = [] := hp
    subst hp
    rfl
  | _ :: _, [], _, _, _, _, _, _, _, _, hp, _, _, _ => (show False from hp).elim
  | s :: P, pv :: p, a, o, m, y, ty, el, _, r, hp, ha, hl, hw => by
    obtain ⟨hs, hp⟩ := hp
    obtain ⟨t1, el1, t2, h1, h2, rfl⟩ := lead_some hl
    have hne := stepLies_ne (stepPart_lies h1)
    rw [List.append_assoc] at hw
    obtain ⟨h3, h4⟩ := steady_part laws ha h1
    have h5 := steady_same laws ha h1 hw
    unfold reach
    simp only [hs, h5]
    cases hpt : (obsStep sub s).part σ o ty with
    | none => rfl
    | some e =>
      cases h4 o e hpt
      dsimp only
      by_cases hemp : p.isEmpty = true
      · simp only [hemp, ↓reduceIte]
      · have hP : P ≠ [] := by
          rintro rfl
          have hp : p = [] := hp
          exact hemp (by rw [hp]; rfl)
        have ht2 := lead_ne hP h2
        rcases Writes.put_child hne hw with ⟨h6, _⟩ | ⟨c, d, h6, h7, _, h8⟩
        · exact absurd (List.append_eq_nil_iff.1 h6).1 ht2
        · simp only [Bool.not_eq_true] at hemp
          simp only [hemp, h6, h7, Bool.false_eq_true, ↓reduceIte]
          rw [steady_reach laws P p _ c d y el1 el t2 r hp h3 h2 h8]

theorem changed_reach (laws : StateLaws σ) {P : SPath} {p : List PathVal} {a : Option Owned} {ty el : σ.Ty} {t : Path}
    (hp : Takes L sub P p) (ha : steady σ ty P = true) (hl : leadPath σ sub a ty P = some (t, el)) {o w : Owned}
    (h : Changed (fun x => ∃ r, x = t ++ r) o w) : reach σ L p w ty = reach σ L p o ty := by
  induction h with
  | refl => rfl
  | set hr _ hw _ ih =>
    obtain ⟨r, rfl⟩ := hr
    exact ih.trans (steady_reach laws P p a _ _ _ ty el t r hp ha hl hw)
  | whole hr _ ih =>
    obtain ⟨r, hr⟩ := hr
    have ht := (List.append_eq_nil_iff.1 hr.symm).1
    have hP : P = [] := Classical.byContradiction fun h => lead_ne h hl ht
    subst hP
    have hp : p = [] := hp
    subst hp
    rfl

/-- What such a path reaches in a content is where it leads in any. -/
theorem steady_at (laws : StateLaws σ) : ∀ (P : SPath) (p : List PathVal) (a : Option Owned) (o : Owned)
    (ty el el' : σ.Ty) (t t' : Path), Takes L sub P p → steady σ ty P = true → leadPath σ sub a ty P = some (t, el) →
    reach σ L p o ty = some (t', el') → t' = t ∧ el' = el
  | [], p, _, _, ty, _, el', _, t', hp, _, hl, h => by
    have hp : p = [] := hp
    subst hp
    cases hl
    cases (show some (([] : Path), ty) = some (t', el') from h)
    exact ⟨rfl, rfl⟩
  | _ :: _, [], _, _, _, _, _, _, _, hp, _, _, _ => (show False from hp).elim
  | s :: P, pv :: p, a, o, ty, el, el', _, t', hp, ha, hl, h => by
    obtain ⟨hs, hp⟩ := hp
    obtain ⟨t1, el1, t2, h1, h2, rfl⟩ := lead_some hl
    obtain ⟨h3, h4⟩ := steady_part laws ha h1
    unfold reach at h
    simp only [hs] at h
    cases hpt : (obsStep sub s).part σ o ty with
    | none =>
      rw [hpt] at h
      cases h
    | some e =>
      cases h4 o e hpt
      rw [hpt] at h
      dsimp only at h
      split at h
      · next hemp =>
        have hp0 : p = [] := List.isEmpty_iff.1 hemp
        subst hp0
        cases P with
        | nil =>
          cases h2
          cases h
          exact ⟨(List.append_nil _).symm, rfl⟩
        | cons s' P => exact (show False from hp).elim
      · cases hc : o.at? t1 with
        | none =>
          rw [hc] at h
          cases h
        | some c =>
          rw [hc] at h
          dsimp only at h
          obtain ⟨⟨t3, el3⟩, h5, h6⟩ := Option.map_eq_some_iff.1 h
          cases h6
          obtain ⟨rfl, rfl⟩ := steady_at laws P p _ c el1 el _ t2 t3 hp h3 h2 h5
          exact ⟨rfl, rfl⟩

/-- A path that reaches nothing holds 0. -/
theorem leaf_unreached : ∀ (P : SPath) (p q : List PathVal) (w : Owned) (ty : σ.Ty), Takes L sub P p →
    reach σ L p w ty = none → leaf σ L (p ++ q) w ty = 0
  | [], p, _, _, ty, hp, h => by
    have hp : p = [] := hp
    subst hp
    cases (show some (([] : Path), ty) = none from h)
  | _ :: _, [], _, _, _, hp, _ => (show False from hp).elim
  | s :: P, pv :: p, q, w, ty, hp, h => by
    obtain ⟨hs, hp⟩ := hp
    unfold reach at h
    simp only [hs] at h
    rw [List.cons_append]
    cases hpt : (obsStep sub s).part σ w ty with
    | none => simp only [leaf, hs, hpt]
    | some e =>
      obtain ⟨t1, el1⟩ := e
      rw [hpt] at h
      dsimp only at h
      split at h
      · cases h
      · cases hc : w.at? t1 with
        | none => simp only [leaf, hs, hpt, hc]
        | some c =>
          rw [hc] at h
          rw [leaf_step hs hpt hc]
          exact leaf_unreached P p q c el1 hp (Option.map_eq_none_iff.1 h)

theorem below_steps (P : SPath) (z : Zone) :
    (z.below P).steps.map (·.sem val) = (prefixSteps P).map (·.sem val) ++ z.steps.map (·.sem val) := by
  unfold Zone.below
  exact List.map_append

/-- A path that takes such steps and then touches a place touches the place
below them. -/
theorem takes_touches (hval : ∀ x, val { names := [x] } = sub x ∧ val (ZBound.next { names := [x] }) = sub x + 1) :
    ∀ (P : SPath) (p : List PathVal) (a : Option Owned) (ty el : σ.Ty) (t : Path) (S : List ZStep) (w : Option ZWord)
      (q : List PathVal), Takes L sub P p → steady σ ty P = true → leadPath σ sub a ty P = some (t, el) →
      StateLaws σ → Touches σ L el S w q → Touches σ L ty ((prefixSteps P).map (·.sem val) ++ S) w (p ++ q)
  | [], p, _, _, _, _, _, _, _, hp, _, hl, _, h => by
    have hp : p = [] := hp
    subst hp
    cases hl
    exact h
  | _ :: _, [], _, _, _, _, _, _, _, hp, _, _, _, _ => (show False from hp).elim
  | s :: P, pv :: p, a, ty, el, _, S, w, q, hp, ha, hl, laws, h => by
    obtain ⟨hs, hp⟩ := hp
    obtain ⟨t1, el1, t2, h1, h2, rfl⟩ := lead_some hl
    obtain ⟨h3, _⟩ := steady_part laws ha h1
    have ih := takes_touches hval P p _ el1 el t2 S w q hp h3 h2 laws h
    cases s with
    | field f =>
      obtain ⟨i, hf, rfl⟩ := stepPart_lies h1
      show Touches σ L ty (ZStep.field f :: ((prefixSteps P).map (·.sem val) ++ S)) w (pv :: (p ++ q))
      simp only [Touches]
      exact ⟨hs, el1, by simp only [stepTy, hf, Option.map_some], ih⟩
    | payload u f => cases ha
    | index x =>
      have he : σ.element ty = some el1 := by
        obtain ⟨a', _, h4⟩ := Option.bind_eq_some_iff.1 h1
        simp only [ObservationStep.part] at h4
        split at h4
        · next he _ =>
          cases h4
          exact he
        · cases h4
      show Touches σ L ty (ZoneStep.sem val (.exactly { names := [x] }) :: ((prefixSteps P).map (·.sem val) ++ S)) w
        (pv :: (p ++ q))
      simp only [ZoneStep.exactly, ZoneStep.sem, Touches]
      refine ⟨⟨sub x, partStep_index hs, ?_, fun b hb => ?_⟩, el1, he, ih⟩
      · rw [(hval x).1]
        exact Int.le_refl _
      · cases hb
        rw [(hval x).2]
        omega

/-- Two contents that differ below such a path alone hold the same integer
along a path that touches none of the places below it, where the windows there
do. -/
theorem below_steady (laws : StateLaws σ)
    (hval : ∀ x, val { names := [x] } = sub x ∧ val (ZBound.next { names := [x] }) = sub x + 1) {T el : σ.Ty}
    (hs : SlotsBeside σ T) {P : SPath} {a0 : Option Owned} {t : Path} (ha : steady σ T P = true)
    (hl : leadPath σ sub a0 T P = some (t, el)) {w0 z a c : Owned} (hch : Changed (fun x => ∃ r, x = t ++ r) w0 z)
    (h0 : w0.at? t = some a) (h1 : z.at? t = some c) {zs : List Zone} {q : List PathVal}
    (hq : ∀ x ∈ zs, ¬ (x.below P).touched σ L val T q)
    (hwin : ∀ q', (∀ x ∈ zs, ¬ Touches σ L el (x.steps.map (·.sem val)) (x.wordAt val) q') →
      leaf σ L q' c el = leaf σ L q' a el) : leaf σ L q z T = leaf σ L q w0 T := by
  by_cases hT : Touches σ L T (P.map (exactStep sub)) none q
  · obtain ⟨p, q', rfl, hp⟩ := exact_takes P T q hT
    have hr := changed_reach laws hp ha hl hch
    cases hreach : reach σ L p w0 T with
    | none => rw [leaf_unreached P p q' z T hp (hr.trans hreach), leaf_unreached P p q' w0 T hp hreach]
    | some e =>
      obtain ⟨t', el'⟩ := e
      obtain ⟨rfl, rfl⟩ := steady_at laws P p a0 w0 T el el' t t' hp ha hl hreach
      rw [leaf_reach p q' z c T _ _ (hr.trans hreach) h1, leaf_reach p q' w0 a T _ _ hreach h0]
      refine hwin q' fun x hx ht => hq x hx ?_
      unfold Zone.touched
      rw [below_steps]
      exact takes_touches hval P p a0 T _ _ _ _ q' hp ha hl laws ht
  · refine hit_leaf laws hs hch fun x hx => ?_
    obtain ⟨r, rfl⟩ := hx
    exact ⟨_, _, steady_hit laws P a0 w0 z T el t r ha hl, hT⟩

/-- The length a problem reads at the container such a path leads to bounds the
offsets the content there admits. -/
theorem len_along (laws : StateLaws σ) {g : String → Mem} : ∀ (P : SPath) (a : Option Owned) (T el : σ.Ty) (t : Path)
    (w c : Owned), steady σ T P = true → leadPath σ (fun x => g x []) a T P = some (t, el) → w.at? t = some c →
    LenBound σ el c (leaf σ L (stepsOf L g P ++ [.sel ((labelAt L (.measure "len")).getD L.length)]) w T)
  | [], _, T, _, _, w, c, _, hl, hc => by
    cases hl
    exact len_bound (g := g) [] T T [] w c rfl hc
  | s :: P, a, T, el, _, w, c, ha, hl, hc => by
    obtain ⟨t1, el1, t2, h1, h2, rfl⟩ := lead_some hl
    obtain ⟨h3, h4⟩ := steady_part laws ha h1
    rw [rel_at?_append] at hc
    obtain ⟨w', hw, hc⟩ := Option.bind_eq_some_iff.1 hc
    have ih := len_along laws (g := g) P _ el1 el t2 w' c h3 h2 hc
    intro x h0 hx
    have hpv : ∃ pv, stepsOf L g (s :: P) = pv :: stepsOf L g P ∧
        (partStep L pv = none ∨ partStep L pv = some (obsStep (fun x => g x []) s)) := by
      cases s with
      | index y => exact ⟨.sub (g y []), rfl, .inr rfl⟩
      | payload u f => cases ha
      | field f =>
        refine ⟨(labelStep L (.field f)).getD (.sel L.length), rfl, ?_⟩
        cases hn : labelAt L (.field f) with
        | none =>
          left
          simp only [labelStep, Label.ofStep, Option.bind_some, hn, Option.map_none, Option.getD_none]
          exact partStep_past
        | some n =>
          right
          simp only [labelStep, Label.ofStep, Option.bind_some, hn, Option.map_some, Option.getD_some, partStep,
            labelAt_spec hn, obsStep]
    obtain ⟨pv, he, hpv⟩ := hpv
    rw [he, List.cons_append] at hx
    rcases hpv with hpv | hpv
    · rw [leaf_stop hpv (by cases stepsOf L g P <;> rfl)] at hx
      omega
    · cases hp : (obsStep (fun x => g x []) s).part σ w T with
      | none =>
        simp only [leaf, hpv, hp] at hx
        omega
      | some e =>
        cases h4 w e hp
        rw [leaf_step hpv hp hw] at hx
        exact ih x h0 hx

end Steady

/-- A part that could be set can be set after changes at and below it: the value
it is a part of keeps its number of parts, or its rule for absent keys. -/
theorem room_kept {q : Path} {i : Nat} {y : Option Owned} {o w : Owned}
    (h : Changed (fun x => ∃ r, x = (q ++ [i]) ++ r) o w) :
    (∃ c, o.at? q = some c ∧ (c.setAt [i] y).isSome = true) → ∃ c, w.at? q = some c ∧ (c.setAt [i] y).isSome = true := by
  induction h with
  | refl => exact id
  | set hr _ hw _ ih =>
    rintro ⟨c, hc, hi⟩
    obtain ⟨r, rfl⟩ := hr
    rw [List.append_assoc] at hw
    obtain ⟨c', d, h1, h2, h3⟩ := StateProof.setAt_above q i r _ _ _ hw
    rw [hc] at h1
    cases h1
    refine ih ⟨d, h2, ?_⟩
    have same := CallWrites.setAt_writeShape h3
    cases c with
    | agg hp t ps =>
      cases d with
      | agg hp' t' qs =>
        have len : ps.length = qs.length := (WriteShape.agg.inj (Option.some.inj same)).2.2
        have bound : i < ps.length := by simpa [Owned.setAt, set?_isSome] using hi
        exact StateProof.setAt_lt (c := .agg hp' t' qs) (show i < qs.length from len ▸ bound) y
      | _ => simp [Owned.writeShape] at same
    | keyed s =>
      cases d with
      | keyed s' =>
        have numbers : s.numbers = s'.numbers := WriteShape.keyed.inj (Option.some.inj same)
        have hi : (s.set? i y).isSome = true := hi
        show (s'.set? i y).isSome = true
        unfold Sparse.set? at hi ⊢
        rw [Option.isSome_map] at hi ⊢
        rw [← numbers]
        exact hi
      | _ => simp [Owned.writeShape] at same
    | _ => simp [Owned.setAt] at hi
  | whole hr _ _ =>
    obtain ⟨r, hr⟩ := hr
    simp at hr

/-- A part that holds a value can be given another after changes below it. A map
asks of an entry that the value is one of an entry. -/
theorem put_room {w0 o a b : Owned} {t : Path} (ha : w0.at? t = some a)
    (fits : ∀ q i s, t = q ++ [i] → w0.at? q = some (.keyed s) → (Sparse.pack s.numbers i (some b)).isSome = true)
    (h : Changed (fun x => ∃ r, x = t ++ r) w0 o) : b.putPart t o ≠ none := by
  unfold Owned.putPart
  split
  · exact fun h => by cases h
  · split
    · exact fun h => by cases h
    · next hemp =>
      have hne : t ≠ [] := fun he => hemp (by rw [he]; rfl)
      have hset := StateProof.setAt_fits (StateProof.setAt_of_at hne ha) fits
      obtain ⟨q, i, rfl⟩ := StateProof.snoc_of_ne hne
      obtain ⟨c, hc, hi⟩ := room_kept h ((StateProof.setAt_isSome q w0 i (some b)).1 hset)
      intro hnone
      have h1 := (StateProof.setAt_isSome q o i (some b)).2 ⟨c, hc, hi⟩
      rw [hnone] at h1
      cases h1

/-- The value a path of steps leads to below another keeps its slots beside its
descriptor. -/
theorem lead_slots (laws : StateLaws σ) {val : String → Int} : ∀ (P : SPath) {a : Option Owned} {ty el : σ.Ty} {t : Path},
    leadPath σ val a ty P = some (t, el) → t ≠ [] → (σ.wildElement el).isSome = true → σ.slotsPath el ≠ []
  | [], _, _, _, _, h, ne, _ => by
    cases h
    exact absurd rfl ne
  | s :: rest, a, ty, el, t, h, _, wild => by
    obtain ⟨t1, el1, t2, first, more, _⟩ := lead_some h
    by_cases nil : t2 = []
    · cases rest with
      | nil =>
        cases more
        have lies := stepPart_lies first
        cases s with
        | field f =>
          obtain ⟨i, hf, _⟩ := lies
          exact laws.wild_part_slots _ _ (.inl ⟨f, i, hf⟩) wild
        | payload u f =>
          obtain ⟨i, hf, _⟩ := lies
          exact laws.wild_part_slots _ _ (.inr (.inl ⟨u, f, i, hf⟩)) wild
        | index x =>
          obtain ⟨he, _⟩ := lies
          exact laws.wild_part_slots _ _ (.inr (.inr he)) wild
      | cons => exact absurd nil (lead_ne (List.cons_ne_nil _ _) more)
    · exact lead_slots laws rest more nil wild

/-- Changes below fields of a value change no whole value. -/
theorem no_whole {ds : List ChangedPlace} {el : σ.Ty}
    (h : ∀ c ∈ ds, c.above = none ∧ c.path.all isField = true ∧ c.path ≠ []) :
    ¬ StateProof.HeaderPlaces.namedAt σ ds false el [] := by
  rintro ⟨c, hc, s1, s2, eq, n⟩
  obtain ⟨rfl, _⟩ := List.append_eq_nil_iff.1 eq.symm
  obtain ⟨above, fields, ne⟩ := h c hc
  have own : ∀ s, s = [] → StateProof.HeaderPlaces.TagNames σ c false el s → False := by
    intro s nil n
    cases n with
    | part _ _ steps =>
      subst nil
      exact ne (List.isEmpty_iff.1 steps.empty.symm)
    | slots _ last _ _ _ => cases List.all_eq_true.1 fields _ (List.mem_of_getLast? last)
    | word _ _ steps _ =>
      obtain ⟨rfl, _⟩ := List.append_eq_nil_iff.1 nil
      exact ne (List.isEmpty_iff.1 steps.empty.symm)
  unfold StateProof.HeaderPlaces.FromEach at n
  rw [above] at n
  exact own _ rfl n

end Kernel.ObligationProblem
