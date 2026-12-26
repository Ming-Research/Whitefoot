import Whitefoot.ObligationProblem.ValuesProof
import Whitefoot.ObligationProblem.Derives
import Whitefoot.StateProof.ReadMap
import Whitefoot.StateProof.ValuesFor

/-!
# A read through a reference parameter that has a value

`heldType` follows a read below the referent of a reference that leads to one
place. In a frame whose reads are sourced (`FrameSources`) that place holds a
value of the referent's type, and each field, and each element at an offset
inside the length, is a value of its own type there (`heldType_held`). So what
`heldFacts` states of such a read holds (`heldFacts_true`).
-/

namespace Kernel.ObligationProblem

open StateProof ReadMapProof PointReads

variable {σ : StateSetting}

/-! ## The reads of the added questions -/

theorem listSame_nil {α : Type} {eq : α → α → Bool} : ∀ {bs : List α}, State.listSame eq [] bs = true → bs = []
  | [], _ => rfl
  | _ :: _, h => by cases h

theorem same_eq {u b : ReadUse} (h : u.same b = true) (hs : u.scope = []) : u = b := by
  obtain ⟨h1, h2, _⟩ := StateProof.PointValues.same_parts h
  unfold ReadUse.same at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  have hr : u.root = b.root := beq_iff_eq.1 h.1.1.1
  have hb := h.2
  rw [hs] at hb
  have hb' := listSame_nil hb
  obtain ⟨s, r, t, sel⟩ := u
  obtain ⟨s', r', t', sel'⟩ := b
  dsimp only at hs hb' hr h1 h2
  subst hs
  subst hb'
  subst hr
  subst h1
  subst h2
  rfl

/-- The steps of a term, and then a measure, list only what is typed: a measure
is an integer, and each part on the way is a support. -/
theorem measured_typed (m : String) : ∀ (o : ObservationPath), (∀ s ∈ o, TermStep s = true) →
    ∀ (base : Path) (ty : σ.Ty) (w : Option Owned),
      (observePath σ (fun _ => none) (o ++ [.measure m]) base ty w false).all (fun p => p.support || p.typed) = true
  | [], _, base, ty, w => by
    rw [List.nil_append, step_measure, List.all_append, Bool.and_eq_true]
    refine ⟨List.all_eq_true.2 fun p hp => ?_, by simp⟩
    simp only [(Frozen.layoutWords_words base ty w _ false p hp).2.1, Bool.true_or]
  | s :: o, hs, base, ty, w => by
    have ih := measured_typed m o fun x hx => hs x (List.mem_cons_of_mem _ hx)
    have h0 := hs s List.mem_cons_self
    rw [List.cons_append]
    cases s with
    | field f =>
      cases hf : σ.field ty f with
      | none =>
        rw [step_field_none _ _ _ _ _ _ _ hf]
        rfl
      | some e =>
        obtain ⟨k, el⟩ := e
        rw [step_field _ _ _ _ _ _ _ _ _ hf]
        split
        · exact ih _ _ _
        · rfl
    | payload v f =>
      rw [step_payload, List.all_cons, Bool.and_eq_true]
      refine ⟨rfl, ?_⟩
      split
      · split
        · exact ih _ _ _
        · rfl
      · rfl
    | index z =>
      rw [Frozen.index_form, List.all_append, List.all_cons, Bool.and_eq_true, Bool.and_eq_true]
      refine ⟨List.all_eq_true.2 fun p hp => ?_, rfl, ?_⟩
      · simp only [(Frozen.wordsAt_words base ty w z false p hp).2.1, Bool.true_or]
      · unfold Frozen.belowAt
        split
        · exact ih _ _ _
        · rfl
    | measure m' =>
      rw [step_measure, List.all_append, Bool.and_eq_true]
      refine ⟨List.all_eq_true.2 fun p hp => ?_, by simp⟩
      simp only [(Frozen.layoutWords_words base ty w _ false p hp).2.1, Bool.true_or]
    | missing =>
      rw [observe_missing]
      rfl
    | every => cases h0
    | group _ => cases h0

section Frame

variable {st : State σ} {f : RelFrame σ.toRelSetting} {v : SValuation} {us : List ReadUse}

/-- A reference `plainReferent` finds leads in the frame to a value of the
type, and is sourced. -/
theorem plainReferent_held (hm : ModelsUnder σ st f v) (hsrc : FrameSources σ st v f us) {x : String} {a : Bool}
    {ty : σ.Ty} (h : plainReferent st us x a = some ty) :
    ∃ e w p ks, f.lookup x = some e ∧ σ.refValid f.history e.root = true ∧ σ.referent e.ty = some ty ∧
      e.held = .ref p ks ∧ ownedAt (if a then f.entry else f.now) p = some w ∧
      typedHeld σ (.owned w) ty = true ∧
      ∀ r ver, st.names.lookup x = some r → st.rootVer r = some ver → st.readsTarget ver = true →
        ∃ e ty, f.lookup x = some e ∧ σ.referent e.ty = some ty ∧
          SelectedSource σ st v (if a then f.entry else f.now) ver e.held ty := by
  unfold plainReferent at h
  split at h
  · next hc =>
    rw [Bool.and_eq_true] at hc
    obtain ⟨u, hu, hux⟩ := List.any_eq_true.1 hc.2
    rw [Bool.and_eq_true] at hux
    have hroot : u.root = x := beq_iff_eq.1 hux.1
    have hsel : u.selection = some a := beq_iff_eq.1 hux.2
    split at h
    · next ver hver =>
      split at h
      · next hrt =>
        rw [Bool.and_eq_true] at hrt
        obtain ⟨r, hr, hrv⟩ := rel_bind_some hver
        obtain ⟨hav, hs⟩ := hsrc.2 u hu
        have hs' := hs a hsel
        obtain ⟨e, ty1, w, h1, h2, h3, h4, h5, _⟩ := available_selection hsel hav
        rw [hroot] at h1 hs'
        obtain ⟨e', ty', h1', _, tg, hft, hat⟩ := hs' r ver hr hrv hrt.1
        rw [h1] at h1'
        cases h1'
        -- the reference holds one place, as its target is no run
        have htg : tg ∈ (st.targetsOf st.nodes.length ver).filter (RefTarget.selected v (evalAll σ v st)) := by
          rw [hft]
          exact List.mem_singleton.2 rfl
        have hrun := List.all_eq_true.1 hrt.2 tg (List.mem_filter.1 htg).1
        -- the type the state gives the reference is the frame's
        have hety : st.tyOf ver = some e.ty := by
          have hmem : e ∈ f.roots := List.mem_of_find?_eq_some h1
          have hname : e.name = x := by simpa using List.find?_some h1
          obtain ⟨r', ver', g1, g2, _, g4⟩ := hm.2.2.1 e hmem
          rw [hname, hr] at g1
          cases g1
          have g2' : st.rootVer r = some ver' := g2
          rw [hrv] at g2'
          cases g2'
          exact g4
        rw [hety] at h
        have hty : ty1 = ty := Option.some.inj (h3.symm.trans h)
        subst hty
        cases hh : e.held with
        | owned _ =>
          rw [hh] at h5
          exact h5.elim
        | ref p ks =>
          rw [hh] at h4 h5
          exact ⟨e, w, p, ks, h1, h2, h3, hh, h4, h5, hs'⟩
        | range b es ks =>
          exfalso
          rw [hh] at hat
          obtain ⟨_, _, _, _, _, _, _, hS⟩ := sourceAt_of_targetAt (v' := v) (memo := evalAll σ v st)
            (tyOf := st.tyOf) hat (fun _ _ => rfl) (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) rfl
          rw [(kind_of_source hS).2 ⟨b, es, ks, rfl⟩] at hrun
          exact absurd hrun (by decide)
      · cases h
    · cases h
  · cases h

/-- A sourced read is available, and its reference points where the state
records. -/
theorem sourced_ok (hm : ModelsUnder σ st f v) (hsrc : FrameSources σ st v f us) {u : ReadUse}
    (h : sourced st us u = true) : FrameSources σ st v f [u] := by
  refine ⟨hsrc.1, fun u' hu' => ?_⟩
  rw [List.mem_singleton.1 hu']
  unfold sourced at h
  rw [Bool.and_eq_true, Bool.or_eq_true] at h
  have hscope : u.scope = [] := List.isEmpty_iff.1 h.1
  rcases h.2 with h | h
  · obtain ⟨b, hb, hs⟩ := List.any_eq_true.1 h
    rw [same_eq hs hscope]
    exact hsrc.2 b hb
  · split at h
    · next t m a ht hsel =>
      obtain ⟨ty, hty⟩ := Option.isSome_iff_exists.1 h
      obtain ⟨e, w, p, ks, h1, h2, h3, h4, h5, h6, h7⟩ := plainReferent_held hm hsrc hty
      refine ⟨?_, fun a' ha' => ?_⟩
      · unfold ReadUse.available
        rw [hsel]
        refine ⟨e, ty, w, h1, h2, h3, ?_, ?_, ?_⟩
        · rw [h4]
          exact h5
        · rw [h4]
          exact h6
        · rw [hscope, ht, h4]
          exact measured_typed m
            (t.observation fun i => ((evalInt σ.toRelSetting f i).map ObservationStep.index).getD .missing)
            (Frozen.obs_steps _ (fun i => by
              show TermStep (((evalInt σ.toRelSetting f i).map ObservationStep.index).getD .missing) = true
              cases evalInt σ.toRelSetting f i <;> rfl) t) [] ty (some w)
      · rw [hsel] at ha'
        cases ha'
        exact h7
    · cases h

/-! ## Values below the referent -/

/-- A read that reaches a place that holds a value of its type. -/
def PlaceHeld (f : RelFrame σ.toRelSetting) (t : Term) (ty : σ.Ty) : Prop :=
  evalVal σ.toRelSetting f t = relValueOf (readAt σ.toRelSetting f false t) ∧
    ∃ s q e w, readAt σ.toRelSetting f false t = some (.place s q, ty, e) ∧ ownedAt s q = some w ∧
      σ.typed w ty = true

theorem PlaceHeld.val {t : Term} {ty : σ.Ty} (h : PlaceHeld f t ty) :
    ∃ w, evalVal σ.toRelSetting f t = some (Val.ofOwned w) ∧ σ.typed w ty = true := by
  obtain ⟨hv, s, q, e, w, hr, ho, ht⟩ := h
  refine ⟨w, ?_, ht⟩
  rw [hv, hr]
  exact valueOf_of ((Frozen.place_value s q).trans ho)

theorem PlaceHeld.measure {t : Term} {ty : σ.Ty} (laws : StateLaws σ) (h : PlaceHeld f t ty) {m : String}
    (hm : σ.hasMeasure ty m = true) : ∃ z, evalVal σ.toRelSetting f (.measure t m) = some (.int z) := by
  obtain ⟨_, s, q, e, w, hr, ho, ht⟩ := h
  obtain ⟨z, hz, _⟩ := laws.measure_present ty m w ht hm
  refine ⟨z, ?_⟩
  have h1 : (Cursor.place s q).measure σ.toRelSetting ty m = some z := by
    show (Cursor.place s q).value?.bind (σ.measure ty m) = some z
    rw [Frozen.place_value, ho]
    exact hz
  simp only [evalVal, hr, h1, Option.map_some]

theorem paired_true {t : Term} {x : Val} (h : evalVal σ.toRelSetting f t = some x) :
    evalRel σ.toRelSetting f (.paired t t) = some true := by
  cases x with
  | int z => simp [evalRel, h]
  | other w => simp [evalRel, h, same_refl w]

/-- What a term that has a value of a type states of it holds. -/
theorem heldRels_true (laws : StateLaws σ) {t : Term} {ty : σ.Ty} (h : PlaceHeld f t ty) :
    ∀ r ∈ heldRels σ ty t, evalRel σ.toRelSetting f r = some true := by
  obtain ⟨w, hv, ht⟩ := h.val
  intro r hr
  cases hrange : σ.range ty with
  | some q =>
    obtain ⟨lo, hi⟩ := q
    simp only [heldRels, hrange] at hr
    obtain ⟨b, s, z, rfl, h1, h2⟩ := laws.ranges w ty lo hi ht hrange
    have hv' : evalVal σ.toRelSetting f t = some (.int z) := hv
    rcases List.mem_cons.1 hr with rfl | hr
    · simp [evalRel, evalVal, hv', Cmp.eval, h1]
    · rw [List.mem_singleton.1 hr]
      simp [evalRel, evalVal, hv', Cmp.eval, h2]
  | none =>
    cases hvs : σ.variants ty with
    | some vs =>
      simp only [heldRels, hrange, hvs] at hr
      cases hr
    | none =>
      simp only [heldRels, hrange, hvs] at hr
      rw [List.mem_singleton.1 hr]
      exact paired_true hv

/-- The part a step selects below a place lies at the place below it. -/
theorem place_part {s : Store} {q : Place} {w w' : Owned} {pre : Path} {k : Nat} (ho : ownedAt s q = some w)
    (ha : w.at? (pre ++ [k]) = some w') :
    (Cursor.place s q).part k pre = some (.place s ⟨q.root, q.path ++ (pre ++ [k])⟩) ∧
      ownedAt s ⟨q.root, q.path ++ (pre ++ [k])⟩ = some w' := by
  have h : ownedAt s ⟨q.root, q.path ++ (pre ++ [k])⟩ = some w' := by
    rw [ownedAt_suffix, ho]
    exact ha
  refine ⟨?_, h⟩
  show (if (s.get? ⟨q.root, q.path ++ (pre ++ [k])⟩).isSome = true then
    some (Cursor.place s ⟨q.root, q.path ++ (pre ++ [k])⟩) else none) = _
  exact ite_eq_left (Frozen.get_of_owned h)

/-- The literal a type fixes for `len` is the length of each value of it. -/
theorem fixedLen_val (laws : StateLaws σ) {ty : σ.Ty} {l : Term} (h : fixedLen σ ty (.name baseProbe) = some l)
    {w : Owned} {n : Int} (hn : σ.measure ty "len" w = some n) (f : RelFrame σ.toRelSetting) :
    evalVal σ.toRelSetting f l = some (.int n) := by
  unfold fixedLen at h
  obtain ⟨rel, hrel, hq⟩ := List.exists_of_findSome?_eq_some h
  let g : RelFrame σ.toRelSetting :=
    { f with roots := [⟨baseProbe, .constant "", .owned w, ty⟩], bound := [(lenProbe, n)] }
  have h1 : evalRel σ.toRelSetting g rel = some true := by
    refine laws.measures ty "len" (.name baseProbe) (.name lenProbe) g w n ?_ hn ?_ rel hrel
    · simp [evalVal, g, RelFrame.lookup, lenProbe, baseProbe, List.lookup]
    · simp [evalVal, g]
  split at hq
  · next y b sg z =>
    split at hq
    · next hy =>
      cases hq
      have hy' : y = lenProbe := by simpa using hy
      subst hy'
      have h2 : n = z := by simpa [evalRel, evalVal, g, Cmp.eval] using h1
      subst h2
      simp only [evalVal]
    · cases hq
  · cases hq

theorem lenBelow_held (laws : StateLaws σ) {t : Term} {ty el : σ.Ty} (h : PlaceHeld f t ty)
    (he : σ.element ty = some el) : ∀ r ∈ (lenBelow σ ty t).1, evalRel σ.toRelSetting f r = some true := by
  unfold lenBelow
  split
  · intro r hr
    simp at hr
  · intro r hr
    rw [List.mem_singleton.1 hr]
    obtain ⟨z, hz⟩ := h.measure laws (laws.element_len ty el he)
    exact paired_true hz

theorem lenBelow_val (laws : StateLaws σ) {t : Term} {ty : σ.Ty} {s : Store} {q : Place} {e : Bool} {w : Owned}
    {n : Int} (hr : readAt σ.toRelSetting f false t = some (.place s q, ty, e)) (ho : ownedAt s q = some w)
    (hn : σ.measure ty "len" w = some n) : evalVal σ.toRelSetting f (lenBelow σ ty t).2 = some (.int n) := by
  unfold lenBelow
  split
  · next l hl => exact fixedLen_val laws hl hn f
  · have h1 : (Cursor.place s q).measure σ.toRelSetting ty "len" = some n := by
      show (Cursor.place s q).value?.bind (σ.measure ty "len") = some n
      rw [Frozen.place_value, ho]
      exact hn
    simp only [evalVal, hr, h1, Option.map_some]

/-- What a sound question derives is so. -/
def AskSound (f : RelFrame σ.toRelSetting) (ask : List Rel → Rel → Bool) : Prop :=
  ∀ ks r, (∀ k ∈ ks, evalRel σ.toRelSetting f k = some true) → ask ks r = true →
    evalRel σ.toRelSetting f r = some true

/-- The integer a derived lower bound is of. -/
theorem below_int {i : Term} (h : evalRel σ.toRelSetting f (.cmp .le (.lit 64 false 0) i) = some true) :
    ∃ z, evalVal σ.toRelSetting f i = some (.int z) ∧ 0 ≤ z := by
  cases hv : evalVal σ.toRelSetting f i with
  | none => simp [evalRel, evalVal, hv] at h
  | some u =>
    cases u with
    | int z => exact ⟨z, rfl, by simpa [evalRel, evalVal, hv, Cmp.eval] using h⟩
    | other _ => simp [evalRel, evalVal, hv] at h

/-- The referent of a reference `plainReferent` finds. -/
theorem deref_held (hm : ModelsUnder σ st f v) (hsrc : FrameSources σ st v f us) {x : String} {a : Bool} {ty : σ.Ty}
    (h : plainReferent st us x a = some ty) :
    ∃ s q e w, readAt σ.toRelSetting f false (.deref (if a then .entry (.name x) else .name x)) =
      some (.place s q, ty, e) ∧ ownedAt s q = some w ∧ σ.typed w ty = true := by
  obtain ⟨e, w, p, ks, h1, h2, h3, h4, h5, h6, _⟩ := plainReferent_held hm hsrc h
  have hb : f.bound = [] := hm.2.1
  have hn : ∀ b, readAt σ.toRelSetting f b (.name x) = some (.held e.root e.held, e.ty, false) := by
    intro b
    simp only [readAt, hb, List.lookup_nil, h1]
  have ht : σ.typed w ty = true := by
    unfold typedHeld at h6
    exact (Bool.and_eq_true_iff.1 h6).2
  refine ⟨if a then f.entry else f.now, p, a, w, ?_, h5, ht⟩
  cases a with
  | false =>
    show readAt σ.toRelSetting f false (.deref (.name x)) = _
    rw [rel_readAt_deref, hn, Option.bind_some, rel_stepDeref_valid h3 h2, h4] <;> rfl
  | true =>
    show readAt σ.toRelSetting f false (.deref (.entry (.name x))) = _
    rw [rel_readAt_deref, rel_readAt_entry, hn, Option.map_some, Option.bind_some]
    show stepDeref σ.toRelSetting f false (.held e.root e.held, e.ty, true) = _
    rw [rel_stepDeref_valid h3 h2, h4] <;> rfl

/-- A read `heldType` gives a type reaches a place that holds a value of it. -/
theorem heldType_held (laws : StateLaws σ) (hm : ModelsUnder σ st f v) (hsrc : FrameSources σ st v f us)
    {ask : List Rel → Rel → Bool} (hask : AskSound f ask) :
    ∀ (t : Term) (ty : σ.Ty), heldType st us ask t = some ty → PlaceHeld f t ty
  | .deref t, ty, h => by
    unfold heldType at h
    refine ⟨rel_evalVal_deref _ f t, ?_⟩
    split at h
    · exact deref_held (a := false) hm hsrc h
    · exact deref_held (a := true) hm hsrc h
    · cases h
  | .field t fl, ty, h => by
    unfold heldType at h
    obtain ⟨ty0, h0, h⟩ := rel_bind_some h
    obtain ⟨⟨k, el⟩, hf, hel⟩ := rel_map_some h
    have hel' : el = ty := hel
    subst hel'
    obtain ⟨_, s, q, e, w, hr, ho, ht⟩ := heldType_held laws hm hsrc hask t ty0 h0
    refine ⟨rel_evalVal_field _ f t fl, ?_⟩
    have hp : (ObservationStep.field fl).part σ w ty0 = some ([k], el) := by
      simp only [ObservationStep.part, hf, Option.map_some]
    obtain ⟨w', ha⟩ := Option.isSome_iff_exists.1 (laws.part_present ty0 el w (.field fl) [k] ht hp)
    obtain ⟨h2, h3⟩ := place_part (pre := []) ho ha
    refine ⟨s, _, e, w', ?_, h3, part_typed laws ht hp ha⟩
    rw [rel_readAt_field, hr, Option.bind_some]
    simp only [stepField, hf, h2, Option.map_some]
  | .index t i, ty, h => by
    unfold heldType at h
    obtain ⟨ty0, h0, h⟩ := rel_bind_some h
    obtain ⟨el, he, h⟩ := rel_bind_some h
    dsimp only at h
    split at h
    · next hc =>
      have hel : el = ty := Option.some.inj h
      subst hel
      rw [Bool.and_eq_true, Bool.and_eq_true] at hc
      obtain ⟨⟨whole, hc1⟩, hc2⟩ := hc
      have H := heldType_held laws hm hsrc hask t ty0 h0
      have hks : ∀ r ∈ ((heldType st us ask i).map fun e => heldRels σ e i).getD [],
          evalRel σ.toRelSetting f r = some true := by
        cases hi : heldType st us ask i with
        | none =>
          intro r hr
          simp at hr
        | some e => exact heldRels_true laws (heldType_held laws hm hsrc hask i e hi)
      obtain ⟨z, hz, hz0⟩ := below_int (hask _ _ hks hc1)
      have a2 := hask _ _ (fun r hr => (List.mem_append.1 hr).elim (lenBelow_held laws H he r) (hks r)) hc2
      obtain ⟨_, s, q, e, w, hr, ho, ht⟩ := H
      obtain ⟨n, hn, _⟩ := laws.measure_present ty0 "len" w ht (laws.element_len ty0 el he)
      have hl := lenBelow_val laws hr ho hn
      have hzn : z < n := by simpa [evalRel, hz, hl, Cmp.eval] using a2
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (laws.slot_inside ty0 el w z n ht he whole hn hz0 hzn)
      have hp : (ObservationStep.index z).part σ w ty0 = some (σ.toRelSetting.slotPath ty0 k, el) := by
        simp only [ObservationStep.part, he, hk]
      obtain ⟨w', ha⟩ := Option.isSome_iff_exists.1 (laws.part_present ty0 el w (.index z) _ ht hp)
      obtain ⟨h2, h3⟩ := place_part (pre := σ.toRelSetting.slotsPath ty0) ho ha
      refine ⟨rel_evalVal_index _ f t i, s, _, e, w', ?_, h3, part_typed laws ht hp ha⟩
      have hi : (evalVal σ.toRelSetting f i).bind Val.asInt = some z := by
        rw [hz]
        rfl
      rw [rel_readAt_index_some _ _ hi, hr, Option.bind_some]
      have hv : (Cursor.place s q).value? = some w := (Frozen.place_value s q).trans ho
      simp only [stepIndex, he, hv, hk, h2, Option.map_some]
    · cases h
  | .lit .., _, h => by unfold heldType at h; cases h
  | .flt .., _, h => by unfold heldType at h; cases h
  | .name _, _, h => by unfold heldType at h; cases h
  | .entry _, _, h => by unfold heldType at h; cases h
  | .payload .., _, h => by unfold heldType at h; cases h
  | .measure .., _, h => by unfold heldType at h; cases h
  | .row .., _, h => by unfold heldType at h; cases h
  | .add .., _, h => by unfold heldType at h; cases h
  | .sub .., _, h => by unfold heldType at h; cases h
  | .mul .., _, h => by unfold heldType at h; cases h

theorem heldValue_val (laws : StateLaws σ) (hm : ModelsUnder σ st f v) (hsrc : FrameSources σ st v f us)
    {ask : List Rel → Rel → Bool} (hask : AskSound f ask) {t : Term} (h : heldValue st us ask t = true) :
    ∃ x, evalVal σ.toRelSetting f t = some x := by
  unfold heldValue at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨ty, hty⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨w, hw, _⟩ := (heldType_held laws hm hsrc hask t ty hty).val
    exact ⟨_, hw⟩
  · split at h
    · next u m =>
      cases hu : heldType st us ask u with
      | none =>
        rw [hu] at h
        cases h
      | some ty =>
        rw [hu] at h
        obtain ⟨z, hz⟩ := (heldType_held laws hm hsrc hask u ty hu).measure laws (m := m) h
        exact ⟨_, hz⟩
    · cases h

/-- What is known of a read through a reference parameter holds. -/
theorem heldFacts_true (laws : StateLaws σ) (hm : ModelsUnder σ st f v) (hsrc : FrameSources σ st v f us)
    {ask : List Rel → Rel → Bool} (hask : AskSound f ask) (t : Term) :
    ∀ r ∈ heldFacts st us ask t, evalRel σ.toRelSetting f r = some true := by
  unfold heldFacts
  split
  · next ty hty => exact heldRels_true laws (heldType_held laws hm hsrc hask t ty hty)
  · split
    · next hv =>
      intro r hr
      rw [List.mem_singleton.1 hr]
      obtain ⟨x, hx⟩ := heldValue_val laws hm hsrc hask hv
      exact paired_true hx
    · intro r hr
      cases hr

end Frame

end Kernel.ObligationProblem
