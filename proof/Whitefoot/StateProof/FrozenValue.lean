module

public import Whitefoot.StateProof.Frozen

/-!
# The value of a frozen position

A formal fixes a position to the value it has in the frame of the
activation's arguments, whose references are all valid and whose one store
is the store at the function's entry (`frozenIndex`). A clause reads the same
expression at a later point, in the store there. This file shows that where
the later frame gives the expression a value, the frame of the arguments gives
it that value (`value_kept`), if

- each name the expression holds is held alike in both frames, or is a named
  constant, which the two stores hold alike (`NameGood`, `Stores`), and
- for each referent the expression reads at the point, some formal lists that
  read, and the store at the point agrees with the store at entry along the
  list (`RefGood`).

The list of such a formal has positions of its own, whose expressions are
smaller, so the proof goes by the size of the expression. Along one
expression it relates the two reads step by step (`Rl`); where the read at
the point stops short of a value nothing is asked of the other (`Gone`).
-/

@[expose] public section


namespace Kernel
namespace StateProof
namespace Frozen

open ReadMapProof RelSubst

variable {σ : StateSetting}

/-- The setting of the frame a formal's positions are evaluated in: every
reference is valid. -/
abbrev frz (σ : StateSetting) : RelSetting :=
  { σ.toRelSetting with History := Unit, refValid := fun _ _ => true }

/-- A read in that frame, as a read of the setting itself. -/
def rd (F : RelFrame (frz σ)) (a : Bool) (t : Term) : Option (ReadSoFar σ.toRelSetting) :=
  readAt (frz σ) F a t

/-! ## The steps of a read in the two settings -/

theorem stepField_frz (f : String) :
    (stepField (frz σ) f : ReadSoFar σ.toRelSetting → Option (ReadSoFar σ.toRelSetting)) =
      stepField σ.toRelSetting f :=
  (stepField_eq (σ := frz σ) f).trans (stepField_eq (σ := σ.toRelSetting) f).symm

theorem selPayload_frz (v f : String) :
    (selPayload (frz σ) v f : σ.Ty → Option Owned → Option (Nat × σ.Ty)) = selPayload σ.toRelSetting v f := by
  funext ty vo
  cases h1 : σ.variants ty with
  | none => simp [selPayload, h1]
  | some vs =>
    cases vo with
    | none => simp [selPayload, h1]
    | some w =>
      cases h3 : indexIn v vs with
      | none => simp [selPayload, h1, h3]
      | some n =>
        cases h4 : w.tag? with
        | none => simp [selPayload, h1, h3, h4]
        | some tag => cases h5 : σ.payloadField ty v f <;> simp [selPayload, h1, h3, h4, h5]

theorem stepPayload_frz (v f : String) :
    (stepPayload (frz σ) v f : ReadSoFar σ.toRelSetting → Option (ReadSoFar σ.toRelSetting)) =
      stepPayload σ.toRelSetting v f := by
  have h1 := stepPayload_eq (σ := frz σ) v f
  have h2 := stepPayload_eq (σ := σ.toRelSetting) v f
  refine h1.trans (Eq.trans ?_ h2.symm)
  exact congrArg (fun sel : σ.Ty → Option Owned → Option (Nat × σ.Ty) =>
    partStep (σ := σ.toRelSetting) (fun _ => []) sel) (selPayload_frz v f)

theorem selIndex_frz (z : Int) :
    (selIndex (frz σ) z : σ.Ty → Option Owned → Option (Nat × σ.Ty)) = selIndex σ.toRelSetting z := by
  funext ty vo
  cases h1 : σ.element ty with
  | none => simp [selIndex, h1]
  | some el => cases vo <;> simp [selIndex, h1]

theorem plainIndex_frz (z : Int) :
    (plainIndex (frz σ) z : ReadSoFar σ.toRelSetting → Option (ReadSoFar σ.toRelSetting)) =
      plainIndex σ.toRelSetting z := by
  have h1 := plainIndex_eq (σ := frz σ) z
  have h2 := plainIndex_eq (σ := σ.toRelSetting) z
  refine h1.trans (Eq.trans ?_ h2.symm)
  exact congrArg (fun sel : σ.Ty → Option Owned → Option (Nat × σ.Ty) =>
    partStep (σ := σ.toRelSetting) σ.slotsPath sel) (selIndex_frz z)

theorem stepIndex_frz (z : Int) :
    (stepIndex (frz σ) z : ReadSoFar σ.toRelSetting → Option (ReadSoFar σ.toRelSetting)) =
      stepIndex σ.toRelSetting z := by
  funext r
  obtain ⟨c, ty, e⟩ := r
  by_cases hc : ∃ s hd, c = .through s hd
  · obtain ⟨s, hd, rfl⟩ := hc
    cases h1 : σ.element ty with
    | none => simp [stepIndex, h1]
    | some el =>
      cases h2 : derefStep hd (.index z.toNat) with
      | none => simp [stepIndex, h1, h2]
      | some q => cases q <;> simp [stepIndex, h1, h2]
  · have hn : ∀ s hd, c ≠ .through s hd := fun s hd h => hc ⟨s, hd, h⟩
    have h1 := stepIndex_plain (σ := frz σ) z c ty e hn
    have h2 := stepIndex_plain (σ := σ.toRelSetting) z c ty e hn
    exact h1.trans ((congrFun (plainIndex_frz z) (c, ty, e)).trans h2.symm)

theorem measure_frz (m : String) (o : Option (ReadSoFar σ.toRelSetting)) :
    relMeasureOf (frz σ) m o = relMeasureOf σ.toRelSetting m o := by
  rcases o with _ | ⟨c, ty, e⟩
  · rfl
  · cases c <;> rfl

/-- A read at a named constant finds no reference. -/
theorem const_noHeld {τ : RelSetting} {G : RelFrame τ} {a : Bool} {x : String} {c : Cursor} {ty : τ.Ty} {e : Bool}
    (h : constRead τ G a x = some (c, ty, e)) : ∀ r hd, c ≠ .held r hd := by
  intro r hd hc
  subst hc
  unfold constRead at h
  split at h
  · dsimp only at h
    repeat' split at h
    all_goals cases h
  · cases h

/-! ## The relation of the two reads -/

/-- A read that has no value and gives none after any further step. -/
def Gone (o : Option (ReadSoFar σ.toRelSetting)) : Prop :=
  ∀ c ty e, o = some (c, ty, e) → c.value? = none ∧ Partless c ∧ ∀ s h, c ≠ .through s h

/-- A range's elements in two stores, which the rest of the read lists alike. -/
def Thr (rest : ObservationPath) (o1 o2 : Option (ReadSoFar σ.toRelSetting)) : Prop :=
  ∃ (s s' : Store) (b : RunBase) (es ks : List Place) (ty el : σ.Ty) (e1 e2 : Bool),
    o1 = some (.through s (.range b es ks), ty, e1) ∧ o2 = some (.through s' (.range b es ks), ty, e2) ∧
    σ.element ty = some el ∧ (∀ p ∈ es, (ownedAt s' p).isSome = true) ∧
    observePath σ (fun _ => none) rest [] ty (some (projectRange s es)) true =
      observePath σ (fun _ => none) rest [] ty (some (projectRange s' es)) true

/-- A range's elements in one store. -/
def ThrSame (o1 o2 : Option (ReadSoFar σ.toRelSetting)) : Prop :=
  ∃ (s : Store) (b : RunBase) (es ks : List Place) (ty : σ.Ty) (e1 e2 : Bool),
    o1 = some (.through s (.range b es ks), ty, e1) ∧ o2 = some (.through s (.range b es ks), ty, e2)

/-- The read at the point and the read in the frame of the arguments, with
`rest` still to be read. -/
def Rl (rest : ObservationPath) (o1 o2 : Option (ReadSoFar σ.toRelSetting)) : Prop :=
  Gone o1 ∨ VRel o1 o2 ∨ (∃ path ty, ObsRel rest path ty o1 o2) ∨ Thr rest o1 o2 ∨ ThrSame o1 o2

theorem gone_none : Gone (σ := σ) none := fun _ _ _ h => nomatch h

theorem partStep_dead {parents : σ.Ty → Path} {sel : σ.Ty → Option Owned → Option (Nat × σ.Ty)}
    {c : Cursor} (hc : ∀ i pre, c.part i pre = none) (ty : σ.Ty) (e : Bool) :
    partStep (σ := σ.toRelSetting) parents sel (c, ty, e) = none := by
  simp only [partStep]
  cases sel ty c.value? with
  | none => rfl
  | some q => simp only [Option.bind_some, hc, Option.map_none]

theorem gone_part {parents : σ.Ty → Path} {sel : σ.Ty → Option Owned → Option (Nat × σ.Ty)}
    {o : Option (ReadSoFar σ.toRelSetting)} (h : Gone o) : o.bind (partStep parents sel) = none := by
  rcases o with _ | ⟨c, ty, e⟩
  · rfl
  · obtain ⟨h1, h2, _⟩ := h c ty e rfl
    exact partStep_dead (h2 h1) ty e

theorem through_part (s : Store) (h : Held) : ∀ i pre, (Cursor.through s h).part i pre = none :=
  fun _ _ => rfl

theorem rl_part {rest rest' : ObservationPath} {parents : σ.Ty → Path}
    {sel : σ.Ty → Option Owned → Option (Nat × σ.Ty)} {o1 o2 : Option (ReadSoFar σ.toRelSetting)}
    (h : Rl rest o1 o2)
    (hobs : ∀ path ty, ObsRel rest path ty o1 o2 →
      ∃ path' ty', ObsRel rest' path' ty' (o1.bind (partStep parents sel)) (o2.bind (partStep parents sel))) :
    Rl rest' (o1.bind (partStep parents sel)) (o2.bind (partStep parents sel)) := by
  rcases h with h | h | ⟨path, ty, h⟩ | h | h
  · rw [gone_part h]
    exact Or.inl gone_none
  · exact Or.inr (Or.inl (vRel_partStep h))
  · exact Or.inr (Or.inr (Or.inl (hobs path ty h)))
  · obtain ⟨s, s', b, es, ks, ty, el, e1, e2, rfl, _⟩ := h
    refine Or.inl ?_
    rw [Option.bind_some, partStep_dead (through_part s _) ty e1]
    exact gone_none
  · obtain ⟨s, b, es, ks, ty, e1, e2, rfl, _⟩ := h
    refine Or.inl ?_
    rw [Option.bind_some, partStep_dead (through_part s _) ty e1]
    exact gone_none

theorem rl_field {f : String} {rest : ObservationPath} {o1 o2 : Option (ReadSoFar σ.toRelSetting)}
    (hT : ∀ s ∈ rest, TermStep s = true) (h : Rl (.field f :: rest) o1 o2) :
    Rl rest (o1.bind (stepField σ.toRelSetting f)) (o2.bind (stepField σ.toRelSetting f)) := by
  have hobs := fun path ty => obs_field (σ := σ) (f := f) (rest := rest) (path := path) (ty := ty)
    (o1 := o1) (o2 := o2) hT
  rw [stepField_eq] at hobs ⊢
  exact rl_part h hobs

theorem rl_payload {v f : String} {rest : ObservationPath} {o1 o2 : Option (ReadSoFar σ.toRelSetting)}
    (h : Rl (.payload v f :: rest) o1 o2) :
    Rl rest (o1.bind (stepPayload σ.toRelSetting v f)) (o2.bind (stepPayload σ.toRelSetting v f)) := by
  have hobs := fun path ty => obs_payload (σ := σ) (v := v) (f := f) (rest := rest) (path := path) (ty := ty)
    (o1 := o1) (o2 := o2)
  rw [stepPayload_eq] at hobs ⊢
  exact rl_part h hobs

/-- A subscript of a range's referent reads the place the capture lists. -/
theorem stepIndex_range {z : Int} (s : Store) (b : RunBase) (es ks : List Place) {ty el : σ.Ty}
    (he : σ.element ty = some el) (e : Bool) :
    stepIndex σ.toRelSetting z (.through s (.range b es ks), ty, e) =
      (es[z.toNat]?).bind fun q =>
        if (decide (0 ≤ z) && (s.get? q).isSome) = true then some (.place s q, el, e) else none := by
  simp only [stepIndex, he, derefStep]
  cases es[z.toNat]? <;> rfl

theorem stepIndex_range_none {z : Int} (s : Store) (b : RunBase) (es ks : List Place) {ty : σ.Ty}
    (he : σ.element ty = none) (e : Bool) :
    stepIndex σ.toRelSetting z (.through s (.range b es ks), ty, e) = none := by
  simp only [stepIndex, he]

theorem place_value (s : Store) (q : Place) : (Cursor.place s q).value? = ownedAt s q := by
  simp only [Cursor.value?, ownedAt]
  cases s.get? q with
  | none => rfl
  | some h => cases h <;> rfl

theorem place_noThrough (s : Store) (q : Place) : ∀ s' h, Cursor.place s q ≠ .through s' h :=
  fun _ _ h => nomatch h

theorem get_of_owned {s : Store} {q : Place} {w : Owned} (h : ownedAt s q = some w) :
    (s.get? q).isSome = true := by
  rw [ownedAt_get h]
  rfl

/-- A place that holds no owned value gives none. -/
theorem gone_place {s : Store} {q : Place} (h : ownedAt s q = none) (ty : σ.Ty) (e : Bool) :
    Gone (σ := σ) (some (.place s q, ty, e)) := by
  intro c ty' e' he
  cases he
  exact ⟨(place_value s q).trans h, partless_place s q, place_noThrough s q⟩

theorem vl_place {s : Store} {q : Place} {w : Owned} (h : ownedAt s q = some w) (ty : σ.Ty) (e : Bool) :
    VL ty (some ((.place s q, ty, e) : ReadSoFar σ.toRelSetting)) := by
  intro c ty' e' he
  cases he
  exact ⟨rfl, w, (place_value s q).trans h⟩

theorem cvo_place (s : Store) (q : Place) (ty : σ.Ty) (e : Bool) :
    cvo (some ((.place s q, ty, e) : ReadSoFar σ.toRelSetting)) = ownedAt s q :=
  place_value s q

theorem range_part (s : Store) (es : List Place) (n : Nat) {q : Place} (h : es[n]? = some q) :
    (projectRange s es).at? [n] = ownedAt s q := by
  rw [projectRange_at, h]
  simp only [Option.bind_some, List.append_nil]

theorem rl_index {z : Int} {rest : ObservationPath} {o1 o2 : Option (ReadSoFar σ.toRelSetting)}
    (h : Rl (.index z :: rest) o1 o2) :
    Rl rest (o1.bind (stepIndex σ.toRelSetting z)) (o2.bind (stepIndex σ.toRelSetting z)) := by
  rcases h with h | h | ⟨path, ty, h⟩ | h | h
  · rw [bind_index z o1 fun c ty e he => (h c ty e he).2.2, gone_part h]
    exact Or.inl gone_none
  · exact Or.inr (Or.inl (vRel_index z h))
  · exact Or.inr (Or.inr (Or.inl (obs_index h)))
  · obtain ⟨s, s', b, es, ks, ty, el, e1, e2, rfl, rfl, he, htyped, hobs⟩ := h
    rw [Option.bind_some, Option.bind_some, stepIndex_range s b es ks he e1, stepIndex_range s' b es ks he e2]
    cases hq : es[z.toNat]? with
    | none => exact Or.inl gone_none
    | some q =>
      rw [Option.bind_some, Option.bind_some]
      by_cases h0 : 0 ≤ z
      · have hmem : q ∈ es := List.mem_of_getElem? hq
        obtain ⟨w', hw'⟩ := Option.isSome_iff_exists.1 (htyped q hmem)
        rw [get_of_owned hw']
        cases hg : (s.get? q).isSome with
        | false =>
          refine Or.inl ?_
          rw [Bool.and_false, ite_eq_right Bool.false_ne_true]
          exact gone_none
        | true =>
          rw [Bool.and_true, decide_eq_true h0, ite_eq_left rfl, ite_eq_left rfl]
          cases hw : ownedAt s q with
          | none => exact Or.inl (gone_place hw el e1)
          | some w =>
            refine Or.inr (Or.inr (Or.inl ⟨[z.toNat], el, vl_place hw el e1, vl_place hw' el e2, ?_⟩))
            have hlt : z.toNat < es.length := by
              rcases Nat.lt_or_ge z.toNat es.length with h | h
              · exact h
              · rw [List.getElem?_eq_none h] at hq
                cases hq
            have hp := op_index_proj he (a := projectRange s es) (b := projectRange s' es)
              ⟨h0, by rw [projectRange_count]; exact hlt⟩
              (by rw [projectRange_count, projectRange_count]) hobs
            rw [range_part s es _ hq, range_part s' es _ hq] at hp
            rw [cvo_place, cvo_place]
            exact hp
      · refine Or.inl ?_
        rw [decide_eq_false h0, Bool.false_and, ite_eq_right Bool.false_ne_true]
        exact gone_none
  · obtain ⟨s, b, es, ks, ty, e1, e2, rfl, rfl⟩ := h
    rw [Option.bind_some, Option.bind_some]
    cases he : σ.element ty with
    | none =>
      rw [stepIndex_range_none s b es ks he e1]
      exact Or.inl gone_none
    | some el =>
      rw [stepIndex_range s b es ks he e1, stepIndex_range s b es ks he e2]
      cases hq : es[z.toNat]? with
      | none => exact Or.inl gone_none
      | some q =>
        rw [Option.bind_some, Option.bind_some]
        by_cases hc : (decide (0 ≤ z) && (s.get? q).isSome) = true
        · rw [ite_eq_left hc, ite_eq_left hc]
          exact Or.inr (Or.inl (Or.inr ⟨_, _, el, e1, e2, rfl, rfl, rfl, partless_place s q,
            partless_place s q, place_noThrough s q, place_noThrough s q⟩))
        · rw [ite_eq_right hc]
          exact Or.inl gone_none

theorem rl_measure {m : String} {rest : ObservationPath} {o1 o2 : Option (ReadSoFar σ.toRelSetting)}
    (h : Rl (.measure m :: rest) o1 o2) {v : Val} (hv : relMeasureOf σ.toRelSetting m o1 = some v) :
    relMeasureOf σ.toRelSetting m o2 = some v := by
  have form : ∀ o : Option (ReadSoFar σ.toRelSetting),
      relMeasureOf σ.toRelSetting m o = (o.bind fun r => r.1.measure σ.toRelSetting r.2.1 m).map Val.int := by
    intro o
    rcases o with _ | ⟨c, ty, e⟩ <;> rfl
  rcases h with h | h | ⟨path, ty, h⟩ | h | h
  · rcases o1 with _ | ⟨c, ty, e⟩
    · cases hv
    · obtain ⟨h1, _, h3⟩ := h c ty e rfl
      have hv' : (c.measure σ.toRelSetting ty m).map Val.int = some v := hv
      rw [measure_plain c ty m h3, h1] at hv'
      cases hv'
  · rw [← vRel_measure m h]
    exact hv
  · rw [form, ← obs_measure h, ← form]
    exact hv
  · obtain ⟨s, s', b, es, ks, ty, el, e1, e2, rfl, rfl, _⟩ := h
    exact hv
  · obtain ⟨s, b, es, ks, ty, e1, e2, rfl, rfl⟩ := h
    exact hv

theorem rl_value {o1 o2 : Option (ReadSoFar σ.toRelSetting)} (h : Rl [] o1 o2) {v : Val}
    (hv : relValueOf o1 = some v) : relValueOf o2 = some v := by
  have form : ∀ o : Option (ReadSoFar σ.toRelSetting), relValueOf o = (cvo o).map Val.ofOwned := by
    intro o
    rcases o with _ | ⟨c, ty, e⟩ <;> rfl
  rcases h with h | h | ⟨path, ty, h⟩ | h | h
  · rcases o1 with _ | ⟨c, ty, e⟩
    · cases hv
    · have hv' : c.value?.map Val.ofOwned = some v := hv
      rw [(h c ty e rfl).1] at hv'
      cases hv'
  · rw [form, ← (vRel_value h).1, ← form]
    exact hv
  · rw [form, ← (obs_end h).1, ← form]
    exact hv
  · obtain ⟨s, s', b, es, ks, ty, el, e1, e2, rfl, _⟩ := h
    cases hv
  · obtain ⟨s, b, es, ks, ty, e1, e2, rfl, _⟩ := h
    cases hv

/-! ## Reads that select no referent -/

theorem part_noHeld {c c' : Cursor} {i : Nat} {pre : Path} (h : c.part i pre = some c') :
    ∀ r hd, c' ≠ .held r hd := by
  intro r hd hc
  subst hc
  cases c with
  | held x hdd =>
    cases hdd with
    | owned v =>
      simp only [Cursor.part] at h
      cases hv : v.at? (pre ++ [i]) with
      | none => rw [hv] at h; cases h
      | some u => rw [hv] at h; cases h
    | ref p => cases h
    | range b es ks => cases h
  | value v =>
    simp only [Cursor.part] at h
    cases hv : v.at? (pre ++ [i]) with
    | none => rw [hv] at h; cases h
    | some u => rw [hv] at h; cases h
  | place s' p =>
    simp only [Cursor.part] at h
    split at h
    · cases h
    · cases h
  | through s' hd' => cases h

theorem partStep_noHeld {τ : RelSetting} {parents : τ.Ty → Path} {sel : τ.Ty → Option Owned → Option (Nat × τ.Ty)}
    {o : Option (ReadSoFar τ)} {c : Cursor} {ty : τ.Ty} {e : Bool}
    (h : o.bind (partStep parents sel) = some (c, ty, e)) : ∀ r hd, c ≠ .held r hd := by
  obtain ⟨⟨c0, ty0, e0⟩, _, h1⟩ := rel_bind_some h
  simp only [partStep] at h1
  obtain ⟨⟨k, ty1⟩, _, h2⟩ := rel_bind_some h1
  obtain ⟨c1, h3, h4⟩ := rel_map_some h2
  cases h4
  exact part_noHeld h3

/-- A referent selection finds a reference only at a root, so a read that has
taken a step selects no referent. -/
theorem deref_noHeld {τ : RelSetting} (G : RelFrame τ) (a : Bool) {o : Option (ReadSoFar τ)}
    (h : ∀ c ty e, o = some (c, ty, e) → ∀ r hd, c ≠ .held r hd) : o.bind (stepDeref τ G a) = none := by
  rcases o with _ | ⟨c, ty, e⟩
  · rfl
  · cases c with
    | held r hd => exact absurd rfl (h _ _ _ rfl r hd)
    | value v => rfl
    | place s p => rfl
    | through s hd => rfl

theorem read_noHeld {τ : RelSetting} (G : RelFrame τ) (a : Bool) :
    ∀ t : Term, (∀ x, t ≠ .name x) → (∀ t', t ≠ .entry t') →
      ∀ c ty e, readAt τ G a t = some (c, ty, e) → ∀ r hd, c ≠ .held r hd := by
  intro t h1 h2 c ty e h
  cases t with
  | name x => exact absurd rfl (h1 x)
  | entry t => exact absurd rfl (h2 t)
  | field t f =>
    rw [rel_readAt_field, stepField_eq] at h
    exact partStep_noHeld h
  | payload t v f =>
    rw [rel_readAt_payload, stepPayload_eq] at h
    exact partStep_noHeld h
  | deref t =>
    rw [rel_readAt_deref] at h
    obtain ⟨⟨c0, ty0, e0⟩, _, h3⟩ := rel_bind_some h
    intro r hd hc
    subst hc
    cases c0 with
    | value v => cases h3
    | place s p => cases h3
    | through s hd' => cases h3
    | held x hd' =>
      cases hty : τ.referent ty0 with
      | none =>
        rw [rel_stepDeref_noReferent hty] at h3
        cases h3
      | some ty' =>
        cases hv : τ.refValid G.history x with
        | false =>
          rw [rel_stepDeref_invalid hv] at h3
          cases h3
        | true =>
          rw [rel_stepDeref_valid hty hv] at h3
          obtain ⟨c1, h4, h5⟩ := rel_map_some h3
          cases h5
          cases hd' <;> cases h4
  | index t i =>
    cases hz : (evalVal τ G i).bind Val.asInt with
    | none =>
      rw [rel_readAt_index_none τ G hz] at h
      cases h
    | some z =>
      rw [rel_readAt_index_some τ G hz] at h
      obtain ⟨⟨c0, ty0, e0⟩, h0, h3⟩ := rel_bind_some h
      by_cases hc : ∃ s hd, c0 = .through s hd
      · obtain ⟨s, hd', rfl⟩ := hc
        intro r hd hc
        subst hc
        simp only [stepIndex] at h3
        split at h3
        · split at h3
          · cases h3
          · cases h3
        · cases h3
      · rw [stepIndex_plain z c0 ty0 e0 fun s hd h => hc ⟨s, hd, h⟩, plainIndex_eq] at h3
        exact partStep_noHeld (o := some (c0, ty0, e0)) h3
  | lit b s z => rw [rel_readAt_lit] at h; cases h
  | flt b p => rw [rel_readAt_flt] at h; cases h
  | measure t m => rw [rel_readAt_measure] at h; cases h
  | row r tys args => rw [rel_readAt_row] at h; cases h
  | add x y => rw [rel_readAt_add] at h; cases h
  | sub x y => rw [rel_readAt_sub] at h; cases h
  | mul x y => rw [rel_readAt_mul] at h; cases h

/-! ## What the two frames agree on -/

section Frames

variable (E : RelFrame σ.toRelSetting) (F : RelFrame (frz σ))

/-- The stores of the two frames: the frame of the arguments has the store at
entry alone, and the two stores hold the same constants. -/
structure Stores : Prop where
  bound : F.bound = []
  now : F.now = E.entry
  entry : F.entry = E.entry
  constants : ConstantsKept σ.toRelSetting E.entry E.now

/-- Both frames hold the same content of one type under a name, or neither has
a root of it. -/
def NameGood (x : String) : Prop :=
  List.lookup x E.bound = none ∧
    ((E.lookup x = none ∧ F.lookup x = none) ∨
      ∃ (e : RootEntry σ.toRelSetting) (r : Root),
        E.lookup x = some e ∧ F.lookup x = some { name := x, root := r, held := e.held, ty := e.ty })

/-- A value a term has, it has in the form formation gives it. -/
theorem int_norm {τ : RelSetting} (f : RelFrame τ) {t : Term} {z : Int} (h : evalInt τ f t = some z) :
    evalInt τ f t.norm = some z := by
  unfold evalInt at h ⊢
  obtain ⟨v, hv, hz⟩ := Option.bind_eq_some_iff.1 h
  rw [show evalVal τ f t.norm = some v from rel_evalVal_norm f t v hv]
  exact hz

/-- A position's integer at the point. -/
def posE (t : Term) : ObservationStep :=
  ((evalInt σ.toRelSetting E t).map ObservationStep.index).getD .missing

/-- A position of a formal's region: the integer it was fixed to, or every
offset. -/
def posR (k : Term → Bool) (t : Term) : ObservationStep :=
  if k t then keptStep (evalInt (frz σ) F) t else .every

/-- A formal lists the read, and the store at the point agrees with the store
at entry along its list. -/
def RefGood (u : ReadUse) : Prop :=
  ∀ e ty, E.lookup u.root = some e → σ.referent e.ty = some ty →
    ∃ (k : Term → Bool) (i : String → Option Int),
      (∀ p ks, e.held = .ref p ks → ∃ W', ownedAt E.entry p = some W' ∧
        Listed σ i (u.term.observation (posR F k)) [] ty (ownedAt E.now p) (some W') false) ∧
      ∀ b es ks, e.held = .range b es ks → (σ.element ty).isSome = true ∧
        (∀ p ∈ es, (ownedAt E.entry p).isSome = true) ∧
        Listed σ i (u.term.observation (posR F k)) [] ty (some (projectRange E.now es))
          (some (projectRange E.entry es)) true

/-- What is asked of the names and the referents an expression reads. -/
def Good (bs : List Binder) (w t : Term) : Prop :=
  EntryNormal t ∧ (∀ x ∈ Frames.occ t, NameGood E F x) ∧
    ∀ u ∈ Term.usesIn bs w t, u.selection = some false → RefGood E F u

variable {E F}

theorem posE_term (t : Term) : TermStep (posE E t) = true := by
  unfold posE
  cases evalInt σ.toRelSetting E t <;> rfl

theorem posR_plain (k : Term → Bool) (t : Term) : Plain (posR F k t) = true := by
  unfold posR
  split
  · unfold keptStep
    split
    · rfl
    · split <;> rfl
  · rfl

theorem obs_steps (pos : Term → ObservationStep) (hpos : ∀ t, TermStep (pos t) = true) :
    ∀ t : Term, ∀ s ∈ t.observation pos, TermStep s = true
  | .deref _, s, hs => nomatch hs
  | .field t _, s, hs => by
    rcases List.mem_append.1 hs with hs | hs
    · exact obs_steps pos hpos t s hs
    · rw [List.mem_singleton.1 hs]; rfl
  | .payload t _ _, s, hs => by
    rcases List.mem_append.1 hs with hs | hs
    · exact obs_steps pos hpos t s hs
    · rw [List.mem_singleton.1 hs]; rfl
  | .index t i, s, hs => by
    rcases List.mem_append.1 hs with hs | hs
    · exact obs_steps pos hpos t s hs
    · rw [List.mem_singleton.1 hs]; exact hpos i
  | .measure t _, s, hs => by
    rcases List.mem_append.1 hs with hs | hs
    · exact obs_steps pos hpos t s hs
    · rw [List.mem_singleton.1 hs]; rfl
  | .lit .., s, hs => by rw [List.mem_singleton.1 hs]; rfl
  | .flt .., s, hs => by rw [List.mem_singleton.1 hs]; rfl
  | .name _, s, hs => by rw [List.mem_singleton.1 hs]; rfl
  | .entry _, s, hs => by rw [List.mem_singleton.1 hs]; rfl
  | .row .., s, hs => by rw [List.mem_singleton.1 hs]; rfl
  | .add .., s, hs => by rw [List.mem_singleton.1 hs]; rfl
  | .sub .., s, hs => by rw [List.mem_singleton.1 hs]; rfl
  | .mul .., s, hs => by rw [List.mem_singleton.1 hs]; rfl

theorem obs_plain (pos : Term → ObservationStep) (hpos : ∀ t, Plain (pos t) = true) :
    ∀ t : Term, ∀ s ∈ t.observation pos, Plain s = true
  | .deref _, s, hs => nomatch hs
  | .field t _, s, hs => by
    rcases List.mem_append.1 hs with hs | hs
    · exact obs_plain pos hpos t s hs
    · rw [List.mem_singleton.1 hs]; rfl
  | .payload t _ _, s, hs => by
    rcases List.mem_append.1 hs with hs | hs
    · exact obs_plain pos hpos t s hs
    · rw [List.mem_singleton.1 hs]; rfl
  | .index t i, s, hs => by
    rcases List.mem_append.1 hs with hs | hs
    · exact obs_plain pos hpos t s hs
    · rw [List.mem_singleton.1 hs]; exact hpos i
  | .measure t _, s, hs => by
    rcases List.mem_append.1 hs with hs | hs
    · exact obs_plain pos hpos t s hs
    · rw [List.mem_singleton.1 hs]; rfl
  | .lit .., s, hs => by rw [List.mem_singleton.1 hs]; rfl
  | .flt .., s, hs => by rw [List.mem_singleton.1 hs]; rfl
  | .name _, s, hs => by rw [List.mem_singleton.1 hs]; rfl
  | .entry _, s, hs => by rw [List.mem_singleton.1 hs]; rfl
  | .row .., s, hs => by rw [List.mem_singleton.1 hs]; rfl
  | .add .., s, hs => by rw [List.mem_singleton.1 hs]; rfl
  | .sub .., s, hs => by rw [List.mem_singleton.1 hs]; rfl
  | .mul .., s, hs => by rw [List.mem_singleton.1 hs]; rfl

theorem stepsLe_append {r e r' e' : ObservationPath} (h : StepsLe r e) (h' : StepsLe r' e') :
    StepsLe (r ++ r') (e ++ e') := by
  induction h with
  | nil => exact h'
  | lost => exact .lost
  | missing => exact .missing
  | field f _ ih => exact .field f ih
  | payload u f _ ih => exact .payload u f ih
  | measure m => exact .measure m
  | index z _ ih => exact .index z ih
  | every z _ ih => exact .every z ih

/-! ## The read of a name -/

theorem read_root {τ : RelSetting} {G : RelFrame τ} {x : String} {e : RootEntry τ}
    (hb : List.lookup x G.bound = none) (hl : G.lookup x = some e) (a : Bool) :
    readAt τ G a (.name x) = some (.held e.root e.held, e.ty, false) := by
  simp only [readAt, hb, hl]

theorem read_const {τ : RelSetting} {G : RelFrame τ} {x : String}
    (hb : List.lookup x G.bound = none) (hl : G.lookup x = none) (a : Bool) :
    readAt τ G a (.name x) = constRead τ G a x := by
  simp only [readAt, hb, hl]

theorem lookup_bound (S : Stores E F) (x : String) : List.lookup x F.bound = none := by
  rw [S.bound]
  rfl

/-- The two frames read a constant alike. -/
theorem const_rel (S : Stores E F) (a : Bool) (x : String) :
    VRel (constRead σ.toRelSetting E a x) (constRead (frz σ) F a x : Option (ReadSoFar σ.toRelSetting)) := by
  cases hc : σ.constant x with
  | none =>
    have h1 : constRead σ.toRelSetting E a x = none := by simp only [constRead, hc]
    have h2 : (constRead (frz σ) F a x : Option (ReadSoFar σ.toRelSetting)) = none := by
      show constRead (frz σ) F a x = none
      simp only [constRead, hc]
    exact Or.inl ⟨h1, h2⟩
  | some q =>
    obtain ⟨ty, k⟩ := q
    have hk := S.constants x ty k hc
    have hget : ∀ s : Store, s.get? ⟨.constant x, []⟩ = s.root? (.constant x) := fun s => rfl
    let sE := if a then E.entry else E.now
    have hsE : sE.get? ⟨.constant x, []⟩ = E.entry.get? ⟨.constant x, []⟩ := by
      cases a with
      | true => rfl
      | false => rw [hget, hget]; exact hk.symm
    have h1 : constRead σ.toRelSetting E a x =
        if (sE.get? ⟨.constant x, []⟩).isSome then some (.place sE ⟨.constant x, []⟩, ty, false) else none := by
      simp only [constRead, hc]
      rfl
    have h2 : (constRead (frz σ) F a x : Option (ReadSoFar σ.toRelSetting)) =
        if (E.entry.get? ⟨.constant x, []⟩).isSome then some (.place E.entry ⟨.constant x, []⟩, ty, false)
        else none := by
      show constRead (frz σ) F a x = _
      simp only [constRead, hc, S.now, S.entry, ite_self] <;> rfl
    rw [h1, h2, hsE]
    cases hg : (E.entry.get? ⟨.constant x, []⟩).isSome with
    | false => exact Or.inl ⟨rfl, rfl⟩
    | true =>
      refine Or.inr ⟨_, _, ty, false, false, rfl, rfl, ?_, partless_place _ _, partless_place _ _,
        place_noThrough _ _, place_noThrough _ _⟩
      rw [place_value, place_value]
      unfold ownedAt
      rw [hsE]

theorem name_rel (S : Stores E F) (a : Bool) {x : String} (hx : NameGood E F x) :
    VRel (readAt σ.toRelSetting E a (.name x)) (rd F a (.name x)) := by
  obtain ⟨hb, ⟨h1, h2⟩ | ⟨e, r, h1, h2⟩⟩ := hx
  · have hF : rd F a (.name x) = (constRead (frz σ) F a x : Option (ReadSoFar σ.toRelSetting)) :=
      read_const (lookup_bound S x) h2 a
    rw [read_const hb h1 a, hF]
    exact const_rel S a x
  · have hF : rd F a (.name x) = some (.held r e.held, e.ty, false) := read_root (lookup_bound S x) h2 a
    rw [read_root hb h1 a, hF]
    refine Or.inr ⟨_, _, e.ty, false, false, rfl, rfl, held_value _ _ _, partless_held _ _, partless_held _ _,
      (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩

/-- A name has one value in the two frames. -/
theorem name_value (S : Stores E F) {x : String} (hx : NameGood E F x) :
    evalVal σ.toRelSetting E (.name x) = evalVal (frz σ) F (.name x) := by
  obtain ⟨hb, ⟨h1, h2⟩ | ⟨e, r, h1, h2⟩⟩ := hx
  · have hc := const_rel S false x
    simp only [evalVal, hb, h1, lookup_bound S x, h2]
    rcases hc with ⟨c1, c2⟩ | ⟨c1, c2, ty, e1, e2, h3, h4, hv, _⟩
    · have c2' : constRead (frz σ) F false x = none := c2
      rw [c1, c2']
    · have h4' : constRead (frz σ) F false x = some (c2, ty, e2) := h4
      rw [h3, h4']
      show c1.value?.map Val.ofOwned = c2.value?.map Val.ofOwned
      rw [hv]
  · simp only [evalVal, hb, h1, lookup_bound S x, h2]

theorem name_type (S : Stores E F) {x : String} (hx : NameGood E F x) : E.tyOf x = (F.tyOf x : Option σ.Ty) := by
  obtain ⟨hb, ⟨h1, h2⟩ | ⟨e, r, h1, h2⟩⟩ := hx
  · show E.tyOf x = F.tyOf x
    simp only [RelFrame.tyOf, hb, h1, lookup_bound S x, h2]
  · show E.tyOf x = F.tyOf x
    simp only [RelFrame.tyOf, hb, h1, lookup_bound S x, h2]

/-! ## The read of a referent -/

/-- The read of a referent at the point against the read in the frame of the
arguments, for a read a formal lists. -/
theorem deref_rel (laws : StateLaws σ) (S : Stores E F) {u : ReadUse} (hx : NameGood E F u.root)
    (hr : RefGood E F u) {rest : ObservationPath}
    (hle : ∀ k, StepsLe (u.term.observation (posR F k)) rest) :
    Rl rest (readAt σ.toRelSetting E false (.deref (.name u.root))) (rd F false (.deref (.name u.root))) := by
  have hF : rd F false (.deref (.name u.root)) =
      ((rd F false (.name u.root)).bind (stepDeref (frz σ) F false) : Option (ReadSoFar σ.toRelSetting)) :=
    rel_readAt_deref (frz σ) F false _
  rw [rel_readAt_deref, hF]
  obtain ⟨hb, ⟨h1, h2⟩ | ⟨e, r, h1, h2⟩⟩ := hx
  · refine Or.inl ?_
    rw [read_const hb h1 false, deref_noHeld E false]
    · exact gone_none
    · exact fun c ty e h => const_noHeld h
  · rw [read_root hb h1 false, Option.bind_some]
    cases hty : σ.referent e.ty with
    | none =>
      rw [rel_stepDeref_noReferent hty]
      exact Or.inl gone_none
    | some ty =>
      cases hv : σ.refValid E.history e.root with
      | false =>
        rw [rel_stepDeref_invalid hv]
        exact Or.inl gone_none
      | true =>
        have hF1 : rd F false (.name u.root) = some (.held r e.held, e.ty, false) :=
          read_root (lookup_bound S _) h2 false
        have hty' : (frz σ).referent e.ty = some ty := hty
        have hF2 : (stepDeref (frz σ) F false (.held r e.held, e.ty, false) : Option (ReadSoFar σ.toRelSetting)) =
            (relDerefAt E.entry e.held).map fun c => (c, ty, false) := by
          have h3 := rel_stepDeref_valid (σ := frz σ) (f := F) (a := false) (rt := r) (hd := e.held)
            (ty := e.ty) (ty' := ty) (e := false) hty' rfl
          rw [Bool.or_false, ite_eq_right Bool.false_ne_true, S.now] at h3
          exact h3
        rw [hF1, Option.bind_some, hF2, rel_stepDeref_valid hty hv, Bool.or_false, ite_eq_right Bool.false_ne_true]
        obtain ⟨k, i, hplain, hrange⟩ := hr e ty h1 hty
        have hP := obs_plain (posR F k) (posR_plain k) u.term
        cases hh : e.held with
        | owned w => exact Or.inl gone_none
        | ref p ks =>
          obtain ⟨W', hW', hl⟩ := hplain p ks hh
          show Rl rest (some (.place E.now p, ty, false)) (some (.place E.entry p, ty, false))
          cases hW : ownedAt E.now p with
          | none => exact Or.inl (gone_place hW ty false)
          | some W =>
            refine Or.inr (Or.inr (Or.inl ⟨[], ty, vl_place hW ty false, vl_place hW' ty false, ?_⟩))
            rw [cvo_place, cvo_place, hW, hW']
            rw [hW] at hl
            exact (refine laws i (hle k) hP [] ty _ _ false hl).1
        | range b es ks =>
          obtain ⟨hel, htyped, hl⟩ := hrange b es ks hh
          obtain ⟨el, hel⟩ := Option.isSome_iff_exists.1 hel
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨E.now, E.entry, b, es, ks, ty, el, false, false, rfl, rfl, hel, htyped,
            (refine laws i (hle k) hP [] ty _ _ true hl).1⟩)))

/-- The read of a referent at entry is one read in the two frames. -/
theorem deref_entry_rel (S : Stores E F) {y : String} (hx : NameGood E F y) (rest : ObservationPath) :
    Rl rest (readAt σ.toRelSetting E false (.deref (.entry (.name y))))
      (rd F false (.deref (.entry (.name y)))) := by
  have hF : rd F false (.deref (.entry (.name y))) =
      (((rd F true (.name y)).map (relFlag true)).bind (stepDeref (frz σ) F false) :
        Option (ReadSoFar σ.toRelSetting)) := by
    have h1 := rel_readAt_deref (frz σ) F false (.entry (.name y))
    rw [rel_readAt_entry] at h1
    exact h1
  rw [rel_readAt_deref, rel_readAt_entry, hF]
  obtain ⟨hb, ⟨h1, h2⟩ | ⟨e, r, h1, h2⟩⟩ := hx
  · refine Or.inl ?_
    rw [read_const hb h1 true, deref_noHeld E false]
    · exact gone_none
    · intro c ty e h
      obtain ⟨⟨c0, ty0, e0⟩, h3, h4⟩ := rel_map_some h
      cases h4
      exact const_noHeld h3
  · have hE1 : (readAt σ.toRelSetting E true (.name y)).map (relFlag true) =
        some (.held e.root e.held, e.ty, true) := by
      rw [read_root hb h1 true]
      rfl
    have hF1 : (rd F true (.name y)).map (relFlag true) = some (.held r e.held, e.ty, true) := by
      have h3 : rd F true (.name y) = some (.held r e.held, e.ty, false) :=
        read_root (lookup_bound S _) h2 true
      rw [h3]
      rfl
    rw [hE1, hF1, Option.bind_some, Option.bind_some]
    cases hty : σ.referent e.ty with
    | none =>
      rw [rel_stepDeref_noReferent hty]
      exact Or.inl gone_none
    | some ty =>
      cases hv : σ.refValid E.history e.root with
      | false =>
        rw [rel_stepDeref_invalid hv]
        exact Or.inl gone_none
      | true =>
        have hty' : (frz σ).referent e.ty = some ty := hty
        have hF2 : (stepDeref (frz σ) F false (.held r e.held, e.ty, true) : Option (ReadSoFar σ.toRelSetting)) =
            (relDerefAt E.entry e.held).map fun c => (c, ty, true) := by
          have h3 := rel_stepDeref_valid (σ := frz σ) (f := F) (a := false) (rt := r) (hd := e.held)
            (ty := e.ty) (ty' := ty) (e := true) hty' rfl
          rw [Bool.or_true, ite_eq_left rfl, S.entry] at h3
          exact h3
        rw [hF2, rel_stepDeref_valid hty hv, Bool.or_true, ite_eq_left rfl]
        cases hh : e.held with
        | owned w => exact Or.inl gone_none
        | ref p =>
          exact Or.inr (Or.inl (Or.inr ⟨_, _, ty, true, true, rfl, rfl, rfl, partless_place _ _,
            partless_place _ _, place_noThrough _ _, place_noThrough _ _⟩))
        | range b es ks =>
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨E.entry, b, es, ks, ty, true, true, rfl, rfl⟩)))

/-! ## An expression, step by step -/

/-- Expressions smaller than `n` keep their values. -/
def Kept (E : RelFrame σ.toRelSetting) (F : RelFrame (frz σ)) (bs : List Binder) (n : Nat) : Prop :=
  ∀ t, sizeOf t < n → Good E F bs t t → ∀ v, evalVal σ.toRelSetting E t = some v → evalVal (frz σ) F t = some v

theorem int_kept {bs : List Binder} {n : Nat} (H : Kept E F bs n) {t : Term} (hs : sizeOf t < n)
    (hg : Good E F bs t t) {z : Int} (h : evalInt σ.toRelSetting E t = some z) :
    evalInt (frz σ) F t = some z := by
  obtain ⟨v, h1, h2⟩ := rel_bind_some h
  unfold evalInt
  rw [H t hs hg v h1]
  exact h2

theorem Good.index {bs : List Binder} {w t i : Term} (h : Good E F bs w (.index t i)) :
    Good E F bs w t ∧ Good E F bs i i := by
  obtain ⟨⟨h1, h2⟩, hn, hu⟩ := h
  exact ⟨⟨h1, fun x hx => hn x (List.mem_append_left _ hx), fun u hu' => hu u (List.mem_append_left _ hu')⟩,
    ⟨h2, fun x hx => hn x (List.mem_append_right _ hx), fun u hu' => hu u (List.mem_append_right _ hu')⟩⟩

/-- The steps of a read at the point lie within the steps of a formal's region
of it. -/
theorem steps_le {bs : List Binder} {n : Nat} (H : Kept E F bs n) (k : Term → Bool) (w : Term) :
    ∀ t : Term, sizeOf t ≤ n → Good E F bs w t →
      StepsLe (t.observation (posR F k)) (t.observation (posE E))
  | .deref _, _, _ => .nil
  | .field t f, hs, hg =>
    stepsLe_append (steps_le H k w t (by simp only [Term.field.sizeOf_spec] at hs; omega) hg) (.field f .nil)
  | .payload t v f, hs, hg =>
    stepsLe_append (steps_le H k w t (by simp only [Term.payload.sizeOf_spec] at hs; omega) hg)
      (.payload v f .nil)
  | .measure t m, hs, hg =>
    stepsLe_append (steps_le H k w t (by simp only [Term.measure.sizeOf_spec] at hs; omega) hg) (.measure m)
  | .index t i, hs, hg => by
    simp only [Term.index.sizeOf_spec] at hs
    refine stepsLe_append (steps_le H k w t (by omega) hg.index.1) ?_
    show StepsLe [posR F k i] [posE E i]
    unfold posE
    cases hz : evalInt σ.toRelSetting E i with
    | none => exact .missing
    | some z =>
      unfold posR keptStep
      rw [int_norm _ (int_kept H (by omega) hg.index.2 hz)]
      split
      · exact .index z .nil
      · exact .every z .nil
  | .lit .., _, _ => .lost
  | .flt .., _, _ => .lost
  | .name _, _, _ => .lost
  | .entry _, _, _ => .lost
  | .row .., _, _ => .lost
  | .add .., _, _ => .lost
  | .sub .., _, _ => .lost
  | .mul .., _, _ => .lost

/-- The read of an expression at the point against its read in the frame of
the arguments, where `rest` is the rest of the read it begins. -/
theorem read_rel (laws : StateLaws σ) (S : Stores E F) {bs : List Binder} {n : Nat} (H : Kept E F bs n)
    {w : Term} (hw : sizeOf w ≤ n) (hgw : Good E F bs w w) :
    ∀ (t : Term) (rest : ObservationPath), sizeOf t ≤ n → Good E F bs w t →
      w.observation (posE E) = t.observation (posE E) ++ rest →
      Rl rest (readAt σ.toRelSetting E false t) (rd F false t)
  | .name x, rest, _, hg, _ => Or.inr (Or.inl (name_rel S false (hg.2.1 x List.mem_cons_self)))
  | .entry t, rest, _, hg, _ => by
    obtain ⟨x, rfl⟩ := hg.1
    have hF : rd F false (.entry (.name x)) = (rd F true (.name x)).map (relFlag true) :=
      rel_readAt_entry (frz σ) F false (.name x)
    rw [rel_readAt_entry, hF]
    rcases name_rel S true (hg.2.1 x List.mem_cons_self) with ⟨h1, h2⟩ | ⟨c1, c2, ty, e1, e2, h1, h2, h3⟩
    · rw [h1, h2]
      exact Or.inl gone_none
    · rw [h1, h2]
      exact Or.inr (Or.inl (Or.inr ⟨c1, c2, ty, true, true, rfl, rfl, h3⟩))
  | .field t f, rest, hs, hg, he => by
    have he' : w.observation (posE E) = t.observation (posE E) ++ (.field f :: rest) := by
      rw [he]
      simp only [Term.observation, List.append_assoc, List.singleton_append]
    have hT : ∀ s ∈ rest, TermStep s = true := fun s hs' =>
      obs_steps (posE E) posE_term w s (by rw [he]; exact List.mem_append_right _ hs')
    have ih := read_rel laws S H hw hgw t (.field f :: rest)
      (by simp only [Term.field.sizeOf_spec] at hs; omega) hg he'
    have hF : rd F false (.field t f) = (rd F false t).bind (stepField σ.toRelSetting f) :=
      (rel_readAt_field (frz σ) F false t f).trans
        (congrArg (fun k : ReadSoFar σ.toRelSetting → Option (ReadSoFar σ.toRelSetting) => (rd F false t).bind k)
          (stepField_frz f))
    rw [rel_readAt_field, hF]
    exact rl_field hT ih
  | .payload t v f, rest, hs, hg, he => by
    have he' : w.observation (posE E) = t.observation (posE E) ++ (.payload v f :: rest) := by
      rw [he]
      simp only [Term.observation, List.append_assoc, List.singleton_append]
    have ih := read_rel laws S H hw hgw t (.payload v f :: rest)
      (by simp only [Term.payload.sizeOf_spec] at hs; omega) hg he'
    have hF : rd F false (.payload t v f) = (rd F false t).bind (stepPayload σ.toRelSetting v f) :=
      (rel_readAt_payload (frz σ) F false t v f).trans
        (congrArg (fun k : ReadSoFar σ.toRelSetting → Option (ReadSoFar σ.toRelSetting) => (rd F false t).bind k)
          (stepPayload_frz v f))
    rw [rel_readAt_payload, hF]
    exact rl_payload ih
  | .index t i, rest, hs, hg, he => by
    simp only [Term.index.sizeOf_spec] at hs
    cases hz : evalInt σ.toRelSetting E i with
    | none =>
      rw [rel_readAt_index_none σ.toRelSetting E hz]
      exact Or.inl gone_none
    | some z =>
      have hzF : evalInt (frz σ) F i = some z := int_kept H (by omega) hg.index.2 hz
      have hp : posE E i = .index z := by
        unfold posE
        rw [hz]
        rfl
      have he' : w.observation (posE E) = t.observation (posE E) ++ (.index z :: rest) := by
        rw [he]
        simp only [Term.observation, List.append_assoc, List.singleton_append, hp]
      have ih := read_rel laws S H hw hgw t (.index z :: rest) (by omega) hg.index.1 he'
      have hF : rd F false (.index t i) = (rd F false t).bind (stepIndex σ.toRelSetting z) :=
        (rel_readAt_index_some (frz σ) F hzF).trans
          (congrArg (fun k : ReadSoFar σ.toRelSetting → Option (ReadSoFar σ.toRelSetting) => (rd F false t).bind k)
            (stepIndex_frz z))
      rw [rel_readAt_index_some σ.toRelSetting E hz, hF]
      exact rl_index ih
  | .deref t, rest, hs, hg, he => by
    have he' : w.observation (posE E) = rest := he
    cases t with
    | name y =>
      have hu : (⟨bs, y, w, some false⟩ : ReadUse) ∈ Term.usesIn bs w (.deref (.name y)) := List.mem_cons_self
      have hr := hg.2.2 _ hu rfl
      exact deref_rel laws S (u := ⟨bs, y, w, some false⟩) (hg.2.1 y List.mem_cons_self) hr
        fun k => by rw [← he']; exact steps_le H k w w hw hgw
    | entry t' =>
      obtain ⟨y, rfl⟩ : ∃ y, t' = .name y := hg.1
      exact deref_entry_rel S (hg.2.1 y List.mem_cons_self) rest
    | _ =>
      refine Or.inl ?_
      rw [rel_readAt_deref, deref_noHeld E false (read_noHeld E false _ (by intro x h; cases h) (by intro x h; cases h))]
      exact gone_none
  | .lit .., _, _, _, _ => Or.inl (by rw [rel_readAt_lit]; exact gone_none)
  | .flt .., _, _, _, _ => Or.inl (by rw [rel_readAt_flt]; exact gone_none)
  | .measure .., _, _, _, _ => Or.inl (by rw [rel_readAt_measure]; exact gone_none)
  | .row .., _, _, _, _ => Or.inl (by rw [rel_readAt_row]; exact gone_none)
  | .add .., _, _, _, _ => Or.inl (by rw [rel_readAt_add]; exact gone_none)
  | .sub .., _, _, _, _ => Or.inl (by rw [rel_readAt_sub]; exact gone_none)
  | .mul .., _, _, _, _ => Or.inl (by rw [rel_readAt_mul]; exact gone_none)

/-! ## The value of an expression -/

mutual
theorem typeOf_frz (T : String → Option σ.Ty) : ∀ t : Term,
    (typeOf (frz σ) T t : Option σ.Ty) = typeOf σ.toRelSetting T t
  | .lit .. => rfl
  | .flt .. => rfl
  | .name _ => rfl
  | .entry t => typeOf_frz T t
  | .field t f =>
    congrArg (fun o : Option σ.Ty => o.bind fun ty => (σ.field ty f).map fun p : Nat × σ.Ty => p.2) (typeOf_frz T t)
  | .payload t v f =>
    congrArg (fun o : Option σ.Ty => o.bind fun ty => (σ.payloadField ty v f).map fun p : Nat × σ.Ty => p.2)
      (typeOf_frz T t)
  | .deref t => congrArg (fun o : Option σ.Ty => o.bind σ.referent) (typeOf_frz T t)
  | .index t _ => congrArg (fun o : Option σ.Ty => o.bind σ.element) (typeOf_frz T t)
  | .measure t m =>
    congrArg (fun o : Option σ.Ty => o.bind fun ty => if σ.hasMeasure ty m then some (σ.int 64 false) else none)
      (typeOf_frz T t)
  | .row r tys args => by
    have h := typesOf_frz T args
    cases h1 : tys.mapM σ.named with
    | none =>
      have h1' : tys.mapM (frz σ).named = none := h1
      simp only [typeOf, h1] <;> rfl
    | some ts =>
      have h1' : tys.mapM (frz σ).named = some ts := h1
      cases h2 : typesOf σ.toRelSetting T args with
      | none =>
        have h2' : typesOf (frz σ) T args = none := h.trans h2
        simp only [typeOf, h1, h2, h2'] <;> rfl
      | some ats =>
        have h2' : typesOf (frz σ) T args = some ats := h.trans h2
        simp only [typeOf, h1, h2, h2'] <;> rfl
  | .add a _ => typeOf_frz T a
  | .sub a _ => typeOf_frz T a
  | .mul a _ => typeOf_frz T a

theorem typesOf_frz (T : String → Option σ.Ty) : ∀ ts : Terms,
    (typesOf (frz σ) T ts : Option (List σ.Ty)) = typesOf σ.toRelSetting T ts
  | .nil => rfl
  | .cons t r => by
    have h1 := typeOf_frz T t
    have h2 := typesOf_frz T r
    cases e1 : typeOf σ.toRelSetting T t with
    | none =>
      have e1' : typeOf (frz σ) T t = none := h1.trans e1
      simp only [typesOf, e1, e1'] <;> rfl
    | some ty =>
      have e1' : typeOf (frz σ) T t = some ty := h1.trans e1
      cases e2 : typesOf σ.toRelSetting T r with
      | none =>
        have e2' : typesOf (frz σ) T r = none := h2.trans e2
        simp only [typesOf, e1, e1', e2, e2'] <;> rfl
      | some tys =>
        have e2' : typesOf (frz σ) T r = some tys := h2.trans e2
        simp only [typesOf, e1, e1', e2, e2'] <;> rfl
end

theorem types_kept (S : Stores E F) {args : Terms} (h : ∀ x ∈ Frames.occs args, NameGood E F x) :
    (typesOf (frz σ) F.tyOf args : Option (List σ.Ty)) = typesOf σ.toRelSetting E.tyOf args := by
  have h1 := typesOf_map (σ := σ.toRelSetting) (T1 := E.tyOf) (T2 := (F.tyOf : String → Option σ.Ty)) Term.name args
    fun y hy => name_type S (h y hy)
  rw [mapTs_name] at h1
  rw [h1]
  exact typesOf_frz (F.tyOf : String → Option σ.Ty) args

theorem args_kept {bs : List Binder} {n : Nat} (H : Kept E F bs n) : ∀ ts : Terms, sizeOf ts < n →
    EntryNormalTs ts → (∀ x ∈ Frames.occs ts, NameGood E F x) →
    (∀ u ∈ Terms.usesIn bs ts, u.selection = some false → RefGood E F u) →
    ∀ vs, evalVals σ.toRelSetting E ts = some vs → evalVals (frz σ) F ts = some vs
  | .nil, _, _, _, _, _, h => h
  | .cons t r, hs, hn, hx, hu, vs, h => by
    simp only [Terms.cons.sizeOf_spec] at hs
    simp only [evalVals] at h ⊢
    cases h1 : evalVal σ.toRelSetting E t with
    | none => rw [h1] at h; cases h
    | some v =>
      cases h2 : evalVals σ.toRelSetting E r with
      | none => rw [h1, h2] at h; cases h
      | some vs' =>
        rw [h1, h2] at h
        rw [H t (by omega) ⟨hn.1, fun x h => hx x (List.mem_append_left _ h),
            fun u h => hu u (List.mem_append_left _ h)⟩ v h1,
          args_kept H r (by omega) hn.2 (fun x h => hx x (List.mem_append_right _ h))
            (fun u h => hu u (List.mem_append_right _ h)) vs' h2]
        exact h

/-- An affine expression keeps its value where its two sides do. -/
theorem sides_kept {bs : List Binder} {n : Nat} (H : Kept E F bs n) {a b : Term} (ha : sizeOf a < n)
    (hb : sizeOf b < n) (hga : Good E F bs a a) (hgb : Good E F bs b b) (op : Int → Int → Int) {v : Val}
    (h : (match (evalVal σ.toRelSetting E a).bind Val.asInt, (evalVal σ.toRelSetting E b).bind Val.asInt with
      | some x, some y => some (Val.int (op x y))
      | _, _ => none) = some v) :
    (match (evalVal (frz σ) F a).bind Val.asInt, (evalVal (frz σ) F b).bind Val.asInt with
      | some x, some y => some (Val.int (op x y))
      | _, _ => none) = some v := by
  cases h1 : (evalVal σ.toRelSetting E a).bind Val.asInt with
  | none => rw [h1] at h; cases h
  | some x =>
    cases h2 : (evalVal σ.toRelSetting E b).bind Val.asInt with
    | none => rw [h1, h2] at h; cases h
    | some y =>
      rw [h1, h2] at h
      have h3 : (evalVal (frz σ) F a).bind Val.asInt = some x := int_kept H ha hga h1
      have h4 : (evalVal (frz σ) F b).bind Val.asInt = some y := int_kept H hb hgb h2
      rw [h3, h4]
      exact h

theorem Good.sides {bs : List Binder} {a b : Term} {l : List ReadUse}
    (hl : l = Term.usesIn bs a a ++ Term.usesIn bs b b) (hn : EntryNormal a ∧ EntryNormal b)
    (hx : ∀ x ∈ Frames.occ a ++ Frames.occ b, NameGood E F x)
    (hu : ∀ u ∈ l, u.selection = some false → RefGood E F u) : Good E F bs a a ∧ Good E F bs b b := by
  subst hl
  exact ⟨⟨hn.1, fun x h => hx x (List.mem_append_left _ h), fun u h => hu u (List.mem_append_left _ h)⟩,
    ⟨hn.2, fun x h => hx x (List.mem_append_right _ h), fun u h => hu u (List.mem_append_right _ h)⟩⟩

theorem kept_succ (laws : StateLaws σ) (S : Stores E F) {bs : List Binder} {n : Nat} (H : Kept E F bs n) :
    Kept E F bs (n + 1) := by
  intro t hs hg v hv
  have hs' : sizeOf t ≤ n := Nat.le_of_lt_succ hs
  have hread := read_rel laws S H hs' hg t [] hs' hg (List.append_nil _).symm
  cases t with
  | lit b s z => exact hv
  | flt b p => exact hv
  | name x => rw [← name_value S (hg.2.1 x List.mem_cons_self)]; exact hv
  | entry t =>
    obtain ⟨x, rfl⟩ : ∃ x, t = .name x := hg.1
    rw [Frames.evalVal_entry_name] at hv ⊢
    refine rl_value (o1 := readAt σ.toRelSetting E true (.name x)) (o2 := rd F true (.name x)) ?_ hv
    exact Or.inr (Or.inl (name_rel S true (hg.2.1 x List.mem_cons_self)))
  | field t f =>
    rw [rel_evalVal_field] at hv ⊢
    exact rl_value hread hv
  | payload t u f =>
    rw [rel_evalVal_payload] at hv ⊢
    exact rl_value hread hv
  | deref t =>
    rw [rel_evalVal_deref] at hv ⊢
    exact rl_value hread hv
  | index t i =>
    rw [rel_evalVal_index] at hv ⊢
    exact rl_value hread hv
  | measure t m =>
    rw [rel_evalVal_measure] at hv ⊢
    have hm := read_rel laws S H hs' hg t [.measure m]
      (by simp only [Term.measure.sizeOf_spec] at hs'; omega) hg rfl
    exact (measure_frz m (rd F false t)).trans (rl_measure (o2 := rd F false t) hm hv)
  | row r tys args =>
    simp only [Term.row.sizeOf_spec] at hs'
    cases h1 : tys.mapM σ.named with
    | none => simp [evalVal, h1] at hv
    | some ts =>
      cases h2 : typesOf σ.toRelSetting E.tyOf args with
      | none => simp [evalVal, h1, h2] at hv
      | some ats =>
        cases h3 : evalVals σ.toRelSetting E args with
        | none => simp [evalVal, h1, h2, h3] at hv
        | some vs =>
          simp only [evalVal, h1, h2, h3] at hv
          have k1 : tys.mapM (frz σ).named = some ts := h1
          have k2 : typesOf (frz σ) F.tyOf args = some ats := (types_kept S hg.2.1).trans h2
          have k3 := args_kept H args (by omega) hg.1 hg.2.1 hg.2.2 vs h3
          simp only [evalVal, k1, k2, k3]
          exact hv
  | add a b =>
    simp only [Term.add.sizeOf_spec] at hs'
    obtain ⟨ga, gb⟩ := Good.sides (bs := bs) (a := a) (b := b) rfl hg.1 hg.2.1 hg.2.2
    simp only [evalVal] at hv ⊢
    exact sides_kept H (by omega) (by omega) ga gb (· + ·) hv
  | sub a b =>
    simp only [Term.sub.sizeOf_spec] at hs'
    obtain ⟨ga, gb⟩ := Good.sides (bs := bs) (a := a) (b := b) rfl hg.1 hg.2.1 hg.2.2
    simp only [evalVal] at hv ⊢
    exact sides_kept H (by omega) (by omega) ga gb (· - ·) hv
  | mul a b =>
    simp only [Term.mul.sizeOf_spec] at hs'
    obtain ⟨ga, gb⟩ := Good.sides (bs := bs) (a := a) (b := b) rfl hg.1 hg.2.1 hg.2.2
    simp only [evalVal] at hv ⊢
    exact sides_kept H (by omega) (by omega) ga gb (· * ·) hv

theorem kept_all (laws : StateLaws σ) (S : Stores E F) (bs : List Binder) : ∀ n, Kept E F bs n
  | 0 => fun _ h => absurd h (Nat.not_lt_zero _)
  | n + 1 => kept_succ laws S (kept_all laws S bs n)

/-- A frozen position has at the point, where it has a value there, the value
it was fixed to. -/
theorem value_kept (laws : StateLaws σ) (S : Stores E F) {bs : List Binder} {t : Term} (hg : Good E F bs t t)
    {z : Int} (h : evalInt σ.toRelSetting E t = some z) : evalInt (frz σ) F t = some z :=
  int_kept (kept_all laws S bs _) (Nat.lt_succ_self _) hg h

/-- Every read's steps at the point lie within the steps of a formal's region
of it. -/
theorem steps_all (laws : StateLaws σ) (S : Stores E F) {bs : List Binder} (k : Term → Bool) {t : Term}
    (hg : Good E F bs t t) : StepsLe (t.observation (posR F k)) (t.observation (posE E)) :=
  steps_le (kept_all laws S bs _) k t t (Nat.le_refl _) hg

end Frames

end Frozen
end StateProof
end Kernel
