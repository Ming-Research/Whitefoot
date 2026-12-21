import Whitefoot.StateProof.Basics

/-!
# Piece 4 of part L8's proofs: a relation over the names a point reads, rewritten over values (#897)

This file will hold the proof of `ReadMapMeans` and `ValuesForCovered`. It reads the lemmas of
`StateProof/Basics.lean` directly, and may take `TransfersExtend` as the premise of an
implication. `research/investigations/spec-redesign/LEAN-L8.md`, "The pieces
of the proofs", says what it proves and what it may take.

## Observations

A read map's agreement for a selection compares what `observePath` lists of the source's
referent and of the value standing for it, along the steps the read takes after the referent
selection (`ReadUse.sameObservation`). The lemmas below take an equality of two such lists
apart step by step: each step of a read that a term forms is a field, a payload field, a
subscript or a measure (`TermStep`), and equal lists give the next step's lists equal. A read
so far that reads a value at a type is then read alike, along the steps that remain, in the
two frames (`ObsRel`).
-/

namespace Kernel
namespace ReadMapProof

open RelSubst

variable {σ : StateSetting}

/-! ## The steps a term's observation takes -/

/-- A step a read that a term forms takes after its referent selection. -/
def TermStep : ObservationStep → Bool
  | .field _ | .payload _ _ | .index _ | .measure _ | .missing => true
  | _ => false

/-- An observation of a term takes only the steps a term forms. -/
theorem obs_steps (pos : Term → ObservationStep) (hpos : ∀ t, TermStep (pos t) = true) :
    ∀ t : Term, ∀ s ∈ t.observation pos, TermStep s = true
  | .deref _, s, hs => by simp [Term.observation] at hs
  | .field t _, s, hs => by
    simp only [Term.observation, List.mem_append, List.mem_singleton] at hs
    rcases hs with hs | rfl
    · exact obs_steps pos hpos t s hs
    · rfl
  | .payload t _ _, s, hs => by
    simp only [Term.observation, List.mem_append, List.mem_singleton] at hs
    rcases hs with hs | rfl
    · exact obs_steps pos hpos t s hs
    · rfl
  | .index t i, s, hs => by
    simp only [Term.observation, List.mem_append, List.mem_singleton] at hs
    rcases hs with hs | rfl
    · exact obs_steps pos hpos t s hs
    · exact hpos i
  | .measure t _, s, hs => by
    simp only [Term.observation, List.mem_append, List.mem_singleton] at hs
    rcases hs with hs | rfl
    · exact obs_steps pos hpos t s hs
    · rfl
  | .lit .., s, hs => by simp [Term.observation] at hs; subst hs; rfl
  | .name _, s, hs => by simp [Term.observation] at hs; subst hs; rfl
  | .entry _, s, hs => by simp [Term.observation] at hs; subst hs; rfl
  | .row .., s, hs => by simp [Term.observation] at hs; subst hs; rfl
  | .add .., s, hs => by simp [Term.observation] at hs; subst hs; rfl
  | .sub .., s, hs => by simp [Term.observation] at hs; subst hs; rfl
  | .mul .., s, hs => by simp [Term.observation] at hs; subst hs; rfl

/-! ## What an observation lists -/

section Listed

variable (idx : String → Option Int)

/-- Each part an observation of a value lists lies at or below the path it starts at. -/
theorem op_len :
    ∀ (L : ObservationPath), (∀ s ∈ L, TermStep s = true) →
      ∀ (path : Path) (ty : σ.Ty) (w : Option Owned),
        ∀ p ∈ observePath σ idx L path ty w false, path.length ≤ p.path.length
  | [], _, path, ty, w, p, hp => by
    simp only [observePath, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hp
    subst hp
    exact Nat.le_refl _
  | s :: rest, hT, path, ty, w, p, hp => by
    have hrest : ∀ s' ∈ rest, TermStep s' = true := fun s' h => hT s' (List.mem_cons_of_mem _ h)
    have hs : TermStep s = true := hT s List.mem_cons_self
    have under : ∀ (q : Path) (el : σ.Ty) (x : Option Owned),
        p ∈ observePath σ idx rest (path ++ q) el x false → path.length ≤ p.path.length := by
      intro q el x hq
      have := op_len rest hrest (path ++ q) el x p hq
      simp only [List.length_append] at this
      omega
    cases s with
    | missing =>
      simp only [observePath, List.mem_singleton] at hp
      subst hp
      exact Nat.le_refl _
    | field f =>
      simp only [observePath] at hp
      split at hp
      · split at hp
        · exact under _ _ _ hp
        · simp only [List.mem_singleton] at hp
          subst hp
          exact Nat.le_refl _
      · simp only [List.mem_singleton] at hp
        subst hp
        exact Nat.le_refl _
    | payload v f =>
      simp only [observePath] at hp
      split at hp
      · split at hp
        · rcases List.mem_cons.1 hp with hp | hp
          · subst hp
            exact Nat.le_refl _
          · exact under _ _ _ hp
        · simp only [List.mem_singleton] at hp
          subst hp
          exact Nat.le_refl _
      · simp only [List.mem_singleton] at hp
        subst hp
        exact Nat.le_refl _
    | index z =>
      cases w with
      | none =>
        simp only [observePath, List.mem_singleton] at hp
        subst hp
        exact Nat.le_refl _
      | some a =>
        cases hel : σ.element ty with
        | none =>
          simp only [observePath, hel, List.mem_singleton] at hp
          subst hp
          exact Nat.le_refl _
        | some el =>
          simp only [observePath, hel, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_map]
            at hp
          rcases hp with ⟨q, -, rfl⟩ | hp
          · simp only [List.length_append]
            omega
          · split at hp
            · rcases List.mem_cons.1 hp with hp | hp
              · subst hp
                exact Nat.le_refl _
              · exact under _ _ _ hp
            · simp only [List.mem_singleton] at hp
              subst hp
              exact Nat.le_refl _
    | measure m =>
      cases w with
      | none =>
        simp only [observePath, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.mem_singleton] at hp
        subst hp
        simp only [List.length_append]
        omega
      | some a =>
        simp only [observePath, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_map,
          List.mem_singleton] at hp
        rcases hp with ⟨q, -, rfl⟩ | rfl
        · simp only [List.length_append]
          omega
        · simp only [List.length_append]
          omega
    | every => simp [TermStep] at hs
    | group _ => simp [TermStep] at hs

end Listed

/-- Two lists that each begin with descriptors and then a part that is no
descriptor are one list exactly where their descriptors, those parts and
their rests are. -/
theorem split_desc :
    ∀ (l1 l2 : List ObservedPart) (x y : ObservedPart) (r1 r2 : List ObservedPart),
      (∀ p ∈ l1, p.descriptor = true) → (∀ p ∈ l2, p.descriptor = true) →
      x.descriptor = false → y.descriptor = false →
      l1 ++ x :: r1 = l2 ++ y :: r2 → l1 = l2 ∧ x = y ∧ r1 = r2
  | [], [], x, y, r1, r2, _, _, _, _, h => by
    simp only [List.nil_append, List.cons.injEq] at h
    exact ⟨rfl, h.1, h.2⟩
  | [], b :: l2, x, y, r1, r2, _, h2, hx, _, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    have hb := h2 b List.mem_cons_self
    rw [← h.1, hx] at hb
    cases hb
  | a :: l1, [], x, y, r1, r2, h1, _, _, hy, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    have ha := h1 a List.mem_cons_self
    rw [h.1, hy] at ha
    cases ha
  | a :: l1, b :: l2, x, y, r1, r2, h1, h2, hx, hy, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨e1, e2, e3⟩ := split_desc l1 l2 x y r1 r2 (fun p hp => h1 p (List.mem_cons_of_mem _ hp))
      (fun p hp => h2 p (List.mem_cons_of_mem _ hp)) hx hy h.2
    exact ⟨by rw [h.1, e1], e2, e3⟩

/-! ## Equal observations, step by step -/

/-- The observation of a value along the steps a term's read takes. -/
abbrev OP (σ : StateSetting) (L : ObservationPath) (path : Path) (ty : σ.Ty) (w : Option Owned) :
    List ObservedPart :=
  observePath σ (fun _ => none) L path ty w false

/-- The descriptor parts an observation lists ahead of a selection. -/
theorem deps_desc (path : Path) (ty : σ.Ty) (a : Owned) (q : LayoutQuery) :
    ∀ p ∈ (layoutPaths σ ty a q).map (fun r =>
      ({ path := path ++ r, value := a.at? r, support := true, descriptor := true } : ObservedPart)),
      p.descriptor = true := by
  intro p hp
  obtain ⟨r, -, rfl⟩ := List.mem_map.1 hp
  rfl

theorem map_ofNat_inj : ∀ {a b : Option Nat}, a.map Int.ofNat = b.map Int.ofNat → a = b
  | none, none, _ => rfl
  | some _, some _, h => by
    first
      | (simp at h; rw [h])
      | (simp at h; subst h; rfl)
      | simp_all
  | none, some _, h => by simp at h
  | some _, none, h => by simp at h

theorem op_nil {path : Path} {ty : σ.Ty} {w w' : Option Owned}
    (h : OP σ [] path ty w = OP σ [] path ty w') : w = w' := by
  have := congrArg (fun l : List ObservedPart => l.head?.bind ObservedPart.value) h
  simpa [OP, observePath] using this

theorem op_field {f : String} {rest : ObservationPath} {path : Path} {ty el : σ.Ty} {i : Nat}
    {w w' : Option Owned} (hT : ∀ s ∈ rest, TermStep s = true) (hf : σ.field ty f = some (i, el))
    (h : OP σ (.field f :: rest) path ty w = OP σ (.field f :: rest) path ty w') :
    OP σ rest (path ++ [i]) el (w.bind fun x => x.at? [i]) =
      OP σ rest (path ++ [i]) el (w'.bind fun x => x.at? [i]) := by
  have no : ∀ a : Owned, OP σ (.field f :: rest) path ty (some a) ≠ OP σ (.field f :: rest) path ty none := by
    intro a he
    have e1 : OP σ (.field f :: rest) path ty (some a) = OP σ rest (path ++ [i]) el (a.at? [i]) := by
      simp [OP, observePath, hf]
    have e2 : OP σ (.field f :: rest) path ty none = [({ path := path, support := true } : ObservedPart)] := by
      simp [OP, observePath, hf]
    rw [e1, e2] at he
    have hm : ({ path := path, support := true } : ObservedPart) ∈ OP σ rest (path ++ [i]) el (a.at? [i]) := by
      rw [he]
      exact List.mem_singleton_self _
    have := op_len (σ := σ) (fun _ => none) rest hT (path ++ [i]) el (a.at? [i]) _ hm
    simp only [List.length_append, List.length_singleton] at this
    omega
  cases w with
  | none =>
    cases w' with
    | none => rfl
    | some b => exact absurd h.symm (no b)
  | some a =>
    cases w' with
    | none => exact absurd h (no a)
    | some b => simpa [OP, observePath, hf] using h

/-- The selection a payload step makes of a value: its part where the value holds
the variant. -/
theorem selPayload_some {v fl : String} {ty : σ.Ty} {vs : List String} {i : Nat} {el : σ.Ty}
    (hv : σ.variants ty = some vs) (hp : σ.payloadField ty v fl = some (i, el)) (w : Owned) :
    selPayload σ.toRelSetting v fl ty (some w) =
      if (w.tag?.isSome && indexIn v vs == w.tag?) = true then some (i, el) else none := by
  simp only [selPayload, hv]
  cases hn : indexIn v vs with
  | none =>
    cases ht : w.tag? with
    | none => simp
    | some t => simp
  | some n =>
    cases ht : w.tag? with
    | none => simp
    | some t =>
      simp only [hp]
      by_cases e : t = n
      · subst e; simp
      · simp [e, Ne.symm e]

theorem op_payload {v f : String} {rest : ObservationPath} {path : Path} {ty el : σ.Ty}
    {vs : List String} {i : Nat} {w w' : Option Owned}
    (hv : σ.variants ty = some vs) (hp : σ.payloadField ty v f = some (i, el))
    (h : OP σ (.payload v f :: rest) path ty w = OP σ (.payload v f :: rest) path ty w') :
    w.bind Owned.tag? = w'.bind Owned.tag? ∧
      (((w.bind Owned.tag?).isSome && indexIn v vs == w.bind Owned.tag?) = true →
        OP σ rest (path ++ [i]) el (w.bind fun x => x.at? [i]) =
          OP σ rest (path ++ [i]) el (w'.bind fun x => x.at? [i])) := by
  simp only [OP, observePath, hv, hp] at h
  have htag : w.bind Owned.tag? = w'.bind Owned.tag? := by
    have hh : ∀ (c1 c2 : Bool) (m1 m2 : ObservedPart) (u1 u2 : List ObservedPart),
        (if c1 = true then m1 :: u1 else [m1]) = (if c2 = true then m2 :: u2 else [m2]) → m1 = m2 := by
      intro c1 c2 m1 m2 u1 u2 he
      cases c1 <;> cases c2 <;> simp at he <;> first | exact he | exact he.1
    have hm := hh _ _ _ _ _ _ h
    have hn := congrArg ObservedPart.number hm
    simp only at hn
    exact map_ofNat_inj hn
  refine ⟨htag, fun hc => ?_⟩
  rw [← htag] at h
  simp only [hc, ↓reduceIte, List.cons.injEq] at h
  exact h.2

theorem op_index {z : Int} {rest : ObservationPath} {path : Path} {ty el : σ.Ty}
    {w w' : Option Owned} (he : σ.element ty = some el)
    (h : OP σ (.index z :: rest) path ty w = OP σ (.index z :: rest) path ty w') :
    w.bind (fun a => σ.slot ty a z) = w'.bind (fun a => σ.slot ty a z) ∧
      ∀ k, w.bind (fun a => σ.slot ty a z) = some k →
        OP σ rest (path ++ σ.toRelSetting.slotPath ty k) el (w.bind fun x => x.at? (σ.toRelSetting.slotPath ty k)) =
          OP σ rest (path ++ σ.toRelSetting.slotPath ty k) el (w'.bind fun x => x.at? (σ.toRelSetting.slotPath ty k)) := by
  -- Each side is its descriptors followed by the slot's mark or an absent part.
  have shape : ∀ x : Option Owned, ∃ ds y r, OP σ (.index z :: rest) path ty x = ds ++ y :: r ∧
      (∀ p ∈ ds, p.descriptor = true) ∧ y.descriptor = false ∧
      y.number = (x.bind fun a => σ.slot ty a z).map Int.ofNat ∧
      ∀ k, x.bind (fun a => σ.slot ty a z) = some k →
        r = OP σ rest (path ++ σ.toRelSetting.slotPath ty k) el (x.bind fun a => a.at? (σ.toRelSetting.slotPath ty k)) := by
    intro x
    cases x with
    | none =>
      refine ⟨[], { path := path, support := true }, [], ?_, by simp, rfl, rfl, by simp⟩
      simp [OP, observePath]
    | some a =>
      cases hs : σ.slot ty a z with
      | none =>
        refine ⟨_, { path := path, support := true }, [], ?_, deps_desc path ty a (.slot z), rfl,
          by simp [hs], by simp [hs]⟩
        simp [OP, observePath, he, hs]
      | some k =>
        refine ⟨_, { path := path, support := true, number := some (Int.ofNat k) },
          OP σ rest (path ++ σ.toRelSetting.slotPath ty k) el (a.at? (σ.toRelSetting.slotPath ty k)), ?_,
          deps_desc path ty a (.slot z), rfl, by simp [hs], ?_⟩
        · simp [OP, observePath, he, hs]
        · intro k' hk
          simp only [Option.bind_some, hs, Option.some.injEq] at hk
          subst hk
          rfl
  obtain ⟨d1, y1, r1, e1, hd1, hy1, hn1, hr1⟩ := shape w
  obtain ⟨d2, y2, r2, e2, hd2, hy2, hn2, hr2⟩ := shape w'
  rw [e1, e2] at h
  obtain ⟨-, hy, hr⟩ := split_desc d1 d2 y1 y2 r1 r2 hd1 hd2 hy1 hy2 h
  have hs : w.bind (fun a => σ.slot ty a z) = w'.bind (fun a => σ.slot ty a z) := by
    have hn := congrArg ObservedPart.number hy
    rw [hn1, hn2] at hn
    exact map_ofNat_inj hn
  refine ⟨hs, fun k hk => ?_⟩
  have hk' : w'.bind (fun a => σ.slot ty a z) = some k := by rw [← hs]; exact hk
  rw [← hr1 k hk, ← hr2 k hk']
  exact hr

theorem op_measure {m : String} {rest : ObservationPath} {path : Path} {ty : σ.Ty}
    {w w' : Option Owned}
    (h : OP σ (.measure m :: rest) path ty w = OP σ (.measure m :: rest) path ty w') :
    w.bind (σ.measure ty m) = w'.bind (σ.measure ty m) := by
  -- The measure's own part is the last the observation lists.
  have last : ∀ x : Option Owned,
      ((OP σ (.measure m :: rest) path ty x).getLast?).bind ObservedPart.number = x.bind (σ.measure ty m) := by
    intro x
    cases x <;> simp [OP, observePath]
  rw [← last w, ← last w', h]

/-! ## Reads so far that a remaining observation reads alike -/

/-- A read so far reads a value of type `ty`, or nothing. -/
def VL (ty : σ.Ty) (o : Option (ReadSoFar σ.toRelSetting)) : Prop :=
  ∀ c t e, o = some (c, t, e) → t = ty ∧ ∃ w, c.value? = some w

/-- The value a read so far reads. -/
def cvo (o : Option (ReadSoFar σ.toRelSetting)) : Option Owned := o.bind fun r => r.1.value?

/-- Two reads so far, each reading a value of type `ty` or nothing, whose values
the remaining observation `rest` lists alike from `path`. -/
def ObsRel (rest : ObservationPath) (path : Path) (ty : σ.Ty)
    (o1 o2 : Option (ReadSoFar σ.toRelSetting)) : Prop :=
  VL ty o1 ∧ VL ty o2 ∧ OP σ rest path ty (cvo o1) = OP σ rest path ty (cvo o2)

theorem vl_none (ty : σ.Ty) : VL ty (none : Option (ReadSoFar σ.toRelSetting)) := by
  intro c t e h
  cases h

theorem obsRel_none (rest : ObservationPath) (path : Path) (ty : σ.Ty) :
    ObsRel rest path ty (none : Option (ReadSoFar σ.toRelSetting)) none :=
  ⟨vl_none ty, vl_none ty, rfl⟩

theorem vl_isSome {ty : σ.Ty} {o : Option (ReadSoFar σ.toRelSetting)} (h : VL ty o) :
    o.isSome = (cvo o).isSome := by
  rcases o with _ | ⟨c, t, e⟩
  · rfl
  · obtain ⟨-, w, hw⟩ := h c t e rfl
    simp [cvo, hw]

theorem vl_noThrough {ty : σ.Ty} {o : Option (ReadSoFar σ.toRelSetting)} (h : VL ty o) :
    ∀ c t e, o = some (c, t, e) → ∀ s hd, c ≠ .through s hd := by
  intro c t e ho
  obtain ⟨-, w, hw⟩ := h c t e ho
  exact noThrough_of_value hw

/-- A step that takes part `k` of a value read alike reads part `k`. -/
theorem partStep_vl {parents : σ.Ty → Path} {sel : σ.Ty → Option Owned → Option (Nat × σ.Ty)}
    {ty el : σ.Ty} {k : Nat} {o : Option (ReadSoFar σ.toRelSetting)} (hvl : VL ty o)
    (hsel : ∀ w, cvo o = some w → sel ty (some w) = some (k, el)) :
    VL el (o.bind (partStep parents sel)) ∧
      cvo (o.bind (partStep parents sel)) = (cvo o).bind (fun w => w.at? (parents ty ++ [k])) := by
  rcases o with _ | ⟨c, t, e⟩
  · exact ⟨vl_none el, rfl⟩
  · obtain ⟨ht, w, hw⟩ := hvl c t e rfl
    have hs := hsel w (by simp [cvo, hw])
    have hstep : partStep parents sel (c, t, e) = (c.part k (parents ty)).map fun c' => (c', el, e) := by
      rw [ht]
      simp [partStep, hw, hs]
    rcases part_of_valued hw k (parents ty) with ⟨hn, ha⟩ | ⟨c', w', hc, hv, ha⟩
    · refine ⟨?_, ?_⟩
      · intro c2 t2 e2 h2
        rw [Option.bind_some, hstep, hn] at h2
        cases h2
      · simp [cvo, hstep, hn, hw, ha]
    · refine ⟨?_, ?_⟩
      · intro c2 t2 e2 h2
        rw [Option.bind_some, hstep, hc] at h2
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h2
        obtain ⟨h21, h22, -⟩ := h2
        refine ⟨h22.symm, w', ?_⟩
        rw [← h21]
        exact hv
      · simp [cvo, hstep, hc, hv, hw, ha]

/-- A step that selects nothing of a value read alike reads nothing. -/
theorem partStep_vl_none {parents : σ.Ty → Path} {sel : σ.Ty → Option Owned → Option (Nat × σ.Ty)}
    {ty : σ.Ty} {o : Option (ReadSoFar σ.toRelSetting)} (hvl : VL ty o)
    (hsel : ∀ w, cvo o = some w → sel ty (some w) = none) :
    o.bind (partStep parents sel) = none := by
  rcases o with _ | ⟨c, t, e⟩
  · rfl
  · obtain ⟨ht, w, hw⟩ := hvl c t e rfl
    have hs := hsel w (by simp [cvo, hw])
    subst ht
    simp [partStep, hw, hs]

theorem obs_field {f : String} {rest : ObservationPath} {path : Path} {ty : σ.Ty}
    {o1 o2 : Option (ReadSoFar σ.toRelSetting)} (hT : ∀ s ∈ rest, TermStep s = true)
    (h : ObsRel (.field f :: rest) path ty o1 o2) :
    ∃ path' ty', ObsRel rest path' ty' (o1.bind (stepField σ.toRelSetting f))
      (o2.bind (stepField σ.toRelSetting f)) := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [stepField_eq]
  cases hf : σ.field ty f with
  | none =>
    rw [partStep_vl_none (parents := fun _ => []) (sel := fun ty _ => σ.toRelSetting.field ty f) h1 (fun _ _ => hf),
      partStep_vl_none (parents := fun _ => []) (sel := fun ty _ => σ.toRelSetting.field ty f) h2 (fun _ _ => hf)]
    exact ⟨path, ty, obsRel_none _ _ _⟩
  | some p =>
    obtain ⟨i, el⟩ := p
    obtain ⟨v1, c1⟩ := partStep_vl (parents := fun _ => []) (sel := fun ty _ => σ.toRelSetting.field ty f) h1 (fun _ _ => hf)
    obtain ⟨v2, c2⟩ := partStep_vl (parents := fun _ => []) (sel := fun ty _ => σ.toRelSetting.field ty f) h2 (fun _ _ => hf)
    refine ⟨path ++ [i], el, v1, v2, ?_⟩
    rw [c1, c2]
    exact op_field hT hf h3

theorem obs_payload {v f : String} {rest : ObservationPath} {path : Path} {ty : σ.Ty}
    {o1 o2 : Option (ReadSoFar σ.toRelSetting)}
    (h : ObsRel (.payload v f :: rest) path ty o1 o2) :
    ∃ path' ty', ObsRel rest path' ty' (o1.bind (stepPayload σ.toRelSetting v f))
      (o2.bind (stepPayload σ.toRelSetting v f)) := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [stepPayload_eq]
  cases hv : σ.variants ty with
  | none =>
    have hs : ∀ (o : Option (ReadSoFar σ.toRelSetting)), ∀ w, cvo o = some w →
        selPayload σ.toRelSetting v f ty (some w) = none := by
      intro o w _
      simp [selPayload, hv]
    rw [partStep_vl_none (parents := fun _ => []) (sel := selPayload σ.toRelSetting v f) h1 (hs o1), partStep_vl_none (parents := fun _ => []) (sel := selPayload σ.toRelSetting v f) h2 (hs o2)]
    exact ⟨path, ty, obsRel_none _ _ _⟩
  | some vs =>
    cases hp : σ.payloadField ty v f with
    | none =>
      have hs : ∀ (o : Option (ReadSoFar σ.toRelSetting)), ∀ w, cvo o = some w →
          selPayload σ.toRelSetting v f ty (some w) = none := by
        intro o w _
        simp only [selPayload, hv]
        cases indexIn v vs <;> cases w.tag? <;> simp [hp]
      rw [partStep_vl_none (parents := fun _ => []) (sel := selPayload σ.toRelSetting v f) h1 (hs o1), partStep_vl_none (parents := fun _ => []) (sel := selPayload σ.toRelSetting v f) h2 (hs o2)]
      exact ⟨path, ty, obsRel_none _ _ _⟩
    | some q =>
      obtain ⟨i, el⟩ := q
      obtain ⟨htag, hund⟩ := op_payload hv hp h3
      by_cases hc : (((cvo o1).bind Owned.tag?).isSome && indexIn v vs == (cvo o1).bind Owned.tag?) = true
      · have hs : ∀ (o : Option (ReadSoFar σ.toRelSetting)),
            (((cvo o).bind Owned.tag?).isSome && indexIn v vs == (cvo o).bind Owned.tag?) = true →
            ∀ w, cvo o = some w → selPayload σ.toRelSetting v f ty (some w) = some (i, el) := by
          intro o ho w hw
          rw [selPayload_some hv hp w]
          rw [hw] at ho
          simp only [Option.bind_some] at ho
          rw [if_pos ho]
        obtain ⟨v1, c1⟩ := partStep_vl (parents := fun _ => []) (sel := selPayload σ.toRelSetting v f) h1 (hs o1 hc)
        obtain ⟨v2, c2⟩ := partStep_vl (parents := fun _ => []) (sel := selPayload σ.toRelSetting v f) h2 (hs o2 (by rw [← htag]; exact hc))
        refine ⟨path ++ [i], el, v1, v2, ?_⟩
        rw [c1, c2]
        exact hund hc
      · have hs : ∀ (o : Option (ReadSoFar σ.toRelSetting)),
            ¬ (((cvo o).bind Owned.tag?).isSome && indexIn v vs == (cvo o).bind Owned.tag?) = true →
            ∀ w, cvo o = some w → selPayload σ.toRelSetting v f ty (some w) = none := by
          intro o ho w hw
          rw [selPayload_some hv hp w]
          rw [hw] at ho
          simp only [Option.bind_some] at ho
          rw [if_neg ho]
        rw [partStep_vl_none (parents := fun _ => []) (sel := selPayload σ.toRelSetting v f) h1 (hs o1 hc),
          partStep_vl_none (parents := fun _ => []) (sel := selPayload σ.toRelSetting v f) h2 (hs o2 (by rw [← htag]; exact hc))]
        exact ⟨path, ty, obsRel_none _ _ _⟩

theorem obs_index {z : Int} {rest : ObservationPath} {path : Path} {ty : σ.Ty}
    {o1 o2 : Option (ReadSoFar σ.toRelSetting)}
    (h : ObsRel (.index z :: rest) path ty o1 o2) :
    ∃ path' ty', ObsRel rest path' ty' (o1.bind (stepIndex σ.toRelSetting z))
      (o2.bind (stepIndex σ.toRelSetting z)) := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [bind_index z o1 (vl_noThrough h1), bind_index z o2 (vl_noThrough h2)]
  cases he : σ.element ty with
  | none =>
    have hs : ∀ (o : Option (ReadSoFar σ.toRelSetting)), ∀ w, cvo o = some w →
        selIndex σ.toRelSetting z ty (some w) = none := by
      intro o w _
      simp [selIndex, he]
    rw [partStep_vl_none (parents := σ.toRelSetting.slotsPath) (sel := selIndex σ.toRelSetting z) h1 (hs o1), partStep_vl_none (parents := σ.toRelSetting.slotsPath) (sel := selIndex σ.toRelSetting z) h2 (hs o2)]
    exact ⟨path, ty, obsRel_none _ _ _⟩
  | some el =>
    obtain ⟨hslot, hund⟩ := op_index he h3
    cases hk : (cvo o1).bind (fun a => σ.slot ty a z) with
    | none =>
      have hs : ∀ (o : Option (ReadSoFar σ.toRelSetting)), (cvo o).bind (fun a => σ.slot ty a z) = none →
          ∀ w, cvo o = some w → selIndex σ.toRelSetting z ty (some w) = none := by
        intro o ho w hw
        rw [hw] at ho
        simp only [Option.bind_some] at ho
        simp [selIndex, he, ho]
      rw [partStep_vl_none (parents := σ.toRelSetting.slotsPath) (sel := selIndex σ.toRelSetting z) h1 (hs o1 hk),
        partStep_vl_none (parents := σ.toRelSetting.slotsPath) (sel := selIndex σ.toRelSetting z) h2 (hs o2 (by rw [← hslot]; exact hk))]
      exact ⟨path, ty, obsRel_none _ _ _⟩
    | some k =>
      have hs : ∀ (o : Option (ReadSoFar σ.toRelSetting)), (cvo o).bind (fun a => σ.slot ty a z) = some k →
          ∀ w, cvo o = some w → selIndex σ.toRelSetting z ty (some w) = some (k, el) := by
        intro o ho w hw
        rw [hw] at ho
        simp only [Option.bind_some] at ho
        simp [selIndex, he, ho]
      obtain ⟨v1, c1⟩ := partStep_vl (parents := σ.toRelSetting.slotsPath) (sel := selIndex σ.toRelSetting z) h1 (hs o1 hk)
      obtain ⟨v2, c2⟩ := partStep_vl (parents := σ.toRelSetting.slotsPath) (sel := selIndex σ.toRelSetting z) h2
        (hs o2 (by rw [← hslot]; exact hk))
      refine ⟨path ++ σ.toRelSetting.slotPath ty k, el, v1, v2, ?_⟩
      rw [c1, c2]
      exact hund k hk

theorem obs_measure {m : String} {rest : ObservationPath} {path : Path} {ty : σ.Ty}
    {o1 o2 : Option (ReadSoFar σ.toRelSetting)}
    (h : ObsRel (.measure m :: rest) path ty o1 o2) :
    (o1.bind fun r => r.1.measure σ.toRelSetting r.2.1 m) = (o2.bind fun r => r.1.measure σ.toRelSetting r.2.1 m) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hm := op_measure h3
  have eq : ∀ (o : Option (ReadSoFar σ.toRelSetting)), VL ty o →
      (o.bind fun r => r.1.measure σ.toRelSetting r.2.1 m) = (cvo o).bind (σ.measure ty m) := by
    intro o ho
    rcases o with _ | ⟨c, t, e⟩
    · rfl
    · obtain ⟨ht, w, hw⟩ := ho c t e rfl
      subst ht
      simp only [Option.bind_some]
      rw [measure_plain c _ m (noThrough_of_value hw)]
      simp [cvo, hw]
  rw [eq o1 h1, eq o2 h2, hm]

theorem obs_end {path : Path} {ty : σ.Ty} {o1 o2 : Option (ReadSoFar σ.toRelSetting)}
    (h : ObsRel [] path ty o1 o2) : cvo o1 = cvo o2 ∧ o1.isSome = o2.isSome := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv := op_nil h3
  exact ⟨hv, by rw [vl_isSome h1, vl_isSome h2, hv]⟩

theorem obs_deref {rest : ObservationPath} {path : Path} {ty : σ.Ty}
    {o1 o2 : Option (ReadSoFar σ.toRelSetting)} (h : ObsRel rest path ty o1 o2)
    (F G : RelFrame σ.toRelSetting) (a b : Bool) :
    o1.bind (stepDeref σ.toRelSetting F a) = none ∧ o2.bind (stepDeref σ.toRelSetting G b) = none := by
  obtain ⟨h1, h2, -⟩ := h
  have hd : ∀ (H : RelFrame σ.toRelSetting) (x : Bool) (o : Option (ReadSoFar σ.toRelSetting)), VL ty o →
      o.bind (stepDeref σ.toRelSetting H x) = none := by
    intro H x o ho
    rcases o with _ | ⟨c, t, e⟩
    · rfl
    · obtain ⟨-, w, hw⟩ := ho c t e rfl
      exact deref_valued H x hw t e
  exact ⟨hd F a o1 h1, hd G b o2 h2⟩

end ReadMapProof
end Kernel
