import Whitefoot.StateProof.Growing

/-!
# The value a referent read takes from a state (shared by pieces 4 and 9)

`State.mapSelections` and `State.mapAlternatives` give a referent read its
value: a read of the version of the root its reference's path names, a
projection of it, or an input of its own. Piece 4 (#897) uses them for the
names a point reads, and piece 9b for the arguments of a call. This file
proves once what the value holds: the content the reference selects in the
store the read asks for. The lemmas are over any entry and current stores and
name no frame.

## Following an observation

A formal's version agrees with the store at its observations alone, so a read
of the version finds what the store holds where one of those observations
follows the read's path (`Follows`). Two contents with the same observation
along a path have the same part at the path's end (`follows_walk`), and so do
two contents a range selects (`follows_slot`).
-/

namespace Kernel
namespace StateProof

open Growing

variable {σ : StateSetting}

/-- An observation follows a path: its steps are the path's, each subscript
the integer `idx` gives, as far as the observation goes. A missing position
follows a subscript, and no typed observation reaches one. -/
inductive Follows (idx : String → Option Int) : ObservationPath → SPath → Prop
  | whole (path : SPath) : Follows idx [] path
  | field {o : ObservationPath} {path : SPath} (f : String) :
      Follows idx o path → Follows idx (.field f :: o) (.field f :: path)
  | payload {o : ObservationPath} {path : SPath} (u f : String) :
      Follows idx o path → Follows idx (.payload u f :: o) (.payload u f :: path)
  | index {o : ObservationPath} {path : SPath} {x : String} {z : Int} :
      idx x = some z → Follows idx o path → Follows idx (.index z :: o) (.index x :: path)
  | missing {o : ObservationPath} {path : SPath} {x : String} :
      Follows idx (.missing :: o) (.index x :: path)

/-! ### The observation of one step -/

/-- The mark of a step that selects nothing. -/
def absentPart (base : Path) : ObservedPart := { path := base, support := true }

/-- The layout words an indexed step depends on. -/
def slotWords (σ : StateSetting) (base : Path) (ty : σ.Ty) (a : Owned) (z : Int) : List ObservedPart :=
  (layoutPaths σ ty a (.slot z)).map fun p =>
    { path := base ++ p, value := a.at? p, support := true, descriptor := true }

theorem observe_nil (i : String → Option Int) (base : Path) (ty : σ.Ty) (w : Option Owned) :
    observePath σ i [] base ty w false =
      [{ path := base, value := w, typed := w.all fun x => typedHeld σ (.owned x) ty }] := by
  first
    | rfl
    | (unfold observePath; rfl)

theorem observe_field (i : String → Option Int) (f : String) (o : ObservationPath) (base : Path)
    (ty el : σ.Ty) (k : Nat) (w : Option Owned) (h : σ.field ty f = some (k, el)) :
    observePath σ i (.field f :: o) base ty w false =
      if w.isSome then observePath σ i o (base ++ [k]) el (w.bind fun x => x.at? [k]) false
      else [absentPart base] := by
  rw [observePath]
  simp only [h]
  rfl

theorem observe_payload (i : String → Option Int) (u f : String) (o : ObservationPath) (base : Path)
    (ty el : σ.Ty) (k : Nat) (vs : List String) (w : Option Owned) (hv : σ.variants ty = some vs)
    (h : σ.payloadField ty u f = some (k, el)) :
    observePath σ i (.payload u f :: o) base ty w false =
      { absentPart base with number := (w.bind Owned.tag?).map Int.ofNat } ::
        (if ((w.bind Owned.tag?).isSome && indexIn u vs == w.bind Owned.tag?) = true
          then observePath σ i o (base ++ [k]) el (w.bind fun x => x.at? [k]) false else []) := by
  rw [observePath]
  simp only [h, hv]
  split <;> rfl

theorem observe_index_none (i : String → Option Int) (z : Int) (o : ObservationPath) (base : Path)
    (ty : σ.Ty) (projected : Bool) :
    observePath σ i (.index z :: o) base ty none projected = [absentPart base] := by
  rw [observePath]
  rfl

theorem observe_index (i : String → Option Int) (z : Int) (o : ObservationPath) (base : Path)
    (ty el : σ.Ty) (a : Owned) (h : σ.element ty = some el) :
    observePath σ i (.index z :: o) base ty (some a) false =
      slotWords σ base ty a z ++ (match σ.slot ty a z with
        | some k => { absentPart base with number := some (Int.ofNat k) } ::
            observePath σ i o (base ++ σ.toRelSetting.slotPath ty k) el
              (a.at? (σ.toRelSetting.slotPath ty k)) false
        | none => [absentPart base]) := by
  rw [observePath]
  simp only [h]
  rfl

theorem observe_slot (i : String → Option Int) (z : Int) (o : ObservationPath) (base : Path)
    (ty el : σ.Ty) (a : Owned) (h : σ.element ty = some el) :
    observePath σ i (.index z :: o) base ty (some a) true =
      match (if 0 ≤ z ∧ z.toNat < a.partCount then some z.toNat else none) with
      | some k => { absentPart base with number := some (Int.ofNat k) } ::
          observePath σ i o (base ++ [k]) el (a.at? [k]) false
      | none => [absentPart base] := by
  rw [observePath]
  simp only [h]
  rfl

theorem observe_missing (i : String → Option Int) (o : ObservationPath) (base : Path)
    (ty : σ.Ty) (w : Option Owned) (projected : Bool) :
    observePath σ i (.missing :: o) base ty w projected = [{ absentPart base with typed := false }] := by
  rw [observePath]
  rfl

theorem observe_elements (i : String → Option Int) (base : Path) (ty el : σ.Ty) (a : Owned)
    (h : σ.element ty = some el) :
    observePath σ i [] base ty (some a) true =
      (List.range a.partCount).map fun k =>
        { path := base ++ [k], value := a.at? [k],
          typed := (a.at? [k]).all fun x => typedHeld σ (.owned x) el } := by
  rw [observePath]
  · rfl
  · exact h

theorem observe_elements_none (i : String → Option Int) (base : Path) (ty : σ.Ty) :
    observePath σ i [] base ty none true = [{ path := base, typed := false }] := by
  rw [observePath]
  · rfl
  · intro _ _ _ h
    cases h

/-- An observation begins at or below the place it starts from. -/
theorem follows_head {idx i : String → Option Int} {o : ObservationPath} {path : SPath}
    (h : Follows idx o path) : ∀ (base : Path) (ty : σ.Ty) (w : Option Owned),
      ∃ part rest, observePath σ i o base ty w false = part :: rest ∧ base <+: part.path := by
  induction h with
  | whole path =>
    intro base ty w
    exact ⟨_, _, observe_nil i base ty w, List.prefix_refl _⟩
  | field f _ ih =>
    intro base ty w
    cases hf : σ.field ty f with
    | none =>
      refine ⟨absentPart base, [], ?_, List.prefix_refl _⟩
      rw [observePath]
      simp only [hf]
      rfl
    | some r =>
      obtain ⟨k, el⟩ := r
      rw [observe_field i f _ base ty el k w hf]
      split
      · obtain ⟨part, rest, he, hp⟩ := ih (base ++ [k]) el (w.bind fun x => x.at? [k])
        exact ⟨part, rest, he, (List.prefix_append base [k]).trans hp⟩
      · exact ⟨_, _, rfl, List.prefix_refl _⟩
  | payload u f _ ih =>
    intro base ty w
    cases hv : σ.variants ty with
    | none =>
      refine ⟨{ absentPart base with number := (w.bind Owned.tag?).map Int.ofNat }, [], ?_, List.prefix_refl base⟩
      rw [observePath]
      simp only [hv]
      rfl
    | some vs =>
      cases hf : σ.payloadField ty u f with
      | none =>
        refine ⟨{ absentPart base with number := (w.bind Owned.tag?).map Int.ofNat }, [], ?_,
          List.prefix_refl base⟩
        rw [observePath]
        simp only [hv, hf]
        rfl
      | some r =>
        obtain ⟨k, el⟩ := r
        exact ⟨_, _, observe_payload i u f _ base ty el k vs w hv hf, List.prefix_refl _⟩
  | index hz _ ih =>
    intro base ty w
    cases w with
    | none => exact ⟨_, _, observe_index_none i _ _ base ty false, List.prefix_refl _⟩
    | some a =>
      cases he : σ.element ty with
      | none =>
        refine ⟨absentPart base, [], ?_, List.prefix_refl _⟩
        rw [observePath]
        simp only [he]
        rfl
      | some el =>
        rw [observe_index i _ _ base ty el a he]
        unfold slotWords
        cases layoutPaths σ ty a (.slot _) with
        | cons p ps => exact ⟨_, _, rfl, List.prefix_append _ _⟩
        | nil =>
          rw [List.map_nil, List.nil_append]
          split
          · exact ⟨_, _, rfl, List.prefix_refl _⟩
          · exact ⟨_, _, rfl, List.prefix_refl _⟩
  | missing =>
    intro base ty w
    exact ⟨_, _, observe_missing i _ base ty w false, List.prefix_refl _⟩

/-- Two lists of layout words, each followed by a mark that is none, agree
only where the marks and what follows them do. -/
theorem words_split : ∀ (D D' : List ObservedPart) {m m' : ObservedPart} {R R' : List ObservedPart},
    (∀ x ∈ D, x.descriptor = true) → (∀ x ∈ D', x.descriptor = true) →
    m.descriptor = false → m'.descriptor = false →
    D ++ m :: R = D' ++ m' :: R' → m = m' ∧ R = R'
  | [], [], _, _, _, _, _, _, _, _, h => by
    simp only [List.nil_append, List.cons.injEq] at h
    exact h
  | [], y :: D', m, _, _, _, _, hD', hm, _, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    have hy := hD' y List.mem_cons_self
    rw [← h.1, hm] at hy
    cases hy
  | x :: D, [], _, m', _, _, hD, _, _, hm', h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    have hx := hD x List.mem_cons_self
    rw [h.1, hm'] at hx
    cases hx
  | x :: D, y :: D', _, _, _, _, hD, hD', hm, hm', h => by
    simp only [List.cons_append, List.cons.injEq] at h
    exact words_split D D' (fun z hz => hD z (List.mem_cons_of_mem _ hz))
      (fun z hz => hD' z (List.mem_cons_of_mem _ hz)) hm hm' h.2

theorem slotWords_descriptor (base : Path) (ty : σ.Ty) (a : Owned) (z : Int) :
    ∀ x ∈ slotWords σ base ty a z, x.descriptor = true := by
  intro x hx
  obtain ⟨p, _, he⟩ := List.mem_map.1 hx
  rw [← he]

theorem not_below (base : Path) (k : Nat) (rest : Path) : ¬ (base ++ k :: rest) <+: base := by
  intro h
  have := h.length_le
  simp only [List.length_append, List.length_cons] at this
  omega

theorem at_cons (w : Owned) (k : Nat) (q : Path) : w.at? (k :: q) = (w.at? [k]).bind fun c => c.at? q :=
  rel_at?_append w [k] q

/-! ### Reading along an observation -/

/-- Where two contents have one observation along a path, each part of it
typed, and the path selects a value in the first, it selects that value at
that place in the second. -/
theorem follows_walk {idx i : String → Option Int} {o : ObservationPath} {path : SPath}
    (h : Follows idx o path) : ∀ (base : Path) (ty : σ.Ty) (W : Owned) (W' : Option Owned) (q : Path)
      (ty' : σ.Ty) (u : Owned),
      observePath σ i o base ty (some W) false = observePath σ i o base ty W' false →
      (∀ part ∈ observePath σ i o base ty (some W) false, part.typed = true) →
      walkPath σ idx W ty path = some (q, ty') → W.at? q = some u →
      ∃ V, W' = some V ∧ walkPath σ idx V ty path = some (q, ty') ∧ V.at? q = some u := by
  induction h with
  | whole path =>
    intro base ty W W' q ty' u heq _ hw hu
    rw [observe_nil, observe_nil] at heq
    have hv : some W = W' := congrArg ObservedPart.value (List.cons.inj heq).1
    exact ⟨W, hv.symm, hw, hu⟩
  | @field o path f _ ih =>
    intro base ty W W' q ty' u heq ht hw hu
    simp only [walkPath] at hw
    cases hf : σ.field ty f with
    | none => rw [hf] at hw; cases hw
    | some r =>
      obtain ⟨k, el⟩ := r
      rw [hf] at hw
      dsimp only at hw
      rw [observe_field i f o base ty el k _ hf] at heq ht
      rw [observe_field i f o base ty el k _ hf] at heq
      simp only [Option.isSome_some, ite_true, Option.bind_some] at heq ht
      cases ha : W.at? [k] with
      | none =>
        rw [ha] at hw
        dsimp only at hw
        split at hw
        · cases hw
          rw [ha] at hu
          cases hu
        · cases hw
      | some w1 =>
        rw [ha] at hw heq ht
        obtain ⟨⟨q1, t1⟩, hw1, he⟩ := Option.map_eq_some_iff.1 hw
        cases he
        rw [at_cons, ha] at hu
        cases W' with
        | none =>
          simp only [Option.isSome_none, Bool.false_eq_true, ite_false] at heq
          obtain ⟨part, rest, hh, hp⟩ := follows_head (σ := σ) (i := i) ‹Follows idx o path› (base ++ [k]) el (some w1)
          rw [hh] at heq
          rw [(List.cons.inj heq).1] at hp
          exact absurd hp (not_below base k [])
        | some V =>
          simp only [Option.isSome_some, ite_true, Option.bind_some] at heq
          obtain ⟨V1, hV1, hwV, huV⟩ := ih (base ++ [k]) el w1 (V.at? [k]) q1 t1 u heq ht hw1 hu
          refine ⟨V, rfl, ?_, ?_⟩
          · simp only [walkPath, hf, hV1, hwV, Option.map_some]
          · rw [at_cons, hV1]
            exact huV
  | @payload o path vn f _ ih =>
    intro base ty W W' q ty' u heq ht hw hu
    simp only [walkPath] at hw
    cases hv : σ.variants ty with
    | none => rw [hv] at hw; cases hw
    | some vs =>
      cases hf : σ.payloadField ty vn f with
      | none => rw [hv, hf] at hw; cases hw
      | some r =>
        obtain ⟨k, el⟩ := r
        rw [hv, hf] at hw
        dsimp only at hw
        rw [observe_payload i vn f o base ty el k vs _ hv hf] at heq ht
        rw [observe_payload i vn f o base ty el k vs _ hv hf] at heq
        obtain ⟨hhead, htail⟩ := List.cons.inj heq
        have hn : ((some W).bind Owned.tag?).map Int.ofNat = (W'.bind Owned.tag?).map Int.ofNat :=
          congrArg ObservedPart.number hhead
        simp only [Option.bind_some] at hn htail ht
        cases hc : (W.tag?.isSome && indexIn vn vs == W.tag?) with
        | false => rw [hc] at hw; cases hw
        | true =>
          rw [hc] at hw htail ht
          simp only [ite_true] at hw htail ht
          obtain ⟨t, htag⟩ := Option.isSome_iff_exists.1 (Bool.and_eq_true_iff.1 hc).1
          have hW' : W'.bind Owned.tag? = W.tag? := by
            rw [htag] at hn ⊢
            cases hb : W'.bind Owned.tag? with
            | none => rw [hb] at hn; cases hn
            | some t' =>
              rw [hb] at hn
              simp only [Option.map_some, Option.some.injEq] at hn
              rw [Int.ofNat.inj hn]
          cases W' with
          | none => rw [htag] at hW'; cases hW'
          | some V =>
            simp only [Option.bind_some] at hW' htail
            rw [hW', hc] at htail
            simp only [ite_true] at htail
            cases ha : W.at? [k] with
            | none =>
              rw [ha] at hw
              dsimp only at hw
              split at hw
              · cases hw
                rw [ha] at hu
                cases hu
              · cases hw
            | some w1 =>
              rw [ha] at hw htail ht
              obtain ⟨⟨q1, t1⟩, hw1, he⟩ := Option.map_eq_some_iff.1 hw
              cases he
              rw [at_cons, ha] at hu
              obtain ⟨V1, hV1, hwV, huV⟩ := ih (base ++ [k]) el w1 (V.at? [k]) q1 t1 u htail
                (fun part hp => ht part (List.mem_cons_of_mem _ hp)) hw1 hu
              refine ⟨V, rfl, ?_, ?_⟩
              · simp only [walkPath, hv, hf, hW', hc, ite_true, hV1, hwV, Option.map_some]
              · rw [at_cons, hV1]
                exact huV
  | @index o path x z hz _ ih =>
    intro base ty W W' q ty' u heq ht hw hu
    simp only [walkPath] at hw
    cases he : σ.element ty with
    | none => rw [he] at hw; cases hw
    | some el =>
      rw [he, hz] at hw
      dsimp only at hw
      cases hs : σ.slot ty W z with
      | none => rw [hs] at hw; cases hw
      | some k =>
        rw [hs] at hw
        dsimp only at hw
        rw [observe_index i z o base ty el W he, hs] at heq ht
        dsimp only at heq ht
        cases W' with
        | none =>
          rw [observe_index_none] at heq
          have := words_split _ [] (slotWords_descriptor base ty W z) (fun _ h => nomatch h) rfl rfl
            (heq.trans (List.nil_append _).symm)
          exact nomatch congrArg ObservedPart.number this.1
        | some V =>
          rw [observe_index i z o base ty el V he] at heq
          cases hs' : σ.slot ty V z with
          | none =>
            rw [hs'] at heq
            have := words_split _ _ (slotWords_descriptor base ty W z) (slotWords_descriptor base ty V z)
              rfl rfl heq
            exact nomatch congrArg ObservedPart.number this.1
          | some k' =>
            rw [hs'] at heq
            obtain ⟨hm, htail⟩ := words_split _ _ (slotWords_descriptor base ty W z)
              (slotWords_descriptor base ty V z) rfl rfl heq
            have hk : k = k' := Int.ofNat.inj (Option.some.inj (congrArg ObservedPart.number hm))
            subst hk
            cases ha : W.at? (σ.toRelSetting.slotPath ty k) with
            | none =>
              rw [ha] at hw
              dsimp only at hw
              split at hw
              · cases hw
                rw [ha] at hu
                cases hu
              · cases hw
            | some w1 =>
              rw [ha] at hw htail ht
              obtain ⟨⟨q1, t1⟩, hw1, he'⟩ := Option.map_eq_some_iff.1 hw
              cases he'
              rw [rel_at?_append, ha] at hu
              obtain ⟨V1, hV1, hwV, huV⟩ := ih (base ++ σ.toRelSetting.slotPath ty k) el w1 _ q1 t1 u htail
                (fun part hp => ht part (List.mem_append_right _ (List.mem_cons_of_mem _ hp))) hw1 hu
              refine ⟨V, rfl, ?_, ?_⟩
              · simp only [walkPath, he, hz, hs', hV1, hwV, Option.map_some]
              · rw [rel_at?_append, hV1]
                exact huV
  | missing =>
    intro base ty W W' q ty' u _ ht _ _
    rw [observe_missing] at ht
    exact nomatch ht _ List.mem_cons_self

/-- `follows_walk` for the elements a range selects: the first step is an
offset of the capture. -/
theorem follows_slot {idx i : String → Option Int} {o : ObservationPath} {x : String} {z : Int} {rest : SPath}
    (h : Follows idx o (.index x :: rest)) (hz : idx x = some z) (hz0 : 0 ≤ z) {ty el ty' : σ.Ty}
    (he : σ.element ty = some el) {P c u : Owned} {W' : Option Owned} {q : Path}
    (hn : z.toNat < P.partCount) (hc : P.at? [z.toNat] = some c)
    (heq : observePath σ i o [] ty (some P) true = observePath σ i o [] ty W' true)
    (ht : ∀ part ∈ observePath σ i o [] ty (some P) true, part.typed = true)
    (hw : walkPath σ idx c el rest = some (q, ty')) (hu : c.at? q = some u) :
    ∃ V c', W' = some V ∧ V.at? [z.toNat] = some c' ∧ walkPath σ idx c' el rest = some (q, ty') ∧
      c'.at? q = some u := by
  cases h with
  | whole =>
    rw [observe_elements i [] ty el P he] at heq ht
    cases W' with
    | none =>
      rw [observe_elements_none] at heq
      rw [heq] at ht
      exact nomatch ht _ List.mem_cons_self
    | some V =>
      rw [observe_elements i [] ty el V he] at heq
      have hg := congrArg (fun l => (l[z.toNat]?).map ObservedPart.value) heq
      have hlen := congrArg List.length heq
      simp only [List.length_map, List.length_range] at hlen
      have hn' : z.toNat < V.partCount := by omega
      simp only [List.getElem?_map, List.getElem?_range hn, List.getElem?_range hn', Option.map_some,
        Option.some.injEq] at hg
      exact ⟨V, c, rfl, hg ▸ hc, hw, hu⟩
  | @index o' _ _ z' hz' hf =>
    rw [hz] at hz'
    cases hz'
    rw [observe_slot i z o' [] ty el P he, ite_eq_left ⟨hz0, hn⟩] at heq ht
    dsimp only at heq ht
    cases W' with
    | none =>
      rw [observe_index_none] at heq
      exact nomatch congrArg ObservedPart.number (List.cons.inj heq).1
    | some V =>
      rw [observe_slot i z o' [] ty el V he] at heq
      by_cases hr : 0 ≤ z ∧ z.toNat < V.partCount
      · rw [ite_eq_left hr] at heq
        have htail := (List.cons.inj heq).2
        rw [hc] at htail ht
        obtain ⟨c', hc', hw', hu'⟩ := follows_walk hf _ el c _ q ty' u htail
          (fun part hp => ht part (List.mem_cons_of_mem _ hp)) hw hu
        exact ⟨V, c', rfl, hc', hw', hu'⟩
      · rw [ite_eq_right hr] at heq
        exact nomatch congrArg ObservedPart.number (List.cons.inj heq).1
  | missing =>
    rw [observe_missing] at ht
    exact nomatch ht _ List.mem_cons_self

/-! ### An observation of a path a clause or a row names

`State.versionRead` admits a path where a row entry covers it or a clause
reads it. In either case one of the formal's regions follows the path. -/

/-- One step of an observation is a step of a path. -/
def SameStep (idx : String → Option Int) : ObservationStep → SStep → Prop
  | .field f, .field g => f = g
  | .payload v f, .payload u g => v = u ∧ f = g
  | .index z, .index x => idx x = some z
  | .missing, .index _ => True
  | _, _ => False

/-- An observation of the whole of a path, step by step. -/
inductive Along (idx : String → Option Int) : ObservationPath → SPath → Prop
  | nil : Along idx [] []
  | cons {s : ObservationStep} {t : SStep} {o : ObservationPath} {path : SPath} :
      SameStep idx s t → Along idx o path → Along idx (s :: o) (t :: path)

theorem Along.snoc {idx : String → Option Int} {o : ObservationPath} {path : SPath}
    (h : Along idx o path) {s : ObservationStep} {t : SStep} (hs : SameStep idx s t) :
    Along idx (o ++ [s]) (path ++ [t]) := by
  induction h with
  | nil => exact .cons hs .nil
  | cons h1 _ ih => exact .cons h1 ih

theorem Along.follows {idx : String → Option Int} {o : ObservationPath} {path : SPath}
    (h : Along idx o path) : Follows idx o path := by
  induction h with
  | nil => exact .whole []
  | @cons s t o path h1 _ ih =>
    cases s <;> cases t <;> simp only [SameStep] at h1
    · subst h1
      exact .field _ ih
    · obtain ⟨rfl, rfl⟩ := h1
      exact .payload _ _ ih
    · exact .index h1 ih
    · exact .missing

/-- The integer an index of a clause has in a frozen frame is the one a
matching subscript has, where it has one. -/
def IndexAgrees (st : State σ) (eval : Term → Option Int) (idx : String → Option Int) : Prop :=
  ∀ (y : String) (e : Term), st.positionMatches y e = true → ∀ z, eval e = some z → idx y = some z

theorem sameStep_position {st : State σ} {eval : Term → Option Int} {idx : String → Option Int}
    (hi : IndexAgrees st eval idx) {y : String} {e : Term} (h : st.positionMatches y e = true) :
    SameStep idx (((eval e).map ObservationStep.index).getD .missing) (.index y) := by
  cases he : eval e with
  | none => exact True.intro
  | some z => exact hi y e h z he

theorem matches_along {st : State σ} {kept : Term → Bool} {eval : Term → Option Int}
    {idx : String → Option Int} (hi : IndexAgrees st eval idx) :
    ∀ (t : Term) (steps : List SStep), State.pathNames.matchesSteps st kept t steps = true →
      Along idx (t.observation fun i =>
        if kept i then ((eval i).map ObservationStep.index).getD .missing else .every) steps.reverse := by
  intro t
  induction t with
  | deref t _ =>
    intro steps h
    cases steps with
    | nil => exact .nil
    | cons s steps => cases t <;> simp [State.pathNames.matchesSteps] at h
  | field t f ih =>
    intro steps h
    cases steps with
    | nil => simp [State.pathNames.matchesSteps] at h
    | cons s steps =>
      cases s with
      | field g =>
        simp only [State.pathNames.matchesSteps, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨rfl, h⟩ := h
        rw [List.reverse_cons]
        exact (ih steps h).snoc rfl
      | payload _ _ => simp [State.pathNames.matchesSteps] at h
      | index _ => simp [State.pathNames.matchesSteps] at h
  | payload t v f ih =>
    intro steps h
    cases steps with
    | nil => simp [State.pathNames.matchesSteps] at h
    | cons s steps =>
      cases s with
      | payload u g =>
        simp only [State.pathNames.matchesSteps, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨rfl, rfl⟩, h⟩ := h
        rw [List.reverse_cons]
        exact (ih steps h).snoc ⟨rfl, rfl⟩
      | field _ => simp [State.pathNames.matchesSteps] at h
      | index _ => simp [State.pathNames.matchesSteps] at h
  | index t i ih _ =>
    intro steps h
    cases steps with
    | nil => simp [State.pathNames.matchesSteps] at h
    | cons s steps =>
      cases s with
      | index y =>
        simp only [State.pathNames.matchesSteps, Bool.and_eq_true] at h
        obtain ⟨⟨hk, hp⟩, h⟩ := h
        rw [List.reverse_cons]
        refine (ih steps h).snoc ?_
        dsimp only
        rw [ite_eq_left hk]
        exact sameStep_position hi hp
      | field _ => simp [State.pathNames.matchesSteps] at h
      | payload _ _ => simp [State.pathNames.matchesSteps] at h
  | _ =>
    intro steps h
    simp [State.pathNames.matchesSteps] at h

theorem rowCovers_follows {st : State σ} {eval : Term → Option Int} {idx : String → Option Int}
    (hi : IndexAgrees st eval idx) :
    ∀ (row path : SPath), st.rowCovers row path = true →
      Follows idx (row.map fun s => match s with
        | .field f => ObservationStep.field f
        | .payload v f => .payload v f
        | .index x => ((eval (.name x)).map ObservationStep.index).getD .missing) path
  | [], path, _ => .whole path
  | s :: row, [], h => by simp [State.rowCovers] at h
  | s :: row, t :: path, h => by
    cases s with
    | index x =>
      cases t with
      | index y =>
        simp only [State.rowCovers, Bool.and_eq_true] at h
        have ih := rowCovers_follows hi row path h.2
        have hs := sameStep_position hi h.1
        rw [List.map_cons]
        dsimp only
        cases he : eval (.name x) with
        | none => exact .missing
        | some z =>
          rw [he] at hs
          exact .index hs ih
      | field _ => simp [State.rowCovers] at h
      | payload _ _ => simp [State.rowCovers] at h
    | field f =>
      cases t with
      | field g =>
        simp only [State.rowCovers, Bool.and_eq_true, beq_iff_eq, SStep.field.injEq] at h
        obtain ⟨rfl, h⟩ := h
        exact .field _ (rowCovers_follows hi row path h)
      | index _ => simp [State.rowCovers] at h
      | payload _ _ => simp [State.rowCovers] at h
    | payload v f =>
      cases t with
      | payload u g =>
        simp only [State.rowCovers, Bool.and_eq_true, beq_iff_eq, SStep.payload.injEq] at h
        obtain ⟨⟨rfl, rfl⟩, h⟩ := h
        exact .payload _ _ (rowCovers_follows hi row path h)
      | index _ => simp [State.rowCovers] at h
      | field _ => simp [State.rowCovers] at h

/-- A path a formal's version is read along is followed by one of the
regions its current observations have. -/
theorem versionRead_follows {st : State σ} {eval : Term → Option Int} {idx : String → Option Int}
    (hi : IndexAgrees st eval idx) {root : String} {path : SPath} {d : FormalReads}
    (hd : st.formal? root = some d) (h : st.versionRead root path = true) :
    ∃ o ∈ d.regions σ eval false, Follows idx o path := by
  unfold State.versionRead at h
  rw [hd] at h
  dsimp only at h
  have clause : ∀ (req : Bool) (u : ReadUse),
      (u.selection == some false && st.pathNames (u.keepPosition σ d req) path u.term) = true →
      Follows idx (u.region σ d req eval) path := by
    intro req u hu
    rw [Bool.and_eq_true] at hu
    have := (matches_along hi u.term path.reverse hu.2).follows
    rw [List.reverse_reverse] at this
    exact this
  have sel : ∀ (u : ReadUse) (b : Bool), (u.selection == some false && b) = true →
      (false || u.selection == some false) = true := by
    intro u b hu
    rw [Bool.and_eq_true] at hu
    rw [hu.1]
    rfl
  rcases Bool.or_eq_true_iff.1 h with h | h
  · obtain ⟨row, hrow, hc⟩ := List.any_eq_true.1 h
    rw [Bool.and_eq_true] at hc
    refine ⟨row.region eval, List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hrow)), ?_⟩
    have hf := rowCovers_follows hi _ _ hc.2
    have hw : row.selection = .whole := beq_iff_eq.1 hc.1
    unfold RowRegion.region
    rw [hw]
    dsimp only
    rw [List.append_nil, ← List.map_append]
    exact hf
  · rcases Bool.or_eq_true_iff.1 h with h | h
    · obtain ⟨u, hu, hc⟩ := List.any_eq_true.1 h
      exact ⟨u.region σ d true eval, List.mem_append_left _ (List.mem_append_right _
        (List.mem_map_of_mem (List.mem_filter.2 ⟨hu, sel u _ hc⟩))), clause true u hc⟩
    · obtain ⟨u, hu, hc⟩ := List.any_eq_true.1 h
      exact ⟨u.region σ d false eval, List.mem_append_right _
        (List.mem_map_of_mem (List.mem_filter.2 ⟨hu, sel u _ hc⟩)), clause false u hc⟩

/-- A name in the frozen frame of a formal's arguments gives the integer its
entry version holds, or, where it is no parameter and no constant, none. -/
theorem frozen_name {st : State σ} {entry : Store} {memo : List (String × Option Held)} {d : FormalReads}
    {x : String} (hx : σ.constant x = none) {z : Int} (h : frozenIndex st entry memo d (.name x) = some z) :
    contentIndex memo (entryVerName x) = some z := by
  unfold frozenIndex at h
  dsimp only at h
  unfold evalInt at h
  simp only [evalVal, List.lookup_nil] at h
  split at h
  · next e he =>
    have hm := List.mem_of_find?_eq_some he
    have hname : e.name = x := by simpa using List.find?_some he
    obtain ⟨y, _, hy⟩ := List.mem_filterMap.1 hm
    split at hy
    · next ty hh _ hc =>
      cases hy
      dsimp only at hname h
      subst hname
      unfold contentIndex contentValue
      rw [hc]
      cases hh with
      | owned w =>
        cases w <;> simp_all [Val.ofOwned, Val.asInt]
      | _ => simp at h
    · cases hy
  · simp [constRead, hx] at h

/-- The integer a matching subscript stands for by its node: a literal's, or
that of the version the node reads whole. -/
def matchIndex (st : State σ) (memo : List (String × Option Held)) (y : String) : Option Int :=
  match st.node? (st.canon y) with
  | some ⟨_, .val (.lit (.int _ _ i)), _⟩ => some i
  | some ⟨_, .val (.read ver []), _⟩ => contentIndex memo ver
  | _ => contentIndex memo y

theorem matchIndex_agrees (st s : State σ) (entry : Store) (memo : List (String × Option Held))
    (d : FormalReads) : IndexAgrees st (frozenIndex s entry memo d) (matchIndex st memo) := by
  intro y e h z hz
  unfold State.positionMatches at h
  unfold matchIndex
  split at h
  · next hn =>
    rw [hn]
    dsimp only
    rw [beq_iff_eq.1 h]
    simpa [frozenIndex, evalInt, evalVal, Val.asInt] using hz
  · next hn =>
    rw [hn]
    dsimp only
    rw [Bool.and_eq_true] at h
    rw [beq_iff_eq.1 h.1]
    exact frozen_name (Option.isNone_iff_eq_none.1 h.2) hz
  · cases h

/-- A subscript that has an integer content has the integer its node
stands for. -/
theorem matchIndex_of_content {st s : State σ} {v : SValuation} {y : String} {z : Int} (hw : s.WellFormed = true)
    (hy : st.canon y = y) (hn : st.node? y = s.node? y)
    (h : contentIndex (evalAll σ v s) y = some z) : matchIndex st (evalAll σ v s) y = some z := by
  unfold matchIndex
  rw [hy, hn]
  have hval : ∀ {nm : String} {sv : SVal} {ty : σ.Ty}, s.node? y = some ⟨nm, .val sv, ty⟩ →
      ∀ {w : Owned}, contentIn (evalAll σ v s) y = some (.owned w) →
        nodeContent σ v (evalAll σ v s) s.tyOf ⟨nm, .val sv, ty⟩ = some (.owned w) := by
    intro nm sv ty hf w hc
    have hname : nm = y := by simpa using List.find?_some hf
    subst hname
    exact val_content hw (List.mem_of_find?_eq_some hf) rfl hc
  have hcont : ∃ b sg, contentIn (evalAll σ v s) y = some (.owned (.int b sg z)) := by
    unfold contentIndex at h
    split at h
    · next b sg z' hv =>
      cases h
      exact ⟨b, sg, contentValue_some hv⟩
    · cases h
  obtain ⟨b, sg, hc⟩ := hcont
  split
  · next hf =>
    have h1 := hval hf hc
    simp only [nodeContent, Option.some.injEq, Held.owned.injEq, Owned.int.injEq] at h1
    rw [h1.2.2]
  · next hf =>
    have h1 := hval hf hc
    have h2 : contentIn (evalAll σ v s) _ = some (.owned (.int b sg z)) := h1
    unfold contentIndex
    rw [contentValue_of h2]
  · exact h

/-- A path that is walked has an integer for each of its subscripts. -/
theorem walk_indexed {idx : String → Option Int} :
    ∀ (path : SPath) (w : Owned) (ty : σ.Ty) (r : Path × σ.Ty), walkPath σ idx w ty path = some r →
      ∀ x ∈ path.subscripts, ∃ z, idx x = some z
  | [], _, _, _, _, x, hx => by cases hx
  | .field f :: rest, w, ty, r, h, x, hx => by
    change x ∈ SPath.subscripts rest at hx
    simp only [walkPath] at h
    split at h
    · split at h
      · obtain ⟨r', h', _⟩ := Option.map_eq_some_iff.1 h
        exact walk_indexed rest _ _ r' h' x hx
      · split at h
        · next hr =>
          rw [Bool.and_eq_true, List.isEmpty_iff] at hr
          rw [hr.1] at hx
          cases hx
        · cases h
    · cases h
  | .payload vn f :: rest, w, ty, r, h, x, hx => by
    change x ∈ SPath.subscripts rest at hx
    simp only [walkPath] at h
    split at h
    · split at h
      · split at h
        · obtain ⟨r', h', _⟩ := Option.map_eq_some_iff.1 h
          exact walk_indexed rest _ _ r' h' x hx
        · split at h
          · next hr =>
            rw [Bool.and_eq_true, List.isEmpty_iff] at hr
            rw [hr.1] at hx
            cases hx
          · cases h
      · cases h
    · cases h
  | .index y :: rest, w, ty, r, h, x, hx => by
    change x ∈ y :: SPath.subscripts rest at hx
    simp only [walkPath] at h
    split at h
    · next z _ hz =>
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨_, hz⟩
      · split at h
        · split at h
          · obtain ⟨r', h', _⟩ := Option.map_eq_some_iff.1 h
            exact walk_indexed rest _ _ r' h' x hx
          · split at h
            · next hr =>
              rw [Bool.and_eq_true, List.isEmpty_iff] at hr
              rw [hr.1] at hx
              cases hx
            · cases h
        · cases h
    · cases h

/-! ### What a version holds along a reference's path

A version of a root stands for a store at the root's place (`VersionOf`): an
ordinary root's is what the store holds there, and a formal's agrees with
what its capture selects at the formal's observations, or, for the version at
entry, holds all of it. -/

/-- A version of a root stands for the store `S`, in the contents of a
state's nodes: the whole of it where `whole` says so, else as
`RootAgreement` compares it. -/
def VersionOf (s : State σ) (memo : List (String × Option Held)) (entry S : Store) (root ver : String)
    (p : Place) (whole : Bool) : Prop :=
  match s.formal? root with
  | none => S.get? p = contentIn memo ver
  | some d => ∃ h ty, contentIn memo d.capture = some h ∧ s.tyOf ver = some ty ∧
      captureTyped σ ty d.mode entry p h = true ∧
      if whole then contentValue memo ver = captureContents S h
      else
        observedEach s d memo entry ty (captureContents S h) = observedEach s d memo entry ty (contentValue memo ver) ∧
          ∀ ps ∈ observedEach s d memo entry ty (captureContents S h), ∀ part ∈ ps, part.typed = true

/-- The held value a reference's path begins from: the capture a range
formal's root indexes, or the root's own place. -/
def parentOf (s : State σ) (memo : List (String × Option Held)) (root : String) (p : Place) : Option Held :=
  match s.projectionOf root with
  | some r => contentIn memo r
  | none => some (.ref p)

theorem versionOf_of_agreement (hl : StateLaws σ) {s : State σ} {memo : List (String × Option Held)}
    {entry S : Store} {root ver : String} {p : Place} (h : RootAgreement s memo entry S root ver p) :
    VersionOf s memo entry S root ver p false := by
  unfold RootAgreement at h
  unfold VersionOf
  cases hf : s.formal? root with
  | none =>
    rw [hf] at h
    exact h.1
  | some d =>
    rw [hf] at h
    dsimp only at h ⊢
    unfold formalAgreement at h
    dsimp only at h
    split at h
    · next hc ty cur hh hty hcur =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨_, hsame⟩, _⟩, hcap⟩, _⟩, _⟩, htyped⟩, hobs⟩ := h
      have hct : ty = cur := hl.same_ty _ _ hsame
      subst hct
      exact ⟨hc, ty, hh, hcur, hcap, hobs, htyped⟩
    · cases h

/-- The observation of one region is the same in the version and in what the
capture selects. -/
theorem region_agrees {s : State σ} {d : FormalReads} {memo : List (String × Option Held)} {entry : Store}
    {ty : σ.Ty} {w w' : Option Owned} {o : ObservationPath}
    (ho : o ∈ d.regions σ (frozenIndex s entry memo d) false)
    (heq : observedEach s d memo entry ty w = observedEach s d memo entry ty w')
    (ht : ∀ ps ∈ observedEach s d memo entry ty w, ∀ part ∈ ps, part.typed = true) :
    observePath σ (fun x => frozenIndex s entry memo d (.name x)) o [] ty w d.mode.isSome =
        observePath σ (fun x => frozenIndex s entry memo d (.name x)) o [] ty w' d.mode.isSome ∧
      ∀ part ∈ observePath σ (fun x => frozenIndex s entry memo d (.name x)) o [] ty w d.mode.isSome,
        part.typed = true := by
  refine ⟨?_, ht _ (List.mem_map_of_mem ho)⟩
  exact List.map_inj_left.1 heq o ho

theorem projection_of_formal {s : State σ} {root : String} {d : FormalReads} (hf : s.formal? root = some d) :
    s.projectionOf root = if d.mode.isSome then some d.capture else none := by
  unfold State.projectionOf
  rw [hf]
  cases d.mode <;> rfl

/-- The place a path below the root's own place names, by the walk of what
the store holds there. -/
theorem selected_ref {S : Store} {idx : String → Option Int} {ty : σ.Ty} {p q : Place} {path : SPath}
    (h : selectedPlace σ S idx ty (.ref p) path = some q) {u : Owned} (hu : ownedAt S q = some u) :
    ∃ W r ty', ownedAt S p = some W ∧ q = ⟨p.root, p.path ++ r⟩ ∧ walkPath σ idx W ty path = some (r, ty') ∧
      W.at? r = some u := by
  unfold selectedPlace at h
  dsimp only at h
  split at h
  · next he =>
    cases h
    rw [List.isEmpty_iff] at he
    subst he
    exact ⟨u, [], ty, hu, by rw [List.append_nil], rfl, by simp [Owned.at?]⟩
  · cases hW : ownedAt S p with
    | none => rw [hW] at h; cases h
    | some W =>
      rw [hW] at h
      cases hr : walkPath σ idx W ty path with
      | none =>
        simp only [Option.bind_eq_bind, Option.bind_some, hr, Option.bind_none] at h
        cases h
      | some r =>
        obtain ⟨r, ty'⟩ := r
        simp only [Option.bind_eq_bind, Option.bind_some, hr] at h
        cases h
        rw [ownedAt_suffix, hW] at hu
        exact ⟨W, r, ty', rfl, rfl, rfl, hu⟩

/-- Below a root with no projection, a version holds at the place a path
names what the store holds there. -/
theorem version_at {t s : State σ} {v : SValuation} {entry S : Store} {root ver : String} {p q : Place}
    {path : SPath} {whole : Bool} {baseTy : σ.Ty} {u : Owned} (hw : s.WellFormed = true)
    (hver : VersionOf s (evalAll σ v s) entry S root ver p whole) (hty : s.tyOf ver = some baseTy)
    (hproj : s.projectionOf root = none) (hformal : t.formal? root = s.formal? root)
    (hread : whole = true ∨ t.versionRead root path = true)
    (hcanon : ∀ y ∈ path.subscripts, t.canon y = y ∧ t.node? y = s.node? y)
    (hsel : selectedPlace σ S (contentIndex (evalAll σ v s)) baseTy (.ref p) path = some q)
    (hu : ownedAt S q = some u) :
    ∃ V r ty', contentValue (evalAll σ v s) ver = some V ∧ q = ⟨p.root, p.path ++ r⟩ ∧
      walkPath σ (contentIndex (evalAll σ v s)) V baseTy path = some (r, ty') ∧ V.at? r = some u := by
  obtain ⟨W, r, ty', hW, hq, hwalk, hat⟩ := selected_ref hsel hu
  unfold VersionOf at hver
  cases hf : s.formal? root with
  | none =>
    rw [hf] at hver
    dsimp only at hver
    refine ⟨W, r, ty', contentValue_of ?_, hq, hwalk, hat⟩
    rw [← hver]
    unfold ownedAt at hW
    split at hW
    · next w hg => rw [hg, Option.some.inj hW]
    · cases hW
  | some d =>
    rw [hf] at hver
    obtain ⟨h, ty, _, hty', hcap, hrest⟩ := hver
    rw [hty] at hty'
    cases hty'
    have hmode : d.mode = none := by
      rw [projection_of_formal hf] at hproj
      cases hm : d.mode with
      | none => rfl
      | some _ => rw [hm] at hproj; cases hproj
    have hh : h = .ref p := by
      unfold captureTyped at hcap
      rw [hmode] at hcap
      cases h with
      | ref q' =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hcap
        rw [hcap.1.2]
      | range _ _ => simp at hcap
      | owned _ => cases hcap
    subst hh
    cases whole with
    | true =>
      rw [ite_eq_left rfl] at hrest
      exact ⟨W, r, ty', hrest.trans hW, hq, hwalk, hat⟩
    | false =>
      rw [ite_eq_right Bool.false_ne_true] at hrest
      obtain ⟨hobs, htyped⟩ := hrest
      rcases hread with hwh | hread
      · cases hwh
      · have hidx : ∀ x ∈ path.subscripts,
            contentIndex (evalAll σ v s) x = matchIndex t (evalAll σ v s) x := by
          intro x hx
          obtain ⟨z, hz⟩ := walk_indexed path W baseTy _ hwalk x hx
          obtain ⟨h1, h2⟩ := hcanon x hx
          rw [hz, matchIndex_of_content hw h1 h2 hz]
        obtain ⟨o, ho, hfollow⟩ := versionRead_follows
          (matchIndex_agrees t s entry (evalAll σ v s) d) (hformal.trans hf) hread
        obtain ⟨h1, h2⟩ := region_agrees ho hobs htyped
        have hW' : captureContents S (.ref p) = some W := hW
        rw [hmode, hW'] at h1 h2
        rw [walkPath_congr W baseTy path hidx] at hwalk
        obtain ⟨V, hV, hwV, haV⟩ := follows_walk hfollow [] baseTy W _ r ty' u h1 h2 hwalk hat
        refine ⟨V, r, ty', hV, hq, ?_, haV⟩
        rw [walkPath_congr V baseTy path hidx]
        exact hwV

end StateProof
end Kernel
