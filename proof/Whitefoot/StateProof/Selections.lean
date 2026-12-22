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
    ∀ (steps : List SStep) (t : Term), State.pathNames.matchesSteps st kept t steps = true →
      Along idx (t.observation fun i =>
        if kept i then ((eval i).map ObservationStep.index).getD .missing else .every) steps.reverse := by
  intro steps
  induction steps with
  | nil =>
    intro t h
    cases t with
    | deref t => exact .nil
    | _ => simp [State.pathNames.matchesSteps] at h
  | cons s steps ih =>
    intro t h
    cases t with
    | field t f =>
      cases s with
      | field g =>
        simp only [State.pathNames.matchesSteps, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨rfl, h⟩ := h
        rw [List.reverse_cons]
        exact (ih t h).snoc rfl
      | payload _ _ => simp [State.pathNames.matchesSteps] at h
      | index _ => simp [State.pathNames.matchesSteps] at h
    | payload t v f =>
      cases s with
      | payload u g =>
        simp only [State.pathNames.matchesSteps, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨rfl, rfl⟩, h⟩ := h
        rw [List.reverse_cons]
        exact (ih t h).snoc ⟨rfl, rfl⟩
      | field _ => simp [State.pathNames.matchesSteps] at h
      | index _ => simp [State.pathNames.matchesSteps] at h
    | index t i =>
      cases s with
      | index y =>
        simp only [State.pathNames.matchesSteps, Bool.and_eq_true] at h
        obtain ⟨⟨hk, hp⟩, h⟩ := h
        rw [List.reverse_cons]
        refine (ih t h).snoc ?_
        dsimp only
        rw [ite_eq_left hk]
        exact sameStep_position hi hp
      | field _ => simp [State.pathNames.matchesSteps] at h
      | payload _ _ => simp [State.pathNames.matchesSteps] at h
    | _ => simp [State.pathNames.matchesSteps] at h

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
    have := (matches_along hi path.reverse u.term hu.2).follows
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
          (∀ ps ∈ observedEach s d memo entry ty (captureContents S h), ∀ part ∈ ps, part.typed = true) ∧
          ∀ b es, h = .range b es → (contentValue memo ver).isSome = true

/-- The held value a reference's path begins from: the capture a range
formal's root indexes, or the root's own place. -/
def parentIn (memo : List (String × Option Held)) (proj : Option String) (p : Place) : Option Held :=
  match proj with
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
      obtain ⟨⟨⟨⟨⟨⟨⟨_, hsame⟩, _⟩, hcap⟩, _⟩, hlen⟩, htyped⟩, hobs⟩ := h
      have hct : ty = cur := hl.same_ty _ _ hsame
      subst hct
      refine ⟨hc, ty, hh, hcur, hcap, hobs, htyped, ?_⟩
      rintro b es rfl
      dsimp only at hlen
      cases hv : contentValue memo ver with
      | none => rw [hv] at hlen; cases hlen
      | some _ => rfl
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
  simp only [Option.bind_eq_bind, Option.bind_some]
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
        exact ⟨W, r, ty', rfl, rfl, hr, hu⟩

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
      obtain ⟨hobs, htyped, _⟩ := hrest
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

/-! ### What a version of a projected root holds -/

theorem idxOf_nodup : ∀ {es : List Place} {i : Nat} {q : Place}, es.Nodup → es[i]? = some q → es.idxOf q = i
  | [], _, _, _, h => by simp at h
  | e :: es, 0, q, _, h => by
    have : e = q := by simpa using h
    subst this
    simp [List.idxOf_cons]
  | e :: es, i + 1, q, hn, h => by
    have hq : es[i]? = some q := by simpa using h
    have hne : e ≠ q := fun he => (List.nodup_cons.1 hn).1 (he ▸ List.mem_of_getElem? hq)
    have hb : (e == q) = false := beq_eq_false_iff_ne.2 hne
    rw [List.idxOf_cons, hb, ite_eq_right Bool.false_ne_true, idxOf_nodup (List.nodup_cons.1 hn).2 hq]

theorem relative_projected {src : RangeSource} {c : String} (hs : src.projection = some c) (base : Option Place)
    {b q : Place} {es : List Place} {i : Nat} (hn : es.Nodup) (hq : es[i]? = some q) :
    src.relative base (some (.range b es)) q = some [i] := by
  have hi : i < es.length := by
    rcases Nat.lt_or_ge i es.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hq
      cases hq
  unfold RangeSource.relative
  rw [hs]
  dsimp only
  rw [idxOf_nodup hn hq]
  simp [hi, guard]

/-- A covered place is the covering one followed by the rest of its path. -/
theorem covers_split {b q : Place} (h : b.covers q = true) : ∃ r, q = ⟨b.root, b.path ++ r⟩ := by
  obtain ⟨br, bp⟩ := b
  obtain ⟨qr, qp⟩ := q
  unfold Place.covers at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.isPrefixOf_iff_prefix] at h
  obtain ⟨rfl, r, rfl⟩ := h
  exact ⟨r, rfl⟩

theorem covers_append (b : Place) (r : Path) : b.covers ⟨b.root, b.path ++ r⟩ = true := by
  unfold Place.covers
  simp only [Bool.and_eq_true, beq_iff_eq, List.isPrefixOf_iff_prefix]
  exact ⟨by first | trivial | rfl, r, rfl⟩

theorem relative_plain {src : RangeSource} (hs : src.projection = none) (b : Place) (parent : Option Held)
    (r : Path) : src.relative (some b) parent ⟨b.root, b.path ++ r⟩ = some r := by
  unfold RangeSource.relative
  rw [hs]
  simp [covers_append, guard, List.drop_left]

theorem option_failure {α : Type} : (failure : Option α) = none := rfl

/-- The place a path names in the elements a range holds. -/
theorem selected_range {S : Store} {idx : String → Option Int} {ty : σ.Ty} {b q : Place} {es : List Place}
    {path : SPath} (h : selectedPlace σ S idx ty (.range b es) path = some q) {u : Owned}
    (hu : ownedAt S q = some u) :
    ∃ x rest z el q0 c r ty', path = .index x :: rest ∧ idx x = some z ∧ 0 ≤ z ∧ σ.element ty = some el ∧
      es[z.toNat]? = some q0 ∧ ownedAt S q0 = some c ∧ walkPath σ idx c el rest = some (r, ty') ∧
      c.at? r = some u ∧ q = ⟨q0.root, q0.path ++ r⟩ := by
  cases path with
  | nil => simp [selectedPlace] at h
  | cons step rest =>
    cases step with
    | field _ => simp [selectedPlace] at h
    | payload _ _ => simp [selectedPlace] at h
    | index x =>
      cases hz : idx x with
      | none => simp [selectedPlace, hz] at h
      | some z =>
        by_cases h0 : 0 ≤ z
        · cases hel : σ.element ty with
          | none => simp [selectedPlace, hz, h0, hel, guard] at h
          | some el =>
            cases hq : es[z.toNat]? with
            | none => simp [selectedPlace, hz, h0, hel, guard, derefStep, hq] at h
            | some q0 =>
              cases rest with
              | nil =>
                have : q0 = q := by simpa [selectedPlace, hz, h0, hel, guard, derefStep, hq] using h
                subst this
                exact ⟨x, [], z, el, q0, u, [], el, rfl, hz, h0, rfl, hq, hu, rfl, by simp [Owned.at?],
                  by rw [List.append_nil]⟩
              | cons t rest =>
                cases hc : ownedAt S q0 with
                | none => simp [selectedPlace, hz, h0, hel, guard, derefStep, hq, hc] at h
                | some c =>
                  cases hw : walkPath σ idx c el (t :: rest) with
                  | none => simp [selectedPlace, hz, h0, hel, guard, derefStep, hq, hc, hw] at h
                  | some r =>
                    obtain ⟨r, ty'⟩ := r
                    have hqq : (⟨q0.root, q0.path ++ r⟩ : Place) = q := by
                      simpa [selectedPlace, hz, h0, hel, guard, derefStep, hq, hc, hw] using h
                    subst hqq
                    rw [ownedAt_suffix, hc] at hu
                    exact ⟨x, t :: rest, z, el, q0, c, r, ty', rfl, hz, h0, rfl, hq, hc, hw, hu, rfl⟩
        · simp [selectedPlace, hz, h0, guard, option_failure] at h

/-- The address a range's source gives a path, where the version holds the
element the path begins from. -/
theorem address_of {src : RangeSource} {idx : String → Option Int} {base : Option Place} {parent : Option Held}
    {b q0 : Place} {es : List Place} {refTy : Option σ.Ty} {ty el ty' : σ.Ty} {V c : Owned} {x : String}
    {rest : SPath} {z : Int} {k r : Path} (hz : idx x = some z) (h0 : 0 ≤ z) (hq : es[z.toNat]? = some q0)
    (hrel : src.relative base parent q0 = some k) (hr : refTy.bind σ.referent = some ty)
    (hel : σ.element ty = some el) (hc : V.at? k = some c) (hw : walkPath σ idx c el rest = some (r, ty')) :
    src.address σ idx base parent (some (.range b es)) refTy (some V) (.index x :: rest) =
      some (⟨q0.root, q0.path ++ r⟩, k ++ r) := by
  cases rest with
  | nil =>
    have hr0 : r = [] := by
      simp only [walkPath, Option.some.injEq, Prod.mk.injEq] at hw
      exact hw.1.symm
    subst hr0
    rw [List.append_nil, List.append_nil]
    simp [RangeSource.address, hz, h0, guard, derefStep, hq, hrel, hr, hel]
  | cons t rest =>
    simp [RangeSource.address, hz, h0, guard, derefStep, hq, hrel, hr, hel, hc, hw]

/-- The version of a projected root: its capture is a range, whose elements
the version lists in the capture's order. -/
theorem versionOf_projected {s : State σ} {memo : List (String × Option Held)} {entry S : Store}
    {root ver : String} {p : Place} {whole : Bool} {d : FormalReads} {ty : σ.Ty}
    (hver : VersionOf s memo entry S root ver p whole) (hf : s.formal? root = some d) (hm : d.mode.isSome = true)
    (hty : s.tyOf ver = some ty) :
    ∃ es el V, contentIn memo d.capture = some (.range p es) ∧ es.Nodup ∧ σ.element ty = some el ∧
      contentValue memo ver = some V ∧
      (V = projectRange S es ∨ whole = false ∧ ∀ o ∈ d.regions σ (frozenIndex s entry memo d) false,
        observePath σ (fun x => frozenIndex s entry memo d (.name x)) o [] ty (some (projectRange S es)) true =
            observePath σ (fun x => frozenIndex s entry memo d (.name x)) o [] ty (some V) true ∧
          ∀ part ∈ observePath σ (fun x => frozenIndex s entry memo d (.name x)) o [] ty
            (some (projectRange S es)) true, part.typed = true) := by
  unfold VersionOf at hver
  rw [hf] at hver
  obtain ⟨h, ty0, hh, hty0, hcap, hrest⟩ := hver
  rw [hty] at hty0
  cases hty0
  unfold captureTyped at hcap
  cases h with
  | owned _ => cases hcap
  | ref _ =>
    simp only [Bool.and_eq_true] at hcap
    cases hmo : d.mode with
    | none => rw [hmo] at hm; cases hm
    | some _ => rw [hmo] at hcap; exact nomatch hcap.1.1
  | range b es =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcap
    obtain ⟨⟨⟨_, rfl⟩, hn⟩, hel⟩ := hcap
    cases he : σ.element ty with
    | none => rw [he] at hel; cases hel
    | some el =>
      cases whole with
      | true =>
        rw [ite_eq_left rfl] at hrest
        exact ⟨es, el, _, hh, hn, rfl, hrest, Or.inl rfl⟩
      | false =>
        rw [ite_eq_right Bool.false_ne_true] at hrest
        obtain ⟨hobs, htyped, hsome⟩ := hrest
        obtain ⟨V, hV⟩ := Option.isSome_iff_exists.1 (hsome _ _ rfl)
        refine ⟨es, el, V, hh, hn, rfl, hV, Or.inr ⟨rfl, fun o ho => ?_⟩⟩
        obtain ⟨h1, h2⟩ := region_agrees ho hobs htyped
        rw [hm, hV] at h1
        rw [hm] at h2
        exact ⟨h1, h2⟩

theorem projectRange_count (S : Store) (es : List Place) : (projectRange S es).partCount = es.length := by
  unfold projectRange Owned.partCount
  exact projectSlots_length S es

theorem projectRange_get (S : Store) (es : List Place) (i : Nat) :
    (projectRange S es).at? [i] = es[i]?.bind (ownedAt S) := by
  rw [projectRange_at]
  congr 1
  funext q
  rw [List.append_nil]

/-- A read of a projected root's version, at the slot its path begins from,
gives what the store holds at the place the path names. -/
theorem version_slot {t s : State σ} {v : SValuation} {entry S : Store} {root ver ref : String} {p q : Place}
    {parent : Held} {path : SPath} {whole : Bool} {baseTy : σ.Ty} {u : Owned} {d : FormalReads}
    {refTy : Option σ.Ty} {base : Option Place} (hw : s.WellFormed = true)
    (hver : VersionOf s (evalAll σ v s) entry S root ver p whole) (hty : s.tyOf ver = some baseTy)
    (hf : s.formal? root = some d) (hm : d.mode.isSome = true) (hformal : t.formal? root = s.formal? root)
    (hread : whole = true ∨ t.versionRead root path = true)
    (hcanon : ∀ y ∈ path.subscripts, t.canon y = y ∧ t.node? y = s.node? y)
    (hparent : contentIn (evalAll σ v s) d.capture = some parent) (hr : refTy.bind σ.referent = some baseTy)
    (hsel : selectedPlace σ S (contentIndex (evalAll σ v s)) baseTy parent path = some q)
    (hu : ownedAt S q = some u) :
    ∃ V r, contentValue (evalAll σ v s) ver = some V ∧
      (⟨root, ref, some d.capture⟩ : RangeSource).address σ (contentIndex (evalAll σ v s)) base (some parent)
        (some parent) refTy (some V) path = some (q, r) ∧ V.at? r = some u := by
  obtain ⟨es, el, V, hh, hn, hel, hV, hag⟩ := versionOf_projected hver hf hm hty
  rw [hh] at hparent
  cases hparent
  obtain ⟨x, rest, z, el', q0, c, r, ty', rfl, hz, h0, hel', hq, hc, hwalk, hat, rfl⟩ := selected_range hsel hu
  rw [hel] at hel'
  cases hel'
  have hP : (projectRange S es).at? [z.toNat] = some c := by
    rw [projectRange_get, hq]
    exact hc
  suffices hs : ∃ c', V.at? [z.toNat] = some c' ∧
      walkPath σ (contentIndex (evalAll σ v s)) c' el rest = some (r, ty') ∧ c'.at? r = some u by
    obtain ⟨c', h1, h2, h3⟩ := hs
    refine ⟨V, [z.toNat] ++ r, hV, address_of hz h0 hq (relative_projected rfl base hn hq) hr hel h1 h2, ?_⟩
    rw [List.singleton_append, at_cons, h1]
    exact h3
  rcases hag with rfl | ⟨hwf, hag⟩
  · exact ⟨c, hP, hwalk, hat⟩
  · rcases hread with hwh | hread
    · rw [hwf] at hwh; cases hwh
    · have hidx : ∀ y ∈ SPath.subscripts (.index x :: rest), ∀ k, contentIndex (evalAll σ v s) y = some k →
          matchIndex t (evalAll σ v s) y = some k := by
        intro y hy k hk
        obtain ⟨h1, h2⟩ := hcanon y hy
        exact matchIndex_of_content hw h1 h2 hk
      have hrest : ∀ y ∈ SPath.subscripts rest,
          contentIndex (evalAll σ v s) y = matchIndex t (evalAll σ v s) y := by
        intro y hy
        obtain ⟨k, hk⟩ := walk_indexed rest c el _ hwalk y hy
        rw [hk, hidx y (List.mem_cons_of_mem x hy) k hk]
      obtain ⟨o, ho, hfollow⟩ := versionRead_follows
        (matchIndex_agrees t s entry (evalAll σ v s) d) (hformal.trans hf) hread
      obtain ⟨h1, h2⟩ := hag o ho
      rw [walkPath_congr c el rest hrest] at hwalk
      have hlt : z.toNat < (projectRange S es).partCount := by
        rw [projectRange_count]
        rcases Nat.lt_or_ge z.toNat es.length with h | h
        · exact h
        · rw [List.getElem?_eq_none h] at hq
          cases hq
      obtain ⟨V', c', hV', hc', hw', hat'⟩ := follows_slot hfollow (hidx x List.mem_cons_self z hz) h0 hel hlt hP
        h1 h2 hwalk hat
      cases hV'
      refine ⟨c', hc', ?_, hat'⟩
      rw [walkPath_congr c' el rest hrest]
      exact hw'

/-! ### The private vector of a range -/

theorem mapM_some {α β γ : Type} {f : α → Option β} {g : β → γ} {k : α → γ} :
    ∀ (l : List α), (∀ a ∈ l, ∃ b, f a = some b ∧ g b = k a) → ∃ bs, l.mapM f = some bs ∧ bs.map g = l.map k
  | [], _ => ⟨[], rfl, rfl⟩
  | a :: l, h => by
    obtain ⟨b, h1, h2⟩ := h a List.mem_cons_self
    obtain ⟨bs, h3, h4⟩ := mapM_some l fun x hx => h x (List.mem_cons_of_mem _ hx)
    refine ⟨b :: bs, ?_, by rw [List.map_cons, List.map_cons, h2, h4]⟩
    rw [List.mapM_cons, h1, h3]
    rfl

/-- The projection of a version is the private vector of what the range
selects in a store, where the version holds each element at the path its
source gives. -/
theorem contents_of {src : RangeSource} {base : Option Place} {parent : Option Held} {b : Place}
    {es : List Place} {V : Owned} {S : Store}
    (h : ∀ (i : Nat) (q : Place), es[i]? = some q → ∃ r, src.relative base parent q = some r ∧ V.at? r = ownedAt S q) :
    src.contents base parent (some (.range b es)) (some V) = some (projectRange S es) := by
  obtain ⟨ps, h1, h2⟩ := mapM_some (f := fun i => do
      let some (.inl p) := derefStep (.range b es) (.index i) | none
      src.relative base parent p) (g := fun p => V.at? p) (k := fun i => es[i]?.bind (ownedAt S))
    (List.range es.length) (by
      intro i hi
      have hlt : i < es.length := List.mem_range.1 hi
      obtain ⟨r, h1, h2⟩ := h i es[i] (List.getElem?_eq_getElem hlt)
      refine ⟨r, ?_, ?_⟩
      · simp only [derefStep, List.getElem?_eq_getElem hlt, Option.map_some]
        exact h1
      · rw [h2, List.getElem?_eq_getElem hlt]
        rfl)
  have h3 : (List.range es.length).map (fun i => es[i]?.bind (ownedAt S)) = es.map (ownedAt S) := by
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_map, List.getElem?_map]
    rcases Nat.lt_or_ge i es.length with hi | hi
    · rw [List.getElem?_range hi, List.getElem?_eq_getElem hi]
      simp [List.getElem?_eq_getElem hi]
    · rw [List.getElem?_eq_none (by simpa using hi), List.getElem?_eq_none hi]
      rfl
  unfold RangeSource.contents
  have hlen : derefStep (.range b es) .len = some (.inr es.length) := rfl
  simp only [Option.bind_eq_bind, Option.bind_some, hlen]
  refine (congrArg (fun o => Option.bind o fun paths =>
    some (Owned.agg false 0 (Parts.ofList (paths.map fun p => V.at? p)))) h1).trans ?_
  simp only [Option.bind_some, projectRange, projectSlots]
  rw [h2, h3]

/-- The projection of an ordinary root's version, or of a plain formal's. -/
theorem range_below {src : RangeSource} (hs : src.projection = none) {p b : Place} {parent : Option Held}
    {es : List Place} {V u : Owned} {S : Store} {r : Path} (hb : b = ⟨p.root, p.path ++ r⟩)
    (hu : ownedAt S b = some u) (hV : V.at? r = some u) (hes : ∀ q ∈ es, b.covers q = true) :
    src.contents (some p) parent (some (.range b es)) (some V) = some (projectRange S es) := by
  apply contents_of
  intro i q hq
  obtain ⟨k, rfl⟩ := covers_split (hes q (List.mem_of_getElem? hq))
  refine ⟨r ++ k, ?_, ?_⟩
  · subst hb
    dsimp only
    rw [List.append_assoc]
    exact relative_plain hs p parent (r ++ k)
  · rw [ownedAt_suffix, hu, rel_at?_append, hV]

theorem follows_nil {idx : String → Option Int} {o : ObservationPath} (h : Follows idx o []) : o = [] := by
  cases h
  rfl

/-- The projection of a projected root's version by its own capture. -/
theorem range_whole {t s : State σ} {v : SValuation} {entry S : Store} {root ver : String} {p : Place}
    {whole : Bool} {baseTy : σ.Ty} {d : FormalReads} {src : RangeSource} {b : Place} {fs : List Place}
    {base : Option Place}
    (hver : VersionOf s (evalAll σ v s) entry S root ver p whole) (hty : s.tyOf ver = some baseTy)
    (hf : s.formal? root = some d) (hm : d.mode.isSome = true) (hformal : t.formal? root = s.formal? root)
    (hread : whole = true ∨ t.versionRead root [] = true) (hs : src.projection = some d.capture)
    {parent : Held} (hparent : contentIn (evalAll σ v s) d.capture = some parent)
    (hin : ∀ q ∈ fs, (src.relative base (some parent) q).isSome = true) :
    src.contents base (some parent) (some (.range b fs)) (contentValue (evalAll σ v s) ver) =
      some (projectRange S fs) := by
  obtain ⟨es, el, V, hh, hn, hel, hV, hag⟩ := versionOf_projected hver hf hm hty
  rw [hh] at hparent
  cases hparent
  have hslots : ∀ (i : Nat) (q : Place), es[i]? = some q → V.at? [i] = ownedAt S q := by
    intro i q hq
    have hP : (projectRange S es).at? [i] = ownedAt S q := by rw [projectRange_get, hq]; rfl
    rcases hag with rfl | ⟨hwf, hag⟩
    · exact hP
    · rcases hread with hwh | hread
      · rw [hwf] at hwh; cases hwh
      · obtain ⟨o, ho, hfollow⟩ := versionRead_follows
          (matchIndex_agrees t s entry (evalAll σ v s) d) (hformal.trans hf) hread
        cases follows_nil hfollow
        obtain ⟨h1, _⟩ := hag [] ho
        rw [observe_elements _ [] baseTy el _ hel, observe_elements _ [] baseTy el _ hel] at h1
        have hlen := congrArg List.length h1
        simp only [List.length_map, List.length_range] at hlen
        have hlt : i < (projectRange S es).partCount := by
          rw [projectRange_count]
          rcases Nat.lt_or_ge i es.length with h | h
          · exact h
          · rw [List.getElem?_eq_none h] at hq
            cases hq
        have hlt' : i < V.partCount := by omega
        have hg := congrArg (fun l => (l[i]?).map ObservedPart.value) h1
        simp only [List.getElem?_map, List.getElem?_range hlt, List.getElem?_range hlt', Option.map_some,
          Option.some.injEq] at hg
        rw [← hg, hP]
  rw [hV]
  apply contents_of
  intro i q hq
  have hrel := hin q (List.mem_of_getElem? hq)
  have hmem : ∃ j : Nat, es[j]? = some q := by
    unfold RangeSource.relative at hrel
    rw [hs] at hrel
    dsimp only at hrel
    by_cases hj : es.idxOf q < es.length
    · obtain ⟨j, hj'⟩ := List.mem_iff_getElem?.1 (List.idxOf_lt_length_iff.1 hj)
      exact ⟨j, hj'⟩
    · simp [hj, guard] at hrel
  obtain ⟨j, hj⟩ := hmem
  exact ⟨[j], relative_projected hs base hn hj, hslots j q hj⟩

/-! ### States that only grow

Each step of the selection code adds nodes, names for new reads, and type
facts, and changes nothing the state had. All contents below are those of
one later state, so a claim about a step's node is stated once. -/

/-- A state grew into another: its nodes, names and facts are kept, and the
later aliases name nothing the first state names. -/
structure Grow (t s : State σ) : Prop where
  nodes : ∃ new, s.nodes = new ++ t.nodes
  kept : Kept t s
  aliases : ∃ new, s.aliases = new ++ t.aliases ∧ ∀ a ∈ new, t.has a.1 = false ∧ t.aliases.lookup a.1 = none
  facts : ∀ f ∈ t.facts, f ∈ s.facts

theorem Grow.refl (t : State σ) : Grow t t :=
  ⟨⟨[], rfl⟩, Kept.refl t, ⟨[], rfl, fun _ h => nomatch h⟩, fun _ h => h⟩

theorem Grow.mem {t s : State σ} (h : Grow t s) : ∀ n ∈ t.nodes, n ∈ s.nodes := by
  obtain ⟨new, hn⟩ := h.nodes
  intro n hm
  rw [hn]
  exact List.mem_append_right _ hm

theorem Grow.has {t s : State σ} (h : Grow t s) {y : String} (hy : t.has y = true) : s.has y = true :=
  has_of_sub h.mem hy

theorem Grow.trans {a b c : State σ} (h1 : Grow a b) (h2 : Grow b c) : Grow a c := by
  obtain ⟨n1, e1⟩ := h1.nodes
  obtain ⟨n2, e2⟩ := h2.nodes
  obtain ⟨a1, f1, g1⟩ := h1.aliases
  obtain ⟨a2, f2, g2⟩ := h2.aliases
  refine ⟨⟨n2 ++ n1, by rw [e2, e1, List.append_assoc]⟩, h1.kept.trans h2.kept,
    ⟨a2 ++ a1, by rw [f2, f1, List.append_assoc], fun x hx => ?_⟩, fun f hf => h2.facts f (h1.facts f hf)⟩
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨g3, g4⟩ := g2 x hx
    constructor
    · cases hh : a.has x.1
      · rfl
      · rw [h1.has hh] at g3
        cases g3
    · rw [f1, List.lookup_append] at g4
      exact (Option.or_eq_none_iff.1 g4).2
  · exact g1 x hx

theorem noRepeat_suffix : ∀ (a : List String) {b : List String}, noRepeat (a ++ b) = true → noRepeat b = true
  | [], _, h => h
  | _ :: a, _, h => noRepeat_suffix a (noRepeat_cons h).2

theorem Grow.distinct {t s : State σ} (h : Grow t s) (hs : noRepeat (s.nodes.map (·.name)) = true) :
    noRepeat (t.nodes.map (·.name)) = true := by
  obtain ⟨new, hn⟩ := h.nodes
  rw [hn, List.map_append] at hs
  exact noRepeat_suffix _ hs

theorem Grow.node? {t s : State σ} (h : Grow t s) (hw : s.WellFormed = true) {y : String}
    (hy : t.has y = true) : s.node? y = t.node? y := by
  obtain ⟨n, hn, rfl⟩ := node_of_has hy
  rw [node?_of_mem (wf_parts hw).1 (h.mem n hn), node?_of_mem (h.distinct (wf_parts hw).1) hn]

theorem Grow.tyOf {t s : State σ} (h : Grow t s) (hw : s.WellFormed = true) {y : String}
    (hy : t.has y = true) : s.tyOf y = t.tyOf y := by
  unfold State.tyOf
  rw [h.node? hw hy]

theorem Grow.canon {t s : State σ} (h : Grow t s) {y : String}
    (hy : t.has y = true ∨ (t.aliases.lookup y).isSome = true) : s.canon y = t.canon y := by
  obtain ⟨new, he, hn⟩ := h.aliases
  unfold State.canon
  rw [he, List.lookup_append]
  cases hl : new.lookup y with
  | none => rfl
  | some z =>
    obtain ⟨h1, h2⟩ := hn _ (mem_of_lookup _ hl)
    dsimp only at h1 h2
    rcases hy with hy | hy
    · rw [h1] at hy; cases hy
    · rw [h2] at hy; cases hy

/-- A node's name stands for itself in every state that grew into a
well-formed one. -/
theorem Grow.canon_self {t s : State σ} (h : Grow t s) (hw : s.WellFormed = true) {y : String}
    (hy : t.has y = true) : t.canon y = y := by
  rw [← h.canon (Or.inl hy)]
  obtain ⟨n, hn, rfl⟩ := node_of_has (h.has hy)
  exact wf_canon hw n hn

theorem has_of_node? {t : State σ} {y : String} {n : SNode σ} (h : t.node? y = some n) : t.has y = true := by
  unfold State.has
  rw [h]
  rfl

theorem Grow.readable {t s : State σ} (h : Grow t s) (hw : s.WellFormed = true) : Readable t := by
  refine ⟨fun n hn => h.canon_self hw (has_of_mem hn), fun ver nm y ty hv => ?_, h.distinct (wf_parts hw).1⟩
  obtain ⟨new, hn⟩ := h.nodes
  have hmem := List.mem_of_find?_eq_some hv
  have hold : ∀ ns : List (SNode σ), readsOlder (new ++ ns) = true → readsOlder ns = true := by
    clear hn
    induction new with
    | nil => exact fun _ h => h
    | cons a new ih => exact fun ns h => ih ns (readsOlder_cons h).2
  have hr := (wf_parts hw).2.1
  rw [hn] at hr
  obtain ⟨m, hm, hmy⟩ := readsOlder_mem _ (hold _ hr) _ hmem y List.mem_cons_self
  obtain ⟨m', hm', hname, sv, hk⟩ := wf_value hw (h.mem _ hmem)
  have : m' = m := by
    have h1 := node?_of_mem (wf_parts hw).1 hm'
    have h2 := node?_of_mem (wf_parts hw).1 (h.mem _ hm)
    rw [hname] at h1
    rw [hmy, h1] at h2
    exact Option.some.inj h2
  subst this
  exact ⟨m', hm, hmy, sv, hk⟩

/-- What a name for a new node must be. -/
def NameFree (t : State σ) (name : String) : Prop :=
  t.has name = false → t.aliases.lookup name = none ∧ ∀ x, name ≠ entryVerName x

theorem nameFree_unused (t : State σ) {base : String} (extra : List String) {c : Char} {cs : List Char}
    (hb : base.toList = c :: cs) (hc : c ≠ 'e') : NameFree t (t.unused base extra) :=
  fun _ => ⟨(unused_apart t base extra).2.2, unused_ne_entry t extra hb hc⟩

theorem grow_addNode {t : State σ} {name : String} (h : NameFree t name) (k : NodeKind) (ty : σ.Ty) :
    Grow t (t.addNode name k ty) := by
  unfold State.addNode
  split
  · exact Grow.refl t
  · next hh =>
    have hh : t.has name = false := by simpa using hh
    refine ⟨⟨[_], rfl⟩, ⟨rfl, rfl, rfl, rfl, fun x hx => ?_⟩, ⟨[], rfl, fun _ h => nomatch h⟩, fun _ h => h⟩
    obtain ⟨n, hn, hname⟩ := node_of_has hx
    rcases List.mem_cons.1 hn with rfl | hn
    · exact absurd hname ((h hh).2 x)
    · rw [← hname]
      exact has_of_mem hn

theorem grow_addFact (t : State σ) (id : String) (c : Cond) (st : Stated) (src : FactSource)
    (route : Option (String × String)) : Grow t (t.addFact id c st src route) := by
  refine ⟨⟨[], ?_⟩, addFact_kept t id c st src route, ⟨[], ?_, fun _ h => nomatch h⟩, fun f hf => ?_⟩
  · unfold State.addFact; split <;> rfl
  · unfold State.addFact; split <;> rfl
  · unfold State.addFact
    split
    · exact hf
    · exact List.mem_append_left _ hf

theorem grow_foldl {α : Type} {g : State σ → α → State σ} (hg : ∀ t x, Grow t (g t x)) :
    ∀ (l : List α) (t : State σ), Grow t (l.foldl g t)
  | [], t => Grow.refl t
  | x :: l, t => (hg t x).trans (grow_foldl hg l (g t x))

theorem grow_addTypeFacts (t : State σ) (site x : String) (ty : σ.Ty) : Grow t (t.addTypeFacts site x ty) :=
  grow_foldl (fun t _ => grow_addFact t _ _ _ _ _) _ t

theorem grow_addValue {t : State σ} {name : String} (h : NameFree t name) (sv : SVal) (ty : σ.Ty) :
    Grow t (t.addValue name sv ty) := by
  unfold State.addValue
  split
  · exact Grow.refl t
  · exact (grow_addNode h _ ty).trans (grow_addTypeFacts _ _ _ _)

theorem grow_alias {t : State σ} {name : String} (h : NameFree t name) (x : String) : Grow t (t.alias name x) := by
  have hk := alias_kept t name x
  unfold State.alias at hk ⊢
  split at hk ⊢
  · exact Grow.refl t
  · next hh =>
    have hh : t.has name = false := by
      cases hq : t.has name
      · rfl
      · rw [hq, Bool.or_true] at hh
        exact absurd rfl hh
    refine ⟨⟨[], rfl⟩, hk, ⟨[_], rfl, fun a ha => ?_⟩, fun _ h => h⟩
    cases List.mem_singleton.1 ha
    exact ⟨hh, (h hh).1⟩

theorem grow_readVer {t : State σ} {name : String} (h : NameFree t name) (ver : String) (path : SPath) :
    Grow t (t.readVer name ver path) := by
  rw [readVer_eq]
  split
  · exact Grow.refl t
  · split
    · exact (grow_alias h _).trans (grow_addTypeFacts _ _ _ _)
    · exact grow_addValue h _ _

/-! ### The value a selection's node has -/

/-- A name is a value of a state with an owned content and a type. -/
structure Holds1 (s : State σ) (v : SValuation) (y : String) (w : Owned) (ty : σ.Ty) : Prop where
  node : ∃ n ∈ s.nodes, n.name = y ∧ n.ty = ty ∧ ∃ sv, n.kind = .val sv
  content : contentIn (evalAll σ v s) y = some (.owned w)

/-- A fact of the type of a value that has a content. -/
def TypeFactOf (s : State σ) (v : SValuation) (fact : Fact) : Prop :=
  ∃ n ∈ s.nodes, (∃ sv, n.kind = .val sv) ∧ (contentIn (evalAll σ v s) n.name).isSome = true ∧
    fact.stated ∈ typeFacts σ n.name n.ty

theorem holds1_of_node {s : State σ} (hw : s.WellFormed = true) {v : SValuation} {n : SNode σ}
    (hn : n ∈ s.nodes) {sv : SVal} (hk : n.kind = .val sv) {w : Owned}
    (hc : nodeContent σ v (evalAll σ v s) s.tyOf n = some (.owned w))
    (hr : inTypeRange σ (.owned w) n.ty = true) : Holds1 s v n.name w n.ty := by
  refine ⟨⟨n, hn, rfl, rfl, sv, hk⟩, ?_⟩
  rw [node_content hw v hn, evalNode_val hk, hc]
  exact filter_some_of hr

/-- A node added under a new name is a node of every later state. -/
theorem addNode_mem {t s : State σ} {name : String} {k : NodeKind} {ty : σ.Ty} (hh : t.has name = false)
    (hg : Grow (t.addNode name k ty) s) : (⟨name, k, ty⟩ : SNode σ) ∈ s.nodes := by
  apply hg.mem
  unfold State.addNode
  rw [ite_eq_right (by rw [hh]; exact Bool.false_ne_true)]
  exact List.mem_cons_self

theorem addNode_facts (t : State σ) (name : String) (k : NodeKind) (ty : σ.Ty) :
    (t.addNode name k ty).facts = t.facts := by
  unfold State.addNode
  split <;> rfl

theorem canonical_self {f : String → String} : ∀ (path : SPath), (∀ y ∈ path.subscripts, f y = y) →
    path.canonical f = path
  | [], _ => rfl
  | .field g :: rest, h => congrArg (SStep.field g :: ·) (canonical_self rest h)
  | .payload u g :: rest, h => congrArg (SStep.payload u g :: ·) (canonical_self rest h)
  | .index y :: rest, h => by
    have h1 : f y = y := h y List.mem_cons_self
    have h2 := canonical_self (f := f) rest fun z hz => h z (List.mem_cons_of_mem _ hz)
    show SStep.index (f y) :: SPath.canonical rest f = _
    rw [h1, h2]

/-- A read of a version along a walked path. -/
theorem readContent_of {memo : List (String × Option Held)} {tyOf : String → Option σ.Ty} {ver : String}
    {path : SPath} {V u : Owned} {r : Path} {ty ty' : σ.Ty} (hV : contentValue memo ver = some V)
    (hty : tyOf ver = some ty) (hw : walkPath σ (contentIndex memo) V ty path = some (r, ty'))
    (hu : V.at? r = some u) : readContent σ memo tyOf ver path = some (.owned u) := by
  unfold readContent
  cases path with
  | nil =>
    simp only [walkPath, Option.some.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, _⟩ := hw
    simp only [Owned.at?, Option.some.injEq] at hu
    subst hu
    exact contentValue_some hV
  | cons t rest => simp [hV, hty, hw, hu]

theorem holdsRead_value {s : State σ} (hw : s.WellFormed = true) {v : SValuation} {ver : String} {p : SPath}
    {n : SNode σ} (hn : n ∈ s.nodes) (hk : ∃ sv, n.kind = .val sv) (h : HoldsRead s ver p n) {w : Owned}
    (hc : readContent σ (evalAll σ v s) s.tyOf ver p = some (.owned w))
    (hr : inTypeRange σ (.owned w) n.ty = true) : Holds1 s v n.name w n.ty := by
  obtain ⟨sv, hk⟩ := hk
  rcases h with h | ⟨hp, m, hm, hname, hmk⟩
  · refine holds1_of_node hw hn h ?_ hr
    unfold nodeContent
    rw [h]
    exact hc
  · subst hp
    refine ⟨⟨n, hn, rfl, rfl, sv, hk⟩, ?_⟩
    have h1 : contentIn (evalAll σ v s) ver = some (.owned w) := hc
    rw [← hname, node_content hw v hm] at h1
    unfold evalNode nodeContent at h1
    rw [hmk] at h1
    exact h1

/-- What a name a read is given must be: new, or that of the same read. -/
def ReadName (t : State σ) (name ver : String) (path : SPath) : Prop :=
  (t.has name = false ∧ t.aliases.lookup name = none ∧ ∀ x, name ≠ entryVerName x) ∨
    ∃ n ∈ t.nodes, n.name = name ∧ n.kind = .val (.read ver path)

theorem ReadName.free {t : State σ} {name ver : String} {path : SPath} (h : ReadName t name ver path) :
    NameFree t name := by
  intro hh
  rcases h with ⟨_, h⟩ | ⟨n, hn, rfl, _⟩
  · exact h
  · rw [has_of_mem hn] at hh
    cases hh

theorem alias_facts (t : State σ) (name x : String) : (t.alias name x).facts = t.facts := by
  unfold State.alias
  split <;> rfl

theorem alias_nodes (t : State σ) (name x : String) : (t.alias name x).nodes = t.nodes := by
  unfold State.alias
  split <;> rfl

/-- The value a read of a version names holds the version's content along the
path, and the facts the read adds are of the type of a value with it. -/
theorem readVer_value (hl : StateLaws σ) {t s : State σ} (hw : s.WellFormed = true) {v : SValuation}
    {name ver : String} {path : SPath} (hg : Grow (t.readVer name ver path) s) (hname : ReadName t name ver path)
    (hver : t.has ver = true) (hpath : ∀ y ∈ path.subscripts, t.has y = true) {ty : σ.Ty}
    (hty : (s.tyOf ver).bind (fun b => pathTy σ b path) = some ty) {w : Owned}
    (hc : readContent σ (evalAll σ v s) s.tyOf ver path = some (.owned w))
    (hr : inTypeRange σ (.owned w) ty = true) :
    Holds1 s v ((t.readVer name ver path).canon name) w ty ∧
      ∀ f ∈ (t.readVer name ver path).facts, f ∈ t.facts ∨ TypeFactOf s v f := by
  have h0 : Grow t s := (grow_readVer hname.free ver path).trans hg
  have hR := h0.readable hw
  have hcp : path.canonical t.canon = path := canonical_self path fun y hy => h0.canon_self hw (hpath y hy)
  have hty' : (t.tyOf ver).bind (fun b => pathTy σ b (path.canonical t.canon)) = some ty := by
    rw [hcp, ← h0.tyOf hw hver]
    exact hty
  have older : ∀ x, olderRead t ver path ty = some x → ∃ n ∈ s.nodes, n.name = x ∧ n.ty = ty ∧
      Holds1 s v x w ty := by
    intro x hx
    obtain ⟨n, hn, rfl, ht, hk, hread⟩ := olderRead_spec hl hR hx
    subst ht
    exact ⟨n, h0.mem n hn, rfl, rfl, holdsRead_value hw (h0.mem n hn) hk (holdsRead_sub h0.mem hread) hc hr⟩
  have fact : ∀ {x : String}, Holds1 s v x w ty → ∀ f : Fact, f.stated ∈ typeFacts σ x ty → TypeFactOf s v f := by
    rintro x ⟨⟨n, hn, rfl, rfl, hk⟩, hcx⟩ f hf
    exact ⟨n, hn, hk, by rw [hcx]; rfl, hf⟩
  rcases hname with ⟨hhas, hal, hne⟩ | ⟨n, hn, rfl, hk⟩
  · obtain ⟨n, hn, hnn, hnt, hk, hread⟩ := readVer_found hl hR hhas hal hty'
    rw [hcp] at hread
    subst hnt
    have hv : Holds1 s v n.name w n.ty := holdsRead_value hw (hg.mem n hn) hk (holdsRead_sub hg.mem hread) hc hr
    rw [← hnn]
    refine ⟨hv, fun f hf => ?_⟩
    rcases (readVer_spec hl hR hhas hal hne ver path).facts f hf with h | ⟨n', hn', _, hname', hf'⟩
    · exact Or.inl h
    · have : n' = n := by
        have h1 := node?_of_mem (wf_parts hw).1 (hg.mem _ hn')
        have h2 := node?_of_mem (wf_parts hw).1 (hg.mem _ hn)
        rw [hname', ← hnn, h2] at h1
        exact (Option.some.inj h1).symm
      subst this
      exact Or.inr (fact hv f hf')
  · have hmem := h0.mem n hn
    have hnt : n.ty = ty := by
      have hkinds : s.nodeKinds = true := by
        have hw' := hw
        unfold State.WellFormed at hw'
        simp only [Bool.and_eq_true] at hw'
        exact hw'.2.1.1.1
      unfold State.nodeKinds at hkinds
      rw [Bool.and_eq_true] at hkinds
      have h1 := List.all_eq_true.1 hkinds.2 n hmem
      rw [hk] at h1
      simp only [Bool.and_eq_true] at h1
      have h2 := h1.2
      rw [hty] at h2
      exact (hl.same_ty _ _ h2).symm
    have hv : Holds1 s v n.name w ty := by
      rw [← hnt] at hr ⊢
      exact holdsRead_value hw hmem ⟨_, hk⟩ (Or.inl hk) hc hr
    have hh : t.has n.name = true := has_of_mem hn
    have hcan : (t.readVer n.name ver path).canon n.name = n.name :=
      hg.canon_self hw ((grow_readVer (fun h => by rw [hh] at h; cases h) ver path).has hh)
    rw [hcan]
    refine ⟨hv, fun f hf => ?_⟩
    rw [readVer_eq, hty'] at hf
    dsimp only at hf
    rw [hcp] at hf
    cases ho : olderRead t ver path ty with
    | none =>
      rw [ho] at hf
      dsimp only at hf
      unfold State.addValue at hf
      rw [ite_eq_left hh] at hf
      exact Or.inl hf
    | some x =>
      rw [ho] at hf
      dsimp only at hf
      obtain ⟨n', hn', hname', _, hv'⟩ := older x ho
      rcases addTypeFacts_mem _ _ _ _ hf with h | ⟨_, _, _, h⟩
      · rw [alias_facts] at h
        exact Or.inl h
      · exact Or.inr (fact hv' f h)

/-! ### One leg of a selection

`State.mapLeg` gives a referent read its value in one of six ways: the
range's capture, for a read of its length alone; an input of its own; the
range's projection of the root's version; a slot of a projected root's
version; a read under a name of its own; and the version's shared read. The
lemmas below take the content of each from the store the read asks for, by
the place the reference's one path names (`SourceAt`). -/

/-- What a reference's one path names in a store: for a plain reference the
place its path selects, of the read's type, and for a range the array its path
selects and its elements in it. The check `targetAt` in the terms of one
version's type. -/
def SourceAt (memo : List (String × Option Held)) (S : Store) (proj : Option String) (p : Place)
    (baseTy target : σ.Ty) (t : RefTarget) : Held → Prop
  | .ref q => t.capture = .plain ∧ (∃ ty', pathTy σ baseTy t.path = some ty' ∧ σ.sameTy target ty' = true) ∧
      ∃ parent, parentIn memo proj p = some parent ∧
        selectedPlace σ S (contentIndex memo) baseTy parent t.path = some q
  | .range b es => t.capture ≠ .plain ∧ es.Nodup ∧ (σ.element target).isSome = true ∧
      ∃ parent, parentIn memo proj p = some parent ∧
        (t.path = [] ∧ b = p ∨ t.path ≠ [] ∧
          selectedPlace σ S (contentIndex memo) baseTy parent t.path = some b) ∧
        (∃ u, ownedAt S b = some u) ∧
        ∀ q ∈ es, b.covers q = true ∧ (t.path = [] ∨ proj = none) ∧
          ∀ r, ((⟨t.root, r, proj⟩ : RangeSource).relative (some p) (some parent) q).isSome = true
  | .owned _ => False

/-- The name a leg gives a read of a version. -/
def legKey (t : State σ) (activation : Bool) (name ver : String) (path : SPath) : String :=
  if activation then t.readKey ver path else t.unused name

theorem nameFree_prefix (t : State σ) (pre name : String)
    (hp : (match pre.toList with | c :: _ => c != 'e' | [] => false) = true) :
    NameFree t (t.unused (pre ++ name)) := by
  cases hl : pre.toList with
  | nil => rw [hl] at hp; cases hp
  | cons c cs =>
    rw [hl] at hp
    exact nameFree_unused t [] (c := c) (cs := cs ++ name.toList)
      (by rw [String.toList_append, hl]; rfl) (by simpa using hp)

theorem mapLeg_grow {t : State σ} {m : ReadMap} {x ref : String} {tg : RefTarget} {target : σ.Ty}
    {atEntry activation : Bool} {ver name : String} (hk : NameFree t (legKey t activation name ver tg.path)) :
    Grow t (t.mapLeg m x ref tg target atEntry activation ver name).1 ∧
      ∃ new, (t.mapLeg m x ref tg target atEntry activation ver name).2.1 =
        { m with inputs := new ++ m.inputs } := by
  unfold legKey at hk
  unfold State.mapLeg
  dsimp only
  generalize (if activation = true then t.readKey ver tg.path else t.unused name) = key at hk ⊢
  split
  · exact ⟨Grow.refl t, [], rfl⟩
  · split
    · exact ⟨Grow.refl t, [], rfl⟩
    · split
      · exact ⟨grow_addNode (nameFree_prefix t "observation " name (by decide)) _ _, [_], rfl⟩
      · split
        · exact ⟨grow_addNode (nameFree_prefix t "projection " name (by decide)) _ _, [], rfl⟩
        · split
          · exact ⟨grow_addNode (nameFree_prefix t "slot " name (by decide)) _ _, [], rfl⟩
          · split
            · exact ⟨grow_addNode (nameFree_prefix t "selection " name (by decide)) _ _, [], rfl⟩
            · exact ⟨grow_readVer hk _ _, [], rfl⟩

theorem has_of_isVer {t : State σ} {x : String} (h : t.isVer x = true) : t.has x = true := by
  unfold State.isVer at h
  unfold State.has
  cases hn : t.node? x with
  | none => rw [hn] at h; cases h
  | some _ => rfl

theorem versionRead_none {t : State σ} {root : String} (path : SPath) (h : t.formal? root = none) :
    t.versionRead root path = true := by
  unfold State.versionRead
  rw [h]

/-- Why a leg may read a version: the version is the activation's entry
version, a row or a clause covers the path, or the selection is a formal's
own, whole. -/
theorem known_cases {t : State σ} {m : ReadMap} {x ref : String} {tg : RefTarget} {atEntry activation : Bool}
    {ver : String} (h : t.knownSelection m x ref tg atEntry activation ver = true) :
    (activation = true ∧ atEntry = true ∧ ver = entryVerName tg.root ∧ (t.formal? tg.root).isSome = true) ∨
      t.versionRead tg.root tg.path = true ∨ activation = true ∧ tg.path = [] := by
  unfold State.knownSelection at h
  split at h
  · next hf => exact Or.inr (Or.inl (versionRead_none _ hf))
  · next d hf =>
    split at h
    · next hc =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact Or.inl ⟨hc.1.2, hc.1.1, hc.2, by rw [hf]; rfl⟩
    · split at h
      · next hr => exact Or.inr (Or.inl hr)
      · simp only [Bool.and_eq_true, List.isEmpty_iff] at h
        exact Or.inr (Or.inr ⟨h.1.1.1.1, h.1.2⟩)

theorem inRange_projection (hl : StateLaws σ) {ty : σ.Ty} (h : (σ.element ty).isSome = true) (w : Held) :
    inTypeRange σ w (σ.projectionTy ty) = true := by
  obtain ⟨el, he⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨_, h1, h2, _⟩ := hl.projection_slots ty el he
  unfold inTypeRange
  rw [h1, h2]

theorem inRange_of_typed {h : Held} {ty : σ.Ty} (ht : typedHeld σ h ty = true) : inTypeRange σ h ty = true := by
  unfold typedHeld at ht
  exact (Bool.and_eq_true_iff.1 ht).1

theorem projection_formal {s : State σ} {root c : String} (h : s.projectionOf root = some c) :
    ∃ d, s.formal? root = some d ∧ d.mode.isSome = true ∧ c = d.capture := by
  cases hf : s.formal? root with
  | none =>
    unfold State.projectionOf at h
    rw [hf] at h
    cases h
  | some d =>
    rw [projection_of_formal hf] at h
    split at h
    · next hm => exact ⟨d, rfl, hm, (Option.some.inj h).symm⟩
    · cases h

/-- What the lemmas on a leg ask: the store the read asks for, the version the
leg reads and the place the reference names in the store. `P` is what a caller
shows of a formal's own whole selection, which a version may hold in part. -/
structure LegSource (t s : State σ) (v : SValuation) (entry S : Store) (m : ReadMap) (x ref : String)
    (tg : RefTarget) (target : σ.Ty) (atEntry activation : Bool) (ver : String) (h : Held) (W : Owned)
    (P : Owned → Prop) where
  p : Place
  whole : Bool
  baseTy : σ.Ty
  place : v.place tg.root = some p
  version : VersionOf s (evalAll σ v s) entry S tg.root ver p whole
  type : s.tyOf ver = some baseTy
  capture : contentIn (evalAll σ v s) (t.canon ref) = some h
  content : captureContents S h = some W
  source : SourceAt (evalAll σ v s) S (s.projectionOf tg.root) p baseTy target tg h
  typed : ∀ q, h = .ref q → typedHeld σ (.owned W) target = true
  reads : ∀ y ∈ tg.path.subscripts, t.has y = true
  base : ∀ c, s.projectionOf tg.root = some c → t.has c = true ∧ (s.tyOf c).bind σ.referent = some baseTy
  entered : activation = true → atEntry = true → ver = entryVerName tg.root →
    (t.formal? tg.root).isSome = true → whole = true
  own : activation = true → tg.path = [] → whole = false → t.versionRead tg.root tg.path = false →
    t.knownSelection m x ref tg atEntry activation ver = true → ∃ W', P W' ∧
      (tg.capture = .plain → readContent σ (evalAll σ v s) s.tyOf ver tg.path = some (.owned W') ∧
        inTypeRange σ (.owned W') target = true) ∧
      (tg.capture ≠ .plain → (⟨tg.root, t.canon ref, s.projectionOf tg.root⟩ : RangeSource).contents (v.place tg.root)
        ((s.projectionOf tg.root).bind (contentIn (evalAll σ v s))) (some h)
        (contentValue (evalAll σ v s) ver) = some W')

/-- What a version holds at the place a plain path names. -/
theorem LegSource.at_place {t s : State σ} {v : SValuation} {entry S : Store} {m : ReadMap} {x ref : String}
    {tg : RefTarget} {target : σ.Ty} {atEntry activation : Bool} {ver : String} {h : Held} {W : Owned}
    {P : Owned → Prop} (hs : LegSource t s v entry S m x ref tg target atEntry activation ver h W P)
    (hw : s.WellFormed = true) (h0 : Grow t s) (hread : hs.whole = true ∨ t.versionRead tg.root tg.path = true)
    (hproj : s.projectionOf tg.root = none) {q : Place} {u : Owned}
    (hsel : selectedPlace σ S (contentIndex (evalAll σ v s)) hs.baseTy (.ref hs.p) tg.path = some q)
    (hu : ownedAt S q = some u) :
    ∃ V r ty', contentValue (evalAll σ v s) ver = some V ∧ q = ⟨hs.p.root, hs.p.path ++ r⟩ ∧
      walkPath σ (contentIndex (evalAll σ v s)) V hs.baseTy tg.path = some (r, ty') ∧ V.at? r = some u :=
  version_at hw hs.version hs.type hproj (h0.kept.formal? _).symm hread
    (fun y hy => ⟨h0.canon_self hw (hs.reads y hy), (h0.node? hw (hs.reads y hy)).symm⟩) hsel hu

/-- The projection a range's leg makes of the version. -/
theorem LegSource.projected {t s : State σ} {v : SValuation} {entry S : Store} {m : ReadMap} {x ref : String}
    {tg : RefTarget} {target : σ.Ty} {atEntry activation : Bool} {ver : String} {h : Held} {W : Owned}
    {P : Owned → Prop} (hs : LegSource t s v entry S m x ref tg target atEntry activation ver h W P)
    (hw : s.WellFormed = true) (h0 : Grow t s) (hcap : tg.capture ≠ .plain)
    (hknown : t.knownSelection m x ref tg atEntry activation ver = true) :
    ∃ W', (W' = W ∨ P W') ∧
      (⟨tg.root, t.canon ref, s.projectionOf tg.root⟩ : RangeSource).contents (v.place tg.root)
        ((s.projectionOf tg.root).bind (contentIn (evalAll σ v s))) (some h)
        (contentValue (evalAll σ v s) ver) = some W' := by
  have hcase : (hs.whole = true ∨ t.versionRead tg.root tg.path = true) ∨
      activation = true ∧ tg.path = [] ∧ hs.whole = false ∧ t.versionRead tg.root tg.path = false := by
    cases hwh : hs.whole with
    | true => exact Or.inl (Or.inl rfl)
    | false =>
      cases hr : t.versionRead tg.root tg.path with
      | true => exact Or.inl (Or.inr rfl)
      | false =>
        rcases known_cases hknown with ⟨h1, h2, h3, h4⟩ | h1 | ⟨h1, h2⟩
        · rw [hs.entered h1 h2 h3 h4] at hwh; cases hwh
        · rw [hr] at h1; cases h1
        · exact Or.inr ⟨h1, h2, rfl, rfl⟩
  rcases hcase with hread | ⟨h1, h2, h3, h4⟩
  swap
  · obtain ⟨W', hP, _, hc⟩ := hs.own h1 h2 h3 h4 hknown
    exact ⟨W', Or.inr hP, hc hcap⟩
  refine ⟨W, Or.inl rfl, ?_⟩
  have hsrc := hs.source
  have hcont := hs.content
  cases h with
  | owned _ => exact hsrc.elim
  | ref _ => exact absurd hsrc.1 hcap
  | range b es =>
    obtain ⟨_, hnd, hel, parent, hpar, harr, ⟨u, hu⟩, hin⟩ := hsrc
    have hW : W = projectRange S es := (Option.some.inj hcont).symm
    rw [hW, hs.place]
    cases hproj : s.projectionOf tg.root with
    | none =>
      rw [hproj] at hpar hin
      have hpe : parent = .ref hs.p := (Option.some.inj hpar).symm
      subst hpe
      have hsel : selectedPlace σ S (contentIndex (evalAll σ v s)) hs.baseTy (.ref hs.p) tg.path = some b := by
        rcases harr with ⟨hp0, hb⟩ | ⟨_, hb⟩
        · rw [hp0, hb]; rfl
        · exact hb
      obtain ⟨V, r, ty', hV, hb, _, hat⟩ := hs.at_place hw h0 hread hproj hsel hu
      rw [hV]
      exact range_below rfl hb hu hat fun q hq => (hin q hq).1
    | some c =>
      rw [hproj] at hpar hin
      obtain ⟨d, hf, hm, rfl⟩ := projection_formal hproj
      change contentIn (evalAll σ v s) d.capture = some parent at hpar
      show RangeSource.contents _ _ (contentIn (evalAll σ v s) d.capture) _ _ = _
      rw [hpar]
      by_cases hp0 : tg.path = []
      · rw [hp0] at hread
        exact range_whole hs.version hs.type hf hm (h0.kept.formal? _).symm hread rfl hpar
          fun q hq => (hin q hq).2.2 _
      · obtain ⟨_, _, V, _, _, _, hV, _⟩ := versionOf_projected hs.version hf hm hs.type
        rw [hV]
        apply contents_of
        intro i q hq
        rcases (hin q (List.mem_of_getElem? hq)).2.1 with h | h
        · exact absurd h hp0
        · cases h

/-- **One leg.** The facts a leg adds are of the type of a value with a
content, and the value it gives a read holds what the reference selects in the
store the read asks for, at the read's type. A read of a range's length alone
takes the capture itself. -/
theorem mapLeg_value (hl : StateLaws σ) {t s : State σ} (hw : s.WellFormed = true) {v : SValuation}
    {entry S : Store} {f : RelFrame σ.toRelSetting} {m : ReadMap} {x ref : String} {tg : RefTarget}
    {target : σ.Ty} {atEntry activation : Bool} {ver name : String} {h : Held} {W : Owned} {P : Owned → Prop}
    (hk : ReadName t (legKey t activation name ver tg.path) ver tg.path)
    (hg : Grow (t.mapLeg m x ref tg target atEntry activation ver name).1 s)
    (hown : ∀ i ∈ (t.mapLeg m x ref tg target atEntry activation ver name).2.1.inputs,
      v.own i.name = i.content σ f)
    (hinput : ∀ n, (⟨n, x, atEntry⟩ : ReadInput).content σ f = some (.owned W))
    (hs : LegSource t s v entry S m x ref tg target atEntry activation ver h W P) :
    (∀ fact ∈ (t.mapLeg m x ref tg target atEntry activation ver name).1.facts,
      fact ∈ t.facts ∨ TypeFactOf s v fact) ∧
    ∀ y, (t.mapLeg m x ref tg target atEntry activation ver name).2.2 = some y →
      (tg.capture ≠ .plain ∧ ∃ us ∈ m.requested x atEntry, ∀ u ∈ us, ∃ b, u.term = .measure (.deref b) "len") ∨
        ∃ W', (W' = W ∨ P W') ∧
          Holds1 s v y W' (if tg.capture != .plain then σ.projectionTy target else target) := by
  have h0 : Grow t s := (mapLeg_grow hk.free).1.trans hg
  have hprojt : t.projectionOf tg.root = s.projectionOf tg.root := (h0.kept.projectionOf _).symm
  have hformt : t.formal? tg.root = s.formal? tg.root := (h0.kept.formal? _).symm
  unfold legKey at hk
  unfold State.mapLeg at hg hown ⊢
  dsimp only at hg hown ⊢
  generalize (if activation = true then t.readKey ver tg.path else t.unused name) = key at hk hg hown ⊢
  have plain : ∀ q, h = .ref q → tg.capture = .plain := by
    rintro q rfl
    exact hs.source.1
  split at hg
  · next c1 =>
    rw [ite_eq_left c1]
    exact ⟨fun _ hf => Or.inl hf, fun _ h => nomatch h⟩
  next c1 =>
  rw [ite_eq_right c1] at hown ⊢
  have hver : t.has ver = true := by
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_false] at c1
    exact has_of_isVer c1.2
  split at hg
  · next c2 =>
    rw [ite_eq_left c2]
    refine ⟨fun _ hf => Or.inl hf, fun y _ => Or.inl ?_⟩
    rw [Bool.and_eq_true] at c2
    refine ⟨by simpa using c2.1, ?_⟩
    have h2 := c2.2
    cases hus : m.requested x atEntry with
    | none => rw [hus] at h2; cases h2
    | some us =>
    rw [hus] at h2
    have hall : us.all _ = true := h2
    refine ⟨us, rfl, fun u hu => ?_⟩
    have h1 := List.all_eq_true.1 hall u hu
    split at h1
    · next b hb => exact ⟨b, hb⟩
    · cases h1
  next c2 =>
  rw [ite_eq_right c2] at hown ⊢
  split at hg
  · next c3 =>
    rw [ite_eq_left c3] at hown ⊢
    refine ⟨fun _ hf => Or.inl (by rwa [addNode_facts] at hf), fun y hy => Or.inr ⟨W, Or.inl rfl, ?_⟩⟩
    cases hy
    have hmem := addNode_mem (unused_apart t _ []).2.1 hg
    refine holds1_of_node hw hmem rfl ((hown _ List.mem_cons_self).trans (hinput _)) ?_
    show inTypeRange σ (.owned W) (if _ then _ else _) = true
    split
    · next hc =>
      have hel : (σ.element target).isSome = true := by
        have hsrc := hs.source
        cases h with
        | owned _ => exact hsrc.elim
        | ref q => rw [hsrc.1] at hc; exact absurd hc (by decide)
        | range _ _ => exact hsrc.2.2.1
      exact inRange_projection hl hel _
    · next hc =>
      have hsrc := hs.source
      cases h with
      | owned _ => exact hsrc.elim
      | ref q => exact inRange_of_typed (hs.typed q rfl)
      | range _ _ => exact absurd (by simpa using hc) hsrc.1
  next c3 =>
  rw [ite_eq_right c3] at hown ⊢
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_false] at c3
  obtain ⟨hknown, htyck⟩ := c3
  split at hg
  · next c4 =>
    rw [ite_eq_left c4] at hown ⊢
    refine ⟨fun _ hf => Or.inl (by rwa [addNode_facts] at hf), fun y hy => Or.inr ?_⟩
    cases hy
    have hcap : tg.capture ≠ .plain := by simpa using c4
    obtain ⟨W', hW', hc⟩ := hs.projected hw h0 hcap hknown
    refine ⟨W', hW', ?_⟩
    have hmem := addNode_mem (unused_apart t _ []).2.1 hg
    have hel : (σ.element target).isSome = true := by
      have hsrc := hs.source
      cases h with
      | owned _ => exact hsrc.elim
      | ref q => exact absurd hsrc.1 hcap
      | range _ _ => exact hsrc.2.2.1
    have hr : inTypeRange σ (.owned W') (if (tg.capture != .plain) = true then σ.projectionTy target else target)
        = true := by
      rw [ite_eq_left c4]
      exact inRange_projection hl hel _
    refine holds1_of_node hw hmem rfl ?_ hr
    show Option.map Held.owned (RangeSource.contents ⟨tg.root, t.canon ref, t.projectionOf tg.root⟩ (v.place tg.root)
      ((t.projectionOf tg.root).bind (contentIn (evalAll σ v s))) (contentIn (evalAll σ v s) (t.canon ref))
      (contentValue (evalAll σ v s) ver)) = _
    rw [hprojt, hs.capture, hc]
    rfl
  next c4 =>
  rw [ite_eq_right c4] at hown ⊢
  have hcap : tg.capture = .plain := by simpa using c4
  have hty : (if (tg.capture != .plain) = true then σ.projectionTy target else target) = target := ite_eq_right c4
  rw [hty] at hg hown ⊢
  have hsrc := hs.source
  cases h with
  | owned _ => exact hsrc.elim
  | range _ _ => exact absurd hcap hsrc.1
  | ref q =>
  obtain ⟨_, ⟨ty', hpt, hsame⟩, parent, hpar, hsel⟩ := hsrc
  have hu : ownedAt S q = some W := hs.content
  have hrange : inTypeRange σ (.owned W) target = true := inRange_of_typed (hs.typed q rfl)
  have hcan : ∀ y ∈ tg.path.subscripts, t.canon y = y ∧ t.node? y = s.node? y :=
    fun y hy => ⟨h0.canon_self hw (hs.reads y hy), (h0.node? hw (hs.reads y hy)).symm⟩
  have ht' : ty' = target := (hl.same_ty _ _ hsame).symm
  subst ht'
  have hread : (hs.whole = true ∨ t.versionRead tg.root tg.path = true) ∨
      activation = true ∧ tg.path = [] ∧ hs.whole = false ∧ t.versionRead tg.root tg.path = false := by
    cases hwh : hs.whole with
    | true => exact Or.inl (Or.inl rfl)
    | false =>
      cases hr : t.versionRead tg.root tg.path with
      | true => exact Or.inl (Or.inr rfl)
      | false =>
        rcases known_cases hknown with ⟨h1, h2, h3, h4⟩ | h1 | ⟨h1, h2⟩
        · rw [hs.entered h1 h2 h3 h4] at hwh; cases hwh
        · rw [hr] at h1; cases h1
        · exact Or.inr ⟨h1, h2, rfl, rfl⟩
  split at hg
  · next base hbase =>
    simp only [hbase] at hown ⊢
    refine ⟨fun _ hf => Or.inl (by rwa [addNode_facts] at hf), fun y hy => Or.inr ⟨W, Or.inl rfl, ?_⟩⟩
    cases hy
    have hmem := addNode_mem (unused_apart t _ []).2.1 hg
    rw [hprojt] at hbase
    rw [hbase] at hpar
    change contentIn (evalAll σ v s) base = some parent at hpar
    obtain ⟨d, hf, hm, rfl⟩ := projection_formal hbase
    obtain ⟨hhb, hrt⟩ := hs.base _ hbase
    have hread' : hs.whole = true ∨ t.versionRead tg.root tg.path = true := by
      rcases hread with h | ⟨_, h, _⟩
      · exact h
      · rw [h] at hsel
        obtain ⟨es, _, _, hh, _⟩ := versionOf_projected hs.version hf hm hs.type
        rw [hh] at hpar
        cases hpar
        exact nomatch hsel
    obtain ⟨V, r, hV, haddr, hat⟩ := version_slot (ref := d.capture) (base := some hs.p) hw hs.version hs.type hf hm
      hformt hread' hcan hpar hrt hsel hu
    refine holds1_of_node hw hmem rfl ?_ hrange
    have hsrc : t.rangeSource tg.root d.capture = ⟨tg.root, d.capture, some d.capture⟩ := by
      unfold State.rangeSource
      rw [h0.canon_self hw hhb, hprojt, hbase]
    rw [hsrc]
    simp only [nodeContent, hV, hs.place, Option.bind_eq_bind, Option.bind_some, hpar, haddr, hat, Option.map_some]
  next hbase =>
  have hbase' : s.projectionOf tg.root = none := by
    cases hb : s.projectionOf tg.root with
    | none => rfl
    | some c => exact absurd (hprojt.trans hb) (hbase c)
  have hbt : t.projectionOf tg.root = none := hprojt.trans hbase'
  simp only [hbt] at hown ⊢
  rw [hbase'] at hpar
  have hpe : parent = .ref hs.p := (Option.some.inj hpar).symm
  subst hpe
  split at hg
  · next c5 =>
    rw [ite_eq_left c5] at hown ⊢
    refine ⟨fun _ hf => Or.inl (by rwa [addNode_facts] at hf), fun y hy => Or.inr ?_⟩
    cases hy
    have hmem := addNode_mem (unused_apart t _ []).2.1 hg
    rcases hread with hread | ⟨h1, h2, h3, h4⟩
    · obtain ⟨V, r, ty1, hV, _, hwalk, hat⟩ := hs.at_place hw h0 hread hbase' hsel hu
      exact ⟨W, Or.inl rfl, holds1_of_node hw hmem rfl (readContent_of hV hs.type hwalk hat) hrange⟩
    · obtain ⟨W', hP, hc, _⟩ := hs.own h1 h2 h3 h4 hknown
      exact ⟨W', Or.inr hP, holds1_of_node hw hmem rfl (hc hcap).1 (hc hcap).2⟩
  next c5 =>
  rw [ite_eq_right c5] at hown ⊢
  have hread' : hs.whole = true ∨ t.versionRead tg.root tg.path = true := by
    simp only [Bool.and_eq_true, not_and, Bool.not_eq_true', Bool.not_eq_false] at c5
    cases hf : t.formal? tg.root with
    | none => exact Or.inr (versionRead_none _ hf)
    | some d => exact Or.inr (c5 (by rw [hf]; rfl))
  obtain ⟨V, r, ty1, hV, _, hwalk, hat⟩ := hs.at_place hw h0 hread' hbase' hsel hu
  obtain ⟨h1, h2⟩ := readVer_value hl hw hg hk hver hs.reads (ty := ty') (by
    rw [hs.type]
    exact hpt) (readContent_of hV hs.type hwalk hat) hrange
  refine ⟨h2, fun y hy => Or.inr ⟨W, Or.inl rfl, ?_⟩⟩
  cases hy
  exact h1

end StateProof
end Kernel
