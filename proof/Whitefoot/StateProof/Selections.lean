import Whitefoot.StateProof.Basics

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
  rw [observePath]
  rfl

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
  simp only [h]
  rfl

theorem observe_elements_none (i : String → Option Int) (base : Path) (ty : σ.Ty) :
    observePath σ i [] base ty none true = [{ path := base, typed := false }] := by
  rw [observePath]
  cases σ.element ty <;> rfl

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
          obtain ⟨V1, hV1, hwV, huV⟩ := ih (base ++ [k]) el w1 (V.at? [k]) q1 ty' u heq ht hw1 hu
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
              obtain ⟨V1, hV1, hwV, huV⟩ := ih (base ++ [k]) el w1 (V.at? [k]) q1 ty' u htail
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
              obtain ⟨V1, hV1, hwV, huV⟩ := ih (base ++ σ.toRelSetting.slotPath ty k) el w1 _ q1 ty' u htail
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

end StateProof
end Kernel
