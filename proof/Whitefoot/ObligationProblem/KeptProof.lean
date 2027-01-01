module

public import Whitefoot.ObligationProblem.Interp
public import Whitefoot.ObligationProblem.HeaderProof

/-!
# What a call's version keeps

`leadPath` is the part a symbolic path leads to in a content, with a field's
part the same in every content. A path finds in a later content what it finds in
an earlier one where the words and the parts it is found by are the same
(`Aligned`): a change at or below a place that `leadsPast` passes, or of the
length of a container (`lenPast`), leaves that so (`aligned_set`,
`overlay_aligned`). The changed parts lie below the place they are named by
(`Lies`, `WordBelow`). A part below the one such a path leads to is a changed
place of the path's own steps (`aligned_hit`), so replacing it leaves a value's
integers along every path that does not take them (`hit_leaf`).
-/

@[expose] public section


namespace Kernel.ObligationProblem

open Der (PathVal isPrefix)
open StateProof

variable {σ : StateSetting} {L : Labels}

theorem mapM_mem {α β : Type} {g : α → Option β} : ∀ {xs : List α} {ys : List β}, xs.mapM g = some ys →
    ∀ y ∈ ys, ∃ x ∈ xs, g x = some y
  | [], ys, h, y, hy => by
    cases h
    cases hy
  | x :: xs, ys, h, y, hy => by
    rw [List.mapM_cons] at h
    obtain ⟨y0, h0, h⟩ := rel_bind_some h
    obtain ⟨zs, hzs, h⟩ := rel_bind_some h
    cases h
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨x, List.mem_cons_self, h0⟩
    · obtain ⟨x', h1, h2⟩ := mapM_mem hzs y hy
      exact ⟨x', List.mem_cons_of_mem _ h1, h2⟩

theorem fieldsAt_cons {ty el : σ.Ty} {f : String} {fs : List String} {t : Path}
    (h : fieldsAt σ ty (f :: fs) = some (t, el)) :
    ∃ i el1 t', σ.field ty f = some (i, el1) ∧ fieldsAt σ el1 fs = some (t', el) ∧ t = i :: t' := by
  unfold fieldsAt at h
  cases hf : σ.field ty f with
  | none => rw [hf] at h; cases h
  | some e =>
    rw [hf] at h
    obtain ⟨⟨t', el'⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
    cases h2
    exact ⟨e.1, e.2, t', rfl, h1, rfl⟩

/-- The steps of a path start with its leading fields. -/
theorem steps_fields {F : SStep → ObservationStep} (hF : ∀ f, F (.field f) = .field f) : ∀ path : SPath,
    ∃ m, path.map F = (fieldSteps path).map ObservationStep.field ++ m
  | [] => ⟨[], rfl⟩
  | .index x :: rest => ⟨(SStep.index x :: rest).map F, rfl⟩
  | .payload u f :: rest => ⟨(SStep.payload u f :: rest).map F, rfl⟩
  | .field f :: rest => by
    obtain ⟨m, h⟩ := steps_fields hF rest
    refine ⟨m, ?_⟩
    rw [List.map_cons, hF, h]
    rfl

theorem steps_append {F : SStep → ObservationStep} (hF : ∀ f, F (.field f) = .field f) (path : SPath)
    (rest : ObservationPath) : ∃ m, path.map F ++ rest = (fieldSteps path).map ObservationStep.field ++ m := by
  obtain ⟨m, h⟩ := steps_fields hF path
  exact ⟨m ++ rest, by rw [h, List.append_assoc]⟩

theorem region_fields (eval : Term → Option Int) (row : RowRegion) :
    ∃ m, row.region eval = (fieldSteps (rowSteps row)).map ObservationStep.field ++ m := by
  obtain ⟨path, sel, suffix⟩ := row
  unfold RowRegion.region rowSteps
  dsimp only
  cases sel with
  | whole =>
    dsimp only
    rw [List.append_nil, ← List.map_append]
    refine steps_fields ?_ _
    intro _
    rfl
  | _ =>
    dsimp only
    rw [List.append_assoc]
    refine steps_append ?_ _ _
    intro _
    rfl

/-- Each terminal part of an observation lies at or below the fields the
observation starts with. -/
theorem observe_fields (idx : String → Option Int) (m : ObservationPath) :
    ∀ (fs : List String) (base : Path) (ty el : σ.Ty) (t : Path) (w : Option Owned),
      fieldsAt σ ty fs = some (t, el) →
      ∀ x ∈ observePath σ idx (fs.map ObservationStep.field ++ m) base ty w false, x.support = false →
        (base ++ t) <+: x.path
  | [], base, ty, _, _, w, h, x, hx, _ => by
    cases h
    rw [List.append_nil]
    exact Writes.observe_prefix idx m base ty w x hx
  | f :: fs, base, ty, el, _, w, h, x, hx, hs => by
    obtain ⟨i, el1, t', h1, h2, rfl⟩ := fieldsAt_cons h
    rw [List.map_cons, List.cons_append, observe_field idx f _ base ty el1 i w h1] at hx
    split at hx
    · have h3 := observe_fields idx m fs (base ++ [i]) el1 el t' _ h2 x hx hs
      rw [List.append_assoc] at h3
      exact h3
    · rw [List.mem_singleton.1 hx] at hs
      cases hs

/-! ## Where a path leads -/

/-- The step of an observation a step of a path makes, a subscript having the
integer `val` gives. -/
def obsStep (val : String → Int) : SStep → ObservationStep
  | .field f => .field f
  | .payload u f => .payload u f
  | .index x => .index (val x)

/-- The part a step leads to in a content: a field's in any. -/
def stepPart (σ : StateSetting) (val : String → Int) (w : Option Owned) (ty : σ.Ty) : SStep → Option (Path × σ.Ty)
  | .field f => (σ.field ty f).map fun e => ([e.1], e.2)
  | .payload u f => w.bind fun w => (ObservationStep.payload u f).part σ w ty
  | .index x => w.bind fun w => (ObservationStep.index (val x)).part σ w ty

/-- The part a path leads to in a content, and its type. -/
def leadPath (σ : StateSetting) (val : String → Int) : Option Owned → σ.Ty → SPath → Option (Path × σ.Ty)
  | _, ty, [] => some ([], ty)
  | w, ty, s :: rest => (stepPart σ val w ty s).bind fun e =>
      (leadPath σ val (w.bind fun x => x.at? e.1) e.2 rest).map fun r => (e.1 ++ r.1, r.2)

variable {val : String → Int}

theorem stepPart_some {w : Owned} {ty : σ.Ty} (s : SStep) :
    stepPart σ val (some w) ty s = (obsStep val s).part σ w ty := by
  cases s <;> rfl

theorem lead_cons (w : Option Owned) (ty : σ.Ty) (s : SStep) (rest : SPath) :
    leadPath σ val w ty (s :: rest) = (stepPart σ val w ty s).bind fun e =>
      (leadPath σ val (w.bind fun x => x.at? e.1) e.2 rest).map fun r => (e.1 ++ r.1, r.2) := rfl

theorem lead_some {w : Option Owned} {ty el : σ.Ty} {s : SStep} {rest : SPath} {t : Path}
    (h : leadPath σ val w ty (s :: rest) = some (t, el)) :
    ∃ t1 el1 t2, stepPart σ val w ty s = some (t1, el1) ∧
      leadPath σ val (w.bind fun x => x.at? t1) el1 rest = some (t2, el) ∧ t = t1 ++ t2 := by
  rw [lead_cons] at h
  obtain ⟨e, h1, h2⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨r, h3, h4⟩ := Option.map_eq_some_iff.1 h2
  cases h4
  exact ⟨e.1, e.2, r.1, h1, h3, rfl⟩

/-- A path of fields leads to one part in every content. -/
theorem lead_static : ∀ {path : SPath}, path.all isField = true → ∀ (w w' : Option Owned) (ty : σ.Ty),
    leadPath σ val w ty path = leadPath σ val w' ty path
  | [], _, _, _, _ => rfl
  | .field f :: rest, h, w, w', ty => by
    have h' : rest.all isField = true := by simpa [isField] using h
    rw [lead_cons, lead_cons]
    show ((σ.field ty f).map _).bind _ = ((σ.field ty f).map _).bind _
    cases σ.field ty f with
    | none => rfl
    | some e => exact congrArg (Option.map _) (lead_static h' _ _ e.2)
  | .payload _ _ :: _, h, _, _, _ => Bool.noConfusion (show false = true from h)
  | .index _ :: _, h, _, _, _ => Bool.noConfusion (show false = true from h)

theorem map_fields : ∀ fs : List String, (fs.map SStep.field).all isField = true
  | [] => rfl
  | _ :: fs => map_fields fs

theorem lead_fields : ∀ (fs : List String) (w : Option Owned) (ty : σ.Ty),
    leadPath σ val w ty (fs.map .field) = fieldsAt σ ty fs
  | [], _, _ => rfl
  | f :: fs, w, ty => by
    show leadPath σ val w ty (.field f :: fs.map .field) = _
    rw [lead_cons]
    unfold fieldsAt
    show ((σ.field ty f).map fun e => ([e.1], e.2)).bind _ = _
    cases σ.field ty f with
    | none => rfl
    | some e => exact congrArg (Option.map _) (lead_fields fs _ e.2)

/-- An effect path uses the position arguments captured at call entry. -/
def effectStep (idx : String → Option Int) : SStep → ObservationStep
  | .field f => .field f
  | .payload u f => .payload u f
  | .index x => ((idx x).map ObservationStep.index).getD .missing

/-- Every non-support observation of a whole write follows the entire
typed path, including the steps after any number of subscripts. -/
theorem effect_lead {idx : String → Option Int} (hi : ∀ x z, idx x = some z → val x = z)
    {pt : ObservedPart} (hs : pt.support = false) :
    ∀ (S : SPath) (base : Path) (ty : σ.Ty) (w : Option Owned),
      pt ∈ observePath σ idx (S.map (effectStep idx)) base ty w false →
      ∃ t el, leadPath σ val w ty S = some (t, el) ∧ pt.path = base ++ t
  | [], base, ty, w, hp => by
    simp only [List.map_nil, observePath, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hp
    subst pt
    exact ⟨[], ty, rfl, (List.append_nil _).symm⟩
  | s :: S, base, ty, w, hp => by
    have absent : ∀ y : ObservedPart, y.support = true → pt ≠ y := by
      intro y hy h
      rw [h, hy] at hs
      cases hs
    have go (q : Path) (el : σ.Ty) (h : stepPart σ val w ty s = some (q, el))
        (hp' : pt ∈ observePath σ idx (S.map (effectStep idx)) (base ++ q) el (w.bind fun a => a.at? q) false) :
        ∃ t result, leadPath σ val w ty (s :: S) = some (t, result) ∧ pt.path = base ++ t := by
      obtain ⟨t, result, hl, he⟩ := effect_lead hi hs S _ _ _ hp'
      refine ⟨q ++ t, result, ?_, he.trans (List.append_assoc ..)⟩
      rw [lead_cons, h, Option.bind_some]
      simp only [hl, Option.map_some]
    rw [List.map_cons] at hp
    cases s with
    | field f =>
      cases hf : σ.field ty f with
      | none =>
        simp only [effectStep, observePath, hf, List.mem_singleton] at hp
        exact absurd hp (absent _ rfl)
      | some e =>
        obtain ⟨i, el⟩ := e
        rw [effectStep, observe_field idx f _ base ty el i w hf] at hp
        split at hp
        · exact go [i] el (by simp [stepPart, hf]) hp
        · exact absurd (List.mem_singleton.1 hp) (absent _ rfl)
    | payload u f =>
      cases hv : σ.variants ty with
      | none =>
        simp only [effectStep, observePath, hv, List.mem_singleton] at hp
        exact absurd hp (absent _ rfl)
      | some vs =>
        cases hf : σ.payloadField ty u f with
        | none =>
          simp only [effectStep, observePath, hv, hf, List.mem_singleton] at hp
          exact absurd hp (absent _ rfl)
        | some e =>
          obtain ⟨i, el⟩ := e
          rw [effectStep, observe_payload idx u f _ base ty el i vs w hv hf] at hp
          rcases List.mem_cons.1 hp with hp | hp
          · exact absurd hp (absent _ rfl)
          split at hp
          · next ok =>
            apply go [i] el _ hp
            cases w with
            | none => cases ok
            | some a =>
              simp only [Option.bind_some] at ok
              simp only [stepPart, Option.bind_some, ObservationStep.part, hv, hf, ok, ↓reduceIte]
          · cases hp
    | index x =>
      rw [effectStep] at hp
      cases hz : idx x with
      | none =>
        simp only [hz, Option.map_none, Option.getD_none, observe_missing, List.mem_singleton] at hp
        exact absurd hp (absent _ rfl)
      | some z =>
        simp only [hz, Option.map_some, Option.getD_some] at hp
        cases w with
        | none =>
          rw [observe_index_none] at hp
          exact absurd (List.mem_singleton.1 hp) (absent _ rfl)
        | some a =>
          cases he : σ.element ty with
          | none =>
            simp only [observePath, he, List.mem_singleton] at hp
            exact absurd hp (absent _ rfl)
          | some el =>
            rw [observe_index idx z _ base ty el a he] at hp
            rcases List.mem_append.1 hp with hp | hp
            · obtain ⟨_, _, h⟩ := List.mem_map.1 hp
              exact absurd h.symm (absent _ rfl)
            split at hp
            · next k hk =>
              rcases List.mem_cons.1 hp with hp | hp
              · exact absurd hp (absent _ rfl)
              exact go (σ.toRelSetting.slotPath ty k) el
                (by simp [stepPart, ObservationStep.part, hi x z hz, he, hk]) hp
            · exact absurd (List.mem_singleton.1 hp) (absent _ rfl)

/-- Each terminal observation below a row argument belongs to the slot
selected by that argument, below the fields following the subscript. -/
theorem indexed_part {idx : String → Option Int} (hi : ∀ x z, idx x = some z → val x = z)
    {x : String} {rest suffix : SPath} {sel : SRowSelection} {ty el result : σ.Ty} {a : Owned}
    {t : Path} (he : σ.element ty = some el)
    (hf : fieldsAt σ el (fieldSteps (rowSteps ⟨rest, sel, suffix⟩)) = some (t, result))
    {pt : ObservedPart}
    (hp : pt ∈ (⟨.index x :: rest, sel, suffix⟩ : RowRegion).parts σ idx ty (some a) false)
    (hs : pt.support = false) :
    ∃ q, leadPath σ val (some a) ty (.index x :: (fieldSteps (rowSteps ⟨rest, sel, suffix⟩)).map .field) =
      some (q, result) ∧ q <+: pt.path := by
  let ev := fun t : Term => match t with | .name y => idx y | _ => none
  let tail := (⟨rest, sel, suffix⟩ : RowRegion).region ev
  change pt ∈ observePath σ idx (((idx x).map ObservationStep.index).getD .missing :: tail) [] ty (some a) false at hp
  have habs : ∀ y : ObservedPart, y.support = true → pt ≠ y := by
    intro y hy h
    rw [h, hy] at hs
    cases hs
  cases hz : idx x with
  | none =>
    rw [hz] at hp
    change pt ∈ observePath σ idx (.missing :: tail) [] ty (some a) false at hp
    rw [observe_missing] at hp
    exact absurd (List.mem_singleton.1 hp) (habs _ rfl)
  | some z =>
    rw [hz] at hp
    change pt ∈ observePath σ idx (.index z :: tail) [] ty (some a) false at hp
    rw [observe_index idx z tail [] ty el a he] at hp
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨_, _, h⟩ := List.mem_map.1 hp
      exact absurd h.symm (habs _ rfl)
    split at hp
    · next k hk =>
      rcases List.mem_cons.1 hp with hp | hp
      · exact absurd hp (habs _ rfl)
      obtain ⟨m, hm⟩ := region_fields ev ⟨rest, sel, suffix⟩
      change tail = _ at hm
      rw [hm, List.nil_append] at hp
      refine ⟨σ.toRelSetting.slotPath ty k ++ t, ?_, observe_fields idx m _ _ el result t _ hf pt hp hs⟩
      have hstep : stepPart σ val (some a) ty (.index x) = some (σ.toRelSetting.slotPath ty k, el) := by
        rw [stepPart_some]
        simp only [obsStep, hi x z hz, ObservationStep.part, he, hk]
      rw [lead_cons, hstep, Option.bind_some]
      simp only [lead_fields, hf, Option.map_some]
    · exact absurd (List.mem_singleton.1 hp) (habs _ rfl)

theorem lead_append : ∀ (path S : SPath) (w : Option Owned) (ty : σ.Ty),
    leadPath σ val w ty (path ++ S) = (leadPath σ val w ty path).bind fun r =>
      (leadPath σ val (w.bind fun x => x.at? r.1) r.2 S).map fun x => (r.1 ++ x.1, x.2)
  | [], S, w, ty => by
    show leadPath σ val w ty S = (leadPath σ val (w.bind fun x => x.at? []) ty S).map _
    rw [Writes.bind_at_nil]
    cases leadPath σ val w ty S <;> rfl
  | s :: path, S, w, ty => by
    show leadPath σ val w ty (s :: (path ++ S)) = _
    rw [lead_cons, lead_cons]
    cases stepPart σ val w ty s with
    | none => rfl
    | some e =>
      obtain ⟨t, el⟩ := e
      simp only [Option.bind_some]
      rw [lead_append path S]
      cases leadPath σ val (w.bind fun x => x.at? t) el path with
      | none => rfl
      | some r =>
        obtain ⟨t', el'⟩ := r
        have h : ((w.bind fun x => x.at? t).bind fun x => x.at? t') = w.bind fun x => x.at? (t ++ t') := by
          cases w with
          | none => rfl
          | some w => exact (rel_at?_append w t t').symm
        simp only [Option.bind_some, Option.map_some, h, Option.map_map, Function.comp_def, List.append_assoc]

/-- The walk of a path leads where the path does. -/
theorem walk_lead {idx : String → Option Int} (hidx : ∀ x z, idx x = some z → val x = z) :
    ∀ (path : SPath) (w : Owned) (ty el : σ.Ty) (t : Path),
      walkPath σ idx w ty path = some (t, el) → leadPath σ val (some w) ty path = some (t, el)
  | [], _, _, _, _, h => h
  | s :: rest, w, ty, el, t, hw => by
    have go : ∀ (t1 : Path) (el1 : σ.Ty) (b : Bool), (obsStep val s).part σ w ty = some (t1, el1) →
        (match w.at? t1 with
          | some w' => (walkPath σ idx w' el1 rest).map fun (p, t) => (t1 ++ p, t)
          | none => if rest.isEmpty && b then some (t1, el1) else none) = some (t, el) →
        leadPath σ val (some w) ty (s :: rest) = some (t, el) := by
      intro t1 el1 b h1 h2
      rw [lead_cons, stepPart_some, h1]
      show (leadPath σ val (w.at? t1) el1 rest).map _ = _
      cases ha : w.at? t1 with
      | none =>
        rw [ha] at h2
        dsimp only at h2
        split at h2
        · next hc =>
          rw [Bool.and_eq_true] at hc
          rw [List.isEmpty_iff.1 hc.1]
          cases h2
          show some (t ++ [], el) = _
          rw [List.append_nil]
        · cases h2
      | some w' =>
        rw [ha] at h2
        dsimp only at h2
        obtain ⟨⟨r, el2⟩, h3, h4⟩ := Option.map_eq_some_iff.1 h2
        cases h4
        rw [walk_lead hidx rest w' el1 _ r h3]
        rfl
    cases s with
    | field f =>
      simp only [walkPath] at hw
      cases hf : σ.field ty f with
      | none => rw [hf] at hw; cases hw
      | some e =>
        obtain ⟨i, el1⟩ := e
        rw [hf] at hw
        exact go [i] el1 _ (by simp only [obsStep, ObservationStep.part, hf, Option.map_some]) hw
    | payload u f =>
      simp only [walkPath] at hw
      cases hv : σ.variants ty with
      | none => rw [hv] at hw; cases hw
      | some vs =>
        cases hf : σ.payloadField ty u f with
        | none => rw [hv, hf] at hw; cases hw
        | some e =>
          obtain ⟨i, el1⟩ := e
          rw [hv, hf] at hw
          dsimp only at hw
          split at hw
          · next ht =>
            exact go [i] el1 _ (by simp only [obsStep, ObservationStep.part, hv, hf, ht, ↓reduceIte]) hw
          · cases hw
    | index x =>
      simp only [walkPath] at hw
      cases he : σ.element ty with
      | none => rw [he] at hw; cases hw
      | some el1 =>
        cases hz : idx x with
        | none => rw [he, hz] at hw; cases hw
        | some z =>
          rw [he, hz] at hw
          dsimp only at hw
          cases hk : σ.slot ty w z with
          | none => rw [hk] at hw; cases hw
          | some k =>
            rw [hk] at hw
            exact go _ el1 _ (by simp only [obsStep, hidx x z hz, ObservationStep.part, he, hk]) hw

/-! ## The parts at and below a place -/

/-- The parts a step may lead to in some content. -/
def StepLies (σ : StateSetting) (ty : σ.Ty) : SStep → Path → σ.Ty → Prop
  | .field f, t, el => ∃ i, σ.field ty f = some (i, el) ∧ t = [i]
  | .payload u f, t, el => ∃ i, σ.payloadField ty u f = some (i, el) ∧ t = [i]
  | .index _, t, el => σ.wildElement ty = some el ∧ ∃ k, t = σ.slotsPath ty ++ [k]

/-- Whether a part is at or below one a place may lead to in some content, a
last subscript standing for the whole slot sequence too. -/
def Lies (σ : StateSetting) : σ.Ty → SPath → Path → Prop
  | _, [], _ => True
  | ty, s :: S, p =>
    (∃ t el p', StepLies σ ty s t el ∧ p = t ++ p' ∧ Lies σ el S p') ∨
      (S = [] ∧ (∃ x, s = .index x) ∧ (σ.wildElement ty).isSome = true ∧ p = σ.slotsPath ty ∧ p ≠ [])

theorem stepLies_ne {ty el : σ.Ty} {s : SStep} {t : Path} (h : StepLies σ ty s t el) : t ≠ [] := by
  cases s with
  | field f =>
    obtain ⟨i, _, rfl⟩ := h
    exact List.cons_ne_nil _ _
  | payload u f =>
    obtain ⟨i, _, rfl⟩ := h
    exact List.cons_ne_nil _ _
  | index x =>
    obtain ⟨_, k, rfl⟩ := h
    simp

theorem stepPart_lies {w : Option Owned} {ty el : σ.Ty} {s : SStep} {t : Path}
    (h : stepPart σ val w ty s = some (t, el)) : StepLies σ ty s t el := by
  cases s with
  | field f =>
    obtain ⟨e, h1, h2⟩ := Option.map_eq_some_iff.1 (show (σ.field ty f).map _ = _ from h)
    cases h2
    exact ⟨e.1, h1, rfl⟩
  | payload u f =>
    obtain ⟨w, _, h⟩ := Option.bind_eq_some_iff.1 h
    simp only [ObservationStep.part] at h
    split at h
    · next vs i el' _ h2 =>
      split at h
      · cases h
        exact ⟨i, h2, rfl⟩
      · cases h
    · cases h
  | index x =>
    obtain ⟨w, _, h⟩ := Option.bind_eq_some_iff.1 h
    simp only [ObservationStep.part] at h
    split at h
    · next el' k h1 _ =>
      cases h
      exact ⟨StateSetting.wild_of_element h1, k, rfl⟩
    · cases h

theorem lead_ne {w : Option Owned} {ty el : σ.Ty} : ∀ {path : SPath} {t : Path}, path ≠ [] →
    leadPath σ val w ty path = some (t, el) → t ≠ []
  | [], _, h, _ => absurd rfl h
  | s :: path, t, _, h => by
    obtain ⟨t1, el1, t2, h1, _, rfl⟩ := lead_some h
    exact fun he => stepLies_ne (stepPart_lies h1) (List.append_eq_nil_iff.1 he).1

/-- What lies below the part a path leads to lies at or below the path. -/
theorem lead_lies : ∀ (path S : SPath) (w : Option Owned) (ty el : σ.Ty) (t r : Path),
    leadPath σ val w ty path = some (t, el) → Lies σ el S r → Lies σ ty (path ++ S) (t ++ r)
  | [], S, w, ty, el, t, r, h, hr => by
    cases h
    exact hr
  | s :: path, S, w, ty, el, t, r, h, hr => by
    obtain ⟨t1, el1, t2, h1, h2, rfl⟩ := lead_some h
    exact Or.inl ⟨t1, el1, t2 ++ r, stepPart_lies h1, List.append_assoc _ _ _, lead_lies path S _ el1 el t2 r h2 hr⟩

theorem lead_below {path : SPath} {w : Option Owned} {ty el : σ.Ty} {t : Path} (r : Path)
    (h : leadPath σ val w ty path = some (t, el)) : Lies σ ty path (t ++ r) := by
  have h1 := lead_lies path [] w ty el t r h trivial
  rwa [List.append_nil] at h1

theorem past_nil : ∀ {path : SPath}, leadsPast path [] = true → path.all isField = true
  | [], _ => rfl
  | _ :: _, h => h

theorem past_append : ∀ path S : SPath, leadsPast path (path ++ S) = true
  | [], S => by cases S <;> rfl
  | .field f :: path, S => by
    simp only [List.cons_append, leadsPast, beq_self_eq_true, ↓reduceIte]
    exact past_append path S
  | .payload u f :: path, S => by
    simp only [List.cons_append, leadsPast, beq_self_eq_true, ↓reduceIte]
    exact past_append path S
  | .index _ :: path, S => past_append path S

theorem field_part {o : Owned} {ty el : σ.Ty} {f : String} {i : Nat} (h : σ.field ty f = some (i, el)) :
    (ObservationStep.field f).part σ o ty = some ([i], el) := by
  simp only [ObservationStep.part, h, Option.map_some]

theorem payload_part {o : Owned} {ty el : σ.Ty} {u f g : String} {j : Nat} {r : Path × σ.Ty}
    (h : (ObservationStep.payload u f).part σ o ty = some r) (h2 : σ.payloadField ty u g = some (j, el)) :
    (ObservationStep.payload u g).part σ o ty = some ([j], el) := by
  simp only [ObservationStep.part] at h ⊢
  split at h
  · next vs i el' hv _ =>
    split at h
    · next hc => simp only [hv, h2, hc, ↓reduceIte]
    · cases h
  · cases h

/-! ### A path in two contents -/

/-- What tells where the elements of a container lie is the same in both: the
variant, the number of parts and the words a slot is found from. The lengths may
differ. -/
structure SameWindow (σ : StateSetting) (ty : σ.Ty) (a b : Owned) : Prop where
  tag : a.tag? = b.tag?
  count : a.partCount = b.partCount
  support : ∀ z, ∀ d ∈ σ.layoutSupport ty a (.slot z), a.at? d = b.at? d

theorem SameWindow.refl (ty : σ.Ty) (a : Owned) : SameWindow σ ty a a := ⟨rfl, rfl, fun _ _ _ => rfl⟩

/-- Whether a path is found in the content `b` by what it is found by in `a`.
An element the path takes may lie past the length of `b`. -/
def Aligned (σ : StateSetting) (val : String → Int) : SPath → Option Owned → Option Owned → σ.Ty → Prop
  | [], _, _, _ => True
  | .field f :: rest, a, b, ty => ∀ i el, σ.field ty f = some (i, el) →
      Aligned σ val rest (a.bind fun x => x.at? [i]) (b.bind fun x => x.at? [i]) el
  | .payload u f :: rest, a, b, ty =>
      stepPart σ val b ty (.payload u f) = stepPart σ val a ty (.payload u f) ∧
        ∀ t el, stepPart σ val a ty (.payload u f) = some (t, el) →
          Aligned σ val rest (a.bind fun x => x.at? t) (b.bind fun x => x.at? t) el
  | .index x :: rest, a, b, ty => ∀ a', a = some a' → ∃ b', b = some b' ∧ SameWindow σ ty a' b' ∧
      ∀ t el, stepPart σ val a ty (.index x) = some (t, el) → Aligned σ val rest (a'.at? t) (b'.at? t) el

theorem aligned_fields : ∀ {path : SPath}, path.all isField = true → ∀ (a b : Option Owned) (ty : σ.Ty),
    Aligned σ val path a b ty
  | [], _, _, _, _ => trivial
  | .field f :: rest, h, a, b, ty => fun _ el _ =>
    aligned_fields (path := rest) (by simpa [isField] using h) _ _ el
  | .payload _ _ :: _, h, _, _, _ => Bool.noConfusion (show false = true from h)
  | .index _ :: _, h, _, _, _ => Bool.noConfusion (show false = true from h)

theorem aligned_refl : ∀ (path : SPath) (a : Option Owned) (ty : σ.Ty), Aligned σ val path a a ty
  | [], _, _ => trivial
  | .field _ :: rest, _, _ => fun _ el _ => aligned_refl rest _ el
  | .payload _ _ :: rest, _, _ => ⟨rfl, fun _ el _ => aligned_refl rest _ el⟩
  | .index _ :: rest, _, ty => fun a' ha => ⟨a', ha, .refl ty a', fun _ el _ => aligned_refl rest _ el⟩

/-- A path that goes on by fields is found where its start is. -/
theorem aligned_append {S : SPath} (hS : S.all isField = true) : ∀ (path : SPath) (a b : Option Owned) (ty : σ.Ty),
    Aligned σ val path a b ty → Aligned σ val (path ++ S) a b ty
  | [], a, b, ty, _ => aligned_fields hS a b ty
  | .field _ :: rest, _, _, _, h => fun i el hf => aligned_append hS rest _ _ el (h i el hf)
  | .payload _ _ :: rest, _, _, _, h => ⟨h.1, fun t el ht => aligned_append hS rest _ _ el (h.2 t el ht)⟩
  | .index _ :: rest, _, _, _, h => fun a' ha => by
    obtain ⟨b', hb, hw, hr⟩ := h a' ha
    exact ⟨b', hb, hw, fun t el ht => aligned_append hS rest _ _ el (hr t el ht)⟩

/-- Below some fields a path is aligned where the rest of it is at their part. -/
theorem aligned_below : ∀ (fs : List String) (path : SPath) (a b : Option Owned) (ty : σ.Ty),
    Aligned σ val (fs.map SStep.field ++ path) a b ty ↔ ∀ t el, fieldsAt σ ty fs = some (t, el) →
      Aligned σ val path (a.bind fun x => x.at? t) (b.bind fun x => x.at? t) el
  | [], path, a, b, ty => by
    refine ⟨fun h t el ht => ?_, fun h => ?_⟩
    · cases ht
      rw [Writes.bind_at_nil, Writes.bind_at_nil]
      exact h
    · have h1 := h [] ty rfl
      rw [Writes.bind_at_nil, Writes.bind_at_nil] at h1
      exact h1
  | f :: fs, path, a, b, ty => by
    have two : ∀ (w : Option Owned) (i : Nat) (t : Path),
        ((w.bind fun x => x.at? [i]).bind fun x => x.at? t) = w.bind fun x => x.at? (i :: t) := by
      intro w i t
      cases w with
      | none => rfl
      | some w => exact (rel_at?_append w [i] t).symm
    refine ⟨fun h t el ht => ?_, fun h i el hf => (aligned_below fs path _ _ el).2 fun t el' ht => ?_⟩
    · obtain ⟨i, el1, t', h1, h2, rfl⟩ := fieldsAt_cons ht
      have h3 := (aligned_below fs path _ _ el1).1 (h i el1 h1) t' el h2
      rwa [two, two] at h3
    · rw [two, two]
      refine h (i :: t) el' ?_
      unfold fieldsAt
      rw [hf]
      show (fieldsAt σ el fs).map _ = _
      rw [ht]
      rfl

/-- The parts a change of which leaves a path found by what it was: beside the
path, below a part it takes, and in a container it takes an element of, a slot,
the slot sequence and the length. The path goes on by fields where what the part
it takes holds may be another. -/
def Spares (σ : StateSetting) : SPath → σ.Ty → Path → Prop
  | [], _, _ => True
  | .field f :: rest, ty, p => rest.all isField = true ∨
      ∃ g i el p', σ.field ty g = some (i, el) ∧ p = i :: p' ∧ (f = g → Spares σ rest el p')
  | .payload u f :: rest, ty, p =>
      ∃ g i el p', σ.payloadField ty u g = some (i, el) ∧ p = i :: p' ∧ (f = g → Spares σ rest el p')
  | .index _ :: rest, ty, p =>
      (∃ k el p', σ.wildElement ty = some el ∧ p = σ.slotsPath ty ++ k :: p' ∧ Spares σ rest el p') ∨
        (rest.all isField = true ∧ p ≠ [] ∧
          (((σ.wildElement ty).isSome = true ∧ p = σ.slotsPath ty) ∨ ∃ a, σ.measurePath ty a "len" = some p))

theorem spares_fields {ty : σ.Ty} {p : Path} : ∀ {path : SPath}, path.all isField = true → Spares σ path ty p
  | [], _ => trivial
  | .field _ :: _, h => .inl (by simpa [isField] using h)
  | .payload _ _ :: _, h => Bool.noConfusion (show false = true from h)
  | .index _ :: _, h => Bool.noConfusion (show false = true from h)

theorem spares_nil {ty : σ.Ty} : ∀ {path : SPath}, Spares σ path ty [] → path.all isField = true
  | [], _ => rfl
  | .field _ :: _, h => by
    rcases h with h | ⟨_, _, _, _, _, h, _⟩
    · simpa [isField] using h
    · cases h
  | .payload _ _ :: _, h => by
    obtain ⟨_, _, _, _, _, h, _⟩ := h
    cases h
  | .index _ :: _, h => by
    rcases h with ⟨_, _, _, _, h, _⟩ | ⟨_, h, _⟩
    · simp at h
    · exact absurd rfl h

/-- A part at or below a place that `leadsPast` passes is one of them. -/
theorem spares_lies : ∀ (path S : SPath) (ty : σ.Ty) (p : Path), leadsPast path S = true → Lies σ ty S p →
    Spares σ path ty p
  | [], _, _, _, _, _ => trivial
  | _ :: _, [], _, _, h, _ => spares_fields (past_nil h)
  | .field f :: path, .field g :: S, ty, p, h, hl => by
    rcases hl with ⟨t, el, p', ⟨i, hg, rfl⟩, rfl, hl⟩ | ⟨_, ⟨x, hx⟩, _⟩
    · refine .inr ⟨g, i, el, p', hg, rfl, fun he => spares_lies path S el p' ?_ hl⟩
      simpa [leadsPast, he] using h
    · cases hx
  | .payload u f :: path, .payload u' g :: S, ty, p, h, hl => by
    by_cases hu : u = u'
    · subst hu
      rcases hl with ⟨t, el, p', ⟨i, hg, rfl⟩, rfl, hl⟩ | ⟨_, ⟨x, hx⟩, _⟩
      · refine ⟨g, i, el, p', hg, rfl, fun he => spares_lies path S el p' ?_ hl⟩
        simpa [leadsPast, he] using h
      · cases hx
    · simp [leadsPast, hu] at h
  | .index _ :: path, .index _ :: S, ty, p, h, hl => by
    have h : leadsPast path S = true := h
    rcases hl with ⟨t, el, p', ⟨he, k, rfl⟩, rfl, hl⟩ | ⟨rfl, _, he, hp, hne⟩
    · exact .inl ⟨k, el, p', he, by simp, spares_lies path S el p' h hl⟩
    · exact .inr ⟨past_nil h, hne, .inl ⟨he, hp⟩⟩
  | .field _ :: _, .payload _ _ :: _, _, _, h, _ => Bool.noConfusion (show false = true from h)
  | .field _ :: _, .index _ :: _, _, _, h, _ => Bool.noConfusion (show false = true from h)
  | .payload _ _ :: _, .field _ :: _, _, _, h, _ => Bool.noConfusion (show false = true from h)
  | .payload _ _ :: _, .index _ :: _, _, _, h, _ => Bool.noConfusion (show false = true from h)
  | .index _ :: _, .field _ :: _, _, _, h, _ => Bool.noConfusion (show false = true from h)
  | .index _ :: _, .payload _ _ :: _, _, _, h, _ => Bool.noConfusion (show false = true from h)

/-- The word of the length of a container a place leads to, and the slot
sequence beside it. -/
def WordBelow (σ : StateSetting) : σ.Ty → SPath → Path → Prop
  | ty, [], p => p ≠ [] ∧
      (((σ.wildElement ty).isSome = true ∧ p = σ.slotsPath ty) ∨ ∃ a, σ.measurePath ty a "len" = some p)
  | ty, s :: S, p => ∃ t el p', StepLies σ ty s t el ∧ p = t ++ p' ∧ WordBelow σ el S p'

theorem spares_word : ∀ (path S : SPath) (ty : σ.Ty) (p : Path), lenPast path S = true → WordBelow σ ty S p →
    Spares σ path ty p
  | [], _, _, _, _, _ => trivial
  | .index _ :: _, [], _, _, h, hw => .inr ⟨h, hw.1, hw.2⟩
  | .field _ :: _, [], _, _, h, _ => spares_fields h
  | .payload _ _ :: _, [], _, _, h, _ => spares_fields h
  | .field f :: path, .field g :: S, ty, p, h, hw => by
    obtain ⟨t, el, p', ⟨i, hg, rfl⟩, rfl, hw⟩ := hw
    refine .inr ⟨g, i, el, p', hg, rfl, fun he => spares_word path S el p' ?_ hw⟩
    simpa [lenPast, he] using h
  | .payload u f :: path, .payload u' g :: S, ty, p, h, hw => by
    by_cases hu : u = u'
    · subst hu
      obtain ⟨t, el, p', ⟨i, hg, rfl⟩, rfl, hw⟩ := hw
      refine ⟨g, i, el, p', hg, rfl, fun he => spares_word path S el p' ?_ hw⟩
      simpa [lenPast, he] using h
    · simp [lenPast, hu] at h
  | .index _ :: path, .index _ :: S, ty, p, h, hw => by
    obtain ⟨t, el, p', ⟨he, k, rfl⟩, rfl, hw⟩ := hw
    exact .inl ⟨k, el, p', he, by simp, spares_word path S el p' h hw⟩
  | .field _ :: _, .payload _ _ :: _, _, _, h, _ => Bool.noConfusion (show false = true from h)
  | .field _ :: _, .index _ :: _, _, _, h, _ => Bool.noConfusion (show false = true from h)
  | .payload _ _ :: _, .field _ :: _, _, _, h, _ => Bool.noConfusion (show false = true from h)
  | .payload _ _ :: _, .index _ :: _, _, _, h, _ => Bool.noConfusion (show false = true from h)
  | .index _ :: _, .field _ :: _, _, _, h, _ => Bool.noConfusion (show false = true from h)
  | .index _ :: _, .payload _ _ :: _, _, _, h, _ => Bool.noConfusion (show false = true from h)

theorem word_lead : ∀ (S : SPath) (w : Option Owned) (ty el : σ.Ty) (t r : Path),
    leadPath σ val w ty S = some (t, el) → WordBelow σ el [] r → WordBelow σ ty S (t ++ r)
  | [], _, _, _, _, _, h, hr => by
    cases h
    exact hr
  | s :: S, w, ty, el, t, r, h, hr => by
    obtain ⟨t1, el1, t2, h1, h2, rfl⟩ := lead_some h
    exact ⟨t1, el1, t2 ++ r, stepPart_lies h1, List.append_assoc _ _ _, word_lead S _ el1 el t2 r h2 hr⟩

theorem word_steps {pj : Bool} {ty t : σ.Ty} {S : SPath} {q : Path} (h : StepsTo σ pj ty S q t) :
    pj = false → ∀ r : Path, WordBelow σ t [] r → WordBelow σ ty S (q ++ r) := by
  induction h with
  | here => exact fun _ _ hr => hr
  | field hf _ ih => exact fun _ r hr => ⟨[_], _, _, ⟨_, hf, rfl⟩, rfl, ih rfl r hr⟩
  | payload hf _ ih => exact fun _ r hr => ⟨[_], _, _, ⟨_, hf, rfl⟩, rfl, ih rfl r hr⟩
  | index k he _ ih =>
    intro hpj r hr
    subst hpj
    exact ⟨σ.slotsPath _ ++ [k], _, _, ⟨he, k, rfl⟩, by simp, ih rfl r hr⟩

/-- A change of a part a path spares leaves the path found by what it was. -/
theorem aligned_set (laws : StateLaws σ) : ∀ (path : SPath) (ty : σ.Ty) (p : Path) (a : Option Owned) (o z : Owned)
    (y : Option Owned), Aligned σ val path a (some o) ty → Spares σ path ty p → p ≠ [] → o.setAt p y = some z →
    Aligned σ val path a (some z) ty
  | [], _, _, _, _, _, _, _, _, _, _ => trivial
  | s :: path, ty, p, a, o, z, y, ha, hs, hp, hw => by
    have htag : o.tag? = z.tag? ∧ o.partCount = z.partCount := by
      obtain ⟨i, rest, rfl⟩ := List.exists_cons_of_ne_nil hp
      exact setAt_shape hw
    -- below the part both the change and the path take
    have child : ∀ {t p' : Path} {el : σ.Ty} {A : Option Owned}, t ≠ [] → p = t ++ p' → Spares σ path el p' →
        Aligned σ val path A (o.at? t) el → Aligned σ val path A (z.at? t) el := by
      intro t p' el A ht he hs' h
      rw [he] at hw
      rcases Writes.put_child ht hw with ⟨h1, _⟩ | ⟨c, d, h1, h2, h3, h4⟩
      · rw [h1] at hs'
        exact aligned_fields (spares_nil hs') _ _ _
      · rw [h1] at h
        rw [h2]
        exact aligned_set laws path el p' A c d y h hs' h3 h4
    have beside : ∀ {t t2 p' : Path}, p = t2 ++ p' → t2 ≠ [] → pathsApart t2 t = true → z.at? t = o.at? t := by
      intro t t2 p' he h1 h2
      rw [he] at hw
      exact (Writes.keeps_of_setAt laws ty h1 hw).other t h2
    cases s with
    | field f =>
      intro i el hf
      have h0 : Aligned σ val path (a.bind fun x => x.at? [i]) (o.at? [i]) el := ha i el hf
      show Aligned σ val path (a.bind fun x => x.at? [i]) (z.at? [i]) el
      rcases hs with hall | ⟨g, j, el2, p', hg, he, hs⟩
      · exact aligned_fields hall _ _ _
      · by_cases hfg : f = g
        · subst hfg
          rw [hf] at hg
          cases hg
          exact child (List.cons_ne_nil _ _) he (hs rfl) h0
        · rcases (Writes.step_apart laws (field_part (o := o) hg)).1 _ _ _ (field_part hf) with ⟨h3, h4⟩ | h3
          · cases h3
            subst h4
            exact absurd (laws.parts_distinct ty o _ _ _ _ _ (field_part hf) (field_part hg)) fun e =>
              hfg (ObservationStep.field.inj e)
          · rw [beside (t2 := [j]) he (List.cons_ne_nil _ _) h3]
            exact h0
    | payload u f =>
      obtain ⟨h1, h2⟩ := ha
      have hstep : stepPart σ val (some z) ty (.payload u f) = stepPart σ val (some o) ty (.payload u f) := by
        show (ObservationStep.payload u f).part σ z ty = (ObservationStep.payload u f).part σ o ty
        simp only [ObservationStep.part, htag.1]
      refine ⟨hstep.trans h1, fun t el ht => ?_⟩
      have h0 : Aligned σ val path (a.bind fun x => x.at? t) (o.at? t) el := h2 t el ht
      show Aligned σ val path (a.bind fun x => x.at? t) (z.at? t) el
      have ht' : (ObservationStep.payload u f).part σ o ty = some (t, el) := h1.trans ht
      obtain ⟨g, j, el2, p', hg, he, hs⟩ := hs
      by_cases hfg : f = g
      · subst hfg
        obtain ⟨i, h3, rfl⟩ := stepPart_lies ht
        rw [h3] at hg
        cases hg
        exact child (List.cons_ne_nil _ _) he (hs rfl) h0
      · have hq := payload_part ht' hg
        rcases (Writes.step_apart laws hq).1 _ _ _ ht' with ⟨h3, h4⟩ | h3
        · subst h3 h4
          exact absurd (laws.parts_distinct ty o _ _ _ _ _ ht' hq) fun e => hfg (ObservationStep.payload.inj e).2
        · rw [beside (t2 := [j]) he (List.cons_ne_nil _ _) h3]
          exact h0
    | index x =>
      intro a' ha'
      obtain ⟨o', ho, hwin, hrest⟩ := ha a' ha'
      cases ho
      refine ⟨z, rfl, ⟨hwin.tag.trans htag.1, hwin.count.trans htag.2, fun i d hd => ?_⟩, fun t el ht => ?_⟩
      · refine (hwin.support i d hd).trans ?_
        have hd' : d ∈ layoutPaths σ ty a' (.lookup i none) := List.mem_append_right _ hd
        rcases hs with ⟨k, el2, p', he, hpe, _⟩ | ⟨_, _, ⟨he, hpe⟩ | ⟨b, hb⟩⟩
        · exact (beside (p' := p') (t2 := σ.slotsPath ty ++ [k]) (by rw [hpe]; simp) (by simp)
            (apart_extend [k] (laws.wild_slots_beside ty el2 a' none i he d hd'))).symm
        · obtain ⟨el2, he⟩ := Option.isSome_iff_exists.1 he
          exact (beside (p' := []) (List.append_nil p).symm hp
            (by rw [hpe]; exact laws.wild_slots_beside ty el2 a' none i he d hd')).symm
        · rw [laws.measure_path ty "len" b a'] at hb
          exact (beside (p' := []) (List.append_nil p).symm hp (laws.support_beside_len ty a' i p hb d hd)).symm
      · have h0 := hrest t el ht
        have hpart : (ObservationStep.index (val x)).part σ a' ty = some (t, el) := by
          rw [ha'] at ht
          exact ht
        rcases hs with ⟨k, el2, p', he, hpe, hs⟩ | ⟨hall, _⟩
        · obtain ⟨he', k', hk⟩ := stepPart_lies ht
          rw [he] at he'
          cases he'
          have hpe' : p = (σ.slotsPath ty ++ [k]) ++ p' := by rw [hpe]; simp
          by_cases hkk : k = k'
          · subst hkk
            rw [hk] at h0 ⊢
            exact child (by simp) hpe' hs h0
          · rw [beside hpe' (by simp) (by rw [hk]; exact Writes.slotPath_apart ty hkk)]
            exact h0
        · exact aligned_fields hall _ _ _

/-! ## A content with some parts replaced -/

/-- `w` is `o` with some of the parts `P` replaced, one after another. -/
inductive Changed (P : Path → Prop) : Owned → Owned → Prop where
  | refl (o : Owned) : Changed P o o
  | set {o m w : Owned} {p : Path} {y : Option Owned} :
      P p → p ≠ [] → o.setAt p y = some m → Changed P m w → Changed P o w
  | whole {o m w : Owned} : P [] → Changed P m w → Changed P o w

theorem Changed.mono {P Q : Path → Prop} (hPQ : ∀ p, P p → Q p) {o w : Owned} (h : Changed P o w) : Changed Q o w := by
  induction h with
  | refl o => exact .refl o
  | set hp hne hw _ ih => exact .set (hPQ _ hp) hne hw ih
  | whole hp _ ih => exact .whole (hPQ _ hp) ih

theorem Changed.beside {P : Path → Prop} {o w : Owned} (h : Changed P o w) : Beside o w P fun _ => False := by
  induction h with
  | refl o => exact ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
  | @set o m w p y hp hne hw _ ih =>
    obtain ⟨i, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
    have hr := (setAt_reads rest i _ _ _ hw).2
    refine ⟨fun q h1 h2 => (ih.beside q h1 h2).trans (hr q (h1 _ hp).1 (h1 _ hp).2),
      fun q h1 => (ih.top q h1).trans (set_top hw (h1 _ hp)), fun q h1 h2 => (ih.shape q h1 h2).trans ?_⟩
    by_cases hq : q <+: i :: rest
    · exact CallWrites.setAt_shape_above hw hq fun he => h1 _ hp ⟨[], by rw [List.append_nil]; exact he.symm⟩
    · rw [CallWrites.shapeAt_some, CallWrites.shapeAt_some, hr q (h1 _ hp) hq]
  | whole hp _ _ =>
    exact ⟨fun _ h1 _ => absurd List.nil_prefix (h1 _ hp).1, fun _ h1 => absurd List.nil_prefix (h1 _ hp),
      fun _ h1 _ => absurd List.nil_prefix (h1 _ hp)⟩

/-- Changes of parts a path spares leave the path found by what it was. -/
theorem aligned_changed (laws : StateLaws σ) {path : SPath} {ty : σ.Ty} {P : Path → Prop} {a : Option Owned}
    (hP : ∀ p, P p → Spares σ path ty p) {o w : Owned} (h : Changed P o w) :
    Aligned σ val path a (some o) ty → Aligned σ val path a (some w) ty := by
  induction h with
  | refl => exact id
  | set hp hne hw _ ih => exact fun ha => ih (aligned_set laws path ty _ a _ _ _ ha (hP _ hp) hne hw)
  | whole hp _ ih => exact fun _ => ih (aligned_fields (spares_nil (hP _ hp)) _ _ _)

theorem concrete_cons {s : SStep} {rest : SPath} {p : List PathVal} (h : concrete L val (s :: rest) = some p) :
    ∃ pv ps, p = pv :: ps ∧ partStep L pv = some (obsStep val s) ∧ concrete L val rest = some ps := by
  cases s with
  | index x =>
    simp only [concrete] at h
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨_, q, rfl, rfl, hq⟩
  | field f =>
    simp only [concrete, Label.ofStep, Option.bind_some] at h
    cases hn : labelAt L (.field f) with
    | none => rw [hn] at h; cases h
    | some n =>
      cases hq : concrete L val rest with
      | none => rw [hn, hq] at h; cases h
      | some q =>
        rw [hn, hq] at h
        cases h
        exact ⟨.sel n, q, rfl, by simp only [partStep, labelAt_spec hn, obsStep], rfl⟩
  | payload u f =>
    simp only [concrete, Label.ofStep, Option.bind_some] at h
    cases hn : labelAt L (.payload u f) with
    | none => rw [hn] at h; cases h
    | some n =>
      cases hq : concrete L val rest with
      | none => rw [hn, hq] at h; cases h
      | some q =>
        rw [hn, hq] at h
        cases h
        exact ⟨.sel n, q, rfl, by simp only [partStep, labelAt_spec hn, obsStep], rfl⟩

/-- Changes at parts some places lead to leave the integers along a path that
touches none of them. -/
theorem hit_leaf (laws : StateLaws σ) {ty : σ.Ty} (hs : SlotsBeside σ ty) {P : Path → Prop} {o w : Owned}
    {q : List PathVal} (h : Changed P o w)
    (hP : ∀ p, P p → ∃ S x, Hit σ o w ty S x false p ∧ ¬ Touches σ L ty S x q) : leaf σ L q w ty = leaf σ L q o ty :=
  leaf_beside laws q o w ty _ _ h.beside hs hP fun _ h => h.elim

/-- The step of a place that takes what a step of a path does. -/
def exactStep (val : String → Int) : SStep → ZStep
  | .field f => .field f
  | .payload u f => .payload u f
  | .index x => .elems fun z => z = val x

/-- A part below the one a path leads to in one content is, in another the path
is aligned in, at the place of the path's own steps. -/
theorem aligned_hit (laws : StateLaws σ) : ∀ (path : SPath) (a : Option Owned) (o w : Owned) (ty el : σ.Ty) (t r : Path),
    Aligned σ val path a (some o) ty → leadPath σ val a ty path = some (t, el) →
    Hit σ o w ty (path.map (exactStep val)) none false (t ++ r)
  | [], _, o, w, ty, _, t, r, _, _ => .here o w ty (t ++ r)
  | s :: path, a, o, w, ty, el, t, r, ha, hl => by
    obtain ⟨t1, el1, t2, h1, h2, rfl⟩ := lead_some hl
    rw [List.append_assoc]
    have hnil : t2 ++ r = [] → path.map (exactStep val) = [] ∧ (none : Option ZWord) = none ∧ false = false := by
      intro he
      refine ⟨?_, rfl, rfl⟩
      cases path with
      | nil => rfl
      | cons s1 path => exact absurd (List.append_eq_nil_iff.1 he).1 (lead_ne (List.cons_ne_nil _ _) h2)
    cases s with
    | field f =>
      obtain ⟨i, hf, rfl⟩ := stepPart_lies h1
      refine Hit.step (st := .field f) (field_part hf) (fun o' w' ho _ => ?_) hnil
      have h3 : Aligned σ val path (a.bind fun x => x.at? [i]) (o.at? [i]) el1 := ha i el1 hf
      rw [ho] at h3
      exact aligned_hit laws path _ o' w' el1 el t2 r h3 h2
    | payload u f =>
      refine Hit.step (st := .payload u f) (ha.1.trans h1) (fun o' w' ho _ => ?_) hnil
      have h3 : Aligned σ val path (a.bind fun x => x.at? t1) (o.at? t1) el1 := ha.2 t1 el1 h1
      rw [ho] at h3
      exact aligned_hit laws path _ o' w' el1 el t2 r h3 h2
    | index x =>
      obtain ⟨a', rfl, h3⟩ := Option.bind_eq_some_iff.1 h1
      obtain ⟨o', ho, hwin, hrest⟩ := ha a' rfl
      cases ho
      have h3 : (ObservationStep.index (val x)).part σ a' ty = some (t1, el1) := h3
      simp only [ObservationStep.part] at h3
      split at h3
      · next el' k he hk =>
        cases h3
        refine Hit.step (st := .elems fun z => z = val x) ⟨StateSetting.wild_of_element he, k, rfl, fun z hz => ?_⟩ (fun o' w' ho _ => ?_) hnil
        · exact ((laws.slots_aligned ty a' o (val x) z k k hwin.tag hwin.count (hwin.support (val x)) hk hz).1 rfl).symm
        · have h4 := hrest _ el1 h1
          rw [ho] at h4
          exact aligned_hit laws path _ o' w' el1 el t2 r h4 h2
      · cases h3

/-- A path takes the steps of a place only where it starts with them. -/
theorem touches_exact (hL : L.Nodup) : ∀ (path : SPath) (p q : List PathVal) (ty : σ.Ty),
    concrete L val path = some p → Touches σ L ty (path.map (exactStep val)) none q → isPrefix p q = true
  | [], _, _, _, hc, _ => by
    cases hc
    simp only [isPrefix]
  | s :: path, p, q, ty, hc, ht => by
    obtain ⟨pv, ps, rfl, hs, hps⟩ := concrete_cons hc
    cases q with
    | nil => simp [Touches] at ht
    | cons s' q =>
      simp only [List.map_cons, Touches] at ht
      obtain ⟨hm, el, _, ht⟩ := ht
      have wide : ∀ {s1 : PathVal}, partStep L s1 = some (obsStep val s) → StepMatches L s.wide s1 := by
        intro s1 h
        cases s with
        | field f => exact h
        | payload u f => exact h
        | index x => exact ⟨val x, partStep_index h, trivial⟩
      have hs' : partStep L s' = some (obsStep val s) := by
        cases s with
        | field f => exact hm
        | payload u f => exact hm
        | index x =>
          obtain ⟨z, rfl, hz⟩ := hm
          show some (ObservationStep.index z) = some (.index (val x))
          rw [hz]
      have he : pv = s' := by
        have h1 := (matches_shape hL (wide hs)).symm.trans (matches_shape hL (wide hs'))
        cases pv with
        | sub z =>
          cases s' with
          | sub z' =>
            have h2 := hs.trans hs'.symm
            simp only [partStep, Option.some.injEq, ObservationStep.index.injEq] at h2
            rw [h2]
          | sel n => simp [PathVal.shape] at h1
        | sel n =>
          cases s' with
          | sub z => simp [PathVal.shape] at h1
          | sel m =>
            simp only [PathVal.shape, List.cons.injEq, Option.some.injEq, and_true] at h1
            rw [h1]
      subst he
      simp only [isPrefix, beq_self_eq_true, Bool.true_and]
      exact touches_exact hL path ps q el hps ht

/-- Changes at and below the part a path leads to leave the integers along each
path that does not take its steps. -/
theorem changed_leaf (laws : StateLaws σ) (hL : L.Nodup) {path : SPath} {p : List PathVal} {ty el : σ.Ty} {t : Path}
    (hs : SlotsBeside σ ty) (hc : concrete L val path = some p) {a : Option Owned} {o w : Owned}
    (ha : Aligned σ val path a (some o) ty) (hl : leadPath σ val a ty path = some (t, el))
    (h : Changed (fun x => ∃ r, x = t ++ r) o w) (q : List PathVal) (hq : isPrefix p q = false) :
    leaf σ L q w ty = leaf σ L q o ty := by
  refine hit_leaf laws hs h fun x hx => ?_
  obtain ⟨r, rfl⟩ := hx
  exact ⟨_, _, aligned_hit laws path a o w ty el t r ha hl, fun ht =>
    Bool.noConfusion (hq.symm.trans (touches_exact hL path p q ty hc ht))⟩

/-- The parts an entry takes from a call's content. -/
theorem fold_changed {P : Path → Prop} {at_ : Place → Option Path} {post : Owned} :
    ∀ (ps : List Place) (o w : Owned), (∀ x ∈ ps, ∃ p, at_ x = some p ∧ P p) →
      ps.foldlM (fun (acc : Owned) x => (at_ x).map (takeShared post acc)) o = some w → Changed P o w
  | [], o, w, _, h => by
    rw [List.foldlM_nil] at h
    cases (Option.some.inj h)
    exact .refl _
  | x :: ps, o, w, hx, h => by
    rw [List.foldlM_cons] at h
    obtain ⟨o1, h3, h4⟩ := rel_bind_some h
    have hrest := fold_changed ps o1 w (fun y hy => hx y (List.mem_cons_of_mem _ hy)) h4
    obtain ⟨p, hp, hP⟩ := hx x List.mem_cons_self
    have h5 : (at_ x).map (takeShared post o) = some o1 := h3
    rw [hp] at h5
    have h6 : takeShared post o p = o1 := Option.some.inj h5
    unfold takeShared at h6
    split at h6
    · by_cases he : p = []
      · subst he
        exact .whole hP hrest
      · have h7 : post.takePart p o = o.setAt p (post.at? p) := by
          unfold Owned.takePart
          rw [ite_eq_right fun h => he (List.isEmpty_iff.1 h)]
        rw [h7] at h6
        cases hs : o.setAt p (post.at? p) with
        | none =>
          rw [hs] at h6
          rw [show o = o1 from h6]
          exact hrest
        | some m =>
          rw [hs] at h6
          rw [show m = o1 from h6] at hs
          exact .set hP he hs hrest
    · rw [h6]
      exact hrest

/-! ## A loop header's overlay -/

theorem steps_lies {pj : Bool} {ty t : σ.Ty} {S : SPath} {q : Path} (h : StepsTo σ pj ty S q t) :
    pj = false → ∀ (S2 : SPath) (r : Path), Lies σ t S2 r → Lies σ ty (S ++ S2) (q ++ r) := by
  induction h with
  | here => exact fun _ _ _ hr => hr
  | field hf _ ih => exact fun _ S2 r hr => Or.inl ⟨[_], _, _, ⟨_, hf, rfl⟩, rfl, ih rfl S2 r hr⟩
  | payload hf _ ih => exact fun _ S2 r hr => Or.inl ⟨[_], _, _, ⟨_, hf, rfl⟩, rfl, ih rfl S2 r hr⟩
  | index k he _ ih =>
    intro hpj S2 r hr
    subst hpj
    exact Or.inl ⟨σ.slotsPath _ ++ [k], _, _, ⟨he, k, rfl⟩, by simp, ih rfl S2 r hr⟩

/-- A part at or below one that a place leads to is at or below one that the
start of the place leads to. -/
theorem lies_prefix : ∀ (R T : SPath) (ty : σ.Ty) (p : Path), Lies σ ty (R ++ T) p → Lies σ ty R p
  | [], _, _, _, _ => trivial
  | s :: R, T, ty, p, h => by
    rw [List.cons_append] at h
    rcases h with ⟨t, el, p', ht, hp, hl⟩ | ⟨hS, hx, he, hp⟩
    · exact Or.inl ⟨t, el, p', ht, hp, lies_prefix R T el p' hl⟩
    · exact Or.inr ⟨(List.append_eq_nil_iff.1 hS).1, hx, he, hp⟩

theorem parts_lies {extra : List Nat} (laws : StateLaws σ) {o : Owned} {ty : σ.Ty} {c : ChangedPlace} {p : Path}
    (hs : SlotsBeside σ ty) (h : p ∈ c.partsFrom σ false o ty extra) : Lies σ ty c.path p := by
  cases hw : c.word with
  | some m =>
    rw [HeaderPlaces.partsFrom_word (projected := false) hw rfl] at h
    obtain ⟨x, hx, hp⟩ := List.mem_flatMap.1 h
    obtain ⟨q, _, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 hp)
    have h1 := steps_lies (HeaderPlaces.wildParts_steps _ _ _ _ x hx) rfl [] q trivial
    rwa [List.append_nil] at h1
  | none =>
    by_cases hl : ∃ x, c.path.getLast? = some (.index x)
    · obtain ⟨x, hl⟩ := hl
      rw [HeaderPlaces.partsFrom_slots hw hl] at h
      obtain ⟨y, hy, hp⟩ := List.mem_filterMap.1 h
      obtain ⟨el, he, hp⟩ := Option.map_eq_some_iff.1 hp
      have hp' : y.1 ++ σ.slotsPath y.2 = p := hp
      have hst := HeaderPlaces.wildParts_steps _ _ _ _ y hy
      have hel : (σ.wildElement y.2).isSome = true := by
        rw [he]
        rfl
      have h1 := steps_lies hst rfl [.index x] (σ.slotsPath y.2)
        (Or.inr ⟨rfl, ⟨x, rfl⟩, hel, rfl, (steps_slots laws hst hs).wild laws hel⟩)
      obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.1 hl
      rw [hp', hys, List.dropLast_concat, ← hys] at h1
      exact h1
    · have hl : ∀ x, c.path.getLast? ≠ some (.index x) := fun x hx => hl ⟨x, hx⟩
      rw [HeaderPlaces.partsFrom_path hw hl] at h
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
      have h1 := steps_lies (HeaderPlaces.wildParts_steps _ _ _ _ y hy) rfl [] [] trivial
      rwa [List.append_nil, List.append_nil] at h1

theorem rooms_lies {extra : List Nat} {o : Owned} {ty : σ.Ty} {c : ChangedPlace} {p : Path}
    (h : p ∈ c.roomsFrom σ false o ty extra) : Lies σ ty c.path p := by
  unfold ChangedPlace.roomsFrom at h
  cases hw : c.word with
  | none =>
    rw [hw] at h
    cases h
  | some m =>
    rw [hw] at h
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨x, hx, hp⟩ := List.mem_filterMap.1 h
    by_cases hel : (σ.element x.2).isSome = true
    · rw [ite_eq_left hel] at hp
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 hp
      have h1 := steps_lies (HeaderPlaces.wildParts_steps _ _ _ _ x hx) rfl [] (σ.slotsPath x.2) trivial
      rwa [List.append_nil] at h1
    · rw [ite_eq_right hel] at hp
      cases hp

/-- What a changed place names lies at or below the path the place gives from
the root: below an unknown tail, the known prefix. -/
theorem each_lies {extra : List Nat} {o : Owned} {ty : σ.Ty} {c : ChangedPlace} {p : Path} {f : Bool → Owned → σ.Ty → List Path}
    (hf : p ∈ f false o ty → Lies σ ty c.path p) (h : p ∈ c.fromEach σ f false o ty extra) : Lies σ ty c.known p := by
  unfold ChangedPlace.fromEach at h
  unfold ChangedPlace.known
  cases ha : c.above with
  | none =>
    rw [ha] at h
    exact hf h
  | some R =>
    rw [ha] at h
    obtain ⟨y, hy, h⟩ := List.mem_flatMap.1 h
    obtain ⟨q, _, rfl⟩ := List.mem_map.1 h
    obtain ⟨T, hT⟩ := HeaderPlaces.valuesBelow_steps hy
    have h1 := steps_lies hT rfl [] q trivial
    rw [List.append_nil] at h1
    exact lies_prefix R T ty _ h1

theorem Changed.trans {P : Path → Prop} {o m w : Owned} (h : Changed P o m) (h2 : Changed P m w) : Changed P o w := by
  induction h with
  | refl => exact h2
  | set hp hne hw _ ih => exact .set hp hne hw (ih h2)
  | whole hp _ ih => exact .whole hp (ih h2)

/-- A slot sequence made longer is a part replaced. -/
theorem room_changed {P : Path → Prop} {h w : Owned} {q : Path} (hq : P q) : Changed P w (roomFrom h w q) := by
  unfold roomFrom
  split
  · next hp t ps hp' t' qs _ _ =>
    split
    · cases hs : w.setAt q (some (.agg hp t (ps.withRoom (qs.length - ps.length)))) with
      | none => exact .refl w
      | some z =>
        refine .set hq ?_ hs (.refl z)
        intro he
        rw [he, HeaderPlaces.setAt_nil] at hs
        cases hs
    · exact .refl w
  · exact .refl w

theorem rooms_changed {P : Path → Prop} {h : Owned} : ∀ (l : List Path) (w : Owned), (∀ p ∈ l, P p) →
    Changed P w (l.foldl (roomFrom h) w)
  | [], w, _ => .refl w
  | q :: l, w, hl =>
    (room_changed (hl q List.mem_cons_self)).trans
      (rooms_changed l (roomFrom h w q) fun p hp => hl p (List.mem_cons_of_mem _ hp))

theorem takes_changed {P : Path → Prop} {h : Owned} : ∀ (l : List Path) (w : Owned), (∀ p ∈ l, P p) →
    Changed P w (l.foldl (takeFrom h) w)
  | [], w, _ => .refl w
  | q :: l, w, hl => by
    have hq := hl q List.mem_cons_self
    have hrest := takes_changed (h := h) l (takeFrom h w q) fun p hp => hl p (List.mem_cons_of_mem _ hp)
    rw [List.foldl_cons]
    rcases HeaderPlaces.takeFrom_cases h w q with e | ⟨rfl, _⟩ | ⟨i, rest, z, rfl, hz, e⟩
    · rw [e] at hrest ⊢
      exact hrest
    · exact .whole hq hrest
    · rw [e] at hrest ⊢
      exact .set hq (List.cons_ne_nil _ _) hz hrest

/-- A header's overlay leaves a path found by what it was, where it is past each
changed place. -/
theorem overlay_aligned (laws : StateLaws σ) {ty : σ.Ty} (hs : SlotsBeside σ ty) {h : Owned} {path : SPath}
    {a : Option Owned} : ∀ (pats : List ChangedPlace) (o : Owned), (∀ c ∈ pats, changePast path c = true) →
      Aligned σ val path a (some o) ty → Aligned σ val path a (some (headerOverlay σ false o h ty pats)) ty
  | [], _, _, ha => ha
  | c :: pats, o, hc, ha => by
    refine overlay_aligned laws hs pats (overlayPlace σ false o h ty c)
      (fun c' h' => hc c' (List.mem_cons_of_mem _ h')) ?_
    dsimp only [overlayPlace]
    let keys := h.storedKeys (h.size + 1)
    refine aligned_changed laws (P := fun p => Spares σ path ty p) (fun _ hp => hp) (Changed.trans
      (rooms_changed (c.roomsIn σ false o ty keys) o fun p hp => ?_)
      (takes_changed (c.partsIn σ false o ty keys) _ fun p hp => ?_)) ha
    all_goals
      have hpast := hc c List.mem_cons_self
      unfold changePast at hpast
      rw [Bool.or_eq_true] at hpast
      rcases hpast with hpast | hpast
    · exact spares_lies path _ ty p hpast (each_lies (f := fun pj o ty => c.roomsFrom σ pj o ty keys) rooms_lies hp)
    · simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq] at hpast
      obtain ⟨⟨habove, hword⟩, hpast⟩ := hpast
      unfold ChangedPlace.roomsIn ChangedPlace.fromEach at hp
      rw [habove] at hp
      have hp : p ∈ c.roomsFrom σ false o ty keys := hp
      unfold ChangedPlace.roomsFrom at hp
      rw [hword] at hp
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hp
      obtain ⟨x, hx, hp⟩ := List.mem_filterMap.1 hp
      by_cases hel : (σ.element x.2).isSome = true
      · rw [ite_eq_left hel] at hp
        obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 hp
        have hst := HeaderPlaces.wildParts_steps _ _ _ _ x hx
        exact spares_word path _ ty _ hpast
          (word_steps hst rfl _ ⟨steps_slots laws hst hs hel, .inl ⟨StateSetting.wild_some hel, rfl⟩⟩)
      · rw [ite_eq_right hel] at hp
        cases hp
    · exact spares_lies path _ ty p hpast (each_lies (f := fun pj o ty => c.partsFrom σ pj o ty keys) (parts_lies laws hs) hp)
    · simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq] at hpast
      obtain ⟨⟨habove, hword⟩, hpast⟩ := hpast
      unfold ChangedPlace.partsIn ChangedPlace.fromEach at hp
      rw [habove] at hp
      have hp : p ∈ c.partsFrom σ false o ty keys := hp
      rw [HeaderPlaces.partsFrom_word (projected := false) hword rfl] at hp
      obtain ⟨x, hx, hp⟩ := List.mem_flatMap.1 hp
      obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 hp)
      obtain ⟨b, _, hq⟩ := Option.bind_eq_some_iff.1 hq
      refine spares_word path _ ty _ hpast
        (word_steps (HeaderPlaces.wildParts_steps _ _ _ _ x hx) rfl _ ⟨fun he => ?_, .inr ⟨b, hq⟩⟩)
      rw [he] at hq
      exact laws.measure_inside _ _ _ hq

/-- A path starts with the fields before its first other step. -/
theorem fieldSteps_split : ∀ path : SPath, ∃ S, path = (fieldSteps path).map .field ++ S
  | [] => ⟨[], rfl⟩
  | .index x :: rest => ⟨.index x :: rest, rfl⟩
  | .payload u f :: rest => ⟨.payload u f :: rest, rfl⟩
  | .field f :: rest => by
    obtain ⟨S, h⟩ := fieldSteps_split rest
    exact ⟨S, congrArg (SStep.field f :: ·) h⟩

end Kernel.ObligationProblem
