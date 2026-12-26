import Whitefoot.ObligationProblem.Interp
import Whitefoot.ObligationProblem.HeaderProof

/-!
# What a call's version keeps

`leadPath` is the part a symbolic path leads to in a content, with a field's
part the same in every content. A change at or below a place that `leadsPast`
passes leaves the path leading where it led (`lead_set`, `overlay_lead`), and
the changed parts lie below the place they are named by (`Lies`). Replacing
parts at and below the part a path leads to leaves a value's integers along
every path apart from it (`changed_leaf`).
-/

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

/-- Two contents lead a path to one part where the first step takes the same
part and the rest leads from it to the same. -/
theorem lead_congr {w w' : Option Owned} {ty : σ.Ty} {s : SStep} {rest : SPath}
    (h1 : stepPart σ val w' ty s = stepPart σ val w ty s)
    (h2 : ∀ t el, stepPart σ val w ty s = some (t, el) →
      leadPath σ val (w'.bind fun x => x.at? t) el rest = leadPath σ val (w.bind fun x => x.at? t) el rest) :
    leadPath σ val w' ty (s :: rest) = leadPath σ val w ty (s :: rest) := by
  rw [lead_cons, lead_cons, h1]
  cases h : stepPart σ val w ty s with
  | none => rfl
  | some e => exact congrArg (Option.map _) (h2 e.1 e.2 h)

/-- A path of fields leads to one part in every content. -/
theorem lead_static : ∀ {path : SPath}, path.all isField = true → ∀ (w w' : Option Owned) (ty : σ.Ty),
    leadPath σ val w ty path = leadPath σ val w' ty path
  | [], _, _, _, _ => rfl
  | .field f :: rest, h, w, w', ty => by
    have h' : rest.all isField = true := by simpa [isField] using h
    exact lead_congr rfl fun t el _ => lead_static h' _ _ el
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
  | .index _, t, el => σ.element ty = some el ∧ ∃ k, t = σ.slotsPath ty ++ [k]

/-- Whether a part is at or below one a place may lead to in some content, a
last subscript standing for the whole slot sequence too. -/
def Lies (σ : StateSetting) : σ.Ty → SPath → Path → Prop
  | _, [], _ => True
  | ty, s :: S, p =>
    (∃ t el p', StepLies σ ty s t el ∧ p = t ++ p' ∧ Lies σ el S p') ∨
      (S = [] ∧ (∃ x, s = .index x) ∧ (σ.element ty).isSome = true ∧ p = σ.slotsPath ty ∧ p ≠ [])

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
      exact ⟨h1, k, rfl⟩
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

theorem lies_nil {ty : σ.Ty} : ∀ {S : SPath}, Lies σ ty S [] → S = []
  | [], _ => rfl
  | s :: S, h => by
    rcases h with ⟨t, el, p', h1, h2, _⟩ | ⟨_, _, _, _, h⟩
    · exact absurd (List.append_eq_nil_iff.1 h2.symm).1 (stepLies_ne h1)
    · exact absurd rfl h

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

theorem past_self (path : SPath) : leadsPast path path = true := by
  have h := past_append path []
  rwa [List.append_nil] at h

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

/-- A change at or below a place a path is not changed by leaves the path
leading where it led. -/
theorem lead_set (laws : StateLaws σ) : ∀ (path S : SPath) (ty : σ.Ty) (p : Path) (o z : Owned) (y : Option Owned),
    leadsPast path S = true → Lies σ ty S p → p ≠ [] → o.setAt p y = some z →
    leadPath σ val (some z) ty path = leadPath σ val (some o) ty path
  | [], _, _, _, _, _, _, _, _, _, _ => rfl
  | s :: path, [], _, _, _, _, _, h, _, _, _ => lead_static (past_nil h) _ _ _
  | s :: path, s2 :: S, ty, p, o, z, y, h, hl, hp, hw => by
    have htag : o.tag? = z.tag? := by
      obtain ⟨i, rest, rfl⟩ := List.exists_cons_of_ne_nil hp
      exact (setAt_shape hw).1
    -- below the part both steps take
    have child : ∀ {t p' : Path} {el : σ.Ty}, t ≠ [] → p = t ++ p' → Lies σ el S p' → leadsPast path S = true →
        leadPath σ val (z.at? t) el path = leadPath σ val (o.at? t) el path := by
      intro t p' el ht he hl' hpast
      rw [he] at hw
      rcases Writes.put_child ht hw with ⟨h1, _⟩ | ⟨a, b, h1, h2, h3, h4⟩
      · rw [h1] at hl'
        rw [lies_nil hl'] at hpast
        exact lead_static (past_nil hpast) _ _ _
      · rw [h1, h2]
        exact lead_set laws path S el p' a b y hpast hl' h3 h4
    have beside : ∀ {t t2 p' : Path}, p = t2 ++ p' → t2 ≠ [] → pathsApart t2 t = true → z.at? t = o.at? t := by
      intro t t2 p' he h1 h2
      rw [he] at hw
      exact (Writes.keeps_of_setAt laws ty h1 hw).other t h2
    cases s with
    | field f =>
      cases s2 with
      | field g =>
        refine lead_congr rfl fun t el ht => ?_
        obtain ⟨i, h1, rfl⟩ := stepPart_lies ht
        rcases hl with ⟨t2, el2, p', ⟨j, h2, rfl⟩, he, hl'⟩ | ⟨_, ⟨x, hx⟩, _⟩
        · by_cases hfg : f = g
          · subst hfg
            rw [h1] at h2
            cases h2
            exact child (List.cons_ne_nil _ _) he hl' (by simpa [leadsPast] using h)
          · rcases (Writes.step_apart laws (field_part (o := o) h2)).1 _ _ _ (field_part h1) with ⟨h3, _⟩ | h3
            · cases h3
              exact absurd (laws.parts_distinct ty o _ _ _ _ _ (field_part h1) (field_part h2)) fun e =>
                hfg (ObservationStep.field.inj e)
            · exact congrArg (fun a => leadPath σ val a el path) (beside he (List.cons_ne_nil _ _) h3)
        · cases hx
      | payload _ _ => exact Bool.noConfusion (show false = true from h)
      | index _ => exact Bool.noConfusion (show false = true from h)
    | payload u f =>
      cases s2 with
      | payload u' g =>
        by_cases hu : u = u'
        · subst hu
          refine lead_congr ?_ fun t el ht => ?_
          · show (ObservationStep.payload u f).part σ z ty = (ObservationStep.payload u f).part σ o ty
            simp only [ObservationStep.part, htag]
          · have ht' : (ObservationStep.payload u f).part σ o ty = some (t, el) := ht
            obtain ⟨i, h1, rfl⟩ := stepPart_lies ht
            rcases hl with ⟨t2, el2, p', ⟨j, h2, rfl⟩, he, hl'⟩ | ⟨_, ⟨x, hx⟩, _⟩
            · by_cases hfg : f = g
              · subst hfg
                rw [h1] at h2
                cases h2
                exact child (List.cons_ne_nil _ _) he hl' (by simpa [leadsPast] using h)
              · have hq := payload_part ht' h2
                rcases (Writes.step_apart laws hq).1 _ _ _ ht' with ⟨h3, _⟩ | h3
                · cases h3
                  exact absurd (laws.parts_distinct ty o _ _ _ _ _ ht' hq) fun e =>
                    hfg (ObservationStep.payload.inj e).2
                · exact congrArg (fun a => leadPath σ val a el path) (beside he (List.cons_ne_nil _ _) h3)
            · cases hx
        · simp [leadsPast, hu] at h
      | field _ => exact Bool.noConfusion (show false = true from h)
      | index _ => exact Bool.noConfusion (show false = true from h)
    | index x =>
      cases s2 with
      | index x2 =>
        have h : leadsPast path S = true := h
        have apart : ∀ d ∈ layoutPaths σ ty o (.slot (val x)), pathsApart p d = true := by
          intro d hd
          rcases hl with ⟨t2, el2, p', ⟨he2, k, rfl⟩, rfl, _⟩ | ⟨_, _, he2, rfl, _⟩
          · exact apart_extend p' (apart_extend [k] (laws.slots_beside ty el2 o none (val x) he2 d hd))
          · obtain ⟨el2, he2⟩ := Option.isSome_iff_exists.1 he2
            exact laws.slots_beside ty el2 o none (val x) he2 d hd
        have hlay : SameLayout σ ty o z (.slot (val x)) := by
          obtain ⟨i, rest, hi⟩ := List.exists_cons_of_ne_nil hp
          rw [hi] at hw
          refine layout_setAt laws ty _ hw fun q hq => ?_
          rw [← hi]
          exact Writes.pathsApart_iff.1 (apart q hq)
        have hslot : σ.slot ty o (val x) = σ.slot ty z (val x) := hlay.2
        refine lead_congr ?_ fun t el ht => ?_
        · show (ObservationStep.index (val x)).part σ z ty = (ObservationStep.index (val x)).part σ o ty
          simp only [ObservationStep.part, hslot]
        · obtain ⟨h1, k, rfl⟩ := stepPart_lies ht
          rcases hl with ⟨t2, el2, p', ⟨h2, k2, rfl⟩, he, hl'⟩ | ⟨h2, _, _⟩
          · rw [h1] at h2
            cases h2
            by_cases hk : k2 = k
            · subst hk
              exact child (by simp) he hl' h
            · exact congrArg (fun a => leadPath σ val a el path)
                (beside he (by simp) (Writes.slotPath_apart ty hk))
          · rw [h2] at h
            exact lead_static (past_nil h) _ _ _
      | field _ => exact Bool.noConfusion (show false = true from h)
      | payload _ _ => exact Bool.noConfusion (show false = true from h)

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

/-- Changes at or below a place a path is not changed by leave the path leading
where it led. -/
theorem changed_lead (laws : StateLaws σ) {path S : SPath} {ty : σ.Ty} {P : Path → Prop}
    (hpast : leadsPast path S = true) (hP : ∀ p, P p → Lies σ ty S p) {o w : Owned} (h : Changed P o w) :
    leadPath σ val (some w) ty path = leadPath σ val (some o) ty path := by
  induction h with
  | refl => rfl
  | set hp hne hw _ ih => exact ih.trans (lead_set laws path S ty _ _ _ _ hpast (hP _ hp) hne hw)
  | whole hp _ ih =>
    refine ih.trans (lead_static ?_ _ _ _)
    have h1 := hpast
    rw [lies_nil (hP _ hp)] at h1
    exact past_nil h1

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

/-- A part at or below the one a path leads to can be replaced without changing
the integers along a path apart from it. -/
theorem lead_put_apart (laws : StateLaws σ) (hL : L.Nodup) : ∀ (path : SPath) (p q : List PathVal) (w w' : Owned)
    (y : Option Owned) (ty el : σ.Ty) (t r : Path), leadPath σ val (some w) ty path = some (t, el) →
    concrete L val path = some p → w.setAt (t ++ r) y = some w' → isPrefix p q = false → isPrefix q p = false →
    leaf σ L q w' ty = leaf σ L q w ty
  | [], p, _, _, _, _, _, _, _, _, _, hc, _, h, _ => by
    cases hc
    cases h
  | s :: path, p, q, w, w', y, ty, el, t, r, hl, hc, hw, h1, h2 => by
    obtain ⟨pv, ps, rfl, hs, hps⟩ := concrete_cons hc
    obtain ⟨t1, el1, t2, h3, h4, rfl⟩ := lead_some hl
    rw [stepPart_some] at h3
    cases q with
    | nil => cases h2
    | cons s' q =>
      have hne := Writes.part_ne_nil h3
      have hw' : w.setAt (t1 ++ (t2 ++ r)) y = some w' := by
        rw [← List.append_assoc]
        exact hw
      by_cases he : pv = s'
      · subst he
        have h1' : isPrefix ps q = false := by simpa [isPrefix] using h1
        have h2' : isPrefix q ps = false := by simpa [isPrefix] using h2
        have hk := Writes.keeps_of_setAt laws ty hne hw'
        rcases Writes.put_child hne hw' with ⟨h5, _⟩ | ⟨a, b, h5, h6, _, h7⟩
        · cases path with
          | nil =>
            cases hps
            cases h1'
          | cons s1 path1 =>
            exact absurd (List.append_eq_nil_iff.1 h5).1 (lead_ne (List.cons_ne_nil _ _) h4)
        · have h4' : leadPath σ val (some a) el1 path = some (t2, el) := by
            rw [← h5]
            exact h4
          rw [leaf_step hs ((part_kept laws h3 hk).trans h3) h6, leaf_step hs h3 h5]
          exact lead_put_apart laws hL path ps q a b y el1 el t2 r h4' hps h7 h1' h2'
      · exact leaf_off laws hL hs h3 hw' he

/-- Changes at and below the part a path leads to leave the integers along each
path apart from it. -/
theorem changed_leaf (laws : StateLaws σ) (hL : L.Nodup) {path : SPath} {p : List PathVal} {ty el : σ.Ty} {t : Path}
    (hne : path ≠ []) (hc : concrete L val path = some p) {o w : Owned} (h : Changed (fun x => ∃ r, x = t ++ r) o w) :
    leadPath σ val (some o) ty path = some (t, el) → ∀ q, isPrefix p q = false → isPrefix q p = false →
      leaf σ L q w ty = leaf σ L q o ty := by
  induction h with
  | refl =>
    intro _ _ _ _
    rfl
  | set hp hne' hw _ ih =>
    intro hl q h1 h2
    obtain ⟨r, rfl⟩ := hp
    have h3 := lead_set (val := val) laws path path ty _ _ _ _ (past_self path) (lead_below r hl) hne' hw
    rw [ih (h3.trans hl) q h1 h2]
    exact lead_put_apart laws hL path p q _ _ _ ty el t r hl hc hw h1 h2
  | whole hp _ _ =>
    intro hl
    obtain ⟨r, hr⟩ := hp
    exact absurd (List.append_eq_nil_iff.1 hr.symm).1 (lead_ne hne hl)

/-- The parts an entry takes from a call's content. -/
theorem fold_changed {P : Path → Prop} {at_ : Place → Option Path} {post : Owned} :
    ∀ (ps : List Place) (o w : Owned), (∀ x ∈ ps, ∃ p, at_ x = some p ∧ P p) →
      ps.foldlM (fun (acc : Owned) x => (at_ x).bind (post.takePart · acc)) o = some w → Changed P o w
  | [], o, w, _, h => by
    rw [List.foldlM_nil] at h
    cases (Option.some.inj h)
    exact .refl _
  | x :: ps, o, w, hx, h => by
    rw [List.foldlM_cons] at h
    obtain ⟨o1, h3, h4⟩ := rel_bind_some h
    have hrest := fold_changed ps o1 w (fun y hy => hx y (List.mem_cons_of_mem _ hy)) h4
    obtain ⟨p, hp, hP⟩ := hx x List.mem_cons_self
    have h5 : (at_ x).bind (post.takePart · o) = some o1 := h3
    rw [hp] at h5
    have h6 : (if p.isEmpty then some post else o.setAt p (post.at? p)) = some o1 := h5
    by_cases he : p = []
    · subst he
      exact .whole hP hrest
    · rw [ite_eq_right fun h => he (List.isEmpty_iff.1 h)] at h6
      exact .set hP he h6 hrest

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

theorem parts_lies (laws : StateLaws σ) {o : Owned} {ty : σ.Ty} {c : ChangedPlace} {p : Path}
    (hs : SlotsBeside σ ty) (h : p ∈ c.partsFrom σ false o ty) : Lies σ ty c.path p := by
  cases hw : c.word with
  | some m =>
    rw [HeaderPlaces.partsFrom_word hw] at h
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
      have hel : (σ.element y.2).isSome = true := by
        rw [he]
        rfl
      have h1 := steps_lies hst rfl [.index x] (σ.slotsPath y.2)
        (Or.inr ⟨rfl, ⟨x, rfl⟩, hel, rfl, steps_slots laws hst hs hel⟩)
      obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.1 hl
      rw [hp', hys, List.dropLast_concat, ← hys] at h1
      exact h1
    · have hl : ∀ x, c.path.getLast? ≠ some (.index x) := fun x hx => hl ⟨x, hx⟩
      rw [HeaderPlaces.partsFrom_path hw hl] at h
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
      have h1 := steps_lies (HeaderPlaces.wildParts_steps _ _ _ _ y hy) rfl [] [] trivial
      rwa [List.append_nil, List.append_nil] at h1

theorem rooms_lies {o : Owned} {ty : σ.Ty} {c : ChangedPlace} {p : Path}
    (h : p ∈ c.roomsFrom σ false o ty) : Lies σ ty c.path p := by
  unfold ChangedPlace.roomsFrom at h
  cases hw : c.word with
  | none =>
    rw [hw] at h
    cases h
  | some m =>
    rw [hw] at h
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
theorem each_lies {o : Owned} {ty : σ.Ty} {c : ChangedPlace} {p : Path} {f : Bool → Owned → σ.Ty → List Path}
    (hf : p ∈ f false o ty → Lies σ ty c.path p) (h : p ∈ c.fromEach σ f false o ty) : Lies σ ty c.known p := by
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

/-- A header's overlay leaves a path leading where it led, where it is past each
changed place. -/
theorem overlay_lead (laws : StateLaws σ) {ty : σ.Ty} (hs : SlotsBeside σ ty) {h : Owned} {path : SPath} :
    ∀ (pats : List ChangedPlace) (o : Owned),
      (∀ c ∈ pats, leadsPast path c.known = true) →
      leadPath σ val (some (headerOverlay σ false o h ty pats)) ty path = leadPath σ val (some o) ty path
  | [], _, _ => rfl
  | c :: pats, o, hc => by
    refine (overlay_lead laws hs pats (overlayPlace σ false o h ty c) fun c' h' =>
      hc c' (List.mem_cons_of_mem _ h')).trans ?_
    unfold overlayPlace
    refine changed_lead laws (P := Lies σ ty c.known) (hc c List.mem_cons_self) (fun _ hp => hp) (Changed.trans
      (rooms_changed (c.roomsIn σ false o ty) o fun p hp => ?_)
      (takes_changed (c.partsIn σ false o ty) _ fun p hp => ?_))
    · exact each_lies (f := fun pj o ty => c.roomsFrom σ pj o ty) rooms_lies hp
    · exact each_lies (f := fun pj o ty => c.partsFrom σ pj o ty) (parts_lies laws hs) hp

/-- A path starts with the fields before its first other step. -/
theorem fieldSteps_split : ∀ path : SPath, ∃ S, path = (fieldSteps path).map .field ++ S
  | [] => ⟨[], rfl⟩
  | .index x :: rest => ⟨.index x :: rest, rfl⟩
  | .payload u f :: rest => ⟨.payload u f :: rest, rfl⟩
  | .field f :: rest => by
    obtain ⟨S, h⟩ := fieldSteps_split rest
    exact ⟨S, congrArg (SStep.field f :: ·) h⟩

end Kernel.ObligationProblem
