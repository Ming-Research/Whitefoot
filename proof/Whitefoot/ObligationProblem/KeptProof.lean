import Whitefoot.ObligationProblem.Interp
import Whitefoot.ObligationProblem.LeafProof

/-!
# What a call's version keeps

The parts an effect row writes lie at or below the fields its path starts with
(`observe_fields`), below the place its reference refers to, whose path starts
with the fields of the reference's own (`walk_fields`). Replacing parts there
leaves a value's integers along every path apart from those fields
(`fold_apart`).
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

theorem fieldsAt_append : ∀ {gs fs : List String} {ty el el' : σ.Ty} {t q : Path},
    fieldsAt σ ty (gs ++ fs) = some (t, el') → fieldsAt σ ty gs = some (q, el) →
      ∃ t2, fieldsAt σ el fs = some (t2, el') ∧ t = q ++ t2
  | [], _, _, _, _, t, _, h, hg => by
    cases hg
    exact ⟨t, h, rfl⟩
  | _ :: _, _, _, _, _, _, _, h, hg => by
    obtain ⟨i, el1, t', h1, h2, rfl⟩ := fieldsAt_cons h
    obtain ⟨i', el1', q', h3, h4, rfl⟩ := fieldsAt_cons hg
    rw [h1] at h3
    cases h3
    obtain ⟨t2, h5, rfl⟩ := fieldsAt_append h2 h4
    exact ⟨t2, h5, rfl⟩

/-- A walked path starts with the part its leading fields select, and is that
part where it has no other step. -/
theorem walk_fields {idx : String → Option Int} : ∀ (path : SPath) (w : Owned) (ty el : σ.Ty) (q : Path),
    walkPath σ idx w ty path = some (q, el) → ∃ q0 el0 r, fieldsAt σ ty (fieldSteps path) = some (q0, el0) ∧
      q = q0 ++ r ∧ (path.all isField = true → r = [])
  | [], _, ty, _, q, h => by
    simp only [walkPath, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨[], ty, [], rfl, h.1.symm, fun _ => rfl⟩
  | .index _ :: _, _, ty, _, q, _ => ⟨[], ty, q, rfl, rfl, fun h => by cases h⟩
  | .payload _ _ :: _, _, ty, _, q, _ => ⟨[], ty, q, rfl, rfl, fun h => by cases h⟩
  | .field f :: rest, w, ty, el, q, h => by
    simp only [walkPath] at h
    cases hf : σ.field ty f with
    | none => rw [hf] at h; cases h
    | some e =>
      obtain ⟨i, el1⟩ := e
      rw [hf] at h
      dsimp only at h
      cases ha : w.at? [i] with
      | some w' =>
        rw [ha] at h
        obtain ⟨⟨p, t⟩, h1, h2⟩ := rel_map_some h
        cases h2
        obtain ⟨q0, el0, r, h3, h4, h5⟩ := walk_fields rest w' el1 el p h1
        refine ⟨i :: q0, el0, r, ?_, by rw [h4]; rfl, fun hall => h5 ?_⟩
        · show fieldsAt σ ty (f :: fieldSteps rest) = _
          simp only [fieldsAt, hf, h3, Option.map_some]
        · simpa [isField] using hall
      | none =>
        rw [ha] at h
        dsimp only at h
        split at h
        · next hr =>
          rw [Bool.and_eq_true] at hr
          cases List.isEmpty_iff.1 hr.1
          cases h
          refine ⟨[i], el1, [], ?_, rfl, fun _ => rfl⟩
          show fieldsAt σ ty [f] = _
          simp only [fieldsAt, hf, Option.map_some]
        · cases h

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

/-- A part at or below a place of fields can be replaced without changing the
integers along a path apart from the fields. -/
theorem leaf_fields_apart (laws : StateLaws σ) (hL : L.Nodup) {val : String → Int} :
    ∀ (fs : List String) (p q : List PathVal) (w w' : Owned) (y : Option Owned) (ty el : σ.Ty) (t r : Path),
      fieldsAt σ ty fs = some (t, el) → concrete L val (fs.map .field) = some p →
      w.setAt (t ++ r) y = some w' → isPrefix p q = false → isPrefix q p = false →
      leaf σ L q w' ty = leaf σ L q w ty
  | [], p, _, _, _, _, _, _, _, _, _, hc, _, h, _ => by
    cases hc
    cases h
  | f :: fs, p, q, w, w', y, ty, el, t, r, hf, hc, hw, h1, h2 => by
    obtain ⟨i, el1, t', hi, hfs, rfl⟩ := fieldsAt_cons hf
    simp only [List.map_cons, concrete, Label.ofStep, Option.bind_some] at hc
    cases hl : labelAt L (.field f) with
    | none => rw [hl] at hc; cases hc
    | some n =>
      cases hps : concrete L val (fs.map .field) with
      | none => rw [hl, hps] at hc; cases hc
      | some ps =>
        rw [hl, hps] at hc
        cases hc
        cases q with
        | nil => cases h2
        | cons s' q =>
          have hs : partStep L (.sel n) = some (.field f) := by simp only [partStep, labelAt_spec hl]
          have hp : ∀ u : Owned, (ObservationStep.field f).part σ u ty = some ([i], el1) := fun u => by
            simp only [ObservationStep.part, hi, Option.map_some]
          have hw' : w.setAt ([i] ++ (t' ++ r)) y = some w' := hw
          by_cases he : PathVal.sel n = s'
          · subst he
            have h1' : isPrefix ps q = false := by simpa [isPrefix] using h1
            have h2' : isPrefix q ps = false := by simpa [isPrefix] using h2
            rcases Writes.put_child (List.cons_ne_nil _ _) hw' with ⟨h3, _⟩ | ⟨a, b, h3, h4, _, h5⟩
            · cases fs with
              | nil =>
                cases hps
                cases h1'
              | cons g gs =>
                obtain ⟨_, _, _, _, _, rfl⟩ := fieldsAt_cons hfs
                cases h3
            · rw [leaf_step hs (hp w') h4, leaf_step hs (hp w) h3]
              exact leaf_fields_apart laws hL fs ps q a b y el1 el t' r hfs hps h5 h1' h2'
          · exact leaf_off laws hL hs (hp w) hw' he

theorem fieldsAt_ne {ty el : σ.Ty} {fs : List String} {t : Path} (h : fieldsAt σ ty fs = some (t, el))
    (hne : fs ≠ []) : t ≠ [] := by
  cases fs with
  | nil => exact absurd rfl hne
  | cons f fs =>
    obtain ⟨_, _, _, _, _, rfl⟩ := fieldsAt_cons h
    exact List.cons_ne_nil _ _

/-- The parts an entry takes from a call's content, all at or below a place of
fields, leave the integers along a path apart from the fields. -/
theorem fold_apart (laws : StateLaws σ) (hL : L.Nodup) {val : String → Int} {fs : List String} {p : List PathVal}
    {ty el : σ.Ty} {t : Path} (hf : fieldsAt σ ty fs = some (t, el)) (hne : fs ≠ [])
    (hc : concrete L val (fs.map .field) = some p) {at_ : Place → Option Path} {post : Owned} :
    ∀ (ps : List Place) (o w : Owned), (∀ x ∈ ps, ∃ r, at_ x = some (t ++ r)) →
      ps.foldlM (fun (acc : Owned) x => (at_ x).bind (post.takePart · acc)) o = some w →
      ∀ q, isPrefix p q = false → isPrefix q p = false → leaf σ L q w ty = leaf σ L q o ty
  | [], o, w, _, h, _, _, _ => by
    rw [List.foldlM_nil] at h
    cases (Option.some.inj h)
    rfl
  | x :: ps, o, w, hx, h, q, h1, h2 => by
    rw [List.foldlM_cons] at h
    obtain ⟨o1, h3, h4⟩ := rel_bind_some h
    rw [fold_apart laws hL hf hne hc ps o1 w (fun y hy => hx y (List.mem_cons_of_mem _ hy)) h4 q h1 h2]
    obtain ⟨r, hr⟩ := hx x List.mem_cons_self
    have h5 : (at_ x).bind (post.takePart · o) = some o1 := h3
    rw [hr] at h5
    have h6 : (if (t ++ r).isEmpty then some post else o.setAt (t ++ r) (post.at? (t ++ r))) = some o1 := h5
    rw [ite_eq_right] at h6
    · exact leaf_fields_apart laws hL fs p q o o1 _ ty el t r hf hc h6 h1 h2
    · intro he
      exact fieldsAt_ne hf hne (List.append_eq_nil_iff.1 (List.isEmpty_iff.1 he)).1

end Kernel.ObligationProblem
