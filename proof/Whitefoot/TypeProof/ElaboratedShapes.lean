import Whitefoot.TypeProof.BindingApplications

/-! # A full type has its written shape

The shape reader and the complete reader follow the same items. A written
type's elaboration therefore differs from its shape only by the function
arguments its nominals hold. -/

namespace Kernel.L3

open Modules (Site TyW)

variable {sc : NameScope} {pt : Point} {s : Site} {w : TyW} {t sh : Ty}

theorem elab_strip (read : elabTy sc pt s w = .ok t) : shapeTy sc pt s w = .ok (strip t) := by
  induction w generalizing t with
  | nil =>
    obtain ⟨_, shape, _⟩ := elab_shape read
    cases shape
  | cons tok rest ih =>
    cases t with
    | named d ts cs fs =>
      obtain ⟨q, n, _, items, xs, eq, plain, take, ⟨us, ds, gs, shape⟩, inner, rfl, rfl, rfl⟩ :=
        elab_named read
      cases eq
      have ex : Expands sc pt s [.name q n :: rest] [.nominal d xs] :=
        .nominal _ _ _ _ _ _ _ _ _ _ _ _ plain take shape inner
      have one := BindingProjection.expanded_shape ex (by intro _ _ _ h; cases h; exact plain) shape
      simp only [typeParts, typePart, Option.toList_some, List.append_nil, List.map_cons,
        List.map_nil, List.cons.injEq, and_true] at one
      rw [shape, one]
    | run p e =>
      rcases elab_run read with ⟨_, eq⟩ | ⟨q, n, _, items, dom, cls, xs, e', rfl, eq, get, take, _,
        shape, inner, one⟩
      · cases eq
        obtain ⟨u, eq, inner⟩ := elab_contiguous_inv read
        cases eq
        rw [strip_run]
        exact Scope.contiguous_shape (ih inner)
      · cases eq
        have parse := BindingProjection.parsed inner s
        have flat : items.flatten = rest := by simpa using Selection.partition_items take
        rw [flat, taken_count take] at parse
        have sub := parse.run (rest.length + 1) (Nat.lt_succ_self _) []
        obtain ⟨m, scanned⟩ := BindingProjection.scan_root shape
        simp only [BindingProjection.scan, List.length_cons, shapeItems, Bool.false_eq_true,
          ↓reduceIte, get] at scanned
        rw [StateT.run_bind, sub] at scanned
        change (Except.ok (([TArg.ty (namedTy (.target (.prelude "Run" dom) cls)
          (BindingProjection.project xs) sc)], []), []) : Except (Option Modules.Rejection) _) =
          .ok (([.ty (.run true e')], []), m) at scanned
        have same := TArg.ty.inj (List.cons.inj
          (Prod.mk.inj (Prod.mk.inj (Except.ok.inj scanned)).1).1).1
        have column := (BindingProjection.projected_columns xs).1
        rw [one] at column
        have value : namedTy (.target (.prelude "Run" dom) cls) (BindingProjection.project xs) sc =
            .run true (((BindingProjection.project xs).filterMap
              fun | .ty t => some t | _ => none).headD .unit) := rfl
        rw [value, column] at same
        rw [shape, ← same, strip_run]
        rfl
    | int | float | unit | param =>
      simp only [strip]
      exact (elab_atom (by intros; simp) (by intros; simp)).mp read

/-- The paged spelling reads as a paged run. -/
theorem elab_paged_run {q : Modules.Path} {n : Nat} {rest : TyW} {dom : Modules.Domain}
    {cls : DeclClass} (found : lookup sc (typeNameUse q pt s) = .ok (.target (.prelude "Run" dom) cls))
    (read : elabTy sc pt s (.name q n :: rest) = .ok t) : ∃ u, t = .run true u := by
  obtain ⟨dst, args, get, head⟩ := elabTy_name read
  rw [found] at get
  cases get
  have eq := Except.ok.inj (head.symm.trans (elab_strip read))
  cases t <;> simp only [namedTy, strip, reduceCtorEq] at eq
  obtain ⟨rfl, _⟩ := Ty.run.inj eq
  exact ⟨_, rfl⟩

/-- TYPE-8 judges a type with the shape's forms. -/
theorem form_of_shape (shape : shapeTy sc pt s w = .ok sh) :
    ∃ t, formTy sc pt s w = .ok t ∧ (t = sh ∨ strip t = sh) := by
  unfold formTy
  cases read : elabTy sc pt s w with
  | ok t => exact ⟨t, rfl, .inr (Except.ok.inj ((elab_strip read).symm.trans shape))⟩
  | error e =>
    cases e with
    | none => exact ⟨sh, shape, .inl rfl⟩
    | some r => rw [elab_error.mp read] at shape; cases shape

theorem shape_of_form (form : formTy sc pt s w = .ok t) :
    ∃ sh, shapeTy sc pt s w = .ok sh ∧ (t = sh ∨ strip t = sh) := by
  unfold formTy at form
  cases read : elabTy sc pt s w with
  | ok u => rw [read] at form; cases form; exact ⟨_, elab_strip read, .inr rfl⟩
  | error e =>
    rw [read] at form
    cases e with
    | none => exact ⟨t, form, .inl rfl⟩
    | some => cases form

theorem form_of_elab (read : elabTy sc pt s w = .ok t) : formTy sc pt s w = .ok t := by
  simp only [formTy, read]

variable {inv : Inventory}

/-- A type and its shape have forms without a placement together. -/
theorem noPlaceForms_shape (rel : t = sh ∨ strip t = sh) :
    noPlaceForms inv t = [] ↔ noPlaceForms inv sh = [] := by
  rcases rel with rfl | rfl
  · exact Iff.rfl
  · rw [noPlaceForms_strip, List.map_eq_nil_iff]

theorem argumentForms_shape (rel : t = sh ∨ strip t = sh) :
    argumentForms inv t = [] ↔ argumentForms inv sh = [] := by
  rcases rel with rfl | rfl
  · exact Iff.rfl
  · rw [argumentForms_strip, List.map_eq_nil_iff]

/-- The forms of a written type are its shape's. -/
theorem noPlaceForms_written (shape : shapeTy sc pt s w = .ok sh)
    (clear : ∀ t, formTy sc pt s w = .ok t → noPlaceForms inv t = []) : noPlaceForms inv sh = [] := by
  obtain ⟨t, form, rel⟩ := form_of_shape shape
  exact (noPlaceForms_shape rel).mp (clear t form)

theorem argumentForms_written (shape : shapeTy sc pt s w = .ok sh)
    (clear : ∀ t, formTy sc pt s w = .ok t → argumentForms inv t = []) : argumentForms inv sh = [] := by
  obtain ⟨t, form, rel⟩ := form_of_shape shape
  exact (argumentForms_shape rel).mp (clear t form)

end Kernel.L3
