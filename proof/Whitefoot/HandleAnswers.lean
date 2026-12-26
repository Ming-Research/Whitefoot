import Whitefoot.HandlePremises
import Whitefoot.ConcurrencyProof.HandleLeaves

/-!
# What a view answers about shared handles, from the types of its places

`ViewsTellHandles` (`HandlePremises.lean`) reads the answers of
`Judges.holdsHandle` against the store. They are right where three facts hold,
each about types:

* the answers follow the types of the view's places (`AnswersFollowTypes`)
  [PAR-1, TYPE-12];
* a handle of a shared object lies in the store only where the declared type
  of the root has a shared handle (`SharedHandlesTyped`) [SHARE-1];
* each write a taken member makes outside its own storage is covered by a write
  of its view whose place has, in the store, the type the view gives it
  (`WritesTyped`).

`viewsTellHandles_of_types` puts them together, for a member the judgment
permits: none of its view's writes may then reach a shared handle.
-/

namespace Kernel

section Types
variable {Ty : Type} (tc : TypeCells Ty)

/-- Type `u` is that of a place at or under one of type `t`: `t` itself, or
the type of a field, a payload field, an element or an entry, at any depth. No
step leaves a handle, whose object is a root of its own [OWN-15, PAR-1]. -/
inductive TypeReaches : Ty → Ty → Prop
  | refl (t : Ty) : TypeReaches t t
  | step {t v u : Ty} : tc.handle t = false → v ∈ tc.fields t ++ (tc.variants t).flatten ++ (tc.elem t).toList →
      TypeReaches v u → TypeReaches t u

/-- A place of type `t`, or a place under it, has the type of a handle of a
shared object. -/
def TypeCells.HoldsShared (t : Ty) : Prop := ∃ u, TypeReaches tc t u ∧ (tc.state u).isSome = true

end Types

section Statements
variable {C P Q Ty : Type} [Code C P]

/-- `holdsHandle` is false only of a place whose type, `typeOf`, holds no
shared handle, and of a place that is not resolved only where no root a member
may write outside itself has a type that holds one [PAR-1, TYPE-12]. -/
structure AnswersFollowTypes (J : Judges Q) (tc : TypeCells Ty) (typeOf : Q → Option Ty) (outside : Ty → Prop) :
    Prop where
  resolved : ∀ q, J.holdsHandle (some q) = false → ∃ t, typeOf q = some t ∧ ¬ tc.HoldsShared t
  unresolved : J.holdsHandle none = false → ∀ t, outside t → ¬ tc.HoldsShared t

/-- Under a root of a declared type, a handle of a shared object lies only at
a place whose type is a shared handle's [SHARE-1, TYPE-12]. -/
def SharedHandlesTyped (tc : TypeCells Ty) (rootTy : Machine P → Root → Option Ty) (m : Machine P) : Prop :=
  ∀ (p : Place) (o : ObjId) (v : Owned) (t : Ty), rootTy m p.root = some t → m.store.root? p.root = some (.owned v) →
    v.at? p.path = some (.handle o) → m.holdsShared (.owned (.handle o)) = true →
    ∃ u, typeAtPath tc t v p.path = some u ∧ tc.handle u = true ∧ (tc.state u).isSome = true

/-- Each write a taken member makes outside its own storage is under a root
of a declared type, and a write of its view covers it: one of a place that is
not resolved, or one whose place has the type the view gives it in the store
before the step. -/
def WritesTyped (c : C) (env : Env) (V : Views Q) (den : Denotes Q) (tc : TypeCells Ty)
    (typeOf : Q → Option Ty) (outside : Ty → Prop) (rootTy : Machine P → Root → Option Ty) (m : Machine P) : Prop :=
  ∀ (m₀ m₁ : Machine P) (s : StepSource) (y : StrandId) (k : MemberKey) (i : Nat) (e : Event) (a : Access),
    Reaches c env (Machine.start c) m₀ → stepAt c env m₀ s = some m₁ → Reaches c env m₁ m →
    (y, k) ∈ m₀.members → k.taken = true → y <+: e.origin →
    m₀.trace.size ≤ i → m₁.trace[i]? = some e → e.kind = .access a → a.writes = true →
    m₁.objectReleaseAt i = false → ¬ OwnRoot y a.place.root →
    ∃ t, rootTy m₀ a.place.root = some t ∧ outside t ∧
      ∃ u ∈ ((V k.origin k.site).member k.index).accesses, u.own = false ∧ u.use.writes = true ∧
        (u.place = none ∨ ∃ q x, u.place = some q ∧ den k.origin k.site k.index q x ∧ x.covers a.place = true ∧
          ∀ v, m₀.store.root? a.place.root = some (.owned v) → typeAtPath tc t v x.path = typeOf q)

/-- No member of the views defines a binding. -/
def ViewsDefineNothing (V : Views Q) : Prop :=
  ∀ o n i, ∀ u ∈ ((V o n).member i).accesses, u.defines = false

/-- No write of a taken member's view may reach a shared handle, as the
judgment asks of a member it permits [PAR-1]. -/
def TakenWriteNoHandle (J : Judges Q) (V : Views Q) (m : Machine P) : Prop :=
  ∀ (y : StrandId) (k : MemberKey), (y, k) ∈ m.members → k.taken = true →
    J.writesHandle ((V k.origin k.site).member k.index) = false

end Statements

namespace HandleAnswers
variable {Ty : Type} {tc : TypeCells Ty}

theorem partTy_mem {t u : Ty} {v : Owned} {i : Nat} (h : partTy tc t v i = some u) :
    u ∈ tc.fields t ++ (tc.variants t).flatten ++ (tc.elem t).toList := by
  cases v with
  | agg heap tag parts =>
    cases hv : tc.variants t with
    | nil =>
      simp only [partTy, hv] at h
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_of_getElem? h))
    | cons a l =>
      simp only [partTy, hv] at h
      cases at_ : (a :: l)[tag]? with
      | none =>
        rw [at_] at h
        simp at h
      | some fs =>
        rw [at_] at h
        exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatten.mpr ⟨fs, List.mem_of_getElem? at_, List.mem_of_getElem? h⟩))
  | _ => simp [partTy] at h

theorem elem_mem {t u : Ty} (h : tc.elem t = some u) :
    u ∈ tc.fields t ++ (tc.variants t).flatten ++ (tc.elem t).toList :=
  List.mem_append_right _ (by simp [h])

/-- A step under a place of type `t`. -/
theorem steps_handle {t u : Ty} {v : Owned} {i : Nat} {l : Path} (h : typeAtPath tc t v (i :: l) = some u) :
    tc.handle t = false := (Bool.or_eq_false_iff.mp (typeAtPath_steps h)).2

/-- The type at a path is reached from the type at its start. -/
theorem reaches : ∀ (n : Nat) (p : Path) (t u : Ty) (v : Owned), p.length ≤ n →
    typeAtPath tc t v p = some u → TypeReaches tc t u
  | _, [], t, u, v, _, h => by
    simp only [typeAtPath, Option.some.injEq] at h
    exact h ▸ .refl t
  | 0, _ :: _, _, _, _, le, _ => by simp at le
  | n + 1, [i], t, u, v, _, h => by
    have plain := steps_handle h
    have free := typeAtPath_steps h
    simp only [typeAtPath, free, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · cases h
    · exact .step plain (partTy_mem h) (.refl u)
  | n + 1, i :: j :: rest, t, u, v, le, h => by
    have plain := steps_handle h
    have free := typeAtPath_steps h
    simp only [List.length_cons] at le
    simp only [typeAtPath, free, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · next e isElem =>
      split at h
      · split at h
        · cases h
          exact .step plain (elem_mem isElem) (.refl _)
        · obtain ⟨w, _, inner⟩ := Option.bind_eq_some_iff.mp h
          exact .step plain (elem_mem isElem) (reaches n rest e u w (by omega) inner)
      · cases h
    · obtain ⟨ft, part, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨w, _, inner⟩ := Option.bind_eq_some_iff.mp h
      exact .step plain (partTy_mem part) (reaches n (j :: rest) ft u w (by simp only [List.length_cons]; omega) inner)

/-- The type at a longer path is the type at the rest of it, from the value
and the type at the shorter one. -/
theorem split_at : ∀ (n : Nat) (p r : Path) (t t' u : Ty) (v w : Owned), p.length ≤ n →
    typeAtPath tc t v p = some t' → v.at? p = some w → typeAtPath tc t v (p ++ r) = some u →
    typeAtPath tc t' w r = some u
  | _, [], r, t, t', u, v, w, _, first, here, whole => by
    simp only [typeAtPath, Option.some.injEq] at first
    simp only [Owned.at?, Option.some.injEq] at here
    subst first
    subst here
    exact whole
  | 0, _ :: _, _, _, _, _, _, _, le, _, _, _ => by simp at le
  | n + 1, [i], r, t, t', u, v, w, _, first, here, whole => by
    have free := typeAtPath_steps first
    cases r with
    | nil =>
      rw [List.append_nil, first] at whole
      simpa only [typeAtPath] using whole
    | cons j rest =>
      simp only [typeAtPath, free, Bool.false_eq_true, ↓reduceIte] at first
      split at first
      · cases first
      · next plain =>
        simp only [List.cons_append, List.nil_append, typeAtPath, free, Bool.false_eq_true, ↓reduceIte, plain,
          first, here, Option.bind_some] at whole
        exact whole
  | n + 1, i :: j :: rest, r, t, t', u, v, w, le, first, here, whole => by
    have free := typeAtPath_steps first
    simp only [List.length_cons] at le
    simp only [typeAtPath, free, Bool.false_eq_true, ↓reduceIte] at first
    simp only [List.cons_append, typeAtPath, free, Bool.false_eq_true, ↓reduceIte] at whole
    split at first
    · next e isElem =>
      simp only [isElem] at whole
      split at first
      · next slots =>
        simp only [slots, ↓reduceIte] at whole
        cases rest with
        | nil =>
          simp only [List.isEmpty_nil, ↓reduceIte, Option.some.injEq] at first
          subst first
          cases r with
          | nil =>
            simp only [List.nil_append, List.isEmpty_nil, ↓reduceIte, Option.some.injEq] at whole
            simp only [typeAtPath, whole]
          | cons a l =>
            simp only [List.nil_append, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, here,
              Option.bind_some] at whole
            exact whole
        | cons a l =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at first
          simp only [List.cons_append, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at whole
          obtain ⟨w', at_, inner⟩ := Option.bind_eq_some_iff.mp first
          simp only [at_, Option.bind_some] at whole
          have below : w'.at? (a :: l) = some w := by
            have cut := rel_at?_append v [i, j] (a :: l)
            rw [at_, Option.bind_some] at cut
            exact cut.symm.trans here
          exact split_at n (a :: l) r e t' u w' w (by omega) inner below whole
      · cases first
    · next plain =>
      simp only [plain] at whole
      obtain ⟨ft, part, first⟩ := Option.bind_eq_some_iff.mp first
      obtain ⟨w', at_, inner⟩ := Option.bind_eq_some_iff.mp first
      simp only [part, at_, Option.bind_some] at whole
      have below : w'.at? (j :: rest) = some w := by
        have cut := rel_at?_append v [i] (j :: rest)
        rw [at_, Option.bind_some] at cut
        exact cut.symm.trans here
      exact split_at n (j :: rest) r ft t' u w' w (by simp only [List.length_cons]; omega) inner below whole

end HandleAnswers

/-- The views tell the handles of shared objects, where their answers follow
the types of their places, the store's handles lie at the types of handles,
and each write of a permitted member is covered at its type. -/
theorem viewsTellHandles_of_types {C P Q Ty : Type} [Code C P] {c : C} {env : Env} {J : Judges Q}
    {V : Views Q} {den : Denotes Q} {tc : TypeCells Ty} {typeOf : Q → Option Ty} {outside : Ty → Prop}
    {rootTy : Machine P → Root → Option Ty} {m : Machine P} (answers : AnswersFollowTypes J tc typeOf outside)
    (plain : ViewsDefineNothing V)
    (typed : ∀ m₀ m₁ src, Reaches c env (Machine.start c) m₀ → stepAt c env m₀ src = some m₁ →
      Reaches c env m₁ m → SharedHandlesTyped tc rootTy m₀ ∧ TakenWriteNoHandle J V m₀)
    (writes : WritesTyped c env V den tc typeOf outside rootTy m) : ViewsTellHandles c env J V den m := by
  intro m₀ m₁ s y k i e a reach step rest member taken under fresh record kind wr release far _ _ _ _ q o over leaf
  obtain ⟨handles, clear⟩ := typed m₀ m₁ s reach step rest
  obtain ⟨t, root, out, u, listed, own, use, place⟩ :=
    writes m₀ m₁ s y k i e a reach step rest member taken under fresh record kind wr release far
  have no : J.holdsHandle u.place = false := by
    cases answer : J.holdsHandle u.place with
    | false => rfl
    | true =>
      have yes : J.writesHandle ((V k.origin k.site).member k.index) = true :=
        List.any_eq_true.mpr ⟨u, listed, by simp [own, use, plain _ _ _ u listed, answer]⟩
      rw [clear y k member taken] at yes
      cases yes
  refine Bool.eq_false_iff.mpr fun shared => ?_
  obtain ⟨v, stored, inside⟩ := rel_get?_owned (s := m₀.store) (r := q.root) (path := q.path) leaf
  have same : a.place.root = q.root := by
    simp only [Place.overlaps, Bool.or_eq_true] at over
    rcases over with h | h
    · exact (ov_covers_iff.mp h).1.symm
    · exact (ov_covers_iff.mp h).1
  rw [same] at root
  obtain ⟨ut, here, isHandle, isShared⟩ := handles q o v t root stored inside shared
  rcases place with none_ | ⟨p, x, eq, _, covers, atx⟩
  · rw [none_] at no
    exact answers.unresolved no t out ⟨ut, HandleAnswers.reaches _ _ _ _ _ (Nat.le_refl _) here, isShared⟩
  · rw [eq] at no
    obtain ⟨tp, isTp, free⟩ := answers.resolved p no
    have atx := (atx v (same ▸ stored)).trans isTp
    have px := (ov_covers_iff.mp covers).2
    have cmp : x.path <+: q.path ∨ q.path <+: x.path := by
      simp only [Place.overlaps, Bool.or_eq_true] at over
      rcases over with h | h
      · exact .inl (px.trans (ov_covers_iff.mp h).2)
      · exact List.prefix_or_prefix_of_prefix px (ov_covers_iff.mp h).2
    rcases cmp with ⟨r, path⟩ | ⟨r, path⟩
    · rw [← path] at here inside
      rw [rel_at?_append] at inside
      obtain ⟨w, atw, _⟩ := Option.bind_eq_some_iff.mp inside
      exact free ⟨ut, HandleAnswers.reaches _ _ _ _ _ (Nat.le_refl _)
        (HandleAnswers.split_at _ _ r _ _ _ _ _ (Nat.le_refl _) atx atw here), isShared⟩
    · rw [← path] at atx
      have rest := HandleAnswers.split_at _ _ r _ _ _ _ _ (Nat.le_refl _) here inside atx
      cases r with
      | nil =>
        simp only [typeAtPath, Option.some.injEq] at rest
        exact free ⟨ut, rest ▸ .refl _, isShared⟩
      | cons j l =>
        have closed := HandleAnswers.steps_handle rest
        rw [isHandle] at closed
        cases closed

end Kernel
