module

public import Whitefoot.HandlePremises
public import Whitefoot.SourceCopies
public import Whitefoot.SourceLaunches
public import Whitefoot.ConcurrencyProof.HandleLeaves
public import Whitefoot.ConcurrencyProof.LaunchAccesses
public import Whitefoot.ConcurrencyProof.SerialBelow

/-!
# The premises on handles that the views give, of a source's code

`HandleViewsFaithful` (`HandlePremises.lean`) asks two facts of the views and
places of an execution's sites. This file gives both of a source's code with
sites (`SiteCode`), at the views and places read at each launch (`viewsAt`,
`denotesAt`).

`LaunchValuesCovered` holds of every such code
(`siteCode_launchValuesCovered`): the row of a site hands each member
references to the caller's bindings and no value. The member's own row
evaluates its call's arguments, so their consumption is an access of the
member, which `ViewsTellHandles` speaks of.

`ViewsTellHandles` compares the answers of `Judges.holdsHandle` with the store.
The answers are about types, so it follows (`siteCode_viewsTellHandles`)
where:

* the answers follow the types of the view's places (`AnswersFollowTypes`), a
  condition on the reader of the source [PAR-1, TYPE-12];
* each write a taken member makes outside its own storage is covered by a write
  of its view whose place has, in the store, the type the view gives it
  (`MemberWritesTyped`);
* a handle of a shared object lies in the store only at a place whose type is
  a shared handle's (`HandlesLieAtHandleTypes`) [SHARE-1];
* the judgment permits each launch that is taken (`PermittedLaunches`), so no
  write of a taken member's view may reach a shared handle
  (`takenWritesNoHandle`).

`siteCode_handleViews` gives both facts at one pair of views and places. All
three hold whatever the entry receives (`Started`).
-/

@[expose] public section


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
shared handle, and of an access with no place only where no root a member may
write outside itself has a type that holds one (`outside`) [PAR-1, TYPE-12]. A
reader that knows the type of a place it does not resolve can give the access
a place that carries only the type. -/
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

/-- Path `path` of a value `v` of type `t` leads to a descriptor word of a
storage. No part of a type is such a word, so `typeAtPath` gives it none
[TYPE-2, WIN-1]. -/
def DescriptorWordAt (tc : TypeCells Ty) (t : Ty) (v : Owned) (path : Path) : Prop :=
  ∃ base i s, path = base ++ [i] ∧ i < Layout.slots ∧ typeAtPath tc t v base = some s ∧
    (tc.elem s).isSome = true ∧ tc.handle s = false

/-- Each write a taken member makes outside its own storage is under a root
of a declared type, and a write of its view covers it: one with no place, or
one whose place, in the store before the step, is a part of the type the view
gives it, or a descriptor word where that is the type of a word. The second
case is a member's write of a window's length [WIN-1]. Where the covering
access defines its binding, as that of a `let` statement does, the binding holds
nothing before the step, so no handle is written over. -/
def WritesTyped (c : C) (env : Env) (V : Views Q) (den : Denotes Q) (tc : TypeCells Ty)
    (typeOf : Q → Option Ty) (outside : Ty → Prop) (rootTy : Machine P → Root → Option Ty) (m : Machine P) : Prop :=
  ∀ (m₀ m₁ : Machine P) (s : StepSource) (y : StrandId) (k : MemberKey) (i : Nat) (e : Event) (a : Access),
    Reaches c env (Machine.start c) m₀ → stepAt c env m₀ s = some m₁ → Reaches c env m₁ m →
    (y, k) ∈ m₀.members → k.taken = true → y <+: e.origin →
    m₀.trace.size ≤ i → m₁.trace[i]? = some e → e.kind = .access a → a.writes = true →
    m₁.objectReleaseAt i = false → ¬ OwnRoot y a.place.root →
    ∃ t, rootTy m₀ a.place.root = some t ∧ outside t ∧
      ∃ u ∈ ((V k.origin k.site).member k.index).accesses, u.own = false ∧ u.use.writes = true ∧
        (u.defines = true → m₀.store.root? a.place.root = none) ∧ (u.place = none ∨ ∃ q x, u.place = some q ∧ den k.origin k.site k.index q x ∧ x.covers a.place = true ∧
          ∀ v, m₀.store.root? a.place.root = some (.owned v) →
            typeAtPath tc t v x.path = typeOf q ∨ (typeOf q = some tc.word ∧ DescriptorWordAt tc t v x.path))

/-- No write of a taken member's view may reach a shared handle, as the
judgment asks of a member it permits [PAR-1]. -/
def TakenWritesNoHandle (J : Judges Q) (V : Views Q) (m : Machine P) : Prop :=
  ∀ (y : StrandId) (k : MemberKey), (y, k) ∈ m.members → k.taken = true →
    J.writesHandle ((V k.origin k.site).member k.index) = false

variable (c : C) (env : Env)

/-- `WritesTyped` at the views and places read at each launch, of every
execution before its race. -/
def MemberWritesTyped (views : P → SiteView Q) (den : Machine P → Frame P → PlaceReading Q)
    (tc : TypeCells Ty) (typeOf : Q → Option Ty) (outside : Ty → Prop)
    (rootTy : Machine P → Root → Option Ty) : Prop :=
  AfterRaceFree c env fun m =>
    WritesTyped c env (viewsAt c views m) (denotesAt c env den m) tc typeOf outside rootTy m

/-- `SharedHandlesTyped` at each machine an execution takes a step from,
before its race. -/
def HandlesLieAtHandleTypes (tc : TypeCells Ty) (rootTy : Machine P → Root → Option Ty) : Prop :=
  AfterRaceFree c env fun m : Machine P => ∀ m₀ m₁ src, Reaches c env (Machine.start c) m₀ →
    stepAt c env m₀ src = some m₁ → Reaches c env m₁ m → SharedHandlesTyped tc rootTy m₀

end Statements

namespace SourceHandles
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

/-- A path that goes on under a descriptor word, or stops at it, leads to no
part of a type. -/
theorem word_none {t e : Ty} {v : Owned} {i : Nat} (elem : tc.elem t = some e) (word : i < Layout.slots) :
    ∀ r : Path, typeAtPath tc t v (i :: r) = none
  | [] => by simp [typeAtPath, elem]
  | _ :: _ => by simp [typeAtPath, elem, Nat.ne_of_lt word]

/-- No handle lies at a descriptor word, above it or under it. -/
theorem word_apart {t u : Ty} {v leaf : Owned} {x p : Path} (word : DescriptorWordAt tc t v x)
    (cmp : x <+: p ∨ p <+: x) (inside : v.at? p = some leaf) (here : typeAtPath tc t v p = some u)
    (isHandle : tc.handle u = true) : False := by
  obtain ⟨base, i, s, rfl, low, atBase, elem, plain⟩ := word
  obtain ⟨e, elem⟩ := Option.isSome_iff_exists.mp elem
  have under : base ++ [i] <+: p → False := by
    rintro ⟨r, rfl⟩
    rw [List.append_assoc] at here inside
    rw [rel_at?_append] at inside
    obtain ⟨w, atw, _⟩ := Option.bind_eq_some_iff.mp inside
    have rest := split_at _ _ _ _ _ _ _ _ (Nat.le_refl _) atBase atw here
    rw [List.singleton_append, word_none elem low] at rest
    cases rest
  rcases cmp with below | above
  · exact under below
  · rcases List.prefix_concat_iff.mp above with same | ⟨r, eq⟩
    · exact under (same ▸ List.prefix_refl _)
    · rw [← eq] at atBase
      have rest := split_at _ _ _ _ _ _ _ _ (Nat.le_refl _) here inside atBase
      cases r with
      | nil =>
        simp only [typeAtPath, Option.some.injEq] at rest
        rw [rest, plain] at isHandle
        cases isHandle
      | cons j l =>
        have closed := steps_handle rest
        rw [isHandle] at closed
        cases closed

end SourceHandles

section Composition
variable {C P Q Ty : Type} [Code C P] {c : C} {env : Env} {J : Judges Q}

/-- The views tell the handles of shared objects, where their answers follow
the types of their places, the store's handles lie at the types of handles,
and each write of a permitted member is covered at its type. -/
theorem viewsTellHandles_of_types {V : Views Q} {den : Denotes Q} {tc : TypeCells Ty} {typeOf : Q → Option Ty}
    {outside : Ty → Prop} {rootTy : Machine P → Root → Option Ty} {m : Machine P}
    (answers : AnswersFollowTypes J tc typeOf outside)
    (typed : ∀ m₀ m₁ src, Reaches c env (Machine.start c) m₀ → stepAt c env m₀ src = some m₁ →
      Reaches c env m₁ m → SharedHandlesTyped tc rootTy m₀ ∧ TakenWritesNoHandle J V m₀)
    (writes : WritesTyped c env V den tc typeOf outside rootTy m) : ViewsTellHandles c env J V den m := by
  intro m₀ m₁ s y k i e a reach step rest member taken under fresh record kind wr release far _ _ _ _ q o over leaf
  obtain ⟨handles, clear⟩ := typed m₀ m₁ s reach step rest
  obtain ⟨t, root, out, u, listed, own, use, new, place⟩ :=
    writes m₀ m₁ s y k i e a reach step rest member taken under fresh record kind wr release far
  refine Bool.eq_false_iff.mpr fun shared => ?_
  obtain ⟨v, stored, inside⟩ := rel_get?_owned (s := m₀.store) (r := q.root) (path := q.path) leaf
  have same : a.place.root = q.root := by
    simp only [Place.overlaps, Bool.or_eq_true] at over
    rcases over with h | h
    · exact (ov_covers_iff.mp h).1.symm
    · exact (ov_covers_iff.mp h).1
  have plain : u.defines = false := by
    cases defines : u.defines with
    | false => rfl
    | true =>
      have nothing := new defines
      rw [same, stored] at nothing
      cases nothing
  have no : J.holdsHandle u.place = false := by
    cases answer : J.holdsHandle u.place with
    | false => rfl
    | true =>
      have yes : J.writesHandle ((V k.origin k.site).member k.index) = true :=
        List.any_eq_true.mpr ⟨u, listed, by simp [own, use, plain, answer]⟩
      rw [clear y k member taken] at yes
      cases yes
  rw [same] at root
  obtain ⟨ut, here, isHandle, isShared⟩ := handles q o v t root stored inside shared
  rcases place with none_ | ⟨p, x, eq, _, covers, atx⟩
  · rw [none_] at no
    exact answers.unresolved no t out ⟨ut, SourceHandles.reaches _ _ _ _ _ (Nat.le_refl _) here, isShared⟩
  · rw [eq] at no
    obtain ⟨tp, isTp, free⟩ := answers.resolved p no
    have px := (ov_covers_iff.mp covers).2
    have cmp : x.path <+: q.path ∨ q.path <+: x.path := by
      simp only [Place.overlaps, Bool.or_eq_true] at over
      rcases over with h | h
      · exact .inl (px.trans (ov_covers_iff.mp h).2)
      · exact List.prefix_or_prefix_of_prefix px (ov_covers_iff.mp h).2
    rcases atx v (same ▸ stored) with part | ⟨_, word⟩
    · have atx := part.trans isTp
      rcases cmp with ⟨r, path⟩ | ⟨r, path⟩
      · rw [← path] at here inside
        rw [rel_at?_append] at inside
        obtain ⟨w, atw, _⟩ := Option.bind_eq_some_iff.mp inside
        exact free ⟨ut, SourceHandles.reaches _ _ _ _ _ (Nat.le_refl _)
          (SourceHandles.split_at _ _ r _ _ _ _ _ (Nat.le_refl _) atx atw here), isShared⟩
      · rw [← path] at atx
        have rest := SourceHandles.split_at _ _ r _ _ _ _ _ (Nat.le_refl _) here inside atx
        cases r with
        | nil =>
          simp only [typeAtPath, Option.some.injEq] at rest
          exact free ⟨ut, rest ▸ .refl _, isShared⟩
        | cons j l =>
          have closed := SourceHandles.steps_handle rest
          rw [isHandle] at closed
          cases closed
    · exact SourceHandles.word_apart word cmp inside here isHandle

/-- Where the judgment permits each taken launch and each launch fits its
view, a taken member's view has no write that may reach a shared handle: the
judgment bars such a member (`Member.barred`) [PAR-1]. -/
theorem takenWritesNoHandle {views : P → SiteView Q} {den : Machine P → Frame P → PlaceReading Q}
    (permitted : PermittedLaunches c env J views (Machine.start c))
    (fits : LaunchesFitTheirViews c env J views den) {w m m₀ : Machine P} {src : StepSource}
    (reach : Reaches c env (Machine.start c) w) (free : ¬ Race w.trace) (step : stepAt c env w src = some m)
    (start : Reaches c env (Machine.start c) m₀) (path : Reaches c env m₀ m) :
    TakenWritesNoHandle J (viewsAt c views m) m₀ := by
  intro y k member taken
  obtain ⟨b, launch, starts, _⟩ := LaunchAccesses.sharedLaunch start member member taken taken rfl rfl
  obtain ⟨before, present, run, pending, ⟨fs, frames⟩, ⟨evs, row⟩, choice, first, rest⟩ := launch
  have passed : PassesThrough c env m b.before :=
    ⟨before, .step _ _ _ (.strand b.starter.id) first (Lineage.append rest path)⟩
  have fit := (fits w m src reach free step b.before b.starter b.frame fs b.store evs b.entries b.cells b.next
    passed (List.mem_of_find?_eq_some present) run pending frames row).1
  rw [choice] at fit
  have open_ := SiteView.unbarred _ J fit
    (LaunchViews.permittedChoice_viewsAt permitted (reach.tail step) _ _ choice) starts.2.2.2.1
  rw [starts.2.1, starts.1]
  cases answer : J.writesHandle
      ((viewsAt c views m b.frame.origin (b.before.counts b.frame.origin).sites).member k.index) with
  | false => rfl
  | true => simp [Member.barred, answer] at open_

/-- `ViewsTellHandles` at the views and places read at each launch, from the
named parts and the fit of the launches. -/
theorem viewsTellHandles {views : P → SiteView Q} {den : Machine P → Frame P → PlaceReading Q}
    {tc : TypeCells Ty} {typeOf : Q → Option Ty} {outside : Ty → Prop} {rootTy : Machine P → Root → Option Ty}
    (answers : AnswersFollowTypes J tc typeOf outside)
    (writes : MemberWritesTyped c env views den tc typeOf outside rootTy)
    (handles : HandlesLieAtHandleTypes c env tc rootTy)
    (permitted : PermittedLaunches c env J views (Machine.start c))
    (fits : LaunchesFitTheirViews c env J views den) :
    AfterRaceFree c env fun m => ViewsTellHandles c env J (viewsAt c views m) (denotesAt c env den m) m := by
  intro w m src reach free step
  refine viewsTellHandles_of_types answers ?_ (writes w m src reach free step)
  intro m₀ m₁ s start first rest
  exact ⟨handles w m src reach free step m₀ m₁ s start first rest,
    takenWritesNoHandle permitted fits reach free step start (.step _ _ _ s first rest)⟩

end Composition

/-! ## A source's code with sites -/

/-- A launching point holds references alone. -/
theorem SourcePt.refs_isRef (pt : SourcePt) : ∀ x ∈ pt.refs, x.2.targets.isSome = true := by
  intro x hx
  unfold SourcePt.refs at hx
  split at hx
  · have ok := (List.mem_filter.mp hx).2
    simp only [Bool.and_eq_true] at ok
    exact ok.1.1
  · cases hx

/-- A reference carries no handle. -/
private theorem ref_noHandle {P : Type} {m : Machine P} {h : Held} (isRef : h.targets.isSome = true)
    (shared : m.holdsShared h = true) : False := by
  cases h with
  | owned _ => simp [Held.targets] at isRef
  | ref _ _ | range _ _ _ => simp [Machine.holdsShared, Held.handleList] at shared

/-- A site's entry gives its member references alone. -/
theorem siteMember_refs {prm : RowParams} {src : Source} {s : SourceSite} {f : SourceFn}
    {inside : Option MemberAt} {act : ActId} {refs : List (String × Held)} {p : SPos}
    {entry : SourcePt × List (String × Held)} (given : ∀ x ∈ refs, x.2.targets.isSome = true)
    (h : siteMember prm src s f inside act refs p = .ok entry) :
    ∀ arg ∈ entry.2, arg.2.targets.isSome = true := by
  unfold siteMember at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h
       intro arg listed
       rcases List.mem_append.mp listed with listed | listed
       · simp only [memberBindings, MemberAt.inputs, List.mem_map] at listed
         obtain ⟨_, _, rfl⟩ := listed
         rfl
       · exact given arg listed)

/-- A launch of a source's code hands its members no handle, whatever the
views: it gives them references and, in a counted loop, a value of the binder,
and each member's own rows read what they name. -/
theorem siteCode_launchValuesCovered {Q : Type} (c : Started SiteCode) (env : Env) (J : Judges Q) (V : Views Q)
    (den : Denotes Q) (m : Machine SourcePt) : LaunchValuesCovered c env J V den m := by
  intro _ _ _ _ _ _ _ _ _ _ entry arg _ _ _ _ _ row _ at_ given shared
  obtain ⟨s, _, ⟨_, _, made⟩, _⟩ := SiteCode.launch_row (c := c.code) row
  have mem := List.mem_of_getElem? at_
  have loop : (∃ pi, ∃ inputs : List (String × Held), (∀ a ∈ inputs, a.2.targets.isSome = true) ∧
      ∃ v : Int, entry.2 = (loopBinder pi s.first, Held.owned (.int 64 false v)) :: inputs) → False := by
    rintro ⟨_, inputs, refs, v, eq⟩
    rw [eq] at given
    rcases List.mem_cons.mp given with rfl | given
    · simp [Machine.holdsShared, Held.handleList, Owned.handles] at shared
    · exact ref_noHandle (refs arg given) shared
  cases form : s.form with
  | run =>
    simp only [form] at made
    obtain ⟨_, _, made⟩ := SourceCopies.mapM_ok_mem made entry mem
    exact (ref_noHandle (siteMember_refs (SourcePt.refs_isRef _) made arg given) shared).elim
  | loop | certified =>
    simp only [form] at made
    obtain ⟨pi, _, each⟩ := made
    refine (loop ⟨pi.stmt, _, ?_, each entry mem⟩).elim
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
      rfl
    · exact SourcePt.refs_isRef _ a ha

section Source
variable {Q Ty : Type} {c : Started SiteCode} {env : Env} {J : Judges Q} {views : SourcePt → SiteView Q}
  {den : Machine SourcePt → Frame SourcePt → PlaceReading Q} {tc : TypeCells Ty} {typeOf : Q → Option Ty}
  {outside : Ty → Prop} {rootTy : Machine SourcePt → Root → Option Ty}

/-- The views of a source's sites tell the handles of shared objects, one step
from every machine of an execution whose trace has no race. -/
theorem siteCode_viewsTellHandles (answers : AnswersFollowTypes J tc typeOf outside)
    (writes : MemberWritesTyped c env views den tc typeOf outside rootTy)
    (handles : HandlesLieAtHandleTypes c env tc rootTy)
    (permitted : PermittedLaunches c env J views (Machine.start c)) (formed : SitesFormed c.code)
    (read : ViewsHaveTheirMembers c.code J views) (cells : CellsStandForThemselves c env views den)
    (positions : LaunchWordsApart c env J views den) :
    AfterRaceFree c env fun m => ViewsTellHandles c env J (viewsAt c views m) (denotesAt c env den m) m :=
  viewsTellHandles answers writes handles permitted (siteCode_launchesFit formed read den cells positions)

/-- Both facts `HandleViewsFaithful` asks of the views, at one pair of views
and places, at every machine a race-free execution of a source's code
reaches. -/
theorem siteCode_handleViews (answers : AnswersFollowTypes J tc typeOf outside)
    (writes : MemberWritesTyped c env views den tc typeOf outside rootTy)
    (handles : HandlesLieAtHandleTypes c env tc rootTy)
    (permitted : PermittedLaunches c env J views (Machine.start c)) (formed : SitesFormed c.code)
    (read : ViewsHaveTheirMembers c.code J views) (cells : CellsStandForThemselves c env views den)
    (positions : LaunchWordsApart c env J views den) {m : Machine SourcePt}
    (reach : Reaches c env (Machine.start c) m) (free : ¬ Race m.trace) :
    ViewsTellHandles c env J (viewsAt c views m) (denotesAt c env den m) m ∧
      LaunchValuesCovered c env J (viewsAt c views m) (denotesAt c env den m) m := by
  refine ⟨?_, siteCode_launchValuesCovered c env J _ _ m⟩
  have last : m = Machine.start c ∨ ∃ w src, Reaches c env (Machine.start c) w ∧ stepAt c env w src = some m :=
    reaches_invariant (c := c) (env := env) (m₀ := Machine.start c)
      (fun m => m = Machine.start c ∨ ∃ w src, Reaches c env (Machine.start c) w ∧ stepAt c env w src = some m)
      (.inl rfl) (fun w _ src before _ step => .inr ⟨w, src, before, step⟩) reach
  rcases last with rfl | ⟨w, src, before, step⟩
  · -- No step leads back to the start: it has no member, and members stay.
    intro _ _ src _ _ _ _ _ start first rest member
    exact absurd (SerialSites.members_kept start (.step _ _ _ src first rest) _ member) List.not_mem_nil
  · have clean : ¬ Race w.trace := fun race =>
      free (race_of_prefix race (prefix_of_reaches before (.step _ _ _ src step (.refl _))))
    exact siteCode_viewsTellHandles answers writes handles permitted formed read cells positions w m src before clean step

end Source

end Kernel
