module

public import Whitefoot.StateProof.Basics

/-!
# A read beside a write, by the steps of the two paths (STATE-3)

A write of a place changes the parts at and below it and no other, and it
leaves every layout word, so every other step still reaches the part it
reached (`Keeps`). A path that its own steps separate from the place then
finds what it found before (`look_beside`), and a path they put at or below
the place finds the written value's part (`look_below`). STATE-3 makes such a
read one value with the older one, and `Growing.lean` gives the state's
names that meaning.
-/

@[expose] public section


namespace Kernel
namespace StateProof

/-! ## A put and the parts above it -/

/-- A put of a part keeps an aggregate at each place strictly above it. -/
theorem setAt_above : ∀ (q : Path) (i : Nat) (rest : Path) (w w' : Owned) (x : Option Owned),
    w.setAt (q ++ i :: rest) x = some w' →
      ∃ a b, w.at? q = some a ∧ w'.at? q = some b ∧ a.setAt (i :: rest) x = some b
  | [], i, rest, w, w', x, h => ⟨w, w', by simp [Owned.at?], by simp [Owned.at?], h⟩
  | k :: q, i, rest, w, w', x, h => by
    cases w
    case agg hp tg ps =>
      have hne : (q ++ i :: rest).isEmpty = false := by cases q <;> rfl
      simp only [List.cons_append, Owned.setAt, hne, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      next child hchild =>
        split at h
        next changed hchanged =>
          obtain ⟨ps', hps, rfl⟩ := WinFacts.map_some h
          obtain ⟨a, b, h1, h2, h3⟩ := setAt_above q i rest child changed x hchanged
          have hnew := WinFacts.get?_set?_self ps k (some changed) ps' hps
          exact ⟨a, b, by simp only [Owned.at?, hchild, h1], by simp only [Owned.at?, hnew, h2], h3⟩
        next => cases h
      next => cases h
    case keyed m =>
      have hne : (q ++ i :: rest).isEmpty = false := by cases q <;> rfl
      simp only [List.cons_append, Owned.setAt, hne, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      next child hchild =>
        split at h
        next changed hchanged =>
          obtain ⟨m', rfl, same⟩ := Sparse.set_spec h
          obtain ⟨a, b, h1, h2, h3⟩ := setAt_above q i rest child changed x hchanged
          have hnew : m'.get k = some changed := by rw [same, ite_eq_left rfl]
          exact ⟨a, b, by simp only [Owned.at?, hchild, h1], by simp only [Owned.at?, hnew, h2], h3⟩
        next => cases h
      next => cases h
    all_goals simp [Owned.setAt] at h

namespace Writes

variable {σ : StateSetting}

theorem at_nil (w : Owned) : w.at? [] = some w := by simp [Owned.at?]

theorem slotPath_ne_nil (ty : σ.Ty) (k : Nat) : σ.toRelSetting.slotPath ty k ≠ [] := by
  unfold RelSetting.slotPath
  simp

theorem part_ne_nil {a : Owned} {ty el : σ.Ty} {s : ObservationStep} {t : Path}
    (h : ObservationStep.part σ a ty s = some (t, el)) : t ≠ [] := by
  cases s with
  | field f =>
    obtain ⟨e, _, he⟩ := Option.map_eq_some_iff.1 (show (σ.field ty f).map _ = _ from h)
    cases he
    exact List.cons_ne_nil _ _
  | payload vn f =>
    simp only [ObservationStep.part] at h
    split at h
    · split at h
      · cases h
        exact List.cons_ne_nil _ _
      · cases h
    · cases h
  | index z =>
    simp only [ObservationStep.part] at h
    split at h
    · cases h
      exact slotPath_ne_nil _ _
    · cases h
  | _ => simp [ObservationStep.part] at h

theorem pathsApart_iff {p q : Path} : pathsApart p q = true ↔ ¬ p <+: q ∧ ¬ q <+: p := by
  simp [pathsApart, ← List.isPrefixOf_iff_prefix]

/-- What a layout says of one step's part. -/
theorem step_apart (laws : StateLaws σ) {a : Owned} {ty el : σ.Ty} {s : ObservationStep} {t : Path}
    (h : ObservationStep.part σ a ty s = some (t, el)) :
    (∀ s' t' el', ObservationStep.part σ a ty s' = some (t', el') → (t = t' ∧ el = el') ∨ pathsApart t t' = true) ∧
      (∀ q, ∀ p ∈ layoutPaths σ ty a q, pathsApart t p = true) ∧
      ((σ.element ty).isSome = true → ∃ z, s = .index z) := by
  have hall : ∀ s' q, (ObservationStep.part σ a ty s').all (fun e => (t == e.1 && σ.sameTy el e.2) || pathsApart t e.1) = true ∧
      (layoutPaths σ ty a q).all (pathsApart t) = true ∧
      ((σ.element ty).isNone || match (generalizing := false) s with
        | .index _ => true
        | _ => false) = true := by
    intro s' q
    have h1 := laws.layout_apart a ty s s' q
    unfold layoutApart at h1
    rw [h] at h1
    simp only [Bool.and_eq_true] at h1
    exact ⟨h1.1.1, h1.1.2, h1.2⟩
  refine ⟨fun s' t' el' hs => ?_, fun q p hp => ?_, fun he => ?_⟩
  · have h1 := (hall s' (.slot 0)).1
    rw [hs] at h1
    rcases Bool.or_eq_true_iff.1 (show ((t == t' && σ.sameTy el el') || pathsApart t t') = true from h1) with h2 | h2
    · obtain ⟨h3, h4⟩ := Bool.and_eq_true_iff.1 h2
      exact Or.inl ⟨beq_iff_eq.1 h3, laws.same_ty _ _ h4⟩
    · exact Or.inr h2
  · exact List.all_eq_true.1 (hall s q).2.1 p hp
  · have h1 := (hall s (.slot 0)).2.2
    cases hel : σ.element ty with
    | none => rw [hel] at he; cases he
    | some _ =>
      rw [hel] at h1
      cases s with
      | index z => exact ⟨z, rfl⟩
      | _ => simp at h1

/-! ## The new content of a written part -/

/-- `w'` is `w` with `y` at the path `q`. -/
def Put (q : Path) (y w w' : Option Owned) : Prop :=
  (q = [] ∧ w' = y) ∨ ∃ a b, w = some a ∧ w' = some b ∧ q ≠ [] ∧ a.setAt q y = some b

theorem put_child {t q : Path} {y : Option Owned} {a b : Owned} (ht : t ≠ []) (h : a.setAt (t ++ q) y = some b) :
    Put q y (a.at? t) (b.at? t) := by
  cases q with
  | nil =>
    rw [List.append_nil] at h
    obtain ⟨i, rest, rfl⟩ := List.exists_cons_of_ne_nil ht
    exact Or.inl ⟨rfl, (setAt_reads rest i a b y h).1⟩
  | cons i rest =>
    obtain ⟨c, d, h1, h2, h3⟩ := setAt_above t i rest a b y h
    exact Or.inr ⟨c, d, h1, h2, List.cons_ne_nil _ _, h3⟩

/-- What a write at or below the part `t` of a value keeps of the value. -/
structure Keeps (σ : StateSetting) (ty : σ.Ty) (t : Path) (a a' : Owned) : Prop where
  other : ∀ p, pathsApart t p = true → a'.at? p = a.at? p
  tag : a'.tag? = a.tag?
  layout : ∀ q, (∀ p ∈ layoutPaths σ ty a q, pathsApart t p = true) → SameLayout σ ty a a' q

theorem keeps_of_setAt (laws : StateLaws σ) (ty : σ.Ty) {t q : Path} {y : Option Owned} {a b : Owned}
    (ht : t ≠ []) (h : a.setAt (t ++ q) y = some b) : Keeps σ ty t a b := by
  obtain ⟨i, rest, rfl⟩ := List.exists_cons_of_ne_nil ht
  rw [List.cons_append] at h
  have hap : ∀ p, pathsApart (i :: rest) p = true → ¬ (i :: (rest ++ q)) <+: p ∧ ¬ p <+: (i :: (rest ++ q)) := by
    intro p hp
    obtain ⟨h1, h2⟩ := pathsApart_iff.1 hp
    have hpre : (i :: rest) <+: (i :: (rest ++ q)) := ⟨q, by simp⟩
    refine ⟨fun h3 => h1 (hpre.trans h3), fun h3 => ?_⟩
    rcases List.prefix_or_prefix_of_prefix hpre h3 with h4 | h4
    · exact h1 h4
    · exact h2 h4
  exact ⟨fun p hp => (setAt_reads (rest ++ q) i a b y h).2 p (hap p hp).1 (hap p hp).2,
    (setAt_shape h).1.symm, fun query hq => layout_setAt laws ty query h fun p hp => hap p (hq p hp)⟩

/-! ## A path's steps and the parts they reach -/

/-- The step of an observation that a path's step makes, its subscript read. -/
def stepAt (idx : String → Option Int) : SStep → Option ObservationStep
  | .field f => some (.field f)
  | .payload v f => some (.payload v f)
  | .index x => (idx x).map .index

/-- What a value holds at the end of a path. -/
def look (σ : StateSetting) (idx : String → Option Int) (w : Owned) (ty : σ.Ty) (p : SPath) : Option Owned :=
  (walkPath σ idx w ty p).bind fun e => w.at? e.1

theorem look_nil (idx : String → Option Int) (w : Owned) (ty : σ.Ty) : look σ idx w ty [] = some w := at_nil w

theorem look_tail (idx : String → Option Int) (w : Owned) (t : Path) (b : Bool) (el : σ.Ty) (rest : SPath) :
    ((match w.at? t with
      | some w' => (walkPath σ idx w' el rest).map fun (e : Path × σ.Ty) => (t ++ e.1, e.2)
      | none => if rest.isEmpty && b then some (t, el) else none : Option (Path × σ.Ty)).bind fun e => w.at? e.1) =
      (w.at? t).bind fun c => look σ idx c el rest := by
  cases h : w.at? t with
  | none =>
    dsimp only
    split
    · exact h
    · rfl
  | some c =>
    dsimp only
    show _ = look σ idx c el rest
    unfold look
    cases walkPath σ idx c el rest with
    | none => rfl
    | some e =>
      obtain ⟨p, t'⟩ := e
      show w.at? (t ++ p) = c.at? p
      rw [rel_at?_append, h]
      rfl

theorem part_index (idx : String → Option Int) (w : Owned) (ty : σ.Ty) (x : String) :
    ((stepAt idx (.index x)).bind fun o => ObservationStep.part σ w ty o) =
      (σ.element ty).bind fun el => (idx x).bind fun z =>
        (σ.slot ty w z).map fun k => (σ.toRelSetting.slotPath ty k, el) := by
  show (((idx x).map ObservationStep.index).bind fun o => ObservationStep.part σ w ty o) = _
  cases idx x with
  | none => cases σ.element ty <;> rfl
  | some z =>
    show ObservationStep.part σ w ty (.index z) = _
    cases he : σ.element ty with
    | none => simp [ObservationStep.part, he]
    | some el => cases hk : σ.slot ty w z <;> simp [ObservationStep.part, he, hk]

/-- What a value holds at the end of a path of one or more steps: the first
step's part, looked into along the rest. -/
theorem look_cons (idx : String → Option Int) (w : Owned) (ty : σ.Ty) (s : SStep) (rest : SPath) :
    look σ idx w ty (s :: rest) =
      ((stepAt idx s).bind fun o => ObservationStep.part σ w ty o).bind fun e =>
        (w.at? e.1).bind fun c => look σ idx c e.2 rest := by
  cases s with
  | field f =>
    have hr : ((stepAt idx (.field f)).bind fun o => ObservationStep.part σ w ty o) =
      (σ.field ty f).map fun e => ([e.1], e.2) := rfl
    rw [hr]
    show (walkPath σ idx w ty (.field f :: rest)).bind _ = _
    simp only [walkPath]
    cases σ.field ty f with
    | none => rfl
    | some e =>
      obtain ⟨i, el⟩ := e
      exact look_tail idx w [i] _ el rest
  | payload vn f =>
    have hr : ((stepAt idx (.payload vn f)).bind fun o => ObservationStep.part σ w ty o) =
      ObservationStep.part σ w ty (.payload vn f) := rfl
    rw [hr]
    show (walkPath σ idx w ty (.payload vn f :: rest)).bind _ = _
    simp only [walkPath, ObservationStep.part]
    cases σ.variants ty with
    | none => rfl
    | some vs =>
      cases σ.payloadField ty vn f with
      | none => rfl
      | some e =>
        obtain ⟨i, el⟩ := e
        dsimp only
        cases (w.tag?.isSome && indexIn vn vs == w.tag?) with
        | false => rfl
        | true => exact look_tail idx w [i] _ el rest
  | index x =>
    rw [part_index]
    show (walkPath σ idx w ty (.index x :: rest)).bind _ = _
    simp only [walkPath]
    cases σ.element ty with
    | none => rfl
    | some el =>
      cases idx x with
      | none => rfl
      | some z =>
        dsimp only [Option.bind_some]
        cases σ.slot ty w z with
        | none => rfl
        | some k => exact look_tail idx w (σ.toRelSetting.slotPath ty k) _ el rest

/-- The type a step's part has is the type the step leads to. -/
theorem part_pathTy {idx : String → Option Int} {w : Owned} {ty el : σ.Ty} {s : SStep} {t : Path} (rest : SPath)
    (h : ((stepAt idx s).bind fun o => ObservationStep.part σ w ty o) = some (t, el)) :
    pathTy σ ty (s :: rest) = pathTy σ el rest := by
  cases s with
  | field f =>
    obtain ⟨⟨i, e⟩, hf, he⟩ := Option.map_eq_some_iff.1 (show (σ.field ty f).map _ = _ from h)
    cases he
    simp only [pathTy, hf, Option.bind_some]
  | payload vn f =>
    replace h : ObservationStep.part σ w ty (.payload vn f) = some (t, el) := h
    simp only [ObservationStep.part] at h
    split at h
    · next hf =>
      split at h
      · cases h
        simp only [pathTy, hf, Option.bind_some]
      · cases h
    · cases h
  | index x =>
    rw [part_index] at h
    obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨z, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨k, _, h⟩ := Option.map_eq_some_iff.1 h
    cases h
    simp only [pathTy, he, Option.bind_some]

theorem look_append (idx : String → Option Int) (rest : SPath) : ∀ (p : SPath) (w : Owned) (ty t : σ.Ty),
    pathTy σ ty p = some t → look σ idx w ty (p ++ rest) = (look σ idx w ty p).bind fun c => look σ idx c t rest
  | [], w, ty, t, h => by
    cases h
    rw [look_nil]
    rfl
  | s :: p, w, ty, t, h => by
    rw [List.cons_append, look_cons, look_cons]
    cases hs : ((stepAt idx s).bind fun o => ObservationStep.part σ w ty o) with
    | none => rfl
    | some e =>
      obtain ⟨t1, el⟩ := e
      rw [part_pathTy p hs] at h
      simp only [Option.bind_some]
      cases w.at? t1 with
      | none => rfl
      | some c => exact look_append idx rest p c el t h

/-- A walk of one or more steps, taken apart at the first. -/
theorem walk_uncons {idx : String → Option Int} {a : Owned} {ty tq : σ.Ty} {s : SStep} {p : SPath} {q : Path}
    (h : walkPath σ idx a ty (s :: p) = some (q, tq)) :
    ∃ o tp el, stepAt idx s = some o ∧ ObservationStep.part σ a ty o = some (tp, el) ∧
      ((∃ c r, a.at? tp = some c ∧ walkPath σ idx c el p = some (r, tq) ∧ q = tp ++ r) ∨
        (p = [] ∧ q = tp ∧ tq = el)) := by
  have go : ∀ (t1 : Path) (el1 : σ.Ty) (b : Bool),
      (match a.at? t1 with
        | some w' => (walkPath σ idx w' el1 p).map fun (r, t) => (t1 ++ r, t)
        | none => if p.isEmpty && b then some (t1, el1) else none) = some (q, tq) →
      (∃ c r, a.at? t1 = some c ∧ walkPath σ idx c el1 p = some (r, tq) ∧ q = t1 ++ r) ∨
        (p = [] ∧ q = t1 ∧ tq = el1) := by
    intro t1 el1 b h4
    cases ha : a.at? t1 with
    | none =>
      rw [ha] at h4
      dsimp only at h4
      split at h4
      · next hr =>
        rw [Bool.and_eq_true] at hr
        cases h4
        exact Or.inr ⟨List.isEmpty_iff.1 hr.1, rfl, rfl⟩
      · cases h4
    | some w' =>
      rw [ha] at h4
      dsimp only at h4
      obtain ⟨⟨r, el2⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h4
      cases h2
      exact Or.inl ⟨w', r, rfl, h1, rfl⟩
  cases s with
  | field f =>
    simp only [walkPath] at h
    cases hf : σ.field ty f with
    | none => rw [hf] at h; cases h
    | some e =>
      obtain ⟨i, el1⟩ := e
      rw [hf] at h
      refine ⟨.field f, [i], el1, rfl, ?_, go [i] el1 _ h⟩
      show (σ.field ty f).map _ = _
      rw [hf]
      rfl
  | payload u f =>
    simp only [walkPath] at h
    cases hv : σ.variants ty with
    | none => rw [hv] at h; cases h
    | some vs =>
      cases hf : σ.payloadField ty u f with
      | none => rw [hv, hf] at h; cases h
      | some e =>
        obtain ⟨i, el1⟩ := e
        rw [hv, hf] at h
        dsimp only at h
        split at h
        · next hc =>
          refine ⟨.payload u f, [i], el1, rfl, ?_, go [i] el1 _ h⟩
          simp only [ObservationStep.part, hv, hf]
          exact ite_eq_left hc
        · cases h
  | index x =>
    simp only [walkPath] at h
    cases he : σ.element ty with
    | none => rw [he] at h; cases h
    | some el1 =>
      cases hz : idx x with
      | none => rw [he, hz] at h; cases h
      | some z =>
        rw [he, hz] at h
        dsimp only at h
        cases hk : σ.slot ty a z with
        | none => rw [hk] at h; cases h
        | some k =>
          rw [hk] at h
          refine ⟨.index z, σ.toRelSetting.slotPath ty k, el1, ?_, ?_, go _ el1 _ h⟩
          · show (idx x).map _ = _
            rw [hz]
            rfl
          · simp only [ObservationStep.part, he, hk]

/-- The type a walk ends at is the path's. -/
theorem walk_type {idx : String → Option Int} : ∀ {p : SPath} {a : Owned} {ty tq : σ.Ty} {q : Path},
    walkPath σ idx a ty p = some (q, tq) → pathTy σ ty p = some tq
  | [], _, _, _, _, h => by
    simp only [walkPath, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]
    rfl
  | s :: p, a, ty, tq, q, h => by
    obtain ⟨o, tp, el, ho, hpart, hr⟩ := walk_uncons h
    rw [part_pathTy (idx := idx) (w := a) (t := tp) (el := el) p (by rw [ho]; exact hpart)]
    rcases hr with ⟨c, r, _, hc, _⟩ | ⟨h1, _, h2⟩
    · exact walk_type hc
    · rw [h1, h2]
      rfl

theorem walk_ne_nil {idx : String → Option Int} {a : Owned} {ty tq : σ.Ty} {p : SPath} {q : Path} (hp : p ≠ [])
    (h : walkPath σ idx a ty p = some (q, tq)) : q ≠ [] := by
  obtain ⟨s, p', rfl⟩ := List.exists_cons_of_ne_nil hp
  obtain ⟨o, tp, el, _, hpart, hr⟩ := walk_uncons h
  have hne := part_ne_nil hpart
  rcases hr with ⟨c, r, _, _, rfl⟩ | ⟨_, rfl, _⟩
  · exact fun he => hne (List.append_eq_nil_iff.1 he).1
  · exact hne

/-- A write at or below one step's part leaves the part every step reaches. -/
theorem Keeps.part (laws : StateLaws σ) {ty el : σ.Ty} {t : Path} {a b : Owned} {o : ObservationStep}
    (ho : ObservationStep.part σ a ty o = some (t, el)) (K : Keeps σ ty t a b) (o' : ObservationStep) :
    ObservationStep.part σ b ty o' = ObservationStep.part σ a ty o' := by
  cases o' with
  | payload vn f => simp only [ObservationStep.part, K.tag]
  | index z =>
    have h : σ.slot ty a z = σ.slot ty b z := (K.layout (.slot z) ((step_apart laws ho).2.1 (.slot z))).2
    simp only [ObservationStep.part, h]
  | _ => rfl

/-! ## A read beside a write, and one at or below it

`lit` gives the integers of the subscripts that are literals. What the steps
of two paths say with it holds in every value, so a write leaves what a path
apart from its place finds, and a path at or below the place finds the new
value's part. -/

theorem stepAt_same {lit idx : String → Option Int} (hlit : ∀ x z, lit x = some z → idx x = some z) {s t : SStep}
    (h : s.same lit t = true) : stepAt idx s = stepAt idx t := by
  unfold SStep.same at h
  replace h := Bool.or_eq_true_iff.1 h
  rcases h with h | h
  · rw [beq_iff_eq.1 h]
  · split at h
    · next i j =>
      split at h
      · next a b ha hb =>
        show (idx i).map _ = (idx j).map _
        rw [hlit _ _ ha, hlit _ _ hb, beq_iff_eq.1 h]
      · cases h
    · cases h

theorem stepAt_apart {lit idx : String → Option Int} (hlit : ∀ x z, lit x = some z → idx x = some z) {s t : SStep}
    (h : s.apart lit t = true) {o : ObservationStep} (hs : stepAt idx s = some o) (ht : stepAt idx t = some o) :
    False := by
  unfold SStep.apart at h
  split at h
  · cases hs
    cases ht
    simp at h
  · cases hs
    cases ht
    simp at h
  · next i j =>
    split at h
    · next a b ha hb =>
      replace hs : (idx i).map ObservationStep.index = some o := hs
      replace ht : (idx j).map ObservationStep.index = some o := ht
      rw [hlit _ _ ha] at hs
      rw [hlit _ _ hb] at ht
      cases hs
      cases ht
      simp at h
    · cases h
  · cases h

/-- **A path apart from a written place finds what it found before.** -/
theorem look_beside (laws : StateLaws σ) {lit idx : String → Option Int}
    (hlit : ∀ x z, lit x = some z → idx x = some z) : ∀ (p place : SPath) (a b : Owned) (ty tq : σ.Ty) (q : Path)
      (y : Option Owned), SPath.apart lit p place = true → walkPath σ idx a ty place = some (q, tq) →
      a.setAt q y = some b → look σ idx b ty p = look σ idx a ty p
  | [], _, _, _, _, _, _, _, h, _, _ => by simp [SPath.apart] at h
  | _ :: _, [], _, _, _, _, _, _, h, _, _ => by simp [SPath.apart] at h
  | s :: p, t :: place, a, b, ty, tq, q, y, h, hw, hset => by
    obtain ⟨o, tp, el, ho, hpart, hr⟩ := walk_uncons hw
    have hne := part_ne_nil hpart
    obtain ⟨r0, hq⟩ : ∃ r, q = tp ++ r := by
      rcases hr with ⟨_, r, _, _, h1⟩ | ⟨_, h1, _⟩
      · exact ⟨r, h1⟩
      · exact ⟨[], by rw [h1, List.append_nil]⟩
    have K : Keeps σ ty tp a b := keeps_of_setAt laws ty hne (hq ▸ hset)
    rw [look_cons, look_cons]
    cases hs : stepAt idx s with
    | none => rfl
    | some o' =>
      simp only [Option.bind_some]
      rw [K.part laws hpart o']
      cases hp' : ObservationStep.part σ a ty o' with
      | none => rfl
      | some e =>
        obtain ⟨ts, el'⟩ := e
        simp only [Option.bind_some]
        rcases (step_apart laws hpart).1 o' ts el' hp' with ⟨h1, h2⟩ | hap
        · subst h1
          subst h2
          have hoo : o = o' := laws.parts_distinct ty a o o' tp el el hpart hp'
          subst hoo
          have htail : SPath.apart lit p place = true := by
            unfold SPath.apart at h
            rcases Bool.or_eq_true_iff.1 h with h | h
            · exact (stepAt_apart hlit h hs ho).elim
            · exact (Bool.and_eq_true_iff.1 h).2
          have hpl : place ≠ [] := by
            intro he
            rw [he] at htail
            cases p <;> simp [SPath.apart] at htail
          rcases hr with ⟨c, r, hc, hwc, hqr⟩ | ⟨he, _⟩
          · subst hqr
            rcases put_child hne hset with ⟨h1, _⟩ | ⟨a1, b1, ha1, hb1, _, h1⟩
            · exact absurd h1 (walk_ne_nil hpl hwc)
            · rw [hc] at ha1
              cases ha1
              rw [hb1, hc]
              exact look_beside laws hlit p place c b1 el tq r y htail hwc h1
          · exact absurd he hpl
        · rw [K.other ts hap]

/-- **A path at or below a written place finds the new value's part.** -/
theorem look_below (laws : StateLaws σ) {lit idx : String → Option Int}
    (hlit : ∀ x z, lit x = some z → idx x = some z) : ∀ (p place rest : SPath) (a b : Owned) (ty tq : σ.Ty) (q : Path)
      (y : Option Owned), place ≠ [] → SPath.below lit p place = some rest →
      walkPath σ idx a ty place = some (q, tq) → a.setAt q y = some b →
      look σ idx b ty p = y.bind fun w => look σ idx w tq rest
  | _, [], _, _, _, _, _, _, _, hne, _, _, _ => absurd rfl hne
  | [], _ :: _, _, _, _, _, _, _, _, _, h, _, _ => by simp [SPath.below] at h
  | s :: p, t :: place, rest, a, b, ty, tq, q, y, _, h, hw, hset => by
    obtain ⟨o, tp, el, ho, hpart, hr⟩ := walk_uncons hw
    have hne := part_ne_nil hpart
    obtain ⟨r0, hq⟩ : ∃ r, q = tp ++ r := by
      rcases hr with ⟨_, r, _, _, h1⟩ | ⟨_, h1, _⟩
      · exact ⟨r, h1⟩
      · exact ⟨[], by rw [h1, List.append_nil]⟩
    have K : Keeps σ ty tp a b := keeps_of_setAt laws ty hne (hq ▸ hset)
    obtain ⟨hsame, hb⟩ : s.same lit t = true ∧ SPath.below lit p place = some rest := by
      unfold SPath.below at h
      split at h
      · next h1 => exact ⟨h1, h⟩
      · cases h
    rw [look_cons, stepAt_same hlit hsame, ho]
    simp only [Option.bind_some]
    rw [K.part laws hpart o, hpart]
    simp only [Option.bind_some]
    have last : place = [] → q = tp → tq = el →
        ((b.at? tp).bind fun c => look σ idx c el p) = y.bind fun w => look σ idx w tq rest := by
      intro h1 h2 h3
      subst h1
      subst h2
      subst h3
      have hp : p = rest := by
        cases p <;> exact Option.some.inj hb
      subst hp
      rcases put_child (q := []) hne (by rw [List.append_nil]; exact hset) with ⟨_, h4⟩ | ⟨_, _, _, _, h4, _⟩
      · rw [h4]
      · exact absurd rfl h4
    rcases hr with ⟨c, r, hc, hwc, hqr⟩ | ⟨h1, h2, h3⟩
    · by_cases hpl : place = []
      · subst hpl
        simp only [walkPath, Option.some.injEq, Prod.mk.injEq] at hwc
        exact last rfl (by rw [hqr, ← hwc.1, List.append_nil]) hwc.2.symm
      · subst hqr
        rcases put_child hne hset with ⟨h1, _⟩ | ⟨a1, b1, ha1, hb1, _, h1⟩
        · exact absurd h1 (walk_ne_nil hpl hwc)
        · rw [hc] at ha1
          cases ha1
          rw [hb1]
          exact look_below laws hlit p place rest c b1 el tq r y hpl hb hwc h1
    · exact last h1 h2 h3

end Writes
end StateProof
end Kernel
