module

public import Whitefoot.StateProof.Beside
public import Whitefoot.StateProof.Fits

/-!
# The path a loop's header saves of a reference's target (part L8, #2020)

A header's location describes a target by a prefix of its path (`HeaderLoc.describes`), and gives each
subscript of the prefix a name of its own (`HeaderInfo.indexPath`). This file proves what a store holds
along such a path, for any two paths of one shape whose subscripts have the same values (`SamePath`):

- both find the same part, and what the target's whole path leads to lies at or below the part the prefix
  finds (`known_prefix`);
- so the place or the run a target gives a reference is where the header's own target says it is
  (`sourceAt_saved`);
- an element of a run lies in a slot of the storage the prefix names, where that storage has elements
  (`inSlot_saved`).
-/

@[expose] public section


namespace Kernel
namespace StateProof
namespace SavedPaths

open Writes

variable {σ : StateSetting}

/-! ## Two paths of one shape -/

/-- Paths of the same steps, each subscript of the one with the value `i` gives
it that `j` gives the subscript of the other. -/
inductive SamePath (i j : String → Option Int) : SPath → SPath → Prop
  | nil : SamePath i j [] []
  | field (f : String) {p q : SPath} : SamePath i j p q → SamePath i j (.field f :: p) (.field f :: q)
  | payload (v f : String) {p q : SPath} : SamePath i j p q → SamePath i j (.payload v f :: p) (.payload v f :: q)
  | index {x y : String} {p q : SPath} : i x = j y → SamePath i j p q → SamePath i j (.index x :: p) (.index y :: q)

variable {i j : String → Option Int}

theorem same_empty {p q : SPath} (h : SamePath i j p q) : p.isEmpty = q.isEmpty := by
  cases h <;> rfl

theorem same_pathTy {p q : SPath} (h : SamePath i j p q) : ∀ ty : σ.Ty, pathTy σ ty p = pathTy σ ty q := by
  induction h with
  | nil => intro _; rfl
  | field f _ ih => intro ty; simp only [pathTy, ih]
  | payload v f _ ih => intro ty; simp only [pathTy, ih]
  | index _ _ ih => intro ty; simp only [pathTy, ih]

theorem same_walk {p q : SPath} (h : SamePath i j p q) :
    ∀ (w : Owned) (ty : σ.Ty), walkPath σ i w ty p = walkPath σ j w ty q := by
  induction h with
  | nil => intro _ _; rfl
  | field f h ih =>
    intro w ty
    have he := same_empty h
    simp only [walkPath, ih, he]
  | payload v f h ih =>
    intro w ty
    have he := same_empty h
    simp only [walkPath, ih, he]
  | index hx h ih =>
    intro w ty
    have he := same_empty h
    simp only [walkPath, ih, he, hx]

theorem same_after {p q : SPath} (h : SamePath i j p q) :
    ∀ (ty : σ.Ty) (r : Path), afterPath σ i ty p r = afterPath σ j ty q r := by
  induction h with
  | nil => intro _ _; rfl
  | field f _ ih => intro ty r; simp only [afterPath, ih]
  | payload v f _ ih => intro ty r; simp only [afterPath, ih]
  | index hx _ ih => intro ty r; simp only [afterPath, ih, hx]

/-- The place a path names from the place `p`, whose value is of the type
`ty`. -/
def placeBelow (σ : StateSetting) (S : Store) (idx : String → Option Int) (p : Place) (ty : σ.Ty) (path : SPath) :
    Option Place :=
  if path.isEmpty then some p
  else (ownedAt S p).bind fun w => (walkPath σ idx w ty path).map fun x => (⟨p.root, p.path ++ x.1⟩ : Place)

theorem selected_one (S : Store) (idx : String → Option Int) (ty : σ.Ty) (p : Place) (ks : List Place)
    (path : SPath) :
    selectedPlace σ S idx ty (.ref p ks) path = placeBelow σ S idx p ty path := by
  unfold selectedPlace placeBelow
  dsimp only
  split
  · rfl
  · cases ownedAt S p with
    | none => rfl
    | some w =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      cases walkPath σ idx w ty path with
      | none => rfl
      | some _ => rfl

theorem selected_element (S : Store) (idx : String → Option Int) (ty : σ.Ty) (b : RunBase) (es ks : List Place)
    (x : String) (rest : SPath) {q : Place}
    (h : selectedPlace σ S idx ty (.range b es ks) (.index x :: rest) = some q) :
    ∃ z el e, idx x = some z ∧ 0 ≤ z ∧ σ.element ty = some el ∧ es[z.toNat]? = some e ∧
      placeBelow σ S idx e el rest = some q := by
  cases hz : idx x with
  | none => simp [selectedPlace, hz] at h
  | some z =>
    by_cases h0 : 0 ≤ z
    · cases hel : σ.element ty with
      | none => simp [selectedPlace, hz, hel, guard] at h
      | some el =>
        cases hq : es[z.toNat]? with
        | none => simp [selectedPlace, hz, h0, hel, guard, derefStep, hq] at h
        | some e =>
          refine ⟨z, el, e, rfl, h0, rfl, hq, ?_⟩
          rw [← selected_one S idx el e []]
          simpa [selectedPlace, hz, h0, hel, guard, derefStep, hq] using h
    · simp [selectedPlace, hz, h0, guard, option_failure] at h

theorem selected_element_of (S : Store) {idx : String → Option Int} {ty : σ.Ty} (b : RunBase) {es : List Place}
    (ks : List Place) {x : String} {rest : SPath} {q e : Place} {z : Int} {el : σ.Ty} (hz : idx x = some z)
    (h0 : 0 ≤ z) (hel : σ.element ty = some el) (hq : es[z.toNat]? = some e)
    (h : placeBelow σ S idx e el rest = some q) :
    selectedPlace σ S idx ty (.range b es ks) (.index x :: rest) = some q := by
  rw [← selected_one S idx el e []] at h
  simpa [selectedPlace, hz, h0, hel, guard, derefStep, hq] using h

theorem same_below {p q : SPath} (h : SamePath i j p q) (S : Store) (b : Place) (ty : σ.Ty) :
    placeBelow σ S i b ty p = placeBelow σ S j b ty q := by
  unfold placeBelow
  have hw := same_walk (σ := σ) h
  simp only [same_empty h, hw]

/-- Paths of one shape select one place. -/
theorem same_selected {p q : SPath} (h : SamePath i j p q) (S : Store) (ty : σ.Ty) (g : Held) {b : Place}
    (hs : selectedPlace σ S j ty g q = some b) : selectedPlace σ S i ty g p = some b := by
  cases g with
  | owned _ => simp [selectedPlace] at hs
  | ref a ks =>
    rw [selected_one] at hs ⊢
    rw [same_below h]
    exact hs
  | range r es ks =>
    cases h with
    | nil => simp [selectedPlace] at hs
    | field _ _ => simp [selectedPlace] at hs
    | payload _ _ _ => simp [selectedPlace] at hs
    | index hx h =>
      obtain ⟨z, el, e, h1, h2, h3, h4, h5⟩ := selected_element _ _ _ _ _ _ _ _ hs
      exact selected_element_of S r ks (hx.trans h1) h2 h3 h4 ((same_below h S e el).trans h5)

/-! ## The rest of a path below a prefix of it -/

/-- A rest of a machine path starts with a slot of a value of the type, where
the type has elements. -/
def StartsInSlot (σ : StateSetting) (ty : σ.Ty) (r : Path) : Prop :=
  ∀ x, σ.element ty = none ∨ (slotUnder σ ty (r ++ x)).isSome = true

theorem walk_starts (hl : StateLaws σ) {idx : String → Option Int} {w : Owned} {ty t : σ.Ty} {s : SStep} {q : SPath}
    {r : Path} (h : walkPath σ idx w ty (s :: q) = some (r, t)) : StartsInSlot σ ty r := by
  intro x
  cases s with
  | field f =>
    refine Or.inl ?_
    cases hf : σ.field ty f with
    | none => simp [walkPath, hf] at h
    | some e =>
      obtain ⟨n, el⟩ := e
      cases he : σ.element ty with
      | none => rfl
      | some _ =>
        have hp : ObservationStep.part σ w ty (.field f) = some ([n], el) := by
          simp only [ObservationStep.part, hf, Option.map_some]
        obtain ⟨_, hz⟩ := (step_apart hl hp).2.2 (by rw [he]; rfl)
        cases hz
  | payload vn f =>
    refine Or.inl ?_
    cases hv : σ.variants ty with
    | none => simp [walkPath, hv] at h
    | some vs =>
      cases hf : σ.payloadField ty vn f with
      | none => simp [walkPath, hv, hf] at h
      | some e =>
        obtain ⟨n, el⟩ := e
        cases ht : (w.tag?.isSome && indexIn vn vs == w.tag?) with
        | false =>
          simp only [walkPath] at h
          rw [hv, hf] at h
          dsimp only at h
          rw [ht] at h
          simp at h
        | true =>
          cases he : σ.element ty with
          | none => rfl
          | some _ =>
            have hp : ObservationStep.part σ w ty (.payload vn f) = some ([n], el) := by
              simp only [ObservationStep.part, hv, hf, ht, ↓reduceIte]
            obtain ⟨_, hz⟩ := (step_apart hl hp).2.2 (by rw [he]; rfl)
            cases hz
  | index y =>
    refine Or.inr ?_
    have starts : ∀ (k : Nat) (u : Path),
        (slotUnder σ ty ((σ.toRelSetting.slotPath ty k ++ u) ++ x)).isSome = true := by
      intro k u
      have hs : (σ.toRelSetting.slotPath ty k ++ u) ++ x = σ.slotsPath ty ++ k :: (u ++ x) := by
        unfold RelSetting.slotPath
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [hs, slotUnder_of]
      rfl
    simp only [walkPath] at h
    cases he : σ.element ty with
    | none => rw [he] at h; cases h
    | some el =>
      cases hz : idx y with
      | none => rw [he, hz] at h; cases h
      | some z =>
        rw [he, hz] at h
        dsimp only at h
        cases hk : σ.slot ty w z with
        | none => rw [hk] at h; cases h
        | some k =>
          rw [hk] at h
          dsimp only at h
          cases ha : w.at? (σ.toRelSetting.slotPath ty k) with
          | none =>
            rw [ha] at h
            dsimp only at h
            split at h
            · cases h
              have h1 := starts k []
              rw [List.append_nil] at h1
              exact h1
            · cases h
          | some w' =>
            rw [ha] at h
            obtain ⟨⟨u, _⟩, _, h2⟩ := Option.map_eq_some_iff.1 h
            cases h2
            exact starts k u

/-- A walk along a path passes the part a prefix of the path finds, and goes
on in it. -/
theorem walk_prefix (hl : StateLaws σ) {idx : String → Option Int} {s : SStep} {q : SPath} :
    ∀ (p : SPath) (w : Owned) (ty : σ.Ty) (r : Path) (t : σ.Ty),
      walkPath σ idx w ty (p ++ s :: q) = some (r, t) →
      ∃ r1 r2 t1, walkPath σ idx w ty p = some (r1, t1) ∧ r = r1 ++ r2 ∧ StartsInSlot σ t1 r2
  | [], w, ty, r, t, h => ⟨[], r, ty, rfl, rfl, walk_starts hl h⟩
  | .field f :: p, w, ty, r, t, h => by
    have he : (p ++ s :: q).isEmpty = false := by cases p <;> rfl
    simp only [List.cons_append, walkPath] at h ⊢
    cases hf : σ.field ty f with
    | none => rw [hf] at h; cases h
    | some e =>
      obtain ⟨n, el⟩ := e
      rw [hf] at h
      dsimp only at h ⊢
      cases ha : w.at? [n] with
      | none => rw [ha] at h; simp [he] at h
      | some w' =>
        rw [ha] at h
        obtain ⟨⟨u, _⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
        cases h2
        obtain ⟨r1, r2, t1, h3, rfl, h4⟩ := walk_prefix hl p w' el u _ h1
        exact ⟨n :: r1, r2, t1, by simp only [h3, Option.map_some], rfl, h4⟩
  | .payload vn f :: p, w, ty, r, t, h => by
    have he : (p ++ s :: q).isEmpty = false := by cases p <;> rfl
    simp only [List.cons_append, walkPath] at h ⊢
    cases hv : σ.variants ty with
    | none => rw [hv] at h; cases h
    | some vs =>
      cases hf : σ.payloadField ty vn f with
      | none => rw [hv, hf] at h; cases h
      | some e =>
        obtain ⟨n, el⟩ := e
        rw [hv, hf] at h
        dsimp only at h ⊢
        split at h
        · next ht =>
          rw [ite_eq_left ht]
          cases ha : w.at? [n] with
          | none => rw [ha] at h; simp [he] at h
          | some w' =>
            rw [ha] at h
            obtain ⟨⟨u, _⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
            cases h2
            obtain ⟨r1, r2, t1, h3, rfl, h4⟩ := walk_prefix hl p w' el u _ h1
            exact ⟨n :: r1, r2, t1, by simp only [h3, Option.map_some], rfl, h4⟩
        · cases h
  | .index y :: p, w, ty, r, t, h => by
    have he : (p ++ s :: q).isEmpty = false := by cases p <;> rfl
    simp only [List.cons_append, walkPath] at h ⊢
    cases hel : σ.element ty with
    | none => rw [hel] at h; cases h
    | some el =>
      cases hz : idx y with
      | none => rw [hel, hz] at h; cases h
      | some z =>
        rw [hel, hz] at h
        dsimp only at h ⊢
        cases hk : σ.slot ty w z with
        | none => rw [hk] at h; cases h
        | some k =>
          rw [hk] at h
          dsimp only at h ⊢
          cases ha : w.at? (σ.toRelSetting.slotPath ty k) with
          | none => rw [ha] at h; simp [he] at h
          | some w' =>
            rw [ha] at h
            obtain ⟨⟨u, _⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
            cases h2
            obtain ⟨r1, r2, t1, h3, rfl, h4⟩ := walk_prefix hl p w' el u _ h1
            exact ⟨σ.toRelSetting.slotPath ty k ++ r1, r2, t1, by simp only [h3, Option.map_some],
              (List.append_assoc _ _ _).symm, h4⟩

theorem below_prefix (hl : StateLaws σ) {S : Store} {idx : String → Option Int} {a b : Place} {ty : σ.Ty}
    {p : SPath} {s : SStep} {q : SPath} (h : placeBelow σ S idx a ty (p ++ s :: q) = some b) :
    ∃ b0 r t, placeBelow σ S idx a ty p = some b0 ∧ b = ⟨b0.root, b0.path ++ r⟩ ∧ pathTy σ ty p = some t ∧
      StartsInSlot σ t r := by
  have he : (p ++ s :: q).isEmpty = false := by cases p <;> rfl
  unfold placeBelow at h
  rw [he, ite_eq_right Bool.false_ne_true] at h
  obtain ⟨w, hw, h1⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨u, t⟩, h2, h3⟩ := Option.map_eq_some_iff.1 h1
  obtain ⟨r1, r2, t1, h4, h5, h6⟩ := walk_prefix hl p w ty u t h2
  have h7 := (afterPath_walk hl p w ty r1 t1 h4).1
  dsimp only at h3
  subst h3
  subst h5
  cases hp : p with
  | nil =>
    rw [hp] at h4 h7
    have h8 : (([] : Path), ty) = (r1, t1) := Option.some.inj h4
    cases h8
    exact ⟨a, r2, ty, rfl, rfl, rfl, h6⟩
  | cons s' p' =>
    rw [hp] at h4 h7
    have hne : ¬ (s' :: p').isEmpty = true := by simp
    refine ⟨⟨a.root, a.path ++ r1⟩, r2, t1, ?_, (congrArg (Place.mk a.root) (List.append_assoc _ _ _)).symm,
      h7, h6⟩
    unfold placeBelow
    rw [ite_eq_right hne, hw, Option.bind_some, h4]
    rfl

/-- What a path selects lies in the part a prefix of it selects, where the
prefix has a step or the path starts from one place. -/
theorem selected_prefix (hl : StateLaws σ) {S : Store} {idx : String → Option Int} {g : Held} {b : Place}
    {ty : σ.Ty} {p : SPath} {s : SStep} {q : SPath} (hp : p ≠ [] ∨ ∃ a ks, g = .ref a ks)
    (h : selectedPlace σ S idx ty g (p ++ s :: q) = some b) :
    ∃ b0 r t, selectedPlace σ S idx ty g p = some b0 ∧ b = ⟨b0.root, b0.path ++ r⟩ ∧
      pathTy σ ty p = some t ∧
      StartsInSlot σ t r := by
  cases g with
  | owned _ => simp [selectedPlace] at h
  | ref a ks =>
    rw [selected_one] at h
    obtain ⟨b0, r, t, h1, h2⟩ := below_prefix hl h
    exact ⟨b0, r, t, by rw [selected_one]; exact h1, h2⟩
  | range c es ks =>
    rcases hp with hp | ⟨_, _, he⟩
    · cases p with
      | nil => exact absurd rfl hp
      | cons s' p' =>
        cases s' with
        | field _ => simp [selectedPlace] at h
        | payload _ _ => simp [selectedPlace] at h
        | index x =>
          rw [List.cons_append] at h
          obtain ⟨z, el, e, h1, h2, h3, h4, h5⟩ := selected_element _ _ _ _ _ _ _ _ h
          obtain ⟨b0, r, t, h6, h7, h8, h9⟩ := below_prefix hl h5
          refine ⟨b0, r, t, selected_element_of S c ks h1 h2 h3 h4 h6, h7, ?_, h9⟩
          simp only [pathTy, h3, Option.bind_some]
          exact h8
    · cases he

/-! ## Where a target's path leads -/

theorem covers_trans {a b c : Place} (h : a.covers b = true) (h' : b.covers c = true) : a.covers c = true := by
  obtain ⟨r1, rfl⟩ := covers_split h
  obtain ⟨r2, rfl⟩ := covers_split h'
  have h1 := covers_append a (r1 ++ r2)
  rw [← List.append_assoc] at h1
  exact h1

theorem covers_refl (a : Place) : a.covers a = true := by
  have h1 := covers_append a []
  rw [List.append_nil] at h1
  exact h1

/-- What a root's paths start from: its own place `p`, or, for a range formal,
the run its reference captured at `p`. -/
def ParentAt (proj : Option String) (p : Place) (parent : Held) : Prop :=
  (proj = none ∧ parent = .ref p) ∨
    ∃ c b es ks, proj = some c ∧ parent = .range b es ks ∧ ∀ e ∈ es, p.covers e = true

theorem below_covers {S : Store} {idx : String → Option Int} {a q : Place} {ty : σ.Ty} {path : SPath}
    (h : placeBelow σ S idx a ty path = some q) : a.covers q = true := by
  unfold placeBelow at h
  split at h
  · cases h
    exact covers_refl _
  · obtain ⟨_, _, h1⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, _, h2⟩ := Option.map_eq_some_iff.1 h1
    subst h2
    exact covers_append _ _

/-- A path selects a place at or below what it starts from. -/
theorem selected_covers {S : Store} {idx : String → Option Int} {ty : σ.Ty} {g : Held} {path : SPath} {q : Place}
    (h : selectedPlace σ S idx ty g path = some q) :
    (∃ a ks, g = .ref a ks ∧ a.covers q = true) ∨
      ∃ b es ks e, g = .range b es ks ∧ e ∈ es ∧ e.covers q = true := by
  cases g with
  | owned _ => simp [selectedPlace] at h
  | ref a ks =>
    rw [selected_one] at h
    exact Or.inl ⟨a, ks, rfl, below_covers h⟩
  | range b es ks =>
    cases path with
    | nil => simp [selectedPlace] at h
    | cons s rest =>
      cases s with
      | field _ => simp [selectedPlace] at h
      | payload _ _ => simp [selectedPlace] at h
      | index x =>
        obtain ⟨z, el, e, _, _, _, h4, h5⟩ := selected_element _ _ _ _ _ _ _ _ h
        exact Or.inr ⟨b, es, ks, e, rfl, List.mem_of_getElem? h4, below_covers h5⟩

theorem parent_covers {proj : Option String} {p : Place} {parent : Held} (hpar : ParentAt proj p parent) {S : Store}
    {idx : String → Option Int} {ty : σ.Ty} {path : SPath} {q : Place}
    (h : selectedPlace σ S idx ty parent path = some q) : p.covers q = true := by
  rcases hpar with ⟨_, rfl⟩ | ⟨_, b, es, ks, _, rfl, hes⟩
  · rcases selected_covers h with ⟨a, ks, he, hc⟩ | ⟨_, _, _, _, he, _⟩
    · cases he
      exact hc
    · cases he
  · rcases selected_covers h with ⟨_, _, he, _⟩ | ⟨_, _, _, e, he, hm, hc⟩
    · cases he
    · cases he
      exact covers_trans (hes e hm) hc

/-- The version of a root has a path to a place below one it has a path to. -/
theorem versionPath_below {src : RangeSource} {p : Place} {parent : Held} {e q : Place}
    (hc : e.covers q = true) (h : (src.versionPath (some p) (some parent) e).isSome = true) :
    (src.versionPath (some p) (some parent) q).isSome = true := by
  cases hs : src.projection with
  | none =>
    have hp : p.covers e = true := by
      cases hp : p.covers e with
      | true => rfl
      | false => simp [RangeSource.versionPath, hs, hp, guard, option_failure] at h
    obtain ⟨r, rfl⟩ := covers_split (covers_trans hp hc)
    rw [versionPath_plain hs]
    rfl
  | some c =>
    obtain ⟨b, es, ks, rfl, hany⟩ := versionPath_range hs h
    obtain ⟨x, hx, hxe⟩ := List.any_eq_true.1 hany
    exact versionPath_some hs b ks hx (covers_trans hxe hc)
where
  versionPath_some {src : RangeSource} {c : String} (hs : src.projection = some c) {p : Place} (b : RunBase)
      {es : List Place} (ks : List Place) {x q : Place} (hx : x ∈ es) (hq : x.covers q = true) :
      (src.versionPath (some p) (some (.range b es ks)) q).isSome = true := by
    cases hf : es.find? fun y : Place => y.covers q with
    | none => exact absurd hq (List.find?_eq_none.1 hf x hx)
    | some y => simp [RangeSource.versionPath, hs, hf]

/-- The place a target's path names, and each place below it, have a path in
the root's version. -/
theorem selected_version {src : RangeSource} {p : Place} {parent : Held} (hpar : ParentAt src.projection p parent)
    {S : Store} {idx : String → Option Int} {ty : σ.Ty} {path : SPath} {q : Place}
    (h : selectedPlace σ S idx ty parent path = some q) :
    (src.versionPath (some p) (some parent) q).isSome = true := by
  have hp := parent_covers hpar h
  rcases hpar with ⟨hs, rfl⟩ | ⟨c, b, es, ks, hs, rfl, _⟩
  · obtain ⟨r, rfl⟩ := covers_split hp
    rw [versionPath_plain hs]
    rfl
  · rcases selected_covers h with ⟨_, _, he, _⟩ | ⟨_, _, _, e, he, hm, hc⟩
    · cases he
    · cases he
      exact versionPath_below.versionPath_some hs b ks hm hc

variable {memo memo' : List (String × Option Held)} {S : Store} {p : Place} {baseTy : σ.Ty} {parent : Held}
  {proj : Option String} {P P1 P2 H : SPath}

theorem known_covers (hpar : ParentAt proj p parent) {q0 : Place} (h : KnownAt σ memo S p baseTy parent P q0) :
    p.covers q0 = true := by
  rcases h with ⟨_, rfl⟩ | ⟨_, h⟩
  · exact covers_refl _
  · exact parent_covers hpar h

/-- The place the header's path names has what the target's own path leads to
at or below it. -/
theorem known_prefix (hl : StateLaws σ) (same : SamePath (contentIndex memo') (contentIndex memo) H P1)
    (hpar : ParentAt proj p parent) {q0 : Place} (h : KnownAt σ memo S p baseTy parent (P1 ++ P2) q0) :
    ∃ q1, KnownAt σ memo' S p baseTy parent H q1 ∧ q1.covers q0 = true := by
  by_cases h1 : P1 = []
  · subst h1
    cases same
    exact ⟨p, Or.inl ⟨rfl, rfl⟩, known_covers hpar h⟩
  · have hH : H ≠ [] := by
      intro he
      subst he
      cases same
      exact h1 rfl
    rcases h with ⟨he, _⟩ | ⟨_, h⟩
    · exact absurd (List.append_eq_nil_iff.1 he).1 h1
    · cases P2 with
      | nil =>
        rw [List.append_nil] at h
        exact ⟨q0, Or.inr ⟨hH, same_selected same S baseTy parent h⟩, covers_refl _⟩
      | cons s q =>
        obtain ⟨b0, r, _, h2, h3, _, _⟩ := selected_prefix hl (Or.inl h1) h
        refine ⟨b0, Or.inr ⟨hH, same_selected same S baseTy parent h2⟩, ?_⟩
        rw [h3]
        exact covers_append b0 r

/-! ## The target a header gives a reference -/

variable {tyOf tyOf' : String → Option σ.Ty} {ty : σ.Ty} {t t' : RefTarget} {g : Held}

/-- A reference to one place refers at or below the place its target's path
names. -/
theorem sourceAt_below (hpar : ParentAt proj p parent) (hin : parentIn memo proj p = some parent) {q : Place}
    {ks : List Place} (owned : t.entriesLength = true → proj = none ∨ t.path ≠ [])
    (h : SourceAt memo tyOf S proj p baseTy ty t (.ref q ks)) : PlaceBelow memo S proj p baseTy t q := by
  have same_parent : ∀ {g}, parentIn memo proj p = some g → g = parent := fun h1 =>
    Option.some.inj (h1.symm.trans hin)
  rcases h with ⟨_, _, g, h1, h2⟩ | ⟨_, _, _, h2⟩ | ⟨hn, _, _, _, g, h1, h2⟩ |
    ⟨par, below, held, srcTy, _, _, _, _, _, h3, h4⟩
  · obtain rfl := same_parent h1
    refine ⟨_, hin, ⟨q, ?_, covers_refl _⟩, fun r => selected_version (src := ⟨t.root, r, proj, []⟩) hpar h2⟩
    by_cases he : t.path = []
    · rw [he] at h2 ⊢
      rcases hpar with ⟨_, rfl⟩ | ⟨_, _, _, _, _, rfl, _⟩
      · rw [selected_one] at h2
        have h3 : some p = some q := h2
        cases h3
        exact Or.inl ⟨rfl, rfl⟩
      · simp [selectedPlace] at h2
    · exact Or.inr ⟨he, h2⟩
  · exact h2
  · have covers := option_any_mono (g := fun x : Place => x.covers q) (fun x hx => (Bool.and_eq_true_iff.1
      (show numberAt σ S _ _ _ _ (.ref q ks) q x = true from hx)).1) h2
    obtain ⟨q0, hk, hcov⟩ := knownAt_of (memo' := memo) (fun _ _ => rfl) covers
    have eq := same_parent h1
    rw [eq] at hk
    have within : p.covers q = true := covers_trans (known_covers hpar hk) hcov
    refine ⟨_, hin, ⟨q0, hk, hcov⟩, fun r => ?_⟩
    rcases hpar with ⟨none_, _⟩ | ⟨c, b, es, ks', some_, run, _⟩
    · rw [none_]
      simp [RangeSource.versionPath, within, guard]
    · have steps : t.path.isEmpty = false := by
        rcases owned hn with none_ | steps
        · rw [some_] at none_
          cases none_
        · exact Bool.eq_false_iff.2 fun h => steps (List.isEmpty_iff.1 h)
      obtain ⟨x, _, check⟩ := (Option.any_eq_true _ _).1 h2
      rw [some_, steps, eq, run] at check
      have inside : (es.any fun e => e.covers q) = true := numberAt_inside check
      obtain ⟨e, mem, below⟩ := List.any_eq_true.1 inside
      rw [some_, run]
      cases found : es.find? fun e => e.covers q with
      | none => exact absurd below (List.find?_eq_none.1 found e mem)
      | some e' => simp [RangeSource.versionPath, found]
  · rcases h4 with ⟨b, es, ks', rfl, hrun, _⟩ | ⟨q', ks', rfl, g, h5, ⟨q0, h6, h7⟩, h8⟩
    · obtain ⟨_, _, g, h5, ⟨q0, h6, h7⟩, _, h8⟩ := hrun
      rcases selected_covers h3 with ⟨_, _, he, _⟩ | ⟨_, _, _, e, he, hm, hc⟩
      · cases he
      · cases he
        obtain ⟨h9, h10⟩ := h8 e hm
        exact ⟨g, h5, ⟨q0, h6, covers_trans h7 (covers_trans h9 hc)⟩, fun r => versionPath_below hc (h10 r)⟩
    · rcases selected_covers h3 with ⟨_, _, he, hc⟩ | ⟨_, _, _, _, he, _⟩
      · cases he
        exact ⟨g, h5, ⟨q0, h6, covers_trans h7 hc⟩, fun r => versionPath_below hc (h8 r)⟩
      · cases he

/-- Where a target gives a reference its places, a header's target of a prefix
of the target's path, which saves the reference, gives it them too. -/
theorem sourceAt_saved (hl : StateLaws σ) (hpar : ParentAt proj p parent) (hin : parentIn memo proj p = some parent)
    (hin' : parentIn memo' proj p = some parent) (path : t.path = P1 ++ P2)
    (same : SamePath (contentIndex memo') (contentIndex memo) t'.path P1)
    {l : HeaderLoc} (saves : t'.capture = .saved l) (mode : l.mode = t.capture.mode?) (root : t'.root = t.root)
    (marked : t.entriesLength = true →
      (t'.entriesLength = true ∧ t.capture ≠ .plain ∧ P2 = []) ∨
        (t'.entriesLength = false ∧ (proj = none ∨ t.path ≠ [])))
    (unmarked : t.entriesLength = false → t'.entriesLength = false)
    (h : SourceAt memo tyOf S proj p baseTy ty t g) : SourceAt memo' tyOf' S proj p baseTy ty t' g := by
  have parents : ∀ {x}, parentIn memo proj p = some x → x = parent := fun h1 => Option.some.inj (h1.symm.trans hin)
  have run : t'.capture.isRun = t.capture.isRun := by
    rw [saves]
    exact congrArg Option.isSome mode
  cases g with
  | owned _ => exact h.elim
  | ref q ks =>
    by_cases exact_ : t.entriesLength = true ∧ t'.entriesLength = true
    · obtain ⟨num, num'⟩ := exact_
      obtain ⟨nonplain, tail⟩ : t.capture ≠ .plain ∧ P2 = [] := by
        rcases marked num with h1 | h1
        · exact h1.2
        · rw [num'] at h1; cases h1.1
      rw [tail, List.append_nil] at path
      rw [← path] at same
      rcases h with ⟨hc, _⟩ | ⟨_, _, hn, _⟩ | ⟨_, _, hk, ht, x, hx, hn⟩ | ⟨_, _, _, _, _, hn, _⟩
      · exact absurd hc nonplain
      · rw [num] at hn; cases hn
      · obtain rfl := parents hx
        refine Or.inr (Or.inr (Or.inl ⟨num', by rw [saves]; simp, run.trans hk, ht, _, hin', ?_⟩))
        rw [same_empty same, same_pathTy same]
        cases he : t.path.isEmpty with
        | true => rw [he] at hn; exact hn
        | false =>
          rw [he, ite_eq_right (by decide : ¬ false = true)] at hn
          obtain ⟨m, hm, ok⟩ := (Option.any_eq_true _ _).1 hn
          rw [ite_eq_right (by decide : ¬ false = true), same_selected same S baseTy _ hm]
          exact ok
      · rw [num] at hn; cases hn
    have ordinary : t'.entriesLength = false := by
      cases num : t.entriesLength with
      | false => exact unmarked num
      | true => exact Bool.eq_false_iff.2 fun h1 => exact_ ⟨num, h1⟩
    have owned : t.entriesLength = true → proj = none ∨ t.path ≠ [] := fun num => by
      rcases marked num with h1 | h1
      · rw [ordinary] at h1; cases h1.1
      · exact h1.2
    obtain ⟨x, h1, ⟨q0, h2, h3⟩, h4⟩ := sourceAt_below hpar hin owned h
    obtain rfl := parents h1
    rw [path] at h2
    obtain ⟨q1, h5, h6⟩ := known_prefix hl same hpar h2
    refine Or.inr (Or.inl ⟨by rw [saves]; rfl, by rw [run]; exact h.ref_kind, ordinary, _, hin',
      ⟨q1, h5, covers_trans h6 h3⟩, ?_⟩)
    rw [root]
    exact h4
  | range b es ks =>
    obtain ⟨h0, h1, h2, x, h3, ⟨q0, h4, h5⟩, h6, h7⟩ := h
    obtain rfl := parents h3
    rw [path] at h4
    obtain ⟨q1, h8, h9⟩ := known_prefix hl same hpar h4
    refine ⟨by rw [run]; exact h0, h1, h2, _, hin', ⟨q1, h8, covers_trans h9 h5⟩, fun apart => h6 ?_, fun q hq => ?_⟩
    · refine apart.imp (fun hne he => ?_) id
      rw [path] at he
      have h13 := (List.append_eq_nil_iff.1 he).1
      subst h13
      generalize t'.path = H at same hne
      cases same
      exact hne rfl
    · obtain ⟨h10, h11⟩ := h7 q hq
      refine ⟨h10, ?_⟩
      rw [root]
      exact h11

/-- A header's plain target of a plain target of the same shape gives the same
place. -/
theorem sourceAt_plain (hin : parentIn memo' proj p = parentIn memo proj p)
    (same : SamePath (contentIndex memo') (contentIndex memo) t'.path t.path)
    (plain : t.capture = .plain) (plain' : t'.capture = .plain)
    (h : SourceAt memo tyOf S proj p baseTy ty t g) : SourceAt memo' tyOf' S proj p baseTy ty t' g := by
  cases g with
  | owned _ => exact h.elim
  | range b es ks =>
    have h1 := h.1
    rw [plain] at h1
    cases h1
  | ref q ks =>
    rcases h with ⟨_, ⟨ty', h1, h2⟩, x, h3, h4⟩ | ⟨h1, _⟩ | ⟨_, hn, _⟩ | ⟨_, _, _, _, h1, _⟩
    · exact Or.inl ⟨plain', ⟨ty', (same_pathTy same baseTy).trans h1, h2⟩, x, hin.trans h3,
        same_selected same S baseTy x h4⟩
    · rw [plain] at h1
      cases h1
    · exact absurd plain hn
    · rw [plain] at h1
      cases h1

/-- `targetAt` of a header's target from the terms of `SourceAt`. -/
theorem targetAt_of {st : State σ} {v : SValuation} {ver : String}
    (kind : t.capture = .plain ∨ t.capture.isSaved = true) (hp : v.place t.root = some p)
    (hver : st.rootVer t.root = some ver) (hv : st.isVer ver = true) (hty : st.tyOf ver = some baseTy)
    (h : SourceAt (evalAll σ v st) st.tyOf S (st.projectionOf t.root) p baseTy ty t g) :
    targetAt σ st v S t g ty = true := by
  have hsrc : st.rangeSource t.root "" = ⟨t.root, st.canon "", st.projectionOf t.root, []⟩ := rfl
  have known : ∀ {x b}, (∃ q0, KnownAt σ (evalAll σ v st) S p baseTy x t.path q0 ∧ q0.covers b = true) →
      (if t.path.isEmpty then some p else selectedPlace σ S (contentIndex (evalAll σ v st)) baseTy x t.path).any
        (·.covers b) = true := by
    rintro x b ⟨q0, ⟨h1, rfl⟩ | ⟨h1, h2⟩, h3⟩
    · rw [h1]
      exact h3
    · have he : ¬ t.path.isEmpty = true := fun he => h1 (List.isEmpty_iff.1 he)
      rw [ite_eq_right he, h2]
      exact h3
  unfold targetAt
  rw [hsrc]
  cases g with
  | owned _ => exact h.elim
  | ref q ks =>
    rcases h with ⟨h1, ⟨ty', h2, h3⟩, x, h4, h5⟩ | ⟨h1, h2, ordinary, x, h3, h4, h5⟩ |
      ⟨num, hn, hr, ht, x, hx, check⟩ | ⟨_, _, _, _, h1, _⟩
    · simp [hp, hver, hv, hty, h4, h1, h2, h3, h5]
    · have hn : t.capture ≠ .plain := by
        intro he
        rw [he] at h1
        cases h1
      have h6 := known h4
      have h7 := h5 (st.canon "")
      have h8 : (!t.capture.isRun &&
          (if t.path.isEmpty then some p
            else selectedPlace σ S (contentIndex (evalAll σ v st)) baseTy x t.path).any (·.covers q) &&
          ((⟨t.root, st.canon "", st.projectionOf t.root, []⟩ : RangeSource).versionPath (some p) (some x) q).isSome) =
            true := by
        rw [h2, h6, h7]
        rfl
      simpa [hp, hver, hv, hty, h3, hn, h1, ordinary] using h8
    · have saved := kind.resolve_left hn
      simpa [hp, hver, hv, hty, hx, hn, saved, num, hr, ht] using check
    · rcases kind with h2 | h2
      · rw [h2] at h1
        cases h1
      · rw [h1] at h2
        cases h2
  | range b es ks =>
    obtain ⟨h1, h2, h3, x, h4, h5, h6, h7⟩ := h
    obtain ⟨m, hm⟩ : ∃ m, t.capture = .saved m := by
      rcases kind with hk | hk
      · rw [hk] at h1
        cases h1
      · cases hc : t.capture with
        | saved m => exact ⟨m, rfl⟩
        | _ => rw [hc] at hk; cases hk
    have hleads : (fun q : Place => t.capture.leadsTo q b) = fun q : Place => q.covers b := by
      rw [hm]
      rfl
    have h8 := known h5
    have h9 : (t.path.isEmpty && (st.projectionOf t.root).isSome || (ownedAt S b).isSome) = true := by
      by_cases apart : t.path ≠ [] ∨ st.projectionOf t.root = none
      · obtain ⟨u, hu⟩ := h6 apart
        rw [hu, Option.isSome_some, Bool.or_true]
      · have he : t.path = [] := Decidable.not_not.1 fun hne => apart (.inl hne)
        have hc : (st.projectionOf t.root).isSome = true := by
          cases hc : st.projectionOf t.root with
          | some _ => rfl
          | none => exact absurd (.inr hc) apart
        rw [he, hc]
        rfl
    have h10 : (es.all fun q => (b : Place).covers q &&
        ((⟨t.root, st.canon "", st.projectionOf t.root, []⟩ : RangeSource).versionPath (some p) (some x) q).isSome) =
          true := by
      refine List.all_eq_true.2 fun q hq => ?_
      obtain ⟨h11, h12⟩ := h7 q hq
      rw [h11, h12]
      rfl
    have h14 : (t.capture.isRun && (decide es.Nodup && (σ.element ty).isSome &&
        (if t.path.isEmpty then some p
          else selectedPlace σ S (contentIndex (evalAll σ v st)) baseTy x t.path).any
            (fun q => t.capture.leadsTo q b) &&
        (t.path.isEmpty && (st.projectionOf t.root).isSome || (ownedAt S b).isSome) &&
        es.all fun q => (b : Place).covers q &&
          ((⟨t.root, st.canon "", st.projectionOf t.root, []⟩ : RangeSource).versionPath (some p) (some x) q).isSome)) =
        true := by
      rw [hleads, h1, h3, h8, h9, h10, decide_eq_true h2]
      rfl
    simpa [hp, hver, hv, hty, h4] using h14

/-! ## The slot an element of a saved run lies in -/

theorem same_past (same : SamePath (contentIndex memo') (contentIndex memo) t'.path t.path)
    (projection : t'.projection = t.projection) (base : Option Place) (x : Option Held) (o : Option σ.Ty) (q : Place) :
    t'.past σ (contentIndex memo') base x o q = t.past σ (contentIndex memo) base x o q := by
  unfold RefTarget.past RefTarget.start
  rw [projection]
  cases t.projection with
  | none =>
    cases base with
    | none => rfl
    | some b =>
      cases o with
      | none => rfl
      | some ty =>
        dsimp only
        rw [same_after same]
  | some _ =>
    generalize t'.path = A at same ⊢
    generalize t.path = B at same ⊢
    cases x with
    | none => rfl
    | some g =>
      cases g with
      | owned _ => rfl
      | ref _ _ => rfl
      | range b es ks =>
        cases same with
        | nil => rfl
        | field _ _ => rfl
        | payload _ _ _ => rfl
        | @index x y p' q' hx rest =>
          cases o.bind σ.element with
          | none => rfl
          | some el =>
            dsimp only
            rw [hx]
            cases contentIndex memo y with
            | none => rfl
            | some z =>
              dsimp only
              by_cases h0 : 0 ≤ z
              · rw [ite_eq_left h0, ite_eq_left h0]
                cases es[z.toNat]? with
                | none => rfl
                | some e =>
                  dsimp only [Option.map_some]
                  rw [same_after rest]
              · rw [ite_eq_right h0, ite_eq_right h0]

/-- A place below the one a target's path names that lies in a slot of its
storage lies in a slot of the storage a prefix of the path names. -/
theorem inSlot_saved (hl : StateLaws σ) (hpar : ParentAt proj p parent)
    (hin : parentIn memo proj p = some parent) (hin' : parentIn memo' proj p = some parent)
    (path : t.path = P1 ++ P2) (same : SamePath (contentIndex memo') (contentIndex memo) t'.path P1)
    (projection : t.projection = proj) (projection' : t'.projection = proj) {q0 q : Place}
    (known : KnownAt σ memo S p baseTy parent t.path q0) (below : q0.covers q = true)
    (h : t.inSlot σ (contentIndex memo) (some p) (t.projection.bind (contentIn memo)) (some baseTy) q = true) :
    t'.inSlot σ (contentIndex memo') (some p) (t'.projection.bind (contentIn memo')) (some baseTy) q = true := by
  have parents : proj.bind (contentIn memo') = proj.bind (contentIn memo) := by
    cases proj with
    | none => rfl
    | some c => exact hin'.trans hin.symm
  rw [projection']
  rw [projection] at h
  cases P2 with
  | nil =>
    rw [List.append_nil] at path
    rw [← path] at same
    unfold RefTarget.inSlot at h ⊢
    rw [same_past same (projection'.trans projection.symm), parents]
    exact h
  | cons s P2 =>
    have hsel : selectedPlace σ S (contentIndex memo) baseTy parent (P1 ++ s :: P2) = some q0 := by
      rw [path] at known
      rcases known with ⟨he, _⟩ | ⟨_, hk⟩
      · exact absurd (List.append_eq_nil_iff.1 he).2 (by simp)
      · exact hk
    have hsource : SourceOf t' p (proj.bind (contentIn memo')) parent := by
      rcases hpar with ⟨h1, h2⟩ | ⟨c, b, es, ks, h1, h2, _⟩
      · exact Or.inl ⟨projection'.trans h1, _, h2⟩
      · refine Or.inr ⟨c, b, es, ks, projection'.trans h1, ?_, h2⟩
        rw [h1] at hin' ⊢
        rw [← h2]
        exact hin'
    by_cases hne : P1 ≠ [] ∨ ∃ a ks, parent = .ref a ks
    · obtain ⟨b0, r, t1, h1, h2, h3, h4⟩ := selected_prefix hl hne hsel
      obtain ⟨bt, h5, h6⟩ := selected_past hl hsource (same_selected same S baseTy parent h1)
      rw [same_pathTy same, h3] at h5
      cases h5
      obtain ⟨r', rfl⟩ := covers_split below
      have h7 := h6 (r ++ r')
      rw [← List.append_assoc] at h7
      unfold RefTarget.inSlot
      rw [h2]
      dsimp only
      rw [h7]
      dsimp only
      rcases h4 r' with h8 | h8
      · rw [h8]
        rfl
      · rw [h8, Bool.or_true]
    · have h1 : P1 = [] := Classical.byContradiction fun h1 => hne (Or.inl h1)
      subst h1
      have h2 : t'.path = [] := by
        generalize t'.path = A at same ⊢
        cases same
        rfl
      rcases hpar with ⟨_, h3⟩ | ⟨c, _, _, _, h3, _⟩
      · exact absurd (Or.inr ⟨_, _, h3⟩) hne
      · unfold RefTarget.inSlot RefTarget.past RefTarget.start
        rw [projection', h3, h2]
        dsimp only
        generalize (some c).bind (contentIn memo') = o
        cases o with
        | none => rfl
        | some g => cases g <;> rfl

end SavedPaths
end StateProof
end Kernel
