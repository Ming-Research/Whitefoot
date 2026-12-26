import Whitefoot.DescribeProof.ReferencesSelect.WalksKept
import Whitefoot.StateProof.Fits

/-!
# Places that steps of types lead to from one another

An activation's roots and references refer to places of one store, and one of them can lie
below another. `Aligned` says that of two such places, each with its type, steps of the
upper one's type lead to the lower one, by the tags the store has below the upper one.
Nothing is said of the store above the uppermost, which other activations own.

- What steps lead to from such places is aligned with them (`aligned_reached`): so is
  the place a path selects, and the slot an element of a run is.
- A write leaves aligned the places it does not lie above (`aligned_put`), and so does
  any other change of the store that keeps the tags above them (`aligned_tags`).
- A place in another store root is aligned with them all (`aligned_root`).
-/

namespace Kernel
namespace DescribeProof
namespace HeldReferences

open StateProof ReferencesSelect

variable {σ : StateSetting}

/-- Steps of the type `tu` lead in the store from the place `u` to `x`, of the type `tx`. -/
def LedFrom (σ : StateSetting) (s : Store) (u : Place) (tu : σ.Ty) (x : Place) (tx : σ.Ty) : Prop :=
  ∃ q, x = u.below q ∧ TypeLeads σ (tagsAt s u) tu q tx

/-- Of any two places of a set, each with its type, steps lead from the upper to the lower. -/
def Aligned (σ : StateSetting) (s : Store) (A : Place → σ.Ty → Prop) : Prop :=
  ∀ u tu x tx, A u tu → A x tx → u.covers x = true → LedFrom σ s u tu x tx

/-- The places steps lead to from those of a set. -/
def Reached (σ : StateSetting) (s : Store) (A : Place → σ.Ty → Prop) (x : Place) (tx : σ.Ty) : Prop :=
  ∃ u tu, A u tu ∧ LedFrom σ s u tu x tx

theorem ledFrom_self (s : Store) (u : Place) (tu : σ.Ty) : LedFrom σ s u tu u tu :=
  ⟨[], by simp [Place.below], .nil _ _⟩

theorem ledFrom_covers {s : Store} {u x : Place} {tu tx : σ.Ty} (h : LedFrom σ s u tu x tx) : u.covers x = true := by
  obtain ⟨q, rfl, _⟩ := h
  exact covers_iff.2 ⟨rfl, List.prefix_append u.path q⟩

theorem ledFrom_type {s : Store} {u : Place} {tu tx : σ.Ty} (h : LedFrom σ s u tu u tx) : tu = tx := by
  obtain ⟨q, eq, way⟩ := h
  have path : u.path = u.path ++ q := congrArg Place.path eq
  have nil : q = [] := by simpa using path
  subst nil
  rcases leads_first way with ⟨_, same⟩ | ⟨t, r, mid, eq, step, _⟩
  · exact same
  · exact absurd (List.append_eq_nil_iff.1 eq.symm).1 (typeStep_ne_nil step)

theorem ledFrom_trans {s : Store} {u x y : Place} {tu tx ty : σ.Ty} (h : LedFrom σ s u tu x tx)
    (h' : LedFrom σ s x tx y ty) : LedFrom σ s u tu y ty := by
  obtain ⟨q, rfl, way⟩ := h
  obtain ⟨q', rfl, way'⟩ := h'
  refine ⟨q ++ q', by simp [Place.below], leads_append way ?_⟩
  rw [tagsAt_below]
  exact way'

/-- Where steps lead from one place to two, the upper of which is above the lower, steps
lead from the one to the other. -/
theorem ledFrom_split (laws : StateLaws σ) {s : Store} {u x y : Place} {tu tx ty : σ.Ty} (h : LedFrom σ s u tu x tx)
    (h' : LedFrom σ s u tu y ty) (over : x.covers y = true) : LedFrom σ s x tx y ty := by
  obtain ⟨q, rfl, way⟩ := h
  obtain ⟨q', rfl, way'⟩ := h'
  have pre : q <+: q' := (List.prefix_append_right_inj u.path).1 (covers_iff.1 over).2
  obtain ⟨r, rfl, rest⟩ := leads_split laws way way' pre
  refine ⟨r, by simp [Place.below], ?_⟩
  rw [← tagsAt_below]
  exact rest

theorem covers_comparable {u x y : Place} (h : u.covers y = true) (h' : x.covers y = true) :
    u.covers x = true ∨ x.covers u = true := by
  obtain ⟨r1, p1⟩ := covers_iff.1 h
  obtain ⟨r2, p2⟩ := covers_iff.1 h'
  rcases List.prefix_or_prefix_of_prefix p1 p2 with p | p
  · exact .inl (covers_iff.2 ⟨r2.symm.trans r1, p⟩)
  · exact .inr (covers_iff.2 ⟨r1.symm.trans r2, p⟩)

theorem covers_through {u x y : Place} (h : u.covers x = true) (h' : x.covers y = true) : u.covers y = true := by
  obtain ⟨r1, p1⟩ := covers_iff.1 h
  obtain ⟨r2, p2⟩ := covers_iff.1 h'
  exact covers_iff.2 ⟨r2.trans r1, p1.trans p2⟩

/-- A place of an aligned set leads to each place below it that the set leads to. -/
theorem aligned_leads (laws : StateLaws σ) {s : Store} {A : Place → σ.Ty → Prop} (h : Aligned σ s A) {u y : Place}
    {tu ty : σ.Ty} (at_ : A u tu) (way : Reached σ s A y ty) (over : u.covers y = true) : LedFrom σ s u tu y ty := by
  obtain ⟨u', tu', at', way'⟩ := way
  rcases covers_comparable over (ledFrom_covers way') with c | c
  · exact ledFrom_trans (h _ _ _ _ at_ at' c) way'
  · exact ledFrom_split laws (h _ _ _ _ at' at_ c) way' over

theorem aligned_reached (laws : StateLaws σ) {s : Store} {A : Place → σ.Ty → Prop} (h : Aligned σ s A) :
    Aligned σ s (Reached σ s A) := by
  intro x tx y ty hx hy over
  obtain ⟨u, tu, at_, way⟩ := hx
  exact ledFrom_split laws way (aligned_leads laws h at_ hy (covers_through (ledFrom_covers way) over)) over

theorem aligned_sub {s : Store} {A B : Place → σ.Ty → Prop} (h : Aligned σ s A) (sub : ∀ x t, B x t → A x t) :
    Aligned σ s B :=
  fun u tu x tx hu hx => h u tu x tx (sub u tu hu) (sub x tx hx)

/-- One place has one type in an aligned set. -/
theorem aligned_type {s : Store} {A : Place → σ.Ty → Prop} (h : Aligned σ s A) {x : Place} {t t' : σ.Ty}
    (one : A x t) (two : A x t') : t = t' :=
  ledFrom_type (h x t x t' one two (covers_self x))

theorem aligned_tags {s t : Store} {A : Place → σ.Ty → Prop} (h : Aligned σ s A)
    (same : ∀ x tx, A x tx → ∀ d : Place, d.covers x = true → d ≠ x → tagAt t d = tagAt s d) : Aligned σ t A := by
  intro u tu x tx hu hx over
  obtain ⟨q, rfl, way⟩ := h u tu x tx hu hx over
  refine ⟨q, rfl, leads_congr way fun d pre ne => same _ _ hx (u.below d) ?_ fun eq => ne ?_⟩
  · exact covers_iff.2 ⟨rfl, (List.prefix_append_right_inj u.path).2 pre⟩
  · have paths : u.path ++ d = u.path ++ q := congrArg Place.path eq
    exact List.append_cancel_left paths

theorem aligned_put {s t : Store} {A : Place → σ.Ty → Prop} (h : Aligned σ s A) {p : Place} {y : Option Held}
    (put : s.put p y = some t) (off : ∀ x tx, A x tx → p.covers x = true → p = x) : Aligned σ t A := by
  intro u tu x tx hu hx over
  obtain ⟨q, rfl, way⟩ := h u tu x tx hu hx over
  exact ⟨q, rfl, leads_put put (off _ _ hx) way⟩

/-- A place in a store root none of the others lies in is aligned with them. -/
theorem aligned_root {s : Store} {A : Place → σ.Ty → Prop} (h : Aligned σ s A) {p : Place} {ty : σ.Ty}
    (apart : ∀ x tx, A x tx → x.root ≠ p.root) : Aligned σ s fun x tx => A x tx ∨ (x = p ∧ tx = ty) := by
  intro u tu x tx hu hx over
  have root := (covers_iff.1 over).1
  rcases hu with hu | ⟨rfl, rfl⟩
  · rcases hx with hx | ⟨rfl, rfl⟩
    · exact h u tu x tx hu hx over
    · exact absurd root.symm (apart u tu hu)
  · rcases hx with hx | ⟨rfl, rfl⟩
    · exact absurd root (apart x tx hx)
    · exact ledFrom_self s _ _

/-- The place a path selects from what a reference holds is one steps lead to from it, or
from the element of its run the path starts in. -/
theorem ledFrom_walk {s : Store} {idx : String → Option Int} {p : Place} {ks : List Place} {ty el : σ.Ty}
    {path : SPath} {q : Place} (h : selectedPlace σ s idx ty (.ref p ks) path = some q)
    (typed : pathTy σ ty path = some el) (laws : StateLaws σ) : LedFrom σ s p ty q el := by
  unfold selectedPlace at h
  dsimp only at h
  cases path with
  | nil =>
    simp only [List.isEmpty_nil, ↓reduceIte, Option.some.injEq] at h
    simp only [pathTy, Option.some.injEq] at typed
    subst h
    subst typed
    exact ledFrom_self s _ _
  | cons step rest =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨w, held, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨r, t⟩, walk, eq⟩ := Option.bind_eq_some_iff.1 h
    have eq : (⟨p.root, p.path ++ r⟩ : Place) = q := Option.some.inj eq
    subst eq
    have same : t = el := Option.some.inj ((afterPath_walk laws (step :: rest) w ty r t walk).1.symm.trans typed)
    subst same
    refine ⟨r, rfl, ?_⟩
    rw [tagsAt_owned held]
    exact leads_of_walk (step :: rest) w ty _ r walk

end HeldReferences
end DescribeProof
end Kernel
