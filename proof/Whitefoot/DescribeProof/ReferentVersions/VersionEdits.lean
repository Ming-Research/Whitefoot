import Whitefoot.DescribeProof.ReferencesSelect.WalksKept
import Whitefoot.DescribeProof.ReferentVersions.Acts
import Whitefoot.DescribeProof.RootTypes.Evaluated

/-!
# The type of an edit from the version's own path (#2199)

The act that writes through a reference compares the place in the store
with the place its path has in the version. That second path is a walk
in the version, so it gives the variants above the written part and the
part's type there. No agreement at a row entry and no machine at the
point is needed.
-/

namespace Kernel.ReferentVersions

open StateProof StateProof.Writes StateProof.Growing StateProof.ValueActs FormsProof
open DescribeProof.ReferencesSelect (leads_of_walk)

variable {σ : StateSetting} {st T : State σ} {a : ArrivalAt σ} {v u : SValuation} {row : List RowEntry}

/-- A walk in a typed value ends at a part of the type it gives, so a
value of that type can replace it. -/
theorem walked_fits (laws : StateLaws σ) {idx : String → Option Int} {path : SPath} {x y : Owned} {ty t : σ.Ty}
    {q : Path} (typed : σ.typed x ty = true) (walk : walkPath σ idx x ty path = some (q, t))
    (fit : σ.typed y t = true) : FitsEdit σ ty (some x) q y := by
  have way := leads_of_walk _ _ _ _ _ walk
  have present := DescribeProof.ReferencesSelect.walk_present laws _ _ _ _ _ typed walk
  cases q with
  | nil =>
    have empty : path = [] := by
      by_cases h : path = []
      · exact h
      · exact absurd rfl (walk_ne_nil h walk)
    subst path
    have eq : ty = t := by simpa only [walkPath, Option.some.injEq, Prod.mk.injEq, true_and] using walk
    show σ.typed y ty = true
    rw [eq]
    exact fit
  | cons i tail =>
    intro z eq
    cases eq
    exact ⟨t, way, present, fit⟩

/-- The place a path has below a root that is no range is where the walk
in the root's version leads. -/
theorem place_walk {root ver : String} {path : SPath} {p p0 : Place} {ty : σ.Ty} {w : Owned}
    (plain : st.projectionOf root = none) (place : placeAtPath σ st v root path = some p)
    (at_ : v.place root = some p0) (rootVer : st.rootVer root = some ver) (type : st.tyOf ver = some ty)
    (content : contentValue (evalAll σ v st) ver = some w) :
    ∃ q t, walkPath σ (intIn (evalAll σ v st)) w ty path = some (q, t) ∧ p = ⟨p0.root, p0.path ++ q⟩ := by
  unfold placeAtPath at place
  rw [at_, rootVer] at place
  simp only [plain] at place
  cases path with
  | nil =>
    simp only [List.isEmpty_nil, ↓reduceIte, Option.some.injEq] at place
    subst p
    exact ⟨[], ty, by simp only [walkPath], by rw [List.append_nil]⟩
  | cons s rest =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, contentValue_some content, type] at place
    obtain ⟨⟨q, t⟩, walk, inside⟩ := Option.bind_eq_some_iff.1 place
    dsimp only at inside
    split at inside
    · cases inside
      exact ⟨q, t, walk, rfl⟩
    · cases inside

/-- A write at a path of an ordinary reference parameter's referent fits
the version it changes, where the value written has the path's type. -/
theorem place_fits (laws : StateLaws σ) (cover : CoversUnder σ st a v)
    (before : AtFormals st v (ValueAt σ row a.store)) {root : String} {d : FormalReads} {path : SPath} {p : Place}
    (formal : st.formal? root = some d) (single : d.mode.isSome = false)
    (place : placeAtPath σ st v root path = some p) (same : evalAll σ u st = evalAll σ v st)
    {y : Owned} {target : σ.Ty}
    (leads : ∀ ver ty, st.rootVer root = some ver → st.tyOf ver = some ty → pathTy σ ty path = some target)
    (fit : σ.typed y target = true) {ver : String} {ty : σ.Ty} {base : Place} {q : Path} {c : Option Held}
    (wrote : Wrote st T a u root ver ty base p q c) :
    EditFits σ d ty (contentValue (evalAll σ u st) ver) q y := by
  have plain : st.projectionOf root = none := by
    have mode := Iterations.projection_mode formal
    rw [single] at mode
    exact Option.not_isSome_iff_eq_none.1 (by rw [mode]; exact Bool.false_ne_true)
  obtain ⟨name, t, _, rootVer, type, _, value⟩ := before.current laws cover formal
  have eq := Option.some.inj (rootVer.symm.trans wrote.rootVer)
  subst name
  have eq := Option.some.inj (type.symm.trans wrote.oldTy)
  subst t
  obtain ⟨w, content⟩ := Option.isSome_iff_exists.1 value.present
  have typed := value.base
  rw [single, content] at typed
  obtain ⟨q', t, walk, location⟩ := place_walk plain place (by rw [cover.2.1]; exact wrote.place) rootVer type content
  have lands := wrote.lands
  unfold Lands at lands
  rw [plain] at lands
  have path_ : q' = q := List.append_cancel_left (congrArg Place.path (location.symm.trans lands))
  subst q'
  have ends := Option.some.inj ((walk_type walk).symm.trans (leads ver ty rootVer type))
  subst t
  rw [same, content]
  exact ⟨fun _ => walked_fits laws (typed w rfl) walk fit, fun range => by rw [single] at range; cases range⟩

/-- The type a reference to one place refers to is the type of its target's
path in the root's version. -/
theorem target_type (laws : StateLaws σ) {s : Store} {t : RefTarget} {h : Held} {rty : σ.Ty}
    (plain : t.capture = .plain) (resolves : targetAt σ st v s t h rty = true) {ver : String} {ty : σ.Ty}
    (rootVer : st.rootVer t.root = some ver) (type : st.tyOf ver = some ty) : pathTy σ ty t.path = some rty := by
  obtain ⟨_, name, base, _, at_, _, typed, source⟩ := sourceAt_of_targetAt (v' := v) (memo := evalAll σ v st)
    (tyOf := st.tyOf) resolves (fun _ _ => rfl) (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) rfl
  have eq := Option.some.inj (at_.symm.trans rootVer)
  subst name
  have eq := Option.some.inj (typed.symm.trans type)
  subst base
  cases h with
  | owned _ => exact source.elim
  | range _ _ _ =>
    have run := source.1
    rw [plain] at run
    simp [Capture.isRun, Capture.mode?] at run
  | ref _ _ =>
    rcases source with ⟨_, ⟨other, leads, sameTy⟩, _⟩ | ⟨saved, _⟩ | ⟨_, _, _, _, element, _⟩
    · rw [leads, laws.same_ty _ _ sameTy]
    · rw [plain] at saved
      simp [Capture.isSaved] at saved
    · rw [plain] at element
      cases element

/-- A write through a reference to one place of an ordinary parameter's
referent fits the version. The act gives the place in the version and the
source gives the value the type of the reference's path. -/
theorem through_fits (laws : StateLaws σ) (cover : CoversUnder σ st a v)
    (before : AtFormals st v (ValueAt σ row a.store)) {ref : String} {t : RefTarget} {path : SPath} {p : Place}
    {d : FormalReads} {h : Held} {rty target : σ.Ty} {y : Owned}
    (formal : st.formal? t.root = some d) (single : d.mode.isSome = false) (plain : t.capture = .plain)
    (goes : throughPlace σ st v a.store ref t path = some p) (resolves : targetAt σ st v a.store t h rty = true)
    (leads : pathTy σ rty path = some target) (fit : σ.typed y target = true)
    (same : evalAll σ u st = evalAll σ v st) {ver : String} {ty : σ.Ty} {base : Place} {q : Path} {c : Option Held}
    (wrote : Wrote st T a u t.root ver ty base p q c) :
    EditFits σ d ty (contentValue (evalAll σ u st) ver) q y := by
  have place := (throughPlace_at goes).resolve_right fun other => by
    have bad := other.1
    simp [plain] at bad
  refine place_fits laws cover before formal single place.2 same ?_ fit wrote
  intro name t0 rootVer type
  rw [DescribeProof.RootTypes.pathTy_append, target_type laws plain resolves rootVer type, Option.bind_some,
    pathTy_canonical]
  exact leads

end Kernel.ReferentVersions
