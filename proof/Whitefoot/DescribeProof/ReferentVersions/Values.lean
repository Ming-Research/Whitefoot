import Whitefoot.DescribeProof.ReferentVersions.Agreement

/-!
# Parameter contents through a value write (#2199)

Keep the comparison at the write entries separate from the observations
in coverage. A type is required even for a version that only an indirect
read can select. Presence and agreement are used for different purposes:
a projected walk needs the former even when no write entry names it.
-/

namespace Kernel.ReferentVersions

open StateProof StateProof.Writes StateProof.Growing

variable {σ : StateSetting} {st T : State σ} {a b : ArrivalAt σ} {v u : SValuation}
  {row : List RowEntry} {d : FormalReads} {h : Held} {ty : σ.Ty} {x : Option Owned}
  {root : String} {p : Place}

/-- The type of the complete version and the comparisons needed when a
later update uses the contents of a window. -/
structure ValueAt (σ : StateSetting) (row : List RowEntry) (s : Store) (_ : String)
    (d : FormalReads) (ty : σ.Ty) (h : Held) (x : Option Owned) : Prop where
  base : ReadBase σ ty x d.mode.isSome
  present : x.isSome = true
  filled : FilledSlots h x
  agrees : ∀ e ∈ row, e.cat = .writes → e.path.param = d.parameter → AgreesAt s e h x

theorem values_entry (laws : StateLaws σ) {sig : EntrySig σ} (entry : EntryArrival σ sig a)
    (like : Extend.QuietWF (entryRoots σ sig) st) (cover : CoversUnder σ st a v) :
    AtFormals st v (ValueAt σ row a.store) := by
  apply atFormals_entry laws entry like cover
  intro r d ty p h _ held
  obtain ⟨w, eq, typed⟩ := capture_content held
  exact ⟨eq.symm ▸ typed, Option.isSome_iff_exists.mpr ⟨w, eq⟩, filled_capture held,
    fun _ _ _ _ => agrees_entry _ _ _⟩

theorem values_at_cut (before : AtFormals st v (ValueAt σ row a.store))
    (laws : StateLaws σ) (cover : CoversUnder σ st a v)
    (later : List (Act σ))
    (params : ∀ act ∈ later, ∀ r path, act.place? = some ⟨.root r, path⟩ →
      ∀ d, st.formal? r = some d → ParameterRoot st d) :
    ReferentVersionsAt st v a later :=
  before.versions laws cover (fun _ _ _ _ _ val => val.base) params
    (fun _ _ _ _ _ _ val => val.filled) (fun _ _ _ _ _ _ _ _ _ _ _ _ val => val.present)

/-- Transport agreement without any condition on the storage outside
the selected places. This also applies to changes by another strand. -/
theorem ValueAt.kept {s t : Store} (before : ValueAt σ row s root d ty h x)
    (kept : ∀ e ∈ row, e.cat = .writes → e.path.param = d.parameter →
      ∀ r z, CutPath e h r z → ownedAt t z = ownedAt s z) : ValueAt σ row t root d ty h x := by
  refine ⟨before.base, before.present, before.filled, ?_⟩
  intro e member cat param r z path
  exact (before.agrees e member cat param r z path).trans (kept e member cat param r z path).symm

variable {y : Owned} {q : Path} {prev next : Option Held}

/-- The path of an edit is relative to the version. For a run the
first index is the captured element, with its own type. -/
def EditFits (σ : StateSetting) (d : FormalReads) (ty : σ.Ty) (x : Option Owned) (q : Path) (y : Owned) : Prop :=
  (d.mode.isSome = false → FitsEdit σ ty x q y) ∧
  (d.mode.isSome = true → ∃ i tail, q = i :: tail ∧ ∀ el, σ.element ty = some el →
    FitsEdit σ el (x.bind (·.at? [i])) tail y)

theorem ValueAt.own {s t : Store} (before : ValueAt σ row s root d ty h (ownedOf prev))
    (laws : StateLaws σ) (put : s.put p (some (.owned y)) = some t)
    (loc : h.placeBelow q = some p) (write : Writes.Written q (some (.owned y)) prev next)
    (fits : EditFits σ d ty (ownedOf prev) q y)
    (distinct : ∀ b es ks, h = .range b es ks → placesApart es = true) :
    ValueAt σ row t root d ty h (ownedOf next) := by
  obtain ⟨present, base⟩ := written_base laws before.base write fits.1 fits.2
  refine ⟨base, present, ?_, fun e mem cat param =>
    (before.agrees e mem cat param).own put loc (written_put write) distinct⟩
  by_cases whole : q = []
  · subst q
    intro b es ks eq
    subst h
    cases loc
  exact before.filled.written whole write

/-- A value edit, either direct or through a selected reference. Obtain
the capture's type and the placement of the edit from coverage and the
actual write. Only the source typing of the replacement and separation
of other parameters remain to be supplied. -/
theorem values_written {wk : WriteKind} {c : Option Held} (laws : StateLaws σ) (well : st.WellFormed = true)
    (cover : CoversUnder σ st a v) (before : AtFormals st v (ValueAt σ row a.store))
    (keeps : KeepsInputs st v u) (edit : Edit st T a b u wk root p c)
    (fits : ∀ d, st.formal? root = some d → ∀ old ty base q,
      Wrote st T a u root old ty base p q c →
      ∃ y, c = some (.owned y) ∧ EditFits σ d ty (contentValue (evalAll σ u st) old) q y)
    (apart : ∀ r d, r ≠ root → st.formal? r = some d → ∀ h,
      contentIn (evalAll σ u st) d.capture = some h →
      ∀ e ∈ row, e.cat = .writes → e.path.param = d.parameter → ∀ path z, CutPath e h path z →
        p.overlaps z = false) :
    AtFormals T u (ValueAt σ row b.store) := by
  have memo := FollowsProof.evalAll_kept (Extend.wellFormed_iff.mp well) keeps
  have initial : AtFormals st u (ValueAt σ row a.store) := by
    unfold AtFormals
    rw [memo]
    exact before
  obtain ⟨old, t, base, path, W⟩ := edit.wrote
  refine AtFormals.wrote initial well W edit.others ?_ ?_
  · intro d ty h prev next formal entry cap eq prop write
    subst prev
    obtain ⟨z, atPlace, agree⟩ := cover.2.2.2.1 (root, old) (mem_of_lookup _ W.rootVer)
    dsimp only at atPlace agree
    have same := Option.some.inj (atPlace.symm.trans W.place)
    subst z
    unfold RootAgreement at agree
    rw [formal, ← memo] at agree
    obtain ⟨capturedValue, ct, parts⟩ := Iterations.formalParts_of laws agree
    have hc := Option.some.inj (parts.capture.symm.trans cap)
    have ht := Option.some.inj (parts.entryTy.symm.trans entry)
    have hv := Option.some.inj (parts.verTy.symm.trans W.oldTy)
    subst capturedValue
    subst ct
    subst t
    have whereAt := (FollowsProof.lands_below formal W.lands cap parts.held).1
    obtain ⟨w, rfl, fit⟩ := fits d formal old ty base path W
    rw [contentValue_eq] at fit
    refine prop.own laws edit.put whereAt write fit ?_
    intro b es ks eq
    have held := parts.held
    rw [eq] at held
    simp only [captureTyped, Bool.and_eq_true] at held
    exact held.1.2
  · intro r d ty h x ne formal cap prop
    refine prop.kept ?_
    intro e mem cat param path z selected
    rw [ownedAt_eq, ownedAt_eq, get?_put_apart edit.put (apart r d ne formal h cap e mem cat param path z selected)]

end Kernel.ReferentVersions
