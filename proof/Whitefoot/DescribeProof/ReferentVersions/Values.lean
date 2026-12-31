module

public import Whitefoot.DescribeProof.ReferentVersions.Agreement
public import Whitefoot.DescribeProof.ReferentVersions.ObservedEdits

/-!
# Parameter contents through a value write (#2199)

Keep the comparison at the write entries separate from the observations
in coverage. The type is of the parameters followed, as the content is. Presence
and agreement are used for different purposes: a projected walk needs the former even when no write entry names it.
-/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof StateProof.Writes StateProof.Growing

variable {σ : StateSetting} {st T : State σ} {a b : ArrivalAt σ} {v u : SValuation}
  {row : List RowEntry} {alive : String → Prop} {d : FormalReads} {h : Held} {ty : σ.Ty} {x : Option Owned}
  {root : String} {p : Place}

/-- The parameters whose referent keeps a content for as long as the activation
runs: those the row writes, which no other write can end, and those of `alive`,
which a later use finds valid. A parameter the row does not name can end by a
write through another one, and a loop's header may then take its version from a
store that holds nothing at its place, or something of another type. The same is
so of a range whose length alone the row names: that entry is at no element. -/
def Tracked (row : List RowEntry) (alive : String → Prop) (r : String) (d : FormalReads) : Prop :=
  alive r ∨ ∃ e ∈ row, e.cat = .writes ∧ e.path.param = d.parameter ∧ (d.mode.isSome = true → e.path.steps = [])

theorem tracked_row {e : RowEntry} (mem : e ∈ row) (cat : e.cat = .writes) (param : e.path.param = d.parameter)
    (elements : d.mode.isSome = true → e.path.steps = []) : Tracked row alive root d :=
  .inr ⟨e, mem, cat, param, elements⟩

/-- The row names a write of the parameter, of its elements or of a length alone. -/
def WrittenByRow (row : List RowEntry) (d : FormalReads) : Prop :=
  ∃ e ∈ row, e.cat = .writes ∧ e.path.param = d.parameter

/-- The type of the complete version and the comparisons needed when a
later update uses the contents of a window. All is said of the parameters that are
`Tracked`: a version of any other can hold nothing, or a value of another type. -/
structure ValueAt (σ : StateSetting) (row : List RowEntry) (alive : String → Prop) (s : Store) (r : String)
    (d : FormalReads) (ty : σ.Ty) (h : Held) (x : Option Owned) : Prop where
  base : Tracked row alive r d → ReadBase σ ty x d.mode.isSome
  present : Tracked row alive r d → x.isSome = true
  filled : Tracked row alive r d → FilledSlots h x
  agrees : ∀ e ∈ row, e.cat = .writes → e.path.param = d.parameter → AgreesAt s e h x

/-- Nothing is asked of a parameter that is not followed. -/
theorem ValueAt.untracked {s : Store} {r : String} (no : ¬ Tracked row alive r d)
    (range : d.mode.isSome = true → ∃ b es ks, h = .range b es ks) : ValueAt σ row alive s r d ty h x := by
  refine ⟨fun t => absurd t no, fun t => absurd t no, fun t => absurd t no, fun e mem cat param q z path => ?_⟩
  refine absurd (tracked_row mem cat param fun mode => ?_) no
  obtain ⟨_, _, _, rfl⟩ := range mode
  exact path.1

/-- Fewer parameters that last ask for less. -/
theorem AtFormals.fewer {more : String → Prop} {s : Store} (all : AtFormals st v (ValueAt σ row more s))
    (sub : ∀ r, alive r → more r) : AtFormals st v (ValueAt σ row alive s) := by
  intro r d formal
  obtain ⟨ver, ty, h, root, type, cap, value⟩ := all r d formal
  have wide : Tracked row alive r d → Tracked row more r d := Or.imp_left (sub r)
  exact ⟨ver, ty, h, root, type, cap, fun t => value.base (wide t), fun t => value.present (wide t), fun t => value.filled (wide t),
    value.agrees⟩

theorem values_entry (laws : StateLaws σ) {sig : EntrySig σ} (entry : EntryArrival σ sig a)
    (like : Extend.QuietWF (entryRoots σ sig) st) (cover : CoversUnder σ st a v) :
    AtFormals st v (ValueAt σ row alive a.store) := by
  apply atFormals_entry laws entry like cover
  intro r d ty p h _ held
  obtain ⟨w, eq, typed⟩ := capture_content held
  exact ⟨fun _ => eq.symm ▸ typed, fun _ => Option.isSome_iff_exists.mpr ⟨w, eq⟩, fun _ => filled_capture held,
    fun _ _ _ _ => agrees_entry _ _ _⟩

theorem values_at_cut (before : AtFormals st v (ValueAt σ row alive a.store))
    (laws : StateLaws σ) (cover : CoversUnder σ st a v)
    {fixed : String → Prop} (later : List (Act σ)) (valid : ∀ r, fixed r → formalValid st a r = true → alive r)
    (params : ∀ act ∈ later, ∀ r path, act.place? = some ⟨.root r, path⟩ →
      ∀ d, st.formal? r = some d → ParameterRoot st d) :
    ReferentVersionsAt fixed st v a later :=
  before.versions laws cover (fun r _ _ _ _ kept ok val => val.base (.inl (valid r kept ok))) params
    (fun r _ _ _ _ _ kept ok val => val.filled (.inl (valid r kept ok)))
    (fun _ _ r _ _ _ kept ok _ _ _ _ _ val => val.present (.inl (valid r kept ok)))

/-- The referent of a parameter that lasts has its content at a cut, also where
the remaining acts borrow it whole and walk no step of it. -/
theorem AtFormals.content (before : AtFormals st v (ValueAt σ row alive a.store))
    (laws : StateLaws σ) (cover : CoversUnder σ st a v) {r : String} (known : (st.formal? r).isSome = true)
    (lasts : alive r) : ReferentContent st v r := by
  obtain ⟨d, formal⟩ := Option.isSome_iff_exists.mp known
  obtain ⟨ver, ty, h, root, type, _, holds⟩ := before.current laws cover formal
  obtain ⟨V, value⟩ := Option.isSome_iff_exists.mp (holds.present (.inl lasts))
  refine ⟨ver, ty, V, root, type, value, ?_⟩
  rw [Iterations.projection_mode formal, ← value]
  exact holds.base (.inl lasts)

/-- Transport agreement without any condition on the storage outside
the selected places. This also applies to changes by another strand. -/
theorem ValueAt.kept {s t : Store} (before : ValueAt σ row alive s root d ty h x)
    (kept : ∀ e ∈ row, e.cat = .writes → e.path.param = d.parameter →
      ∀ r z, CutPath e h r z → ownedAt t z = ownedAt s z) : ValueAt σ row alive t root d ty h x := by
  refine ⟨before.base, before.present, before.filled, ?_⟩
  intro e member cat param r z path
  exact (before.agrees e member cat param r z path).trans (kept e member cat param r z path).symm

variable {y : Owned} {q : Path} {prev next : Option Held}

theorem ValueAt.own {s t : Store} (before : ValueAt σ row alive s root d ty h (ownedOf prev))
    (put : s.put p (some (.owned y)) = some t)
    (loc : h.placeBelow q = some p) (write : Writes.Written q (some (.owned y)) prev next)
    (kept : Tracked row alive root d → (ownedOf next).isSome = true ∧ ReadBase σ ty (ownedOf next) d.mode.isSome)
    (distinct : ∀ b es ks, h = .range b es ks → placesApart es = true) :
    ValueAt σ row alive t root d ty h (ownedOf next) := by
  refine ⟨fun tracked => (kept tracked).2, fun tracked => (kept tracked).1, fun tracked => ?_, fun e mem cat param =>
    (before.agrees e mem cat param).own put loc (written_put write) distinct⟩
  by_cases whole : q = []
  · subst q
    intro b es ks eq
    subst h
    cases loc
  exact (before.filled tracked).written whole write

/-- A value edit, either direct or through a selected reference. Coverage and
the actual write give the capture's type, the placement of the edit and the
type of the new version. Remaining are that a parameter's referent held a value
at the place and takes an owned one, and the separation of other parameters. -/
theorem values_written {wk : WriteKind} {c : Option Held} (laws : StateLaws σ) (well : st.WellFormed = true)
    (rooted : st.formalsRooted = true)
    (cover : CoversUnder σ st a v) (after : CoversUnder σ T b u) (before : AtFormals st v (ValueAt σ row alive a.store))
    (keeps : KeepsInputs st v u) (edit : Edit st T a b u wk root p c)
    (filled : (st.formal? root).isSome = true → (∃ y, c = some (.owned y)) ∧ (ownedAt a.store p).isSome = true)
    (apart : ∀ r d, r ≠ root → st.formal? r = some d → ∀ h,
      contentIn (evalAll σ u st) d.capture = some h →
      ∀ e ∈ row, e.cat = .writes → e.path.param = d.parameter → ∀ path z, CutPath e h path z →
        p.overlaps z = false) :
    AtFormals T u (ValueAt σ row alive b.store) := by
  have memo := FollowsProof.evalAll_kept (Extend.wellFormed_iff.mp well) keeps
  have initial : AtFormals st u (ValueAt σ row alive a.store) := by
    unfold AtFormals
    rw [memo]
    exact before
  have place : u.place = v.place := after.2.1.trans (edit.same.2.1.trans cover.2.1.symm)
  have took : u.took = v.took := after.1.trans (edit.same.2.2.1.trans cover.1.symm)
  have now := FollowsProof.coversUnder_same memo took place cover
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
    obtain ⟨⟨w, eq⟩, present⟩ := filled (by rw [formal]; rfl)
    subst c
    obtain ⟨new, found⟩ := Option.isSome_iff_exists.mp (W.keeps root (by rw [W.rootVer]; rfl))
    have member := mem_of_lookup _ found
    have same := written_unique write (W.mine (root, new) member rfl).2
    refine prop.own edit.put whereAt write (fun tracked => ?_) ?_
    · have kept := edit_typed laws rooted now after formal W member edit.same edit.attributed present
        (by rw [contentValue_eq]; exact prop.base tracked)
      rw [contentValue_eq] at kept
      rw [same]
      exact kept
    intro b es ks eq
    have held := parts.held
    rw [eq] at held
    simp only [captureTyped, Bool.and_eq_true] at held
    exact held.1.1.2
  · intro r d ty h x ne formal cap prop
    refine prop.kept ?_
    intro e mem cat param path z selected
    rw [ownedAt_eq, ownedAt_eq, get?_put_apart edit.put (apart r d ne formal h cap e mem cat param path z selected)]

end Kernel.ReferentVersions
