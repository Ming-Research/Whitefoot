import Whitefoot.DescribeProof.MeasureEdits
import Whitefoot.DescribeProof.MeasurePrefixes

/-! # Physical edits and the next raw read -/

namespace Kernel.StateProof

open ReferentVersions Writes

variable {σ : StateSetting} {st : State σ} {v u : SValuation} {a b : ArrivalAt σ}
  {row : List RowEntry} {id : ActId}

/-- The physical replacement, with the route from its enclosing write
entry or captured element. Neither route mentions the resulting version. -/
structure PhysicalEdit (σ : StateSetting) (s : Store) (e : RowEntry) (ty : σ.Ty)
    (h : Held) (old : Owned) (p : Place) (c : Option Held) : Prop where
  present : (ownedAt s p).isSome = true
  replacement : ∃ y target, c = some (.owned y) ∧ typedHeld σ (.owned y) target = true ∧
    (∀ z ks, h = .ref z ks → ∀ tail, p = (z.below e.path.below).below tail →
      ∃ el, TypeLeads σ (tagsIn old) ty e.path.below el ∧
        TypeLeads σ (tagsAt s (z.below e.path.below)) el tail target) ∧
    (∀ base es ks, h = .range base es ks → ∀ (i : Nat) z, es[i]? = some z →
      ∀ tail, p = z.below tail → ∀ el, σ.element ty = some el → TypeLeads σ (tagsAt s z) el tail target)

/-- The replacement chosen by one edit fits the version it changes. -/
theorem edit_fits_at {α : Type} {body : Body α} {saved : Store} {T : State σ} {wk : WriteKind}
    {r : String} {p : Place} {c : Option Held} {d : FormalReads}
    (laws : StateLaws σ) (wf : st.WellFormed = true) (rooted : st.formalsRooted = true)
    (cover : CoversUnder σ st a v) (before : AtFormals st v (ValueAt σ body.row a.store))
    (keeps : KeepsInputs st v u) (rows : CutRows st a saved body id)
    (edit : Edit st T a b u wk r p c) (formal : st.formal? r = some d)
    (physical : ∀ ver ty h old, st.rootVer r = some ver → st.tyOf ver = some ty →
      a.capture d = some h → contentValue (evalAll σ v st) ver = some old →
      ∀ e ∈ body.row, e.cat = .writes → e.path.param = d.parameter → UnderEntry saved id e p →
        PhysicalEdit σ a.store e ty h old p c) :
    ∀ ver ty base q, Wrote st T a u r ver ty base p q c →
      ∃ y, c = some (.owned y) ∧ EditFits σ d ty (contentValue (evalAll σ u st) ver) q y := by
  intro ver ty base q wrote
  obtain ⟨name, t, h, root, type, cap, value⟩ := before.current laws cover formal
  have eq := Option.some.inj (root.symm.trans wrote.rootVer)
  subst name
  have eq := Option.some.inj (type.symm.trans wrote.oldTy)
  subst t
  have capture := captured laws cover formal root (parameter_root rooted formal root) cap
  obtain ⟨e, mem, cat, param, under⟩ := rows.attributed formal capture root type edit.attributed
  obtain ⟨old, found⟩ := Option.isSome_iff_exists.mp value.present
  obtain ⟨present, y, target, gave, fit, single, range⟩ :=
    physical ver ty h old root type capture found e mem cat param under
  have same := FollowsProof.evalAll_kept (Extend.wellFormed_iff.mp wf) keeps
  refine ⟨y, gave, ?_⟩
  rw [same, found]
  rw [found] at value
  obtain ⟨z, placed, agree⟩ := cover.2.2.2.1 (r, ver) (mem_of_lookup _ root)
  change a.place r = some z at placed
  have eq := Option.some.inj (placed.symm.trans wrote.place)
  subst base
  dsimp only at agree
  unfold RootAgreement at agree
  rw [formal] at agree
  obtain ⟨h', ty', parts⟩ := Iterations.formalParts_of laws agree
  have eq := Option.some.inj (parts.capture.symm.trans cap)
  subst h'
  have eq := Option.some.inj (parts.verTy.symm.trans type)
  subst ty'
  have held := parts.held
  have lands := wrote.lands
  unfold Lands at lands
  rw [same] at lands
  obtain ⟨where_, member, below⟩ := under
  rw [param, rows.entry r d formal, capture] at member
  cases h with
  | owned => cases held
  | ref ref keys =>
    simp only [captureTyped, Bool.and_eq_true, beq_iff_eq] at held
    have mode := Option.isNone_iff_eq_none.mp held.1.1
    have eq := held.1.2
    subst ref
    have projection : st.projectionOf r = none := by simp [State.projectionOf, formal, mode, guard, option_failure]
    rw [projection] at lands
    change p = ⟨z.root, z.path ++ q⟩ at lands
    rw [heldRowPlaces_ref] at member
    obtain rfl := List.mem_singleton.mp member
    obtain ⟨tail, suffix⟩ := (covers_iff.mp below).2
    rw [lands] at suffix
    change z.path ++ e.path.below ++ tail = z.path ++ q at suffix
    rw [List.append_assoc] at suffix
    have path := List.append_cancel_left suffix
    have location : p = (z.below e.path.below).below tail := by
      rw [lands, ← path]
      simp [Place.below, List.append_assoc]
    obtain ⟨_, route, way⟩ := single z keys rfl tail location
    rw [← path]
    exact single_edit_at value (by simp [mode]) mem cat param rfl route way (location ▸ present) fit
  | range run es keys =>
    simp only [captureTyped, Bool.and_eq_true, Option.any_eq_true] at held
    obtain ⟨⟨⟨mode, _⟩, _⟩, el, element, _⟩ := held
    have projection : st.projectionOf r = some d.capture := by simp [State.projectionOf, formal, mode, guard]
    rw [projection] at lands
    obtain ⟨_, _, _, i, z', tail, savedCap, slot, rfl, location⟩ := lands
    cases Option.some.inj (cap.symm.trans savedCap)
    rw [heldRowPlaces_range] at member
    have whole : e.path.steps = [] := by
      split at member
      · exact List.isEmpty_iff.mp (by assumption)
      · cases member
    change p = z'.below tail at location
    exact range_edit_at value mode mem cat param whole slot element
      (range run es keys rfl i z' slot tail location el element) (location ▸ present) fit

theorem edit_context_at {α : Type} {body : Body α} {saved : Store} {act : Act σ}
    (laws : StateLaws σ) (wf : st.WellFormed = true) (rooted : st.formalsRooted = true)
    (cover : CoversUnder σ st a v) (before : AtFormals st v (ValueAt σ body.row a.store))
    (keeps : KeepsInputs st v u) (rows : CutRows st a saved body id) (typed : Act.WritesTyped st act)
    (physical : ∀ wk r p c, Edit st (st.perform act) a b u wk r p c →
      ∀ d, st.formal? r = some d → ∀ ver ty h old, st.rootVer r = some ver → st.tyOf ver = some ty →
      a.capture d = some h → contentValue (evalAll σ v st) ver = some old →
      ∀ e ∈ body.row, e.cat = .writes → e.path.param = d.parameter → UnderEntry saved id e p →
        PhysicalEdit σ a.store e ty h old p c) :
    EditContext st a saved body id act b u := by
  exact ⟨rows, typed, fun wk r p c edit d formal =>
    edit_fits_at laws wf rooted cover before keeps rows edit formal (physical wk r p c edit d formal)⟩

/-- The demand identifies a current read. The same witness covers
the raw point and types its value even before measure closure. -/
theorem acts_plain_read {acts : List (Act σ)} {prior out : SValuation → Prop}
    (laws : StateLaws σ) (taken : ActsTaken σ st acts a b prior out)
    (wf : st.WellFormed = true) (formed : st.actsFormed acts = true)
    (input : prior v) (cover : CoversUnder σ st a v)
    (start : ValuesUnder row st a prior) (support : ActsSupport row id st acts a prior) :
    let raw := st.applyAll acts
    ∃ w, out w ∧ KeepsInputs st v w ∧ ActInputs σ st acts a b v w ∧ CoversUnder σ raw b w ∧
      ∀ p, Extend.PlainlyRead raw p → ∀ n ∈ raw.nodes, n.name = p.1 →
      ∀ r ver ty path, raw.rootVer r = some ver → raw.tyOf ver = some ty → raw.projectionOf r = none →
      Bounds.ReadsAt raw ver path p.1 → ∀ x, contentIn (evalAll σ w raw) n.name = some (.owned x) →
        σ.typed x n.ty = true := by
  obtain ⟨w, done, kept, steps, well, raw, _, _, bases⟩ :=
    acts_version_inputs laws taken wf formed input cover start support
  refine ⟨w, done, kept, steps, raw, ?_⟩
  intro p _ n member name r ver ty path root type plain read x content
  rw [← name] at read
  exact raw_measure_read laws well bases root type plain member read content

end Kernel.StateProof
