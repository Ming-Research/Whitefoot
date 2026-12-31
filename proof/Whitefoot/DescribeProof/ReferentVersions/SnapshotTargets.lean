module

public import Whitefoot.StateProof.PlacesAgree
public import Whitefoot.StateProof.ValuesFor
public import Whitefoot.DescribeProof.Returns.Shown
public import Whitefoot.DescribeProof.ReferentVersions.TrackedTargets
public import Whitefoot.DescribeProof.ReferentVersions.ParameterRoots

/-! # Future targets that retain the captured entry value (#2263) -/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof DescribeProof

variable {σ : StateSetting} {st : State σ} {v : SValuation} {a : ArrivalAt σ}
  {later : List (Act σ)}

/-- A join or a back edge may change the name of a version without
changing its contents. Compare the values under this prefix's valuation. -/
def ChangedSnapshot (st : State σ) (v : SValuation) (r : String) : Prop :=
  ∃ ver, st.rootVer r = some ver ∧
    contentValue (evalAll σ v st) ver ≠ contentValue (evalAll σ v st) (entryVerName r)

/-- The entry capture remains typed even when its original holder has
been assigned another reference. The snapshot records every range slot
at its original ordinal, including those outside a later subrange. -/
theorem snapshot_targets (laws : StateLaws σ) (cover : CoversUnder σ st a v)
    (roots : ∀ r d, st.formal? r = some d → (st.rootVer r).isSome = true) :
    TargetVersionsAt (fun r => ¬ ChangedSnapshot st v r) st v later := by
  have equal : ∀ r ver, st.rootVer r = some ver → ¬ ChangedSnapshot st v r →
      contentValue (evalAll σ v st) ver = contentValue (evalAll σ v st) (entryVerName r) :=
    fun _ ver root same => Classical.byContradiction fun ne => same ⟨ver, root, ne⟩
  constructor
  · intro act mem ref path place t target selected same known
    obtain ⟨d, formal⟩ := Option.isSome_iff_exists.mp known
    obtain ⟨ver, root⟩ := Option.isSome_iff_exists.mp (roots _ _ formal)
    obtain ⟨ty, w, typed, value, base⟩ := snapshot laws cover formal root
    exact ⟨ver, ty, w, root, typed, (equal _ _ root same).trans value, base⟩
  · intro act mem ref path place t target selected same i rest below more d formal mode
      b es ks cap j p slot ver w root value
    obtain ⟨_, _, agree⟩ := cover.2.2.2.1 (t.root, ver) (mem_of_lookup _ root)
    dsimp only at agree
    unfold RootAgreement at agree
    rw [formal] at agree
    obtain ⟨_, _, parts⟩ := Iterations.formalParts_of laws agree
    rw [equal _ _ root same, parts.snapshot] at value
    exact filled_capture parts.held b es ks (Option.some.inj (parts.capture.symm.trans cap)) j p slot w value

section Observed

variable {r ver : String} {d : FormalReads} {z : Place} {ks : List Place}

private theorem current_parts (laws : StateLaws σ) (cover : CoversUnder σ st a v)
    (formal : st.formal? r = some d) (root : st.rootVer r = some ver)
    {h : Held} (cap : contentIn (evalAll σ v st) d.capture = some h) :
    ∃ p ty, Iterations.FormalParts st d (evalAll σ v st) a.entry a.store r ver p h ty := by
  obtain ⟨p, _, agree⟩ := cover.2.2.2.1 (r, ver) (mem_of_lookup _ root)
  dsimp only at agree
  unfold RootAgreement at agree
  rw [formal] at agree
  obtain ⟨c, ty, parts⟩ := Iterations.formalParts_of laws agree
  cases Option.some.inj (parts.capture.symm.trans cap)
  exact ⟨p, ty, parts⟩

/-- The current whole observation types a present ordinary capture
even if its entry snapshot has changed and its holder was reassigned. -/
theorem observed_reference_content (laws : StateLaws σ) (cover : CoversUnder σ st a v)
    (formal : st.formal? r = some d) (root : st.rootVer r = some ver)
    (whole : [] ∈ d.regions σ (frozenIndex st a.entry (evalAll σ v st) d) false)
    (cap : contentIn (evalAll σ v st) d.capture = some (.ref z ks))
    (present : (ownedAt a.store z).isSome = true) : ReferentContent st v r := by
  obtain ⟨_, ty, F⟩ := current_parts laws cover formal root cap
  have plain : d.mode.isSome = false := (Writes.capture_mode F.held).symm
  obtain ⟨w, found⟩ := Option.isSome_iff_exists.mp present
  have same := Returns.whole_observed F plain whole
  have typed := (region_agrees whole F.agree F.typed).2
  rw [plain, captureContents, found, observe_nil] at typed
  refine ⟨ver, ty, w, root, F.verTy, same.trans found, ?_⟩
  rw [Iterations.projection_mode formal, plain]
  change ∀ x, some w = some x → σ.typed x ty = true
  intro x eq
  cases eq
  exact typed_of_typedHeld (typed _ List.mem_cons_self)

/-- The empty observation on a projection compares original ordinals.
The selected subrange may start elsewhere or have no elements. -/
theorem observed_original_slot (laws : StateLaws σ) (cover : CoversUnder σ st a v)
    (formal : st.formal? r = some d) (root : st.rootVer r = some ver)
    (whole : [] ∈ d.regions σ (frozenIndex st a.entry (evalAll σ v st) d) false)
    {base : RunBase} {es : List Place} {j : Nat} {w : Owned}
    (cap : contentIn (evalAll σ v st) d.capture = some (.range base es ks))
    (slot : es[j]? = some z) (value : contentValue (evalAll σ v st) ver = some w) :
    w.at? [j] = ownedAt a.store z := by
  obtain ⟨_, ty, F⟩ := current_parts laws cover formal root cap
  obtain ⟨x, got, count⟩ := F.count base es ks rfl
  have sameValue := Option.some.inj (got.symm.trans value)
  subst w
  have held := F.held
  simp only [captureTyped, Bool.and_eq_true, Option.any_eq_true] at held
  obtain ⟨⟨⟨⟨mode, _⟩, _⟩, _⟩, el, elem, _⟩ := held
  have same := (region_agrees whole F.agree F.typed).1
  rw [mode, captureContents, value, observe_elements _ _ _ _ _ elem,
    observe_elements _ _ _ _ _ elem, projectRange_count, count] at same
  have part := List.map_inj_left.mp same j (List.mem_range.mpr (List.getElem?_eq_some_iff.mp slot).1)
  have eq := congrArg ObservedPart.value part.symm
  change x.at? [j] = (projectRange a.store es).at? [j] at eq
  rw [eq, projectRange_get, slot, Option.bind_some]

/-- An indexed observation also compares the captured ordinal directly,
without requiring the rest of the range to be observed. -/
theorem observed_indexed_slot (laws : StateLaws σ) (cover : CoversUnder σ st a v)
    (formal : st.formal? r = some d) (root : st.rootVer r = some ver)
    {base : RunBase} {es : List Place} {j : Nat} {w : Owned}
    (seen : [.index (Int.ofNat j)] ∈ d.regions σ (frozenIndex st a.entry (evalAll σ v st) d) false)
    (cap : contentIn (evalAll σ v st) d.capture = some (.range base es ks))
    (slot : es[j]? = some z) (value : contentValue (evalAll σ v st) ver = some w) :
    w.at? [j] = ownedAt a.store z := by
  obtain ⟨_, ty, F⟩ := current_parts laws cover formal root cap
  obtain ⟨x, got, count⟩ := F.count base es ks rfl
  have sameValue := Option.some.inj (got.symm.trans value)
  subst w
  have held := F.held
  simp only [captureTyped, Bool.and_eq_true, Option.any_eq_true] at held
  obtain ⟨⟨⟨⟨mode, _⟩, _⟩, _⟩, el, elem, _⟩ := held
  have same := (region_agrees seen F.agree F.typed).1
  have inside := (List.getElem?_eq_some_iff.mp slot).1
  have ok : 0 ≤ Int.ofNat j ∧ (Int.ofNat j).toNat < x.partCount :=
    ⟨Int.natCast_nonneg j, by rw [count]; exact inside⟩
  rw [mode, captureContents, value, PlacesAgree.observe_run a.store es elem [] [] inside,
    observe_slot _ _ _ _ _ _ _ elem, ite_eq_left ok] at same
  have tail := (List.cons.inj same).2
  rw [observe_nil, observe_nil, projectRange_get, slot, Option.bind_some] at tail
  exact (congrArg ObservedPart.value (List.cons.inj tail).1).symm

/-- Type the complete version from observations of its original slots.
A nonempty capture forces a positive part count, excluding keyed values
whose lookups need not be bounded by that count. -/
theorem observed_range_content (laws : StateLaws σ) (cover : CoversUnder σ st a v)
    (formal : st.formal? r = some d) (root : st.rootVer r = some ver)
    {base : RunBase} {es : List Place}
    (cap : contentIn (evalAll σ v st) d.capture = some (.range base es ks))
    (nonempty : es ≠ [])
    (seen : ∀ (j : Nat) p, es[j]? = some p →
      [] ∈ d.regions σ (frozenIndex st a.entry (evalAll σ v st) d) false ∨
      [.index (Int.ofNat j)] ∈ d.regions σ (frozenIndex st a.entry (evalAll σ v st) d) false) :
    ReferentContent st v r := by
  obtain ⟨_, ty, F⟩ := current_parts laws cover formal root cap
  obtain ⟨x, value, count⟩ := F.count base es ks rfl
  have held := F.held
  simp only [captureTyped, Bool.and_eq_true, Option.any_eq_true] at held
  obtain ⟨⟨⟨⟨mode, _⟩, _⟩, _⟩, el, elem, _⟩ := held
  refine ⟨ver, ty, x, root, F.verTy, value, ?_⟩
  rw [Iterations.projection_mode formal, mode]
  refine ⟨el, x, elem, rfl, fun j w found => ?_⟩
  have plain : ∀ m, x ≠ .keyed m := by
    intro m eq
    rw [eq] at count
    exact nonempty (List.length_eq_zero_iff.mp count.symm)
  have inside : j < x.partCount := by
    apply Classical.byContradiction
    intro outside
    rw [PointValues.at_beyond plain (Nat.le_of_not_gt outside)] at found
    cases found
  have bound : j < es.length := count ▸ inside
  apply typed_of_typedHeld
  rcases seen j es[j] (List.getElem?_eq_getElem bound) with whole | indexed
  · obtain ⟨same, typed⟩ := region_agrees whole F.agree F.typed
    rw [same, mode, value, observe_elements _ _ _ _ _ elem] at typed
    have ok := typed _ (List.mem_map_of_mem (List.mem_range.mpr inside))
    simpa only [found, Option.all_some] using ok
  · obtain ⟨same, typed⟩ := region_agrees indexed F.agree F.typed
    have ok : 0 ≤ Int.ofNat j ∧ (Int.ofNat j).toNat < x.partCount := ⟨Int.natCast_nonneg j, inside⟩
    rw [same, mode, value, observe_slot _ _ _ _ _ _ _ elem, ite_eq_left ok] at typed
    dsimp only at typed
    rw [observe_nil, show (Int.ofNat j).toNat = j from rfl, found] at typed
    exact typed _ (List.mem_cons_of_mem _ List.mem_cons_self)

end Observed

/-- Partition by root, keeping the original selection and the same
future act and slot on both sides. -/
theorem targets_by_cases {P Q : String → Prop}
    (left : TargetVersionsAt P st v later) (right : TargetVersionsAt Q st v later)
    (all : ∀ r, P r ∨ Q r) : TargetVersionsAt (fun _ => True) st v later where
  contents := by
    intro act mem ref path place t target selected _ known
    rcases all t.root with one | two
    · exact left.contents act mem ref path place t target selected one known
    exact right.contents act mem ref path place t target selected two known
  elements := by
    intro act mem ref path place t target selected _
    rcases all t.root with one | two
    · exact left.elements act mem ref path place t target selected one
    exact right.elements act mem ref path place t target selected two

/-- The independent target proof only needs provenance for versions
that differ from their entry snapshot. No row cuts or validity of the
current holder are assumed in the unchanged case. -/
theorem targets_of_changes {R : Reader} {src : SourceProgram} {env : Env}
    {start : EntryStart} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (changed : ∀ p S first inputs, VersionStart R src m prior p S first inputs →
      ∀ pre post : List (Act (R.setting src)),
      (p, some S, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src) →
      ∀ b out, ActsTaken (R.setting src) S pre first b inputs out →
      ∀ u, out u → CoversUnder (R.setting src) (S.applyAll pre) b u →
        TargetVersionsAt (ChangedSnapshot (S.applyAll pre) u) (S.applyAll pre) u post) :
    TargetVersionsThere R src env start m prior := by
  rintro p S first inputs origin _ pre post listed rfl b out taken u given cover
  exact targets_by_cases (changed p S first inputs origin pre post listed b out taken u given cover)
    (snapshot_targets laws cover fun _ _ formal => transfer_versions accepts reads laws listed formal)
    fun r => Classical.em (ChangedSnapshot (S.applyAll pre) u r)

end Kernel.ReferentVersions
