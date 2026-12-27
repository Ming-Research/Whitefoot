import Whitefoot.ReferentVersions
import Whitefoot.DescribeProof.EntryWay
import Whitefoot.DescribeProof.Expressions.LedPlaces
import Whitefoot.StateProof.Header.Iterations

/-!
# Reading parameter versions at entry (#2199)

The snapshot clause of formal agreement is independent of the observations
of the contract. It types the current version as long as the root keeps its
entry version. For a projected range we use the type of each captured element.
-/

namespace Kernel

open StateProof

variable {σ : StateSetting} {st : State σ} {v : SValuation} {a : ArrivalAt σ}

/-- The base for any selected target, including one that is not the
explicit root of a later act. -/
theorem ReferentVersionsAt.versionsTyped {later : List (Act σ)}
    (atCut : ReferentVersionsAt st v a later) (covers : CoversUnder σ st a v) :
    VersionsTyped st v :=
  FormsProof.versions_typed covers atCut.bases

namespace ReferentVersions

theorem capture_content {s : Store} {h : Held} {ty : σ.Ty} {mode : Option RangeMode} {p : Place}
    (hc : captureTyped σ ty mode s p h = true) :
    ∃ V, captureContents s h = some V ∧ ReadBase σ ty (some V) mode.isSome := by
  cases h with
  | owned => cases hc
  | ref q ks =>
    simp only [captureTyped, Bool.and_eq_true, Option.any_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨plain, rfl⟩, w, held, typed⟩ := hc
    cases mode with
    | some => cases plain
    | none =>
      refine ⟨w, held, ?_⟩
      change ∀ x, some w = some x → σ.typed x ty = true
      intro x same
      cases same
      exact typed_of_typedHeld typed
  | range b es ks =>
    simp only [captureTyped, Bool.and_eq_true, Option.any_eq_true, List.all_eq_true] at hc
    obtain ⟨⟨⟨proj, _⟩, _⟩, el, element, each⟩ := hc
    refine ⟨projectRange s es, rfl, ?_⟩
    rw [proj]
    refine ⟨el, _, element, rfl, fun i x hx => ?_⟩
    rw [projectRange_get] at hx
    obtain ⟨q, hq, hx⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨_, w, hw, ht⟩ := each q (List.mem_of_getElem? hq)
    rw [hw] at hx
    cases hx
    exact typed_of_typedHeld ht

/-- Even after a transfer, the entry value of a known referent has the
current version's type. No observation of the referent is needed. -/
theorem snapshot (laws : StateLaws σ) (cover : CoversUnder σ st a v)
    {r ver : String} {d : FormalReads} (formal : st.formal? r = some d) (root : st.rootVer r = some ver) :
    ∃ ty V, st.tyOf ver = some ty ∧ contentValue (evalAll σ v st) (entryVerName r) = some V ∧
      ReadBase σ ty (some V) (st.projectionOf r).isSome := by
  obtain ⟨p, _, agreement⟩ := cover.2.2.2.1 (r, ver) (mem_of_lookup _ root)
  dsimp only at agreement
  unfold RootAgreement at agreement
  rw [formal] at agreement
  obtain ⟨c, ty, parts⟩ := Iterations.formalParts_of laws agreement
  obtain ⟨V, value, fits⟩ := capture_content parts.held
  exact ⟨ty, V, parts.verTy, parts.snapshot.trans value, by rw [Iterations.projection_mode formal]; exact fits⟩

theorem unchanged (laws : StateLaws σ) (cover : CoversUnder σ st a v)
    {r : String} {d : FormalReads} (formal : st.formal? r = some d)
    (root : st.rootVer r = some (entryVerName r)) : ReferentContent st v r := by
  obtain ⟨ty, V, type, value, fits⟩ := snapshot laws cover formal root
  exact ⟨_, ty, V, root, type, value, fits⟩

/-- The first point and each leading invariant statement keep the roots
and the known parameters of the signature. -/
theorem at_entry (laws : StateLaws σ) {sig : EntrySig σ} (entry : EntryArrival σ sig a)
    (like : Extend.QuietWF (entryRoots σ sig) st) (cover : CoversUnder σ st a v)
    {r : String} {d : FormalReads} (formal : st.formal? r = some d) :
    ReferentContent st v r ∧ formalValid st a r = true := by
  have lookup := formal
  rw [Iterations.formal?_known (Extend.wellFormed_iff.2 like.2) r, like.1.known] at lookup
  have mem := mem_of_lookup _ lookup
  rw [(entryRoots_shape entry.1).known] at mem
  obtain ⟨⟨x, ty, b⟩, listed, eq⟩ := List.mem_map.1 mem
  obtain ⟨inx, isref⟩ := List.mem_filter.1 listed
  change b = true at isref
  subst b
  change (referentName x, formalReads σ sig x) = (r, d) at eq
  cases eq
  have param := List.mem_reverse.1 inx
  refine ⟨unchanged laws cover formal ?_, ?_⟩
  · rw [like.1.rootVer]
    exact entryRoots_rootVer_ref entry.1 param
  · obtain ⟨p, _, placed, _, _, _, valid⟩ := entry.2.2.2.1 x ty true param
    unfold formalValid
    rw [formal]
    change (a.place x).any (fun q => σ.refValid a.history q.root) = true
    rw [placed]
    exact (valid rfl).1

theorem entry_versions (laws : StateLaws σ) {sig : EntrySig σ} (entry : EntryArrival σ sig a)
    (cover : CoversUnder σ (stateAtEntry σ sig).readMeasures a v) (later : List (Act σ)) :
    ReferentVersionsAt (stateAtEntry σ sig).readMeasures v a later ∧
      ParametersValidAt (stateAtEntry σ sig).readMeasures a later := by
  have like := DescribeProof.entry_state laws entry.1
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro r d ver ty formal root type
    exact (at_entry laws entry like cover formal).1.typed root type
  · intro use mem r path place steps known valid
    obtain ⟨d, formal⟩ := Option.isSome_iff_exists.mp known
    exact (at_entry laws entry like cover formal).1
  · intro use mem r path place
    cases formal : (stateAtEntry σ sig).readMeasures.formal? r with
    | none => unfold formalValid; rw [formal]; rfl
    | some d => exact (at_entry laws entry like cover formal).2

/-- At a cut the trace gives validity through the row's `ValidWith` field,
even when the remaining formation has no event of its own. -/
theorem of_trace {P : Type} {m : Machine P} {s : StrandId} {act : ActId} {acc : List RowEvent}
    (valid : ValidWith m s act acc st a) {r ver : String} {d : FormalReads}
    (formal : st.formal? r = some d) (root : st.rootVer d.parameter = some ver)
    (placed : a.place d.parameter = some (Place.binding act d.parameter))
    (trace : refValid (m.emit s (acc.map RowEvent.toEvKind)).trace (.binding act d.parameter) = true) :
    formalValid st a r = true := by
  have kept := List.all_eq_true.mp valid (d.parameter, ver) (mem_of_lookup _ root)
  rw [Bool.or_eq_true, Bool.not_eq_true'] at kept
  rcases kept with ended | kept
  · rw [trace] at ended
    cases ended
  · unfold formalValid
    rw [formal]
    change (a.place d.parameter).any (fun q => σ.refValid a.history q.root) = true
    rw [placed]
    exact kept

end ReferentVersions

end Kernel
