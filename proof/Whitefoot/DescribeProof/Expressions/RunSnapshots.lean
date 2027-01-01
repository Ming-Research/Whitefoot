module

public import Whitefoot.DescribeProof.ReferentVersions.Origins

/-!
# Formal versions at a slice without a projection (#2272)

A slice itself supplies no through path. Recover the version at the
actual prefix, keeping the original capture's ordinals even when the
selected reference was copied before its parameter was reassigned.
-/

@[expose] public section


namespace Kernel.DescribeProof

open StateProof ReferentVersions FormalsApart

variable {σ : StateSetting} {st : State σ} {v : SValuation} {a : ArrivalAt σ}
  {r ver : String} {d : FormalReads}

/-- A path continuing below a range element may use a read of the
element itself or of the entire range to recover its current type.
The index is relative to the parameter's original capture. -/
def ElementObserved (st : State σ) (root : String) (path : SPath) : Prop :=
  ∀ i rest, path = .index i :: rest →
    rest.all SStep.isPayload = true ∨ st.versionRead root [] = true ∨ st.versionRead root [.index i] = true

/-- Paths for which the tags above the selected storage can be checked
without first typing the whole parameter in the current store. -/
def SliceWalk (st : State σ) (root : String) (d : FormalReads) (path : SPath) : Prop :=
  if d.mode.isSome then ElementObserved st root path else path.all SStep.isPayload = true

/-- The version and its occupied slots are about the same formal. -/
structure SliceVersion (st : State σ) (v : SValuation) (r : String) (d : FormalReads) : Prop where
  content : ReferentContent st v r
  filled : ∀ ver, st.rootVer r = some ver → ∀ h, contentIn (evalAll σ v st) d.capture = some h →
    FilledSlots h (contentValue (evalAll σ v st) ver)

theorem SliceVersion.tracked (laws : StateLaws σ) (cover : CoversUnder σ st a v)
    {row : List RowEntry} {alive : String → Prop}
    (values : AtFormals st v (ValueAt σ row alive a.store)) (formal : st.formal? r = some d)
    (follow : Tracked row alive r d) : SliceVersion st v r d := by
  obtain ⟨x, ty, c, root, type, capture, holds⟩ := values.current laws cover formal
  obtain ⟨w, value⟩ := Option.isSome_iff_exists.mp (holds.present follow)
  refine ⟨⟨x, ty, w, root, type, value, ?_⟩, ?_⟩
  · rw [Iterations.projection_mode formal, ← value]
    exact holds.base follow
  · intro y current h found
    rw [← Option.some.inj (root.symm.trans current), ← Option.some.inj (capture.symm.trans found)]
    exact holds.filled follow

theorem SliceVersion.of_entry (laws : StateLaws σ) (cover : CoversUnder σ st a v)
    (formal : st.formal? r = some d) (root : st.rootVer r = some ver)
    (same : contentValue (evalAll σ v st) ver = contentValue (evalAll σ v st) (entryVerName r)) :
    SliceVersion st v r d := by
  obtain ⟨ty, w, type, value, fits⟩ := ReferentVersions.snapshot laws cover formal root
  refine ⟨⟨ver, ty, w, root, type, same.trans value, fits⟩, ?_⟩
  intro y current h found
  obtain ⟨_, _, agree⟩ := cover.2.2.2.1 (r, ver) (mem_of_lookup _ root)
  dsimp only at agree
  unfold RootAgreement at agree
  rw [formal] at agree
  obtain ⟨_, _, parts⟩ := Iterations.formalParts_of laws agree
  rw [← Option.some.inj (root.symm.trans current), ← Option.some.inj (parts.capture.symm.trans found),
    same, parts.snapshot]
  exact filled_capture parts.held

/-- Isolate the remaining case by comparing contents, not version names.
The result applies to both a standing arrival and a call continuation. -/
theorem slice_version_cases {R : Reader} {src : SourceProgram} {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} {s : StrandId} {id : ActId} {p : SPt}
    {row : List RowEntry} {known : List (String × FormalReads)} {used : String → Prop}
    {S : State (R.setting src)} {start cut : ArrivalAt (R.setting src)} {inputs out : SValuation → Prop}
    {pre post : List (Act (R.setting src))}
    (cases_ : OriginCases R src m prior s id p.fn row known used)
    (know : RunsKnown R src) (accepts : R.Accepts src) (origin : Origin R src m prior s id p S start inputs)
    (listed : (p, some S, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src))
    (taken : ActsTaken (R.setting src) S pre start cut inputs out) (given : out v)
    (cover : CoversUnder (R.setting src) (S.applyAll pre) cut v)
    (formal : (S.applyAll pre).formal? r = some d) :
    SliceVersion (S.applyAll pre) v r d ∨
      (¬ Tracked row (fun x => used x ∧ formalValid (S.applyAll pre) cut x = true) r d) ∧
      ∃ x, (S.applyAll pre).rootVer r = some x ∧
        contentValue (evalAll (R.setting src) v (S.applyAll pre)) x ≠
          contentValue (evalAll (R.setting src) v (S.applyAll pre)) (entryVerName r) := by
  have values := cases_.values know accepts origin listed taken (cases_.lasts listed cut) v given cover
  by_cases follow : Tracked row (fun x => used x ∧ formalValid (S.applyAll pre) cut x = true) r d
  · exact .inl (.tracked know.laws cover values formal follow)
  obtain ⟨x, _, _, root, _⟩ := values r d formal
  by_cases same : contentValue (evalAll (R.setting src) v (S.applyAll pre)) x =
      contentValue (evalAll (R.setting src) v (S.applyAll pre)) (entryVerName r)
  · exact .inl (.of_entry know.laws cover formal root same)
  exact .inr ⟨follow, x, root, same⟩

end Kernel.DescribeProof
