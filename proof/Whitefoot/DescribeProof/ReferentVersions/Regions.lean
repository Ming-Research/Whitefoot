module

public import Whitefoot.DescribeProof.ReferentVersions.Outer
public import Whitefoot.DescribeProof.ReferentVersions.Stored
public import Whitefoot.DescribeProof.ReferentVersions.HeaderValues

/-!
# Region writes under the continuation's valuation (#2199)

FromCall fixes the values of the old nodes and the inputs of each fresh
region node. The particular valuation constructed by supply is unnecessary.
The continuation's coverage fixes the path choices and root places.
-/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof StateProof.CallWrites StateProof.CallReads StateProof.Writes
  StateProof.Growing StateProof.Extend

variable {σ : StateSetting} {st : State σ} {info : CallInfo σ} {v u : SValuation}
  {a b : ArrivalAt σ} {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}
  {row : List RowEntry} {alive : String → Prop}

theorem regions_reached (laws : StateLaws σ) (wf : st.WellFormed = true)
    (formed : info.formedIn st = true) (cover : CoversUnder σ st a v)
    (returned : CallReturned σ st info v a b params result)
    (kept : KeepsInputs st v u) (place : u.place = v.place) (took : u.took = v.took)
    (inputs : CallInputs st info b u) :
    Reached st u (rootContent st b) (PathAt st info v a.store) (PathAt st info v a.store)
      (callWritten σ st info) := by
  have w := wellFormed_iff.mp wf
  have cf := callFormed_of formed
  have memo := FollowsProof.evalAll_kept w kept
  have raw := FollowsProof.coversUnder_same memo took place cover
  have R := returned_of memo place took returned
  have sel : ∀ m, RefTarget.selected u m = RefTarget.selected v m := by
    intro m
    funext t
    unfold RefTarget.selected SValuation.holds
    rw [took]
  have held : ∀ root ref, heldWithin σ st u root ref = heldWithin σ st v root ref := by
    intro root ref
    unfold heldWithin
    rw [memo, place]
  have rows : ∀ ref t row, rowPlaces σ st u a.store ref t row = rowPlaces σ st v a.store ref t row := by
    intro ref t row
    unfold rowPlaces
    simp only [sel, memo, place, held]
  have paths : PathAt st info u a.store = PathAt st info v a.store := by
    funext r q
    simp only [PathAt, PathsOf, pathOf, chosenTargets, rows, memo, place, sel]
  rw [← paths, callWritten_eq]
  refine (fold_reached laws w cf (s := a.store) _ 0 st (fun _ _ => False) (Wrote.refl wf)
    (Reached.start w u _ _) (fun e mem => ?_) ?_).congr fun r x =>
      ⟨fun h => h.elim False.elim id, Or.inr⟩
  · obtain ⟨t, ps, selected, places⟩ := R.one e mem
    exact ⟨mem, t, ps, selected, places, fun _ old _ actual _ hz =>
      takes_written laws raw (call_rooted formed) R mem selected places old actual hz⟩
  · rw [← callWritten_eq]
    exact inputs

/-- All selected paths retain their physical caller entry. An unchanged
part, including one absent on both sides, needs no replacement. -/
structure ReturnedPath (row : List RowEntry) (st : State σ) (info : CallInfo σ)
    (v : SValuation) (a b : ArrivalAt σ) (r : String) (d : FormalReads)
    (ty : σ.Ty) (h : Held) (w : Owned) (p : Path) : Prop where
  physical : ∃ z, (r, z) ∈ callPlaces σ st info v a.store ∧ placeOf h p = some z ∧
    BelowCut row d h z p
  replacement : w.at? p = (captureContents b.store h).bind (·.at? p) ∨
    ∃ q, TypedCut σ row d ty h w b.store q ∧ q <+: p

structure RegionCuts (row : List RowEntry) (alive : String → Prop) (st : State σ) (info : CallInfo σ)
    (a b : ArrivalAt σ) (v u : SValuation) : Prop where
  apart : ∀ r d c, st.formal? r = some d → a.capture d = some c →
    ∀ e ∈ row, e.cat = .writes → e.path.param = d.parameter →
    ∀ cut z, CutPath e c cut z → ∀ p, OtherAt st info v a.store r p → p.overlaps z = false
  changed : ∀ r d c old new ty, st.formal? r = some d → Tracked row alive r d → a.capture d = some c →
    st.rootVer r = some old → (callWritten σ st info).rootVer r = some new →
    st.tyOf (entryVerName r) = some ty →
    contentIn (evalAll σ u (callWritten σ st info)) new ≠ contentIn (evalAll σ v st) old →
    ReferentThere σ b.store ty c ∧ ∀ x, contentValue (evalAll σ v st) old = some x →
      ∀ p, PathAt st info v a.store r p → ReturnedPath row st info v a b r d ty c x p

theorem AtFormals.region_updates {P Q : String → FormalReads → σ.Ty → Held → Option Owned → Prop}
    (before : AtFormals st v P)
    (laws : StateLaws σ) (wf : st.WellFormed = true)
    (formed : info.formedIn st = true) (cover : CoversUnder σ st a v)
    (returned : CallReturned σ st info v a b params result)
    (kept : KeepsInputs st v u) (place : u.place = v.place) (took : u.took = v.took)
    (inputs : CallInputs st info b u)
    (step : ∀ r d ty c old new p, st.formal? r = some d → a.capture d = some c →
      st.rootVer r = some old → (callWritten σ st info).rootVer r = some new →
      st.tyOf (entryVerName r) = some ty → Iterations.FormalParts st d (evalAll σ v st) a.entry a.store r old
        p c ty → Captured st v a b r c →
      P r d ty c (contentValue (evalAll σ v st) old) →
      Became (PathAt st info v a.store r) (PathAt st info v a.store r) (rootContent st b r)
        (contentIn (evalAll σ u (callWritten σ st info)) new) (contentIn (evalAll σ v st) old) →
      Q r d ty c (contentValue (evalAll σ u (callWritten σ st info)) new)) :
    AtFormals (callWritten σ st info) u Q := by
  have fold := regions_reached laws wf formed cover returned kept place took inputs
  have after := fold.inv.wf.wellFormed
  have sub := fold.inv.rooted.adds.nodes
  intro r d formal
  rw [JoinCovered.formal_same wf after fold.inv.rooted.known] at formal
  obtain ⟨old, ty, c, first, type, cap, val⟩ := before r d formal
  obtain ⟨new, last⟩ := Option.isSome_iff_exists.mp (fold.rooted r (by rw [first]; rfl))
  obtain ⟨o, root, _, writes⟩ := fold.ver r new last
  have eq := Option.some.inj (root.symm.trans first)
  subst o
  have carry := Same.of_kept wf after sub u
  have memo := FollowsProof.evalAll_kept (wellFormed_iff.mp wf) kept
  have mem : (r, old) ∈ st.roots := mem_of_lookup _ first
  rw [carry.content _ (has_of_isVer (wf_rootVer wf _ mem)), memo] at writes
  obtain ⟨entry, held⟩ := wf_known wf (r, d) (known_of_formal formal)
  refine ⟨new, ty, c, last, (carry.types _ (has_of_isVer entry)).trans type, ?_, ?_⟩
  · rw [carry.content _ (has_of_isVal held), memo, cap]
  obtain ⟨p, _, agree⟩ := cover.2.2.2.1 (r, old) mem
  unfold RootAgreement at agree
  dsimp only at agree
  rw [formal] at agree
  obtain ⟨saved, t, F⟩ := Iterations.formalParts_of laws agree
  have eq := Option.some.inj (F.capture.symm.trans cap)
  subst saved
  have rooted := call_rooted formed
  have actual := (formal_frame cover rooted mem formal F).1
  obtain ⟨h, capture, picked⟩ := root_capture laws cover rooted returned.1 mem
  have eq := Option.some.inj ((picked d formal).symm.trans actual)
  subst h
  have sameTy := Option.some.inj (F.entryTy.symm.trans type)
  subst t
  exact step r d ty c old new p formal actual first last type F capture val writes

theorem AtFormals.regions (before : AtFormals st v (ValueAt σ row alive a.store))
    (laws : StateLaws σ) (wf : st.WellFormed = true)
    (formed : info.formedIn st = true) (cover : CoversUnder σ st a v)
    (returned : CallReturned σ st info v a b params result)
    (kept : KeepsInputs st v u) (place : u.place = v.place) (took : u.took = v.took)
    (inputs : CallInputs st info b u) (cuts : RegionCuts row alive st info a b v u) :
    AtFormals (callWritten σ st info) u (ValueAt σ row alive b.store) := by
  apply before.region_updates laws wf formed cover returned kept place took inputs
  intro r d ty c old new p formal actual first last type F capture val writes
  rw [contentValue_eq] at val ⊢
  refine val.called laws returned capture (cuts.apart r d c formal actual) writes ?_ (range_of_capture (d := d) F.held)
  intro tracked ne
  obtain ⟨there, paths⟩ := cuts.changed r d c old new ty formal tracked actual first last type ne
  rw [contentValue_eq] at paths
  refine ⟨there, fun x hx y hy => CallCuts.of_paths (range_of_capture (d := d) F.held) ?_⟩
  intro p diff
  apply (paths x hx p diff.1).replacement.resolve_left
  rw [hy, Option.bind_some]
  exact diff.2.2

end Kernel.ReferentVersions
