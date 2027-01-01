module

public import Whitefoot.DescribeProof.MeasureCallInputs
public import Whitefoot.DescribeProof.Returns.ObservationActs
public import Whitefoot.DescribeProof.ReferentVersions.Calls

/-!
# Read cuts across an earlier call's region writes

A write above the observed prefix supplies its entire new subtree.
Otherwise the version and the actual capture each keep their node
there. A foreign write below a sibling need not preserve its value.
-/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof StateProof.CallWrites StateProof.FollowsProof

variable {σ : StateSetting} {st : State σ} {info : CallInfo σ} {v : SValuation}
  {a b : ArrivalAt σ} {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}
  {root : String} {d : FormalReads} {h : Held} {old new : Option Held}

theorem returned_node_of
    (capture : Captured st v a b root h)
    (writes : Became (PathAt st info v a.store root) (PathAt st info v a.store root)
      (rootContent st b root) new old)
    {y : Path} (same : nodeAt (ownedOf old) y = nodeAt (captureContents a.store h) y)
    (kept : (∀ q, PathAt st info v a.store root q → ¬ q <+: y) →
      nodeAt (captureContents a.store h) y = nodeAt (captureContents b.store h) y) :
    nodeAt (ownedOf new) y = nodeAt (captureContents b.store h) y := by
  rcases writes with ⟨none_, rfl⟩ | ⟨_, rfl⟩ | ⟨w, x, m, rfl, input, rfl, mixed, layout⟩
  · exact same.trans (kept fun q hq => absurd hq (none_ q))
  · rw [capture.after]
  · by_cases over : ∃ q, PathAt st info v a.store root q ∧ q <+: y
    · obtain ⟨q, hq, pre⟩ := over
      obtain ⟨r, hr, up, takes⟩ := taken_at layout hq
      rw [← capture.after, input]
      change (m.at? y).map Owned.node = (x.at? y).map Owned.node
      rw [mixed.under r y hr takes (up.trans pre)]
    · have noneAbove := fun q hq pre => over ⟨q, hq, pre⟩
      exact (DescribeProof.ReturnVersions.mixed_node mixed layout y noneAbove).trans (same.trans (kept noneAbove))

/-- The region fold precedes the separate storage of a table result. -/
theorem CutsAgree.returned {α : Type} {body : Body α} {id : ActId}
    {cuts : CutFamily} (step : CutStep cuts body id st a b)
    {known : List (String × FormalReads)} (before : CutsAgree cuts body.row a.store root d h (ownedOf old))
    (S : RowStart known body id st a) (laws : StateLaws σ) (selected : RowsSelected σ st body.row)
    (formed : info.formedIn st = true) (cover : CoversUnder σ st a v)
    (initial : AtFormals st v (Observing cuts body.row a))
    (formal : st.formal? root = some d) (cap : a.capture d = some h)
    (returned : CallReturned σ st info v a b params result) (capture : Captured st v a b root h)
    (writes : Became (PathAt st info v a.store root) (PathAt st info v a.store root)
      (rootContent st b root) new old) :
    CutsAgree cuts body.row b.store root d h (ownedOf new) := by
  intro tracked e safe name
  obtain ⟨value, shapes⟩ := before tracked e safe name
  rcases step root d formal h cap e safe name with clear | ⟨same, layout⟩
  case inr =>
    constructor
    · refine value.returned_frame capture ?_ writes
      intro q z path tail _
      rw [show z.below tail = ⟨z.root, z.path ++ tail⟩ from rfl, ownedAt_suffix, ownedAt_suffix, same q z path]
    · rintro base ks rfl y pre ne
      exact returned_node_of capture writes (y := y) (shapes base ks rfl y pre ne)
        (fun _ => layout base ks rfl y pre ne)
  have apart : ∀ q z, CutPath e h q z → ∀ p, OtherAt st info v a.store root p → p.overlaps z = false := by
    intro q z path p other
    exact other_at_apart_of laws S.wf.wellFormed formed cover returned initial S.separate
      (fun r f hf => S.saved r f (S.formal hf)) (S.rows laws selected cover (call_rooted formed)).2
      formal cap name path other (fun f hf cat diff => clear q z path f hf cat diff p)
  refine ⟨value.returned returned capture apart writes, ?_⟩
  rintro base ks rfl y pre ne
  have prior : ComparedAt a.store e (.ref base ks) (ownedOf old) := by
    refine ⟨value, ?_⟩
    rintro q z ⟨rfl, rfl⟩
    exact shapes base ks rfl
  exact (prior.returned returned capture apart writes).nodes e.path.below (base.below e.path.below) ⟨rfl, rfl⟩ y pre ne

open StateProof.Growing StateProof.Extend StateProof.Writes

theorem observations_match {row : List RowEntry} {cuts : CutFamily}
    (includes : ∀ h e, e ∈ row → cuts h e) :
    MatchesWindows row a.store (Observing cuts row a) := by
  intro r d ty c x value e mem cat name
  exact (value ⟨e, mem, cat, name⟩ e (includes c e mem) name).1

/-- Use the valuation chosen by a previous continuation. The entry
comparison is needed only at the selected table operands. -/
theorem observations_from_call {α : Type} {body : Body α} {id : ActId}
    {known : List (String × FormalReads)} {prior : SValuation → Prop}
    {cuts : CutFamily} (includes : ∀ h e, e ∈ body.row → cuts h e) (step : CutStep cuts body id st a b)
    (S : RowStart known body id st a) (laws : StateLaws σ) (selected : RowsSelected σ st body.row)
    (formed : info.formedIn st = true)
    (before : ∀ v, prior v → CoversUnder σ st a v → AtFormals st v (Observing cuts body.row a))
    (actual : ∀ v, prior v → CoversUnder σ st a v →
      CallReturned σ st info v a b params result ∧ ReturnArgs σ st info v params ∧
      WindowCuts body.row st info v a) :
    ∀ w, FromCall st info a b result.held prior w → CoversUnder σ (callContinuation σ st info) b w →
      AtFormals (callContinuation σ st info) w (Observing cuts body.row b) := by
  rintro w ⟨⟨v, input, cover, keeps⟩, _, inputs⟩ raw
  have wf := S.wf.wellFormed
  obtain ⟨returned, args, below⟩ := actual v input cover
  obtain ⟨u, _, keep, fresh, supply, folded, _⟩ :=
    callWritesReached σ st info a b v params result laws wf formed cover returned
  have initial := before v input cover
  have written : AtFormals (callWritten σ st info) u (Observing cuts body.row b) := by
    apply initial.region_updates laws wf formed cover returned keep (by rw [supply]; rfl)
      (by rw [supply]; rfl) fresh
    intro r f ty c old new p formal cap _ _ _ _ capture value writes
    rw [contentValue_eq] at value ⊢
    exact CutsAgree.returned step value S laws selected formed cover initial formal cap returned capture writes
  have values := stored_formals laws wf formed cover args returned initial (observations_match includes) below
    written (observations_match includes) supply folded
  have same := call_keeps laws wf formed (raw.2.1.trans (returned.1.2.1.trans cover.2.1.symm))
    (raw.1.trans (returned.1.2.2.1.trans cover.1.symm)) keeps inputs
  rw [supply] at values
  have inv := callValued_inv laws (wellFormed_iff.mp wf) (callFormed_of formed)
  obtain ⟨quiet, final⟩ := callContinuation_quiet laws (wellFormed_iff.mp wf) formed
  exact values.kept inv.wf.wellFormed final.wellFormed quiet.adds.nodes quiet.roots quiet.known same

end Kernel.ReferentVersions
