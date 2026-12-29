import Whitefoot.DescribeProof.Returns.ObservationActs
import Whitefoot.DescribeProof.ReferentVersions.Calls

/-!
# Read cuts across an earlier call's region writes

A write above the observed prefix supplies its entire new subtree.
Otherwise the version and the actual capture each keep their shape
there. A foreign write below a sibling need not preserve its value.
-/

namespace Kernel.ReferentVersions

open StateProof StateProof.CallWrites

variable {σ : StateSetting} {st : State σ} {info : CallInfo σ} {v : SValuation}
  {a b : ArrivalAt σ} {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}
  {root : String} {d : FormalReads} {h : Held} {old new : Option Held}

private theorem returned_shape (returned : CallReturned σ st info v a b params result)
    (capture : Captured st v a b root h)
    (writes : Became (PathAt st info v a.store root) (PathAt st info v a.store root)
      (rootContent st b root) new old)
    {y : Path} (same : shapeAt (ownedOf old) y = shapeAt (captureContents a.store h) y)
    (off : ∀ z, placeOf h y = some z → ∀ p, OtherAt st info v a.store root p → p.covers z = false) :
    shapeAt (ownedOf new) y = shapeAt (captureContents b.store h) y := by
  have kept := fun (noneAbove : ∀ q, PathAt st info v a.store root q → ¬ q <+: y) =>
    ((ownPaths_of capture).shape (returned_of (u := v) rfl rfl rfl returned).changed noneAbove off).symm
  rcases writes with ⟨none_, rfl⟩ | ⟨_, rfl⟩ | ⟨w, x, m, rfl, input, rfl, mixed, layout⟩
  · exact same.trans (kept fun q hq => absurd hq (none_ q))
  · rw [capture.after]
  · by_cases over : ∃ q, PathAt st info v a.store root q ∧ q <+: y
    · obtain ⟨q, hq, pre⟩ := over
      obtain ⟨r, hr, up, takes⟩ := taken_at layout hq
      rw [← capture.after, input]
      change (m.at? y).map Owned.shape = (x.at? y).map Owned.shape
      rw [mixed.under r y hr takes (up.trans pre)]
    · have noneAbove := fun q hq pre => over ⟨q, hq, pre⟩
      exact (mixed.above y noneAbove).trans (same.trans (kept noneAbove))

/-- The region fold precedes the separate storage of a table result. -/
theorem ObservationAgreement.returned {α : Type} {body : Body α} {id : ActId}
    {known : List (String × FormalReads)} (before : ObservationAgreement body.row a.store root d h (ownedOf old))
    (S : RowStart known body id st a) (laws : StateLaws σ) (selected : RowsSelected σ st body.row)
    (formed : info.formedIn st = true) (cover : CoversUnder σ st a v)
    (initial : AtFormals st v (Observations body.row a))
    (formal : st.formal? root = some d) (cap : a.capture d = some h)
    (returned : CallReturned σ st info v a b params result) (capture : Captured st v a b root h)
    (writes : Became (PathAt st info v a.store root) (PathAt st info v a.store root)
      (rootContent st b root) new old) :
    ObservationAgreement body.row b.store root d h (ownedOf new) := by
  intro tracked e safe name
  have apart : ∀ q z, CutPath e h q z → ∀ p, OtherAt st info v a.store root p → p.overlaps z = false := by
    intro q z path p other
    exact other_at_apart laws S.wf.wellFormed formed cover returned initial S.separate
      (fun r f hf => S.saved r f (S.formal hf)) (S.rows laws selected cover (call_rooted formed)).2 S.apart
      formal cap safe name path other
  obtain ⟨value, shapes⟩ := before tracked e safe name
  refine ⟨value.returned returned capture apart writes, ?_⟩
  rintro base ks rfl y pre ne
  refine returned_shape returned capture writes (y := y) (shapes base ks rfl y pre ne) ?_
  intro z place p other
  have path : CutPath e (.ref base ks) e.path.below (base.below e.path.below) := ⟨rfl, rfl⟩
  have miss := apart _ _ path p other
  exact Bool.eq_false_iff.mpr fun hit => Bool.eq_false_iff.mp (Bool.or_eq_false_iff.mp miss).1
    (ov_covers_trans hit (placeOf_mono place path.place pre))

end Kernel.ReferentVersions
