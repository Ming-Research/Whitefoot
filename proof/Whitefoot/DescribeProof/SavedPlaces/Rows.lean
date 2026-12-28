import Whitefoot.DescribeProof.SavedPlaces.Returns
import Whitefoot.StateProof.CallWrites
import Whitefoot.StateProof.Follows

/-!
# A call whose row supplies the final versions [STATE-6]

Use the valuation actually chosen by FromCall. CallInputs supplies
the contents of all fresh region nodes under this valuation, including
when several entries write through the same root.
-/

namespace Kernel.DescribeProof.SavedPlaces

open StateProof StateProof.Growing StateProof.Extend StateProof.CallWrites HeldReferences

variable {σ : StateSetting} {S : State σ} {info : CallInfo σ} {a b : ArrivalAt σ}
  {v w : SValuation} {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}

theorem reached_row (laws : StateLaws σ) (wf : S.WellFormed = true) (formed : info.formedIn S = true)
    (cover : CoversUnder σ S a v) (back : CallReturned σ S info v a b params result)
    (after : CoversUnder σ (callContinuation σ S info) b w) (keeps : KeepsInputs S v w)
    (inputs : CallInputs S info b w) :
    Reached S w (rootContent S b) (PathAt S info w a.store) (PathAt S info w a.store)
      (callWritten σ S info) := by
  have ok := wellFormed_iff.1 wf
  have memo := FollowsProof.evalAll_kept ok keeps
  have place := after.2.1.trans (back.1.2.1.trans cover.2.1.symm)
  have took := after.1.trans (back.1.2.2.1.trans cover.1.symm)
  exact written_reached laws ok (callFormed_of formed) (FollowsProof.coversUnder_same memo took place cover)
    (rooted_call formed) (returned_of memo place took back) inputs

theorem PlacesNamed.row {A : Place → σ.Ty → Prop} {P : Prop}
    (laws : StateLaws σ) (wf : S.WellFormed = true) (formed : info.formedIn S = true)
    (cover : CoversUnder σ S a v) (back : CallReturned σ S info v a b params result)
    (after : CoversUnder σ (callContinuation σ S info) b w) (keeps : KeepsInputs S v w)
    (inputs : CallInputs S info b w) (row : callValued σ S info = callWritten σ S info)
    (al : Alive σ S v a A) (valid : ValidBefore S a b) (kept : Survives P S v a b A) (hp : P)
    (n : PlacesNamed S v a) : PlacesNamed (callContinuation σ S info) w b := by
  let T := callWritten σ S info
  let U := callContinuation σ S info
  have reached := reached_row laws wf formed cover back after keeps inputs
  have rooted := rooted_call formed
  have quiet := callContinuation_quiet laws (wellFormed_iff.1 wf) formed
  rw [row] at quiet
  have q : Quiet T U := quiet.1
  have wt : T.WellFormed = true := reached.inv.wf.wellFormed
  have wu : U.WellFormed = true := quiet.2.wellFormed
  have sub : ∀ k ∈ S.nodes, k ∈ T.nodes := reached.inv.rooted.adds.nodes
  have same : ∀ r, U.formal? r = S.formal? r :=
    JoinCovered.formal_same wf wu (q.known.trans reached.inv.rooted.known)
  have ready : U.formalsRooted = true := by
    simp only [State.formalsRooted, List.all_eq_true, Option.all_eq_true, Bool.and_eq_true] at rooted ⊢
    rintro ⟨r, x⟩ mem d hd z hz
    rw [q.roots] at mem
    obtain ⟨old, before, _⟩ := reached.mem (r, x) mem
    obtain ⟨⟨has, plain⟩, entry⟩ := rooted (r, old) before d ((same r).symm.trans hd) z hz
    rw [q.rootVer, same z]
    exact ⟨⟨reached.rooted z has, plain⟩, has_of_sub q.adds.nodes (has_of_sub sub entry)⟩
  refine n.returned laws wf formed cover after rooted ready keeps back.1.2.1 back.1.2.2.1 al valid kept hp ?_
  intro r old ver
  obtain ⟨y, now⟩ := Option.isSome_iff_exists.1 (reached.rooted r (by rw [ver]; rfl))
  obtain ⟨x, prior, type, wrote⟩ := reached.ver r y now
  have eq := Option.some.inj (prior.symm.trans ver)
  subst old
  have hx := has_of_isVer (wf_rootVer wf (r, x) (mem_of_lookup _ prior))
  have hy := has_of_isVer (wf_rootVer wt (r, y) (mem_of_lookup _ now))
  refine ⟨y, PathAt S info w a.store r, (q.rootVer r).trans now, ?_, ?_⟩
  · exact (tyOf_cases wt wu q.adds.nodes (.inl hy)).trans (type.trans (tyOf_cases wf wt sub (.inl hx)))
  · have store : rootContent U b r = rootContent S b r := by unfold rootContent; rw [same]
    rw [store, content_cases w wt wu q.adds.nodes (.inl hy), ← content_kept wf wt sub keeps hx]
    exact wrote

end Kernel.DescribeProof.SavedPlaces
