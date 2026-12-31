module

public import Whitefoot.ConcurrencyProof.MemberObjectPlaces
public import Whitefoot.ConcurrencyProof.SoloHeld

/-! # One completed child on the starter's stack (#1130)

The shared statement is `MemberJoinReplay` in `ConcurrencyLemmas.lean`.
`memberJoinReplay_of` gives it from its five parts there: the position at
the child's turn (#1166), the starter's row beside the child's (#1167), one
step of the child as a segment of the starter's (#1168), the steps either
owes for cleanup (#1614) and the storage at the return (#1170). It starts
the position at the child's turn, extends the starter's path by one segment,
possibly empty, for each step of the child's execution, and reads every
clause of the return at that path's one endpoint. The frozen roots of older
objects take `frozenRootKept`, and the objects the statements around the
site hold take `soloHeldObjectsLive` (#1629). The return also keeps, for
frozen values and words, the storage relation of that endpoint, which the
comparison of objects after the last child reads (#1162), the observation of
each ordinary place the child leaves uncovered (#1164), and the words not
born in the child's subtree that the replay has not recorded dead (`words`,
#1602).
-/

@[expose] public section


namespace Kernel

theorem memberJoinReplay_of (entry : MemberReplayEntry)
    (access : MemberReplayAccess) (control : MemberReplayControl) (cleanup : MemberReplayCleanup)
    (storage : MemberReplayStorage) : MemberJoinReplay := by
  intro C P Q _ c env J V den T m facts y k st b ids n start after ready paused first launch
    z varied v q current rest input
  have given : ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest :=
    ⟨facts, ready, paused, first, launch, input⟩
  have step := control frozenRootKept soloHeldObjectsLive access cleanup C P Q c env J V den T m y k st b ids n start
    after z varied v q current rest given
  have walk : ∀ u x, StepsAlone c env.solo z (fun _ => True) u x → x = v → ∀ w,
      StepsAlone c env.solo b.starter.id (fun a => z <+: a.originOf b.starter.id) q w →
      ReplayAt c env b z varied v q current rest u w →
      ∃ out, StepsAlone c env.solo b.starter.id (fun a => z <+: a.originOf b.starter.id) q out ∧
        ReplayAt c env b z varied v q current rest v out := by
    intro u x path
    induction path with
    | refl a =>
      intro same w path here
      subst same
      exact ⟨w, path, here⟩
    | step a a' _ _ move _ ih =>
      intro same w path here
      obtain ⟨w', segment, next⟩ := step a w a' path here move
      exact ih same w' (path.trans segment) next
  obtain ⟨out, path, final⟩ := walk _ v input.isolated rfl q (.refl _)
    (entry C P Q c env J V den T m y k st b ids n start after z varied v q current rest given)
  obtain ⟨targets, other⟩ := storage frozenRootKept C P Q c env J V den T m y k st b ids n start
    after z varied v q current rest given out path final
  obtain ⟨t, here, _, back⟩ := final.child
  obtain ⟨child, found, complete⟩ := input.complete
  have same : t = child := Option.some.inj (here.symm.trans found)
  subst same
  obtain ⟨returned, isolated⟩ := back complete
  refine ⟨out,
    { path := path
      stack := returned.stack
      acts := returned.acts
      dropped := returned.dropped
      isolated := isolated
      entry := final.entry
      observed := final.storage.observed
      counts := final.counts
      targets := targets
      present := fun x hx => (final.storage.copies x hx).1
      other := other
      born := fun o mine => (final.storage.fresh o mine).1
      untouched := ?_
      written := ?_
      words := fun o mine live => final.storage.words o mine live }⟩
  · intro p ord apart compared outside
    exact final.storage.untouched p (OrdinaryRoot.not_binding ord _) apart compared outside
  · intro p ord apart compared
    exact final.storage.written p (OrdinaryRoot.not_binding ord _) apart compared

end Kernel
