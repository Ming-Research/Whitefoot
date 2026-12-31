module

public import Whitefoot.ConcurrencyProof.JoinAvailable
public import Whitefoot.ConcurrencyProof.JoinLaunch
public import Whitefoot.ConcurrencyProof.MemberPlaces
public import Whitefoot.ConcurrencyProof.MemberRestrict

/-! # The launch on the isolated stack and the actual launch (#1159)

The join protects each target back to the launch row. To compare that row
with the isolated one, follow the enclosing member's protection back to
its own birth. Counts outside the new branches stay fixed until readiness.
-/

@[expose] public section


namespace Kernel

namespace JoinStart

variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {V : Views Q}
  {den : Denotes Q} {T : CellDomain} {m n start : Machine P} {y : StrandId}
  {k : MemberKey} {st : Strand P} {b : MemberSite P} {ids : List StrandId}

/-- The chosen pause supplies the birth from which to protect the target,
including when no isolated access to it has yet occurred. -/
theorem beforeRow (facts : MemberFacts c env J V den T m)
    (ready : JoinReady c env m y k st b ids n)
    (pos : MemberPosition c env b.before y k b.starter start n)
    {cl : CellPart} (mem : b.Uses c env cl) :
    PlaceAgrees b.before.store n.store (b.starter.reached cl.cell) := by
  obtain ⟨a, s, path, first, through, fresh, born, taken⟩ := pos.birth
  obtain ⟨_, _, _, _, _, _, _, step, rest⟩ := ready.wait.launch
  have tail := Reaches.step _ _ _ (.strand b.starter.id) step rest
  have hist := memberLineage C P Q c env J V den T m facts y k st start
    ready.member ready.taken ready.live ready.wait.current ready.running
    ⟨a, s, path, first, Lineage.append through tail, fresh, born, taken⟩
  have targets := (facts.sites b ready.wait.launch).1
  have outside := Ordinary.pendingFromBirth facts (Ordinary.onPath facts
    (Ordinary.advances facts ready.live)) hist b ids ready.wait through targets cl mem
  obtain ⟨t, _, control, agree⟩ := pos.control
  apply agree _ (JoinProtection.targetStorage targets mem
    (congrArg StrandReach.holding control.2.2.1.symm))
  intro u v src pre move post away
  exact memberPlaceFrame C P c env u v src _
    (Lineage.append (path.tail (s := .strand s) first) pre) move
    (outside u v src pre move (Lineage.append post tail) away)

/-- Each listed identity extends the origin of the launching frame.
That frame may itself belong to a member running in order. -/
theorem childPrefix {after : Machine P} (h : JoinLaunch b ids n after)
    (pre : b.starter.id <+: b.frame.origin) {z : StrandId} (hz : z ∈ ids) :
    b.starter.id <+: z := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hz
  have lt := (List.getElem?_eq_some_iff.mp hj).1
  rw [h.size] at lt
  obtain ⟨entry, args, ha⟩ : ∃ entry args, b.entries[j]? = some (entry, args) :=
    ⟨b.entries[j].1, b.entries[j].2, List.getElem?_eq_some_iff.mpr ⟨lt, rfl⟩⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, indexed⟩ := h.stack
  rw [(indexed j z entry args hj ha).1]
  exact Lineage.chain pre ⟨_, rfl⟩

end JoinStart

/-- #1127. The launch correspondence holds outright: both facts its proof takes
are proved. -/
theorem memberJoinLaunch : MemberJoinLaunch :=
  memberJoinLaunch_of memberFactsRestrict memberPlacesStable

theorem memberJoinStart : MemberJoinStart := by
  intro C P Q _ c env J V den T m y k st b ids n start after next t ctx
  have places := memberPlacesStable_of memberPlaceFrame memberLineage memberPlaceSources
    memberOrdinaryPlaces memberObjectPlaces
  obtain ⟨u, step, _, pre, keep⟩ :=
    Launch.launch memberFactsRestrict places ctx.facts ctx.ready.wait ctx.paused
  have eq : u = after := Option.some.inj (step.symm.trans ctx.launch)
  subst u
  refine ⟨?_, JoinProtection.waitingFrames ctx.ready.wait, ?_, ?_⟩
  · intro cl mem
    obtain ⟨_, _, same, away, defined⟩ := ctx.available.targets cl mem
    have valid := defined _ (JoinProtection.writeAt _ _)
    have live := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).1
    have prior := JoinStart.beforeRow ctx.facts ctx.ready ctx.paused mem
    have reach : st.reached cl.cell = b.starter.reached cl.cell := by
      simp only [Strand.reached, ctx.available.reach]
    rw [← reach] at prior
    have kept := keep _ away prior (same.1.symm.trans live)
    exact ⟨(same.2 _ (ov_covers_refl _)).trans kept.1, kept.2⟩
  · intro z hz o sub
    exact (ctx.launched.counts o
      (Lineage.chain (JoinStart.childPrefix ctx.launched pre hz) sub)).symm
  · intro o inside away
    exact (JoinProtection.waitingCounts ctx.facts ctx.ready o inside away).trans
      (ctx.launched.counts o (by rw [ctx.paused.id]; exact inside))

end Kernel
