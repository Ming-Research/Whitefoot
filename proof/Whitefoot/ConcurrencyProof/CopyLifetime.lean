import Whitefoot.ConcurrencyProof.JoinHistory
import Whitefoot.ConcurrencyProof.SerialFirst

/-! # The lifetime of the first activation of a taken member [WAIT-2]

An activation is needed on both sides of a step to use the store edits.
The member's last return leaves its first activation for the starter.
-/

namespace Kernel.JoinCopies
variable {C P Q : Type} [Code C P] {c : C} {env : Env} {last m n : Machine P}
  {b : MemberSite P} {z : StrandId} {k : MemberKey} {src : StepSource}
  {J : Judges Q} {V : Views Q} {den : Denotes Q}

theorem launchChild (launch : b.Occurs c env last) (starts : b.Starts z k) :
    ∃ child, b.start.strand? z = some child ∧ child.completed = false ∧ child.member = true ∧
      child.starter = b.starter.id ∧
      child.redirect = (((List.range b.cells.length).zip b.cells).map fun (i, cl) =>
        (cl.places, copyPlace (z, 0) i)) ++ b.starter.reach.redirect ∧
      SerialFirst.bottom child.frames = some (z, 0) := by
  obtain ⟨reach, at_, mode, pending, ⟨fs, frames⟩, ⟨evs, row⟩, chosen, step, _⟩ := launch
  obtain ⟨_, _, raw⟩ := stepBy_next step
  obtain ⟨live, ⟨t, ht, active⟩, room⟩ := stepStrand_next_shape raw
  cases Option.some.inj (at_.symm.trans ht)
  have run : Launch.Running c env b.before b.starter b.frame fs b.store evs
      (.overlap b.entries b.cells b.next) := ⟨live, at_, active, room, pending, mode, frames, row⟩
  have valid := Launch.reachedValid reach
  have child := (Launch.takenExact run chosen step).childAt valid
    (valid.strands _ (List.mem_of_find?_eq_some at_)).1 (List.getElem?_eq_getElem starts.2.2.2.1)
  rw [starts.2.2.2.2.1, starts.1]
  exact ⟨_, child, rfl, rfl, rfl, rfl, rfl⟩

theorem launchAct (launch : b.Occurs c env last) (starts : b.Starts z k) :
    (z, 0) ∈ b.start.store.acts := by
  obtain ⟨child, get, _, _, _, _, first⟩ := launchChild launch starts
  have reached := Lineage.append launch.1
    (.step _ _ _ (.strand b.starter.id) launch.2.2.2.2.2.2.2.1 (.refl _))
  exact (StrandOrigins.everyone reached z child get).live _
    (List.mem_append_left _ (SerialFirst.bottom_mem first))

theorem IntervalStep.activation (h : IntervalStep c env last b z k m n src)
    (faith : StepsFaithful c env J V den last) (choice : PermittedChoice J V env)
    (live : last.ended = none) (start : (z, 0) ∈ m.store.acts) :
    (z, 0) ∈ n.store.acts := by
  rcases h.protectedOrRunning with safe | ⟨⟨child, found, active⟩, _⟩
  · exact (safe (z, 0) (Lineage.self z)).1.mp start
  have member := h.state.member found h.taken
  obtain ⟨u, now, keeps⟩ := h.advance.strand z child found
  have reached := Lineage.append h.before (.step _ _ _ src h.step (.refl _))
  have after := Lineage.openOfReaches h.after live
  cases done : u.completed with
  | false =>
    have first := SerialFirst.firstAt reached (MemberRestriction.faithful ⟨reached, h.after⟩ faith)
      choice after z u now (keeps.member.trans member) done
    exact (StrandOrigins.everyone reached z u now).live _
      (List.mem_append_left _ (SerialFirst.bottom_mem first))
  | true =>
    have same : z = src.concerns := by
      apply Classical.byContradiction
      intro ne
      have eq := Option.some.inj ((StrandSteps.otherKeeps h.before h.step found ne).symm.trans now)
      cases eq
      cases active.symm.trans done
    have rest : Reaches c env m last := .step _ _ _ src h.step h.after
    have first := SerialFirst.firstAt h.before (MemberRestriction.faithful ⟨h.before, rest⟩ faith)
      choice (Lineage.openOfReaches rest live) z child found member active
    have empty := (h.advance.state.get now).finished done
    have step := h.step
    cases src with
    | terminate =>
      obtain ⟨_, ended, _⟩ := stepAt_terminate step
      cases after.symm.trans ended
    | host s =>
      subst z
      have frames := (SerialJoins.produced step found now).1.1
      rw [← frames, empty] at first
      cases first
    | strand s =>
      subst z
      rcases SerialFirst.ownReturn step found member now with ⟨_, acts⟩ | kept |
          ⟨f, store, evs, ctl, frames, mode, pending, row, tail⟩
      · rw [acts first]
        exact start
      · rw [empty, first] at kept
        cases kept
      · rw [frames] at first
        have leaves := faith.firstFrame m child f [] store evs ctl _ k ⟨h.before, rest⟩
          (List.mem_of_find?_eq_some found) mode pending frames row tail h.taken.1 (Option.some.inj first)
        obtain ⟨origin, site, _, index, _⟩ := h.starts
        have ok := MemberSite.unbarred h.launch faith.sites choice index
        rw [site, origin] at leaves
        simp [Member.barred, leaves] at ok

end Kernel.JoinCopies
