import Whitefoot.ConcurrencyProof.MemberOtherStepsMachine

/-! # Other strands preserve a taken member's comparison

The lookup survives even while the starter waits for children. For a
running or completed position the step must also be outside the member's
subtree. Apply the successor's protection to that step and restrict it
to the old prefix. The isolated run stays at the same position.
-/

namespace Kernel

open OtherStep

theorem memberOtherSteps : MemberOtherSteps := by
  intro C P Q code c env J V den T m next s before after _ _ h y k st mem taken ne current
  have inv := OtherStep.valid before
  obtain ⟨x, hx, active, change⟩ := OtherStep.step inv after.faithful.sites after.permitted
    ⟨before.reached, .step _ _ _ s h (.refl _)⟩ h
  have id := lookup_id hx
  have diff : y ≠ x.id := by rw [id]; exact ne
  have kept := change.kept y diff st current
  refine ⟨kept, ?_⟩
  intro start n pos
  obtain ⟨b, a, past, launch, path, fresh, member, chosen⟩ := pos.birth
  obtain ⟨t, solo, ctrl, agree⟩ := pos.control
  obtain ⟨frames, done, reach, pending, head, run, rest⟩ := ctrl
  have outside := inv.outside ⟨k, mem, taken⟩ current run
    (show m.strand? x.id = some x by rw [id]; exact hx) active diff
  have origin : ¬ y <+: m.originOf s := by simpa [Machine.originOf, hx] using outside
  refine ⟨⟨b, a, past, launch, path.tail h, fresh, member, chosen⟩, pos.alone, kept, pos.id,
    ?_, t, solo, ⟨frames, done, reach, ?_, head, run, rest⟩, ?_⟩
  · intro o pre
    exact (change.same o (fun e => outside (e ▸ pre))).trans (pos.counts o pre)
  · have counted := before.faithful.counted m ⟨before.reached, .refl _⟩
    exact (inv.filter (x := st) (by rw [pos.id]; exact current) counted change.life).trans pending
  · intro p store stable
    have last := stable m next s path h (.refl _) origin
    have old := agree p store (fun u v i first step suffix =>
      stable u v i first step (suffix.tail h))
    exact ⟨last.1.symm.trans old.1, fun q cover =>
      (last.2 q cover).symm.trans (old.2 q cover)⟩

end Kernel
