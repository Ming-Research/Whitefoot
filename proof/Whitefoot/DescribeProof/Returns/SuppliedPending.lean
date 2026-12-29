import Whitefoot.DescribeProof.Returns.SuppliedControl
import Whitefoot.ConcurrencyProof.ChildQueue
import Whitefoot.ConcurrencyProof.ReplayOwed
import Whitefoot.OwnProofs.ConsumeKeeps

/-! # Pending work between rows of a supplied definition

A release can queue ends of life without receivers. Such an end can
queue a release of the dead object's root. A close can instead deliver
to the private result binding. No step in this queue drops a frame.
-/

namespace Kernel.DescribeProof.Returns

open Strands

/-- Neither the release nor delivery to a receiver can use a kept root. -/
def PrivatePending (s : StrandId) (held : List ObjId) (a : ActId) : Pending → Prop
  | .release p _ => ¬ KeptRoot s held a p.root
  | .endOfLife _ (some d) => ¬ KeptRoot s held a d.root
  | .endOfLife _ none => True
  | .drop _ => False

private theorem unheld_root {s : StrandId} {held : List ObjId} {a : ActId} {o : ObjId}
    (free : o ∉ held) (kind : ObjKind) : ¬ KeptRoot s held a (kind.root o) := by
  intro kept
  cases kind with
  | shared => exact free kept.1
  | frozen => exact kept.1
  | word => exact kept.1

theorem pending_effect {P : Type} {m n : Machine P} {s : StrandId}
    {y z : Strand P} {a : ActId} {p : Pending} {ps : List Pending} {e : List Effect}
    (before : m.strand? s = some y) (after : n.strand? s = some z)
    (queue : y.pending = p :: ps) (privateQueue : ∀ q ∈ y.pending, PrivatePending s y.holding a q)
    (ran : pendingStep m { y with steps := y.steps + 1, pending := ps } p = .next n e)
    (live : n.statementsLive) :
    z.frames = y.frames ∧ z.mode = y.mode ∧ z.holding = y.holding ∧
    (∀ q ∈ z.pending, PrivatePending s z.holding a q) ∧
    ∀ r, KeptRoot s y.holding a r → RootKept.Same r m.store n.store := by
  rw [queue] at privateQueue
  have head := privateQueue p List.mem_cons_self
  have tail := fun q hq => privateQueue q (List.mem_cons_of_mem p hq)
  have updated : ∀ (u : Machine P) (more : List Pending),
      u.strands = m.strands →
      (u.setStrand { y with steps := y.steps + 1, pending := more ++ ps }).strand? s = some z →
      z = { y with steps := y.steps + 1, pending := more ++ ps } := by
    intro u more eq found
    change strandAt (setL u.strands { y with steps := y.steps + 1, pending := more ++ ps }) s = some z at found
    rw [eq] at found
    exact Option.some.inj (found.symm.trans (strandAt_setL_self
      (st := { y with steps := y.steps + 1, pending := more ++ ps }) before rfl))
  cases p with
  | drop => exact False.elim head
  | release place walk =>
    cases released : release walk m y.id place with
    | error => simp [pendingStep, released] at ran
    | ok pair =>
      obtain ⟨u, more⟩ := pair
      simp only [pendingStep, released] at ran
      cases ran
      have eq := updated u more (release_strands released) after
      rw [eq]
      refine ⟨rfl, rfl, rfl, ?_, fun r kept => StoreSame.release_same (u := u) released
        (.other fun same => head (same.symm ▸ kept))⟩
      intro q mem
      rcases List.mem_append.mp mem with added | old
      · obtain ⟨_, rfl⟩ := ChildEvents.release_pending released q added
        trivial
      · exact tail q old
  | endOfLife o receiver =>
    cases ended : endOfLife m y.id o receiver with
    | error => simp [pendingStep, ended] at ran
    | ok pair =>
      obtain ⟨u, more⟩ := pair
      simp only [pendingStep, ended] at ran
      cases ran
      have strands := endOfLife_strands ended
      have free : o ∉ y.holding := ConsumeKeeps.life_unheld
        (st' := { y with steps := y.steps + 1, pending := more ++ ps }) live ended rfl
        (by rw [setStrand_strands, strands]) (fun _ => ⟨rfl, rfl⟩) (List.mem_of_find?_eq_some before)
      rw [updated u more strands after]
      refine ⟨rfl, rfl, rfl, ?_, ?_⟩
      · intro q mem
        rcases List.mem_append.mp mem with added | old
        · cases receiver with
          | none =>
            obtain ⟨ob, _, _, _, _, rfl, _⟩ := ReplayOwed.lifeNone ended
            obtain rfl := List.mem_singleton.mp added
            exact unheld_root free ob.kind
          | some d =>
            obtain ⟨_, _, _, _, _, rfl, _⟩ := ConsumeKeeps.life_shape ended
            cases added
        · exact tail q old
      · intro r kept
        apply StoreSame.endOfLife_same (u := u) ended
        intro d dest
        subst receiver
        exact ⟨fun eq => free (show StrandLocal.Readable s y.holding (.state o) from eq ▸ kept.1),
          fun eq => (show StrandLocal.Readable s y.holding (.frozen o) from eq ▸ kept.1),
          fun eq => (show StrandLocal.Readable s y.holding (.word o) from eq ▸ kept.1),
          fun eq => head (eq ▸ kept)⟩

end Kernel.DescribeProof.Returns
