import Whitefoot.CallProof.HandBackRetention
import Whitefoot.ConcurrencyProof.MemberBeside
import Whitefoot.ConcurrencyProof.Redirects

/-! Redirect sources precede the strand that receives them. In
particular a private binding in its running frame is read directly. -/

namespace Kernel.CallProof.HandBackPrivate

open Lineage

variable {c : Started SiteCode} {env : Env} {last : Machine SourcePt}

/-- An inherited redirect cannot acquire a source in a descendant. -/
private def Above (z : Strand SourcePt) : Prop :=
  ∀ e ∈ z.redirect, ∀ a key, e.1.root = .binding a key → ¬ z.id <+: a.1

private theorem above (preserves : Preserves c env last)
    (reach : Reaches c env (Machine.start c) last) :
    ∀ z ∈ last.strands, Above z := by
  suffices Reaches c env last last → ∀ z ∈ last.strands, Above z from this (.refl _)
  refine reaches_invariant (fun m => Reaches c env m last → ∀ z ∈ m.strands, Above z)
    ?_ ?_ reach
  · intro _ z hz
    cases List.mem_singleton.mp hz
    simp [Above, Machine.start, Machine.startAt]
  intro m n src past ih step rest z hz
  have earlier := ih (.step _ _ _ _ step rest)
  rcases HeldLive.stepRecords step with ⟨x, X, get, _, found, fol, all⟩ | same
  · have prior := earlier x (List.mem_of_find?_eq_some get)
    rcases all z hz with was | rfl | born
    · exact earlier z was
    · unfold Above
      rw [fol.same.id, fol.same.redirect]
      exact prior
    intro e mem act key root under
    rcases born.layer with empty | ⟨ids, cells, next, mode, shape⟩
    · rw [empty] at mem
      cases mem
    have pre := (MemberBeside.ownerOf past get).under
    simp only [Machine.originOf, get] at pre
    rw [← foundId get] at pre
    obtain ⟨i, child⟩ := born.child
    have below : x.id <+: z.id := chain pre ⟨[i], child.symm⟩
    rw [shape, reachRedirect, fol.same.redirect] at mem
    rcases List.mem_append.mp mem with fresh | old
    · obtain ⟨j, hj, rfl⟩ := (JoinProtection.inLayer (z := z.id) (cells := cells)).mp fresh
      have state := preserves.state (m := n) ⟨past.tail step, rest⟩
      have sound := state.sound X (by rw [foundId found]; exact found)
      have localCell := (sound.joining ids cells next mode).2 cells[j] (List.getElem_mem hj)
      have prefix := chain under (localCell act key root)
      have live : Present n z.id :=
        ⟨z, strand?_of_nodup (strandIds_nodup (past.tail step)) hz⟩
      have back := sound.owner.longest z.id live prefix
      rw [fol.same.id] at back
      have small := lengthLe back
      have large := lengthLe pre
      simp only [child, List.length_append, List.length_cons, List.length_nil] at small
      omega
    · exact prior e old act key root (chain below under)
  · rw [same] at hz
    exact earlier z hz

/-- No member access coverage or joint induction conclusion is needed
to establish the address used by the private read. -/
theorem direct {Q : Type} {J : Judges Q} {V : Views Q} {den : Denotes Q}
    (rows : RowsStayLocalIn c env last) (sites : SitesFaithfulIn c J V den env last)
    (permitted : PermittedChoice J V env)
    {s : StrandId} {st : Strand SourcePt} {f : Frame SourcePt}
    (running : RunningFrame c env last s st f) (key : String) :
    st.reached (Place.binding f.act key) = Place.binding f.act key := by
  obtain ⟨reach, live, look, _, _, rest, frames⟩ := running
  have preserves : Preserves c env last := by
    apply preservesOfRows rows live
    intro m n z turn mode pending run
    exact turn.row rows sites permitted (Lineage.controls c env live) mode pending run
  have state := preserves.state ⟨reach, .refl _⟩
  have sound := state.sound st (by rw [foundId look]; exact look)
  have frame := sound.stack.frame f (by rw [frames]; exact List.mem_cons_self)
  have under : st.id <+: f.act.1 := by rw [frame.origin]; exact frame.owner.under
  unfold Strand.reached Place.redirectBy
  rw [reachRedirect]
  split
  · rename_i cl copy found
    have cover : cl.covers (Place.binding f.act key) = true := List.find?_some found
    obtain ⟨q, sub, part, hit⟩ := (CellPlaces.covers_iff _ _).mp cover
    have root := (ov_covers_iff.mp hit).1.trans part.root
    exact (above preserves reach st (List.mem_of_find?_eq_some look) (cl, copy)
      (List.mem_of_find?_eq_some found) f.act key root.symm under).elim
  · rfl

/-- Connect the direct read of the active member to retention. The
remaining value evidence is at row entry for the receiving name only. -/
theorem retained {Q T : Type} {J : Judges Q} {V : Views Q} {den : Denotes Q}
    {r : Realization T SourcePt} {ms : Nat → Machine SourcePt}
    {p t n : Nat} {s : StrandId} {x A d : ActId} {a : Access} {key : String}
    (rows : RowsStayLocalIn c env (ms t)) (sites : SitesFaithfulIn c J V den env (ms t))
    (permitted : PermittedChoice J V env)
    (back : PassedHandBack c r env ms t n s x a)
    (run : RunTo c env ms p) (lt : t < p) (made : MadeAt ms t n s x a)
    (below : BegunFrom c env ms p A x) (passed : PassedTo c env r ms p A t a.place)
    (dest : a.place = Place.binding d key)
    (selected : ∀ v, (ms t).store.root? (.binding x key) = some v → ∃ z, v.sel? = some z) :
    (ms (t+1)).store.holdsReference a.place.root = true := by
  refine back.retainedBinding run lt made below passed dest ?_ selected
  intro st look
  obtain ⟨strand, fr, _, _, _, _, _, _, cut, act, _⟩ := back
  have same := Option.some.inj (look.symm.trans cut.running.2.2.1)
  subst strand
  rw [← act]
  exact direct rows sites permitted cut.running key

#print axioms direct
#print axioms retained

end Kernel.CallProof.HandBackPrivate
