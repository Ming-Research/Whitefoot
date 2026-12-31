module

public import Whitefoot.ConcurrencyProof.CopyAccess
public import Whitefoot.CallProof.MemberLayer

/-! # The redirect used in the member's actual interval [WAIT-2]

The turn can be indexed on any execution through this step. Membership
already holds before the turn, so its launch is strictly earlier. The
numbered copy, rather than a choice of a denotation, fixes the owner.
-/

@[expose] public section


namespace Kernel.JoinCopies
open CallProof

variable {Q T : Type} [DecidableEq T] {c : Started SiteCode} {env : Env}
  {J : Judges Q} {view : LaunchReading SourcePt Q T}
  {last m n : Machine SourcePt} {b : MemberSite SourcePt}
  {z : StrandId} {k : MemberKey} {src : StepSource}
  {e : Event} {a : Access} {i : Nat}

theorem IntervalStep.origin (h : IntervalStep c env last b z k m n src)
    (endpoint : MemberEndpoint c env J view last)
    (mem : e ∈ stepEvents m n) (kind : e.kind = .access a)
    (root : a.place.root = (copyPlace (z, 0) i).root) : CopyOrigin m z e.strand a := by
  have under := (h.actor mem kind root).2
  obtain ⟨ms, p, t, run, end_, lt, before, after⟩ := path_through h.before h.step h.after
  have listed := h.taken.1
  rw [← before] at listed
  obtain ⟨j, st, g, members, cells, next, launch⟩ :=
    member_launched (run.before (Nat.le_of_lt lt)) listed h.taken.2
  rw [← before, ← after] at mem
  obtain ⟨idx, seen⟩ := List.getElem?_of_mem mem
  rw [stepEvents, List.getElem?_drop, Array.getElem?_toList] at seen
  have turn : AtTurn ms t ((ms t).trace.size + idx) e := ⟨Nat.le_add_right _ _, seen⟩
  obtain ⟨_, _, _, made, _⟩ := turn.made run lt kind
  have early := launch.begins.lt
  rw [← end_] at endpoint
  rw [← before]
  exact endpoint.copy_origin run (launch.within (Nat.lt_trans early lt)) early lt under made
    ⟨(z, 0), i, root⟩

/-- This also covers a pending release and an inner reduction into an
inherited copy. A direct read would require a descendant to have launched
its own ancestor. -/
theorem IntervalStep.redirect (h : IntervalStep c env last b z k m n src)
    (endpoint : MemberEndpoint c env J view last)
    (mem : e ∈ stepEvents m n) (kind : e.kind = .access a)
    (root : a.place.root = (copyPlace (z, 0) i).root) :
    ∃ st, m.strand? e.strand = some st ∧
      ∃ q : Place, ∃ cl dest, q.outsideCopies = true ∧ a.place = q.redirectBy st.redirect ∧
        st.redirect.find? (fun entry => entry.1.covers q) = some (cl, dest) ∧
        a.place.root = dest.root ∧ m.standsFor a.place = q := by
  obtain ⟨st, look, ordinary | direct⟩ := h.origin endpoint mem kind root
  · exact ⟨st, look, ordinary⟩
  obtain ⟨_, ids, cells, next, mode, act, j, path, listed, _, read, _⟩ := direct
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp listed
  have eq : y = z := (JoinProtection.copyRootEq (x := y) (z := z) (i := j) (j := i)
    (by rw [read] at root; exact root)).1
  have sound := h.state.get look
  obtain ⟨_, number, child⟩ := (sound.joining _ _ _ mode).1 y hy
  have under := (h.actor mem kind root).2
  rw [← Lineage.foundId look] at under
  have len := Lineage.lengthLe (ov_prefix_trans under sound.owner.under)
  rw [← eq, child, List.length_append, List.length_singleton] at len
  omega

#print axioms IntervalStep.redirect

end Kernel.JoinCopies
