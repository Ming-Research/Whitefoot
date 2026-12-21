import Whitefoot.ConcurrencyProof.ReplayEdits
import Whitefoot.OwnProofs.Handles

/-! # What a step a strand owes does to one machine (#1614)

A strand's step from the head of its queue is the end of an object's life,
a release or a drop (`pendingStep`). An end of life that gives the state to
no close ends the object's life and queues the release of its root; a
release consumes a place and ends the handles its value holds, each end
of a last handle queuing that object's end of life; a drop removes an
activation's bindings. None of them changes the walks or another strand,
and the events each appends access only the place it consumes.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine for part L12's replay proofs.
-/

namespace Kernel
namespace ReplayOwed

variable {P : Type}

/-- An event kind that is no access. -/
def NoAccess (k : EvKind) : Prop := ∀ a, k ≠ .access a

theorem emit_objects (m : Machine P) (s : StrandId) (ks : List EvKind) :
    (m.emit s ks).objects = m.objects := by
  unfold Machine.emit
  split <;> rfl

theorem emit_obj (m : Machine P) (s : StrandId) (ks : List EvKind) (x : ObjId) :
    (m.emit s ks).obj? x = m.obj? x := by
  unfold Machine.obj?
  rw [emit_objects]

theorem emit_walks (m : Machine P) (s : StrandId) (ks : List EvKind) :
    (m.emit s ks).walks = m.walks := by
  unfold Machine.emit
  split <;> rfl

theorem emit_walk (m : Machine P) (s : StrandId) (ks : List EvKind) (x : ObjId) :
    (m.emit s ks).walk? x = m.walk? x := by
  unfold Machine.walk?
  rw [emit_walks]

theorem obj_set (m : Machine P) (o : ObjId) (v : Obj) (x : ObjId) :
    (m.setObj o v).obj? x = (m.obj? x).map (fun y => if x = o then v else y) :=
  ReleaseTrace.lookup_set m.objects o x v

/-! ## The ends of handles -/

/-- What ending the handles of the objects `os` does, queuing `pend`. -/
structure Ended (m n : Machine P) (os : List ObjId) (pend : List Pending) : Prop where
  store : n.store = m.store
  walks : n.walks = m.walks
  strands : n.strands = m.strands
  others : ∀ x, x ∉ os → n.obj? x = m.obj? x
  live : ∀ x, (n.obj? x).map Obj.live = (m.obj? x).map Obj.live
  queued : ∀ q ∈ pend, ∃ x ∈ os, q = .endOfLife x none
  trace : ReplaySides.Adds NoAccess m n

theorem Ended.nil (m : Machine P) : Ended m m [] [] :=
  ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ => rfl, by simp, ReplaySides.Adds.refl m⟩

theorem Ended.trans {m n u : Machine P} {os os' : List ObjId} {p p' : List Pending}
    (a : Ended m n os p) (b : Ended n u os' p') : Ended m u (os ++ os') (p ++ p') := by
  refine ⟨b.store.trans a.store, b.walks.trans a.walks, b.strands.trans a.strands, ?_,
    fun x => (b.live x).trans (a.live x), ?_, a.trace.trans b.trace⟩
  · intro x hx
    exact (b.others x fun h => hx (List.mem_append_right _ h)).trans
      (a.others x fun h => hx (List.mem_append_left _ h))
  · intro q hq
    rcases List.mem_append.mp hq with h | h
    · obtain ⟨x, hx, e⟩ := a.queued q h
      exact ⟨x, List.mem_append_left _ hx, e⟩
    · obtain ⟨x, hx, e⟩ := b.queued q h
      exact ⟨x, List.mem_append_right _ hx, e⟩

theorem endOne {m n : Machine P} {s : StrandId} {o : ObjId} {pend : List Pending}
    (h : endHandle m s o none = .ok (n, pend)) : Ended m n [o] pend := by
  simp only [endHandle] at h
  split at h
  · cases h
  · rename_i ob ho
    split at h
    · cases h
    · have base : Ended m ((m.setObj o { ob with handles := ob.handles - 1, ended := ob.ended + 1 }).emit s
          [.handleEnd o]) [o] [] := by
        refine ⟨?_, ?_, ?_, ?_, ?_, by simp, ?_⟩
        · rw [Machine.emit_store]
          rfl
        · rw [emit_walks]
          rfl
        · rw [Machine.emit_strands]
          rfl
        · intro x hx
          rw [emit_obj, obj_set]
          have ne : x ≠ o := fun e => hx (by simp [e])
          simp [ne]
        · intro x
          rw [emit_obj, obj_set]
          by_cases e : x = o
          · subst e
            simp [ho]
          · simp [e]
        · refine ((ReplaySides.Adds.refl m).obj o _).emit ?_
          intro k hk a e
          rw [List.mem_singleton.mp hk] at e
          cases e
      split at h
      · cases h
        refine { base with queued := ?_ }
        intro q hq
        refine ⟨o, List.mem_singleton_self _, ?_⟩
        simpa using hq
      · cases h
        exact base

theorem ends {s : StrandId} :
    ∀ {os : List ObjId} {m n : Machine P} {pend : List Pending},
      endHandles m s os = .ok (n, pend) → Ended m n os pend
  | [], m, n, pend, h => by
    simp only [endHandles, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Ended.nil m
  | o :: os, m, n, pend, h => by
    simp only [endHandles] at h
    split at h <;> try contradiction
    rename_i m1 p1 first
    split at h <;> try contradiction
    rename_i m2 p2 rest
    cases h
    exact (endOne first).trans (ends rest)

/-! ## An end of life -/

/-- An end of life that gives the state to no close: the object lived, its
life ends, and its root's release is queued with the walk its creation gave. -/
theorem lifeNone {m n : Machine P} {s : StrandId} {o : ObjId} {pend : List Pending}
    (h : endOfLife m s o none = .ok (n, pend)) :
    ∃ ob walk, m.obj? o = some ob ∧ ob.live = true ∧ m.walk? o = some walk ∧
      pend = [.release ⟨ob.kind.root o, []⟩ walk] ∧ n.store = m.store ∧ n.walks = m.walks ∧
      n.strands = m.strands ∧ (∀ x, x ≠ o → n.obj? x = m.obj? x) ∧
      n.obj? o = some { ob with live := false } ∧ ReplaySides.Adds NoAccess m n := by
  simp only [endOfLife] at h
  split at h
  · cases h
  · rename_i ob ho
    split at h
    · cases h
    · rename_i alive
      split at h
      · rename_i walk hw
        cases h
        have live : ob.live = true := by simpa using alive
        rw [emit_walk] at hw
        refine ⟨ob, walk, ho, live, hw, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [Machine.emit_store]
          rfl
        · rw [emit_walks]
          rfl
        · rw [Machine.emit_strands]
          rfl
        · intro x ne
          rw [emit_obj, obj_set]
          simp [ne]
        · rw [emit_obj, obj_set, ho]
          simp
        · refine ((ReplaySides.Adds.refl m).obj o _).emit ?_
          intro k hk a e
          rw [List.mem_singleton.mp hk] at e
          cases e
      · cases h

/-! ## A release -/

/-- The objects whose handles the release of a value ends. -/
def walked (walk : Owned → List ObjId) : Held → List ObjId
  | .owned v => walk v
  | _ => []

/-- A release: the place held a value and holds none after it; the step
appends the consumption, then ends the handles the walk names. -/
theorem released {walk : Owned → List ObjId} {m n : Machine P} {s : StrandId} {p : Place}
    {pend : List Pending} (h : release walk m s p = .ok (n, pend)) :
    ∃ held store mid, m.store.get? p = some held ∧ m.store.put p none = some store ∧
      mid.store = store ∧ mid.walks = m.walks ∧ mid.strands = m.strands ∧ mid.objects = m.objects ∧
      ReplaySides.Adds (fun k => ∀ a, k = .access a → a = { kind := .consume, place := p }) m mid ∧
      Ended mid n (walked walk held) pend := by
  unfold release at h
  split at h
  · rename_i held store hg hs
    have first : ReplaySides.Adds (fun k => ∀ a, k = .access a → a = { kind := .consume, place := p }) m
        (({ m with store } : Machine P).emit s [.access { kind := .consume, place := p }]) := by
      refine ((ReplaySides.Adds.refl m).store store).emit ?_
      intro k hk a e
      rw [List.mem_singleton.mp hk] at e
      cases e
      rfl
    have keep : ∀ x : Machine P, x = ({ m with store } : Machine P).emit s
        [.access { kind := .consume, place := p }] →
        x.store = store ∧ x.walks = m.walks ∧ x.strands = m.strands ∧ x.objects = m.objects := by
      intro x hx
      subst hx
      exact ⟨Machine.emit_store _ _ _, emit_walks _ _ _, Machine.emit_strands _ _ _,
        emit_objects _ _ _⟩
    cases held with
    | ref r =>
      dsimp only at h
      cases h
      obtain ⟨a, b, c, d⟩ := keep _ rfl
      exact ⟨_, store, _, hg, hs, a, b, c, d, first, Ended.nil _⟩
    | range r q =>
      dsimp only at h
      cases h
      obtain ⟨a, b, c, d⟩ := keep _ rfl
      exact ⟨_, store, _, hg, hs, a, b, c, d, first, Ended.nil _⟩
    | owned v =>
      dsimp only at h
      obtain ⟨a, b, c, d⟩ := keep _ rfl
      refine ⟨.owned v, store, _, hg, hs, ?_, ?_, ?_, ?_, ?_, ends h⟩
      · split
        · exact a
        · rw [Machine.emit_store]
          exact a
      · split
        · exact b
        · rw [emit_walks]
          exact b
      · split
        · exact c
        · rw [Machine.emit_strands]
          exact c
      · split
        · exact d
        · rw [emit_objects]
          exact d
      · split
        · exact first
        · refine first.emit ?_
          intro k hk a e
          rw [List.mem_singleton.mp hk] at e
          cases e
  · cases h

end ReplayOwed
end Kernel
