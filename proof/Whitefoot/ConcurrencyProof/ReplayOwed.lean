import Whitefoot.ConcurrencyProof.ReplayEdits
import Whitefoot.OwnProofs.Handles
import Whitefoot.OwnProofs.HandleCount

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
      Ended mid n (walked walk held) pend ∧
      (∀ x, n.outstanding x + (walked walk held).count x = mid.outstanding x) ∧
      n.ended = m.ended ∧ n.endedByHost = m.endedByHost := by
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
        x.store = store ∧ x.walks = m.walks ∧ x.strands = m.strands ∧ x.objects = m.objects ∧
          x.ended = m.ended ∧ x.endedByHost = m.endedByHost := by
      intro x hx
      subst hx
      refine ⟨Machine.emit_store _ _ _, emit_walks _ _ _, Machine.emit_strands _ _ _,
        emit_objects _ _ _, ?_, ?_⟩ <;> (unfold Machine.emit; split <;> rfl)
    cases held with
    | ref r =>
      dsimp only at h
      cases h
      obtain ⟨a, b, c, d, e, f⟩ := keep _ rfl
      exact ⟨_, store, _, hg, hs, a, b, c, d, first, Ended.nil _, fun _ => by simp [walked], e, f⟩
    | range r q =>
      dsimp only at h
      cases h
      obtain ⟨a, b, c, d, e, f⟩ := keep _ rfl
      exact ⟨_, store, _, hg, hs, a, b, c, d, first, Ended.nil _, fun _ => by simp [walked], e, f⟩
    | owned v =>
      dsimp only at h
      obtain ⟨a, b, c, d, e, f⟩ := keep _ rfl
      have whole := HandleCount.many_ends h
      refine ⟨.owned v, store, _, hg, hs, ?_, ?_, ?_, ?_, ?_, ends h, whole.balance, ?_, ?_⟩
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
      · have eE : ∀ y : Machine P, (y.emit s [.free v.allocations]).ended = y.ended :=
          fun y => by unfold Machine.emit; split <;> rfl
        rw [whole.ended]
        split
        · exact e
        · rw [eE]
          exact e
      · have eH : ∀ y : Machine P, (y.emit s [.free v.allocations]).endedByHost = y.endedByHost :=
          fun y => by unfold Machine.emit; split <;> rfl
        rw [whole.source]
        split
        · exact f
        · rw [eH]
          exact f
  · cases h

/-! ## Counting the handles a release ends -/

theorem anyMap {f : Strand P → Strand P} {q : Strand P → Bool} :
    ∀ {L : List (Strand P)}, (∀ t ∈ L, q (f t) = q t) → (L.map f).any q = L.any q
  | [], _ => rfl
  | t :: L, h => by
    simp only [List.map_cons, List.any_cons, h t List.mem_cons_self,
      anyMap (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem filterLength {f : Strand P → Strand P} {p : Strand P → Bool} :
    ∀ {L : List (Strand P)}, (∀ t ∈ L, p (f t) = p t) →
      ((L.map f).filter p).length = (L.filter p).length
  | [], _ => rfl
  | t :: L, h => by
    have rest := filterLength (L := L) (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.filter_cons, h t List.mem_cons_self]
    split <;> simp [rest]

theorem filterFlat {f : Strand P → Strand P} {p : Strand P → Bool} {g : Strand P → List ObjId} :
    ∀ {L : List (Strand P)}, (∀ t ∈ L, p (f t) = p t ∧ g (f t) = g t) →
      ((L.map f).filter p).flatMap g = (L.filter p).flatMap g
  | [], _ => rfl
  | t :: L, h => by
    have rest := filterFlat (L := L) (fun x hx => h x (List.mem_cons_of_mem _ hx))
    obtain ⟨hp, hg⟩ := h t List.mem_cons_self
    simp only [List.map_cons, List.filter_cons, hp]
    split <;> simp [hg, rest]

/-- The handles a machine holds of an object read its store, the strands'
identities, modes, frames, results and statements, and its end. -/
theorem handlesHeld_map {x y : Machine P} {f : Strand P → Strand P} (o : ObjId)
    (store : (y.store.roots.flatMap fun r => r.2.handleList).count o =
      (x.store.roots.flatMap fun r => r.2.handleList).count o)
    (strands : y.strands = x.strands.map f)
    (same : ∀ t ∈ x.strands, (f t).id = t.id ∧ (f t).mode = t.mode ∧ (f t).frames = t.frames ∧
      (f t).result = t.result ∧ (f t).holding = t.holding)
    (ended : y.ended = x.ended) (host : y.endedByHost = x.endedByHost) :
    handlesHeld y o = handlesHeld x o := by
  have joins : ∀ s, y.joinsLater s = x.joinsLater s := by
    intro s
    unfold Machine.joinsLater
    rw [strands]
    refine anyMap fun t ht => ?_
    obtain ⟨_, hm, hf, _, _⟩ := same t ht
    rw [hm, hf]
  have pred : (fun st : Strand P => y.joinsLater st.id) = (fun st => x.joinsLater st.id) :=
    funext fun st => joins st.id
  have results : ((y.strands.filter fun st => y.joinsLater st.id).flatMap fun st =>
      st.result.toList.flatMap Held.handleList) =
      ((x.strands.filter fun st => x.joinsLater st.id).flatMap fun st =>
        st.result.toList.flatMap Held.handleList) := by
    rw [pred, strands]
    refine filterFlat fun t ht => ?_
    obtain ⟨hi, _, _, hr, _⟩ := same t ht
    rw [hi, hr]
    exact ⟨rfl, rfl⟩
  have holders : (y.strands.filter fun st => st.holding.contains o || st.mode.begun o).length =
      (x.strands.filter fun st => st.holding.contains o || st.mode.begun o).length := by
    rw [strands]
    refine filterLength fun t ht => ?_
    obtain ⟨_, hm, _, _, hh⟩ := same t ht
    rw [hm, hh]
  unfold handlesHeld
  rw [store, results, holders, ended, host]

theorem sameId {L : List (Strand P)} (nd : (L.map (·.id)).Nodup) {a b : Strand P} (ha : a ∈ L)
    (hb : b ∈ L) (e : a.id = b.id) : a = b := by
  induction L with
  | nil => cases ha
  | cons c L ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    have notIn : ∀ t ∈ L, t.id ≠ c.id := fun t ht he => nd.1 (List.mem_map.mpr ⟨t, ht, he⟩)
    rcases List.mem_cons.mp ha with h1 | ha <;> rcases List.mem_cons.mp hb with h2 | hb
    · rw [h1, h2]
    · subst h1
      exact absurd e.symm (notIn b hb)
    · subst h2
      exact absurd e (notIn a ha)
    · exact ih nd.2 ha hb

/-- The release of a whole root by a strand ends no handle of an object the
root's value does not hold, where the machine counts every live object's
handles before and after the step: the store loses only that value's
handles, no strand's holdings change, and an end of a live object's handle
would leave it one handle short of those held. -/
theorem walkApart {x n : Machine P} {s : StrandId} {st : Strand P} {r : Root}
    {walk : Owned → List ObjId} {rest : List Pending} {e : List Effect} {held : Held}
    (look : x.strand? s = some st)
    (step : pendingStep x { st with steps := st.steps + 1, pending := rest } (.release ⟨r, []⟩ walk) =
      .next n e)
    (ids : (x.strands.map (·.id)).Nodup) (unique : HandleCount.Unique x.store)
    (countedX : HandlesCountedIn x) (countedN : HandlesCountedIn (commit n e))
    (dead : OtherStep.DeadZero x) (value : x.store.root? r = some held) {o : ObjId}
    (apart : o ∉ held.handleList) : o ∉ walked walk held := by
  simp only [pendingStep] at step
  cases rel : release walk x st.id ⟨r, []⟩ with
  | error msg =>
    rw [rel] at step
    cases step
  | ok res =>
    obtain ⟨m, pend⟩ := res
    rw [rel] at step
    dsimp only at step
    injection step with h1 h2
    subst h1
    subst h2
    obtain ⟨held', store, mid, hg, hs, mstore, _, mstrands, mobjects, _, E, count, ended, host⟩ :=
      released rel
    rw [Store.get?_root, value] at hg
    obtain rfl := Option.some.inj hg
    rw [Store.put_root] at hs
    obtain rfl := Option.some.inj hs
    intro mem
    have pos : 0 < (walked walk held).count o := List.count_pos_iff.mpr mem
    have cnt := count o
    have midObj : mid.obj? o = x.obj? o := by unfold Machine.obj?; rw [mobjects]
    have outMid : mid.outstanding o = x.outstanding o := by unfold Machine.outstanding; rw [midObj]
    cases hx : x.obj? o with
    | none =>
      rw [outMid] at cnt
      simp only [Machine.outstanding, hx, Option.map_none, Option.getD_none] at cnt
      omega
    | some ob =>
      cases hl : ob.live with
      | false =>
        rw [outMid] at cnt
        simp only [Machine.outstanding, hx, Option.map_some, Option.getD_some, dead o ob hx hl] at cnt
        omega
      | true =>
        have liveN := E.live o
        rw [midObj, hx] at liveN
        cases hm : m.obj? o with
        | none => rw [hm] at liveN; cases liveN
        | some ob' =>
          rw [hm] at liveN
          have hl' : ob'.live = true := by simpa [hl] using liveN
          have atN : (commit (m.setStrand { st with steps := st.steps + 1, pending := pend ++ rest }) e).obj? o =
              some ob' := hm
          have keepX := countedX o ob hx hl
          have same : handlesHeld (commit (m.setStrand { st with steps := st.steps + 1, pending := pend ++ rest }) e) o =
              handlesHeld x o := by
            refine handlesHeld_map (f := fun t => if t.id == st.id then
              { st with steps := st.steps + 1, pending := pend ++ rest } else t) o ?_ ?_ ?_ ended host
            · show (m.store.roots.flatMap fun r => r.2.handleList).count o = _
              rw [E.store, mstore]
              have h := HandleCount.set_count unique r none o
              unfold storeHandles at h
              rw [value] at h
              simp only [HandleCount.heldCount, List.count_eq_zero_of_not_mem apart] at h
              omega
            · show (m.setStrand _).strands = _
              rw [Strands.setStrand_strands, E.strands, mstrands]
              rfl
            · intro t ht
              by_cases eq : t.id = st.id
              · have tst : t = st := sameId ids ht (List.mem_of_find?_eq_some look) eq
                subst tst
                simp
              · simp [eq]
          have keepN := (countedN o ob' atN hl').trans same
          rw [outMid] at cnt
          simp only [Machine.outstanding, hx, hm, Option.map_some, Option.getD_some] at cnt
          omega

end ReplayOwed
end Kernel
