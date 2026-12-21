import Whitefoot.ConcurrencyProof.ChildObjectEvents
import Whitefoot.ConcurrencyProof.ReplaySides
import Whitefoot.ConcurrencyProof.MemberObjectPlaces
import Whitefoot.ConcurrencyProof.MemberBirths

/-! # The child's writes of older objects' roots (#1170)

`MemberReplayStorage` compares, at a child's return, the frozen value and
the word of an object older than the replay only where no ordinary write of
the child's execution after its launch reaches them (`storageOf` in
`ReplayStorage.lean`). This file proves that no such write exists
(`olderWrites`): every write of the child's run to a frozen value or a word
names an object born in the child's subtree, or is the machine's release of
the root of an object whose life the child ended (`Machine.objectReleaseAt`).

The accesses of the child's run alone from its actual launch at those roots
are classified once, in `ChildObjectEvents.lean`
(`ChildEvents.childObjectEvents`): an access of an object born in the child's
subtree, a read of a frozen value that lives, or the machine's release. A
write is no read, so the second case does not arise for it. The run from
varied copies has the trace and the objects of its actual pair
(`ReplaySides.paired`), so the two runs agree on which events are releases
(`releaseAt_congr`). A child just launched owes nothing (`Birth.bornIdle`),
which the classification starts from.

The rest of the file is what `JoinChildWalk.lean` (#1644) states of the
events a step of the child emits: the events of a silent step and of a bind,
the accesses a row's writes make, the records of a release or an end of life,
and how a strand record is found again after the machine replaces it.
-/

namespace Kernel
namespace ChildWrites

open ReplaySides

variable {C P Q : Type} {z : StrandId}

/-! ## Events of the child's steps -/

/-- An event kind that is no access. -/
def Silent (k : EvKind) : Prop := ∀ a, k ≠ .access a

theorem defined_admitted {a : Access} {s : Store} {hs : List ObjId} (h : a.defined s hs = true) :
    a.admitted hs = true := by
  simp only [Access.defined, Bool.and_eq_true] at h
  exact h.2

theorem silent_bind (act : ActId) (args : List (String × Held)) :
    ∀ k ∈ bindEvents act args, Silent k := by
  intro k hk
  unfold bindEvents at hk
  obtain ⟨⟨name, v⟩, _, h⟩ := List.mem_filterMap.mp hk
  cases ht : v.targets with
  | none => simp [ht] at h
  | some ts =>
    simp [ht] at h
    subst h
    intro a h
    cases h

theorem silent_end (x : Machine P) (act : ActId) : ∀ k ∈ activationEnd x act, Silent k := by
  intro k hk
  obtain ⟨roots, rfl⟩ := activationEnd_scope hk
  intro a h
  cases h

theorem accesses_append (xs ys : List RowEvent) :
    RowEvent.accesses (xs ++ ys) = RowEvent.accesses xs ++ RowEvent.accesses ys := by
  simp [RowEvent.accesses, List.filterMap_append]

theorem accesses_single (a : Access) (v : Option Held) : RowEvent.accesses [.access a v] = [a] := by
  simp [RowEvent.accesses]

theorem accesses_ofWrite (a : Access) (p : Place) (v : Held) :
    RowEvent.accesses (RowEvent.ofWrite a p v) = [a] := by
  unfold RowEvent.ofWrite
  split <;> simp [RowEvent.accesses]

/-! ## The events of the lifecycle steps -/

section Lifecycle

variable {m n u : Machine P} {s : StrandId} {hs : List ObjId} {p : Place} {v : Held} {x : ObjId}
  {ps : List Pending}

theorem silentEnd {dest : Option Place} (h : Adds Silent m n)
    (ok : endHandle n s x dest = .ok (u, ps)) : Adds Silent m u := by
  simp only [endHandle] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok
       refine Adds.emit (h.obj _ _) ?_
       intro e he
       obtain rfl := List.mem_singleton.mp he
       intro a h
       cases h)

theorem silentEnds {xs : List ObjId} (h : Adds Silent m n)
    (ok : endHandles n s xs = .ok (u, ps)) : Adds Silent m u := by
  induction xs generalizing n ps with
  | nil => cases ok; exact h
  | cons y ys ih =>
    rw [endHandles] at ok
    split at ok <;> try contradiction
    rename_i w a first
    split at ok <;> try contradiction
    rename_i w' b rest
    cases ok
    exact ih (silentEnd h first) rest

/-- The steps a strand owes and the steps it adds: an ordinary release, an
end of life that receives nothing, or a drop. -/
def OrdinaryPending : Pending → Prop
  | .release p _ => OrdinaryRoot p.root
  | .endOfLife _ r => r = none
  | .drop _ => True

theorem endOrdinary (ok : endHandle n s x none = .ok (u, ps)) : ∀ q ∈ ps, OrdinaryPending q := by
  simp only [endHandle] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; intro q hq; cases hq; done)
    | (cases ok
       intro q hq
       simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
       subst hq
       simp [OrdinaryPending])

theorem endsOrdinary {xs : List ObjId} (ok : endHandles n s xs = .ok (u, ps)) :
    ∀ q ∈ ps, OrdinaryPending q := by
  induction xs generalizing n ps with
  | nil => cases ok; intro q hq; cases hq
  | cons y ys ih =>
    rw [endHandles] at ok
    split at ok <;> try contradiction
    rename_i w a first
    split at ok <;> try contradiction
    rename_i w' b rest
    cases ok
    intro q hq
    rcases List.mem_append.mp hq with h | h
    · exact endOrdinary first q h
    · exact ih rest q h

theorem emit_trace (m : Machine P) (s : StrandId) (ks : List EvKind) (hr : m.record = true) :
    (m.emit s ks).trace.toList =
      m.trace.toList ++ ks.map fun k => ({ strand := s, kind := k, origin := m.originOf s } : Event) := by
  simp [Machine.emit, hr]

/-- A release consumes its place first; it then queues only ends of life
that receive nothing, and its other events are no accesses. -/
theorem releaseFacts {walk : Owned → List ObjId} (ok : release walk m s p = .ok (n, ps))
    (hr : m.record = true) :
    (∃ es, n.trace.toList = m.trace.toList ++
        ({ strand := s, kind := .access { kind := .consume, place := p }, origin := m.originOf s } :
          Event) :: es ∧ ∀ e ∈ es, Silent e.kind) ∧
      ∀ q ∈ ps, OrdinaryPending q := by
  unfold release at ok
  split at ok <;> try contradiction
  rename_i w store _ _
  have first := emit_trace ({ m with store } : Machine P) s [.access { kind := .consume, place := p }] hr
  suffices rest : Adds Silent
      (({ m with store } : Machine P).emit s [.access { kind := .consume, place := p }]) n ∧
      ∀ q ∈ ps, OrdinaryPending q by
    obtain ⟨⟨es, tr, each⟩, pend⟩ := rest
    refine ⟨⟨es, ?_, each⟩, pend⟩
    rw [tr, first]
    simp only [List.map_cons, List.map_nil, List.append_assoc, List.singleton_append]
    rfl
  repeat' split at ok
  all_goals first
    | (cases ok; exact ⟨Adds.refl _, fun q hq => by cases hq⟩)
    | exact ⟨silentEnds (Adds.refl _) ok, endsOrdinary ok⟩
    | (refine ⟨silentEnds (Adds.emit (Adds.refl _) ?_) ok, endsOrdinary ok⟩
       intro k hk
       obtain rfl := List.mem_singleton.mp hk
       intro a h
       cases h)

/-- An end of life that receives nothing makes its one event and queues the
release of its object's root. -/
theorem lifeFacts {o : ObjId} (ok : endOfLife m s o none = .ok (n, ps)) (hr : m.record = true) :
    n.trace.toList = m.trace.toList ++
        [({ strand := s, kind := .endOfLife o false, origin := m.originOf s } : Event)] ∧
      n.strands = m.strands ∧ ∃ kind walk, ps = [.release ⟨ObjKind.root kind o, []⟩ walk] := by
  simp only [endOfLife] at ok
  split at ok <;> try contradiction
  rename_i ob _
  split at ok <;> try contradiction
  have tr := emit_trace (m.setObj o { ob with live := false }) s
    [.endOfLife o (none : Option Place).isSome] hr
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact ⟨tr, Machine.emit_strands _ _ _, _, _, rfl⟩)

end Lifecycle

/-! ## Finding the child's strand and events again -/

theorem set_found {m : Machine P} {st t : Strand P} {s : StrandId} (id : st.id = s)
    (h : (m.setStrand st).strand? s = some t) : t = st := by
  subst id
  have hid := StepWalk.found_id h
  have mem : t ∈ (m.setStrand st).strands := List.mem_of_find?_eq_some h
  obtain ⟨x, _, e⟩ := List.mem_map.mp mem
  split at e
  · exact e.symm
  · rename_i ne
    subst e
    exact absurd (by simpa using hid) ne

theorem strand?_emit (m : Machine P) (s : StrandId) (ks : List EvKind) (y : StrandId) :
    (m.emit s ks).strand? y = m.strand? y := by
  unfold Machine.strand?
  rw [Machine.emit_strands]

/-- The last event strand `z` made is the end of life of `o`, made from the
origin `z` runs in now. -/
def LastEnd (x : Machine P) (z : StrandId) (o : ObjId) : Prop :=
  x.trace.toList.reverse.find? (·.strand == z) =
    some { strand := z, kind := .endOfLife o false, origin := x.originOf z }

theorem old_at {x y : Machine P} {es : List Event} (tr : y.trace.toList = x.trace.toList ++ es)
    {i : Nat} {e : Event} (lt : i < x.trace.size) (seen : y.trace[i]? = some e) :
    x.trace[i]? = some e := by
  have below : i < x.trace.toList.length := by simpa using lt
  rw [← Array.getElem?_toList, tr, List.getElem?_append_left below, Array.getElem?_toList] at seen
  exact seen

/-- An index `i` of `n`'s trace, which appends `d` and then `es` to `m`'s:
an index of `m`'s trace, the index of `d`, or an event of `es`. -/
theorem traceAt₁ {m n : Machine P} {d : Event} {es : List Event}
    (tr : n.trace.toList = m.trace.toList ++ d :: es) {i : Nat} {e : Event}
    (found : n.trace[i]? = some e) :
    (i < m.trace.size ∧ m.trace[i]? = some e) ∨ (i = m.trace.size ∧ e = d) ∨ e ∈ es := by
  rw [← Array.getElem?_toList, tr] at found
  have len : m.trace.toList.length = m.trace.size := by simp
  by_cases lt : i < m.trace.size
  · have below : i < m.trace.toList.length := by omega
    rw [List.getElem?_append_left below, Array.getElem?_toList] at found
    exact .inl ⟨lt, found⟩
  · have above : m.trace.toList.length ≤ i := by omega
    rw [List.getElem?_append_right above, len] at found
    by_cases eq : i = m.trace.size
    · subst eq
      rw [Nat.sub_self, List.getElem?_cons_zero] at found
      exact .inr (.inl ⟨rfl, (Option.some.inj found).symm⟩)
    · have shift : i - m.trace.size = (i - m.trace.size - 1) + 1 := by omega
      rw [shift, List.getElem?_cons_succ] at found
      exact .inr (.inr (List.mem_of_getElem? found))

theorem commit_strand? (m : Machine P) (e : List Effect) (s : StrandId) :
    (commit m e).strand? s = m.strand? s := rfl

theorem commit_originOf (m : Machine P) (e : List Effect) (s : StrandId) :
    (commit m e).originOf s = m.originOf s := rfl

theorem strand?_of {m n : Machine P} (h : m.strands = n.strands) (s : StrandId) :
    m.strand? s = n.strand? s := by
  unfold Machine.strand?
  rw [h]

theorem originOf_setStrand {m : Machine P} {st : Strand P} (hw : ∃ y, m.strand? st.id = some y) :
    (m.setStrand st).originOf st.id = st.origin := by
  obtain ⟨y, hy⟩ := hw
  simp only [Machine.originOf, FrameStep.strand?_setStrand_self m (st := st) rfl hy]

theorem found_origin {m : Machine P} {s : StrandId} {t : Strand P} (h : m.strand? s = some t) :
    m.originOf s = t.origin := by
  simp only [Machine.originOf, h]

variable [Code C P] {c : C}

variable {env : Env} {J : Judges Q} {V : Views Q} {den : Denotes Q}
  {T : Place → Owned → Prop} {m : Machine P} {b : MemberSite P} {key : MemberKey}

theorem releaseAt_congr {u v : Machine P} (trace : v.trace = u.trace) (objects : v.objects = u.objects)
    (i : Nat) : v.objectReleaseAt i = u.objectReleaseAt i := by
  cases u
  cases v
  dsimp only at trace objects
  subst trace
  subst objects
  rfl

/-- No ordinary write of the child's execution from varied copies after its
launch reaches the frozen value or the word of an object born outside its
subtree. -/
theorem olderWrites {y : StrandId} {k : MemberKey} {st : Strand P} {ids : List StrandId}
    {n start after : Machine P} {varied : Store} {v q : Machine P} {current : Strand P}
    {rest : List (Frame P)}
    (g : ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest) :
    ∀ i (e : Event) (a : Access) (o : ObjId), b.start.trace.size ≤ i →
      v.trace[i]? = some e → e.kind = .access a → v.objectReleaseAt i = false → a.writes = true →
      (a.place.root = .frozen o ∨ a.place.root = .word o) → z <+: o.1 := by
  intro i e a o le seen kind ordinary writes root
  obtain ⟨key, _, _, starts⟩ := childBirth g
  obtain ⟨u₀, path, _, trace, _, objects, _⟩ :=
    paired g.facts g.ready.wait.launch starts g.input.legal g.input.isolated
  have seen₀ : u₀.trace[i]? = some e := by
    rw [trace]
    exact seen
  have ordinary₀ : u₀.objectReleaseAt i = false := by
    rw [releaseAt_congr trace objects i]
    exact ordinary
  have empty : ∀ t, b.start.strand? z = some t → t.pending = [] := by
    obtain ⟨_, s, reached, step, _, absent, mem, taken⟩ := startOf g.ready.wait.launch starts
    obtain ⟨t', found', idle⟩ := Birth.bornIdle (src := .strand s) reached step mem absent taken
    intro t found
    rw [found'] at found
    cases found
    exact idle
  rcases ChildEvents.childObjectEvents g.facts g.ready.wait.launch starts g.ready.live empty path
      i e a o le seen₀ kind ordinary₀ root with h | ⟨hr, _⟩
  · exact h
  · simp [Access.writes, hr] at writes

end ChildWrites
end Kernel
