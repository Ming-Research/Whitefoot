module

public import Whitefoot.ConcurrencyProof.ChildObjectEvents
public import Whitefoot.ConcurrencyProof.ReplaySides
public import Whitefoot.ConcurrencyProof.MemberObjectPlaces
public import Whitefoot.ConcurrencyProof.MemberBirths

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

The rest of the file is what `JoinChildWalk.lean` (#1644) needs beside the
lemmas of `ChildEventsFine.lean` and `ChildQueue.lean`: the accesses a row's
event makes, and how an event and a strand's origin are found again after a
step.
-/

@[expose] public section


namespace Kernel
namespace ChildWrites

open ReplaySides

variable {C P Q : Type} {z : StrandId}

/-! ## The accesses of a row -/

theorem writeHolding_sub {r : StrandReach} {o : ObjId} (h : o ∈ r.writeHolding) : o ∈ r.holding := by
  unfold StrandReach.writeHolding at h
  split at h
  · cases h
  · exact List.mem_of_mem_take h

theorem defined_admitted {a : Access} {s : Store} {hs : List ObjId} (h : a.defined s hs = true) :
    a.admitted hs = true := by
  simp only [Access.defined, Bool.and_eq_true] at h
  exact h.2

theorem accesses_single (a : Access) (v : Option Held) : RowEvent.accesses [.access a v] = [a] := by
  simp [RowEvent.accesses]

theorem accesses_ofWrite (a : Access) (p : Place) (v : Held) :
    RowEvent.accesses (RowEvent.ofWrite a p v) = [a] := by
  unfold RowEvent.ofWrite
  split <;> simp [RowEvent.accesses]

/-! ## Finding the child's strand and events again -/

/-- The last event strand `z` made is the end of life of `o`, made from the
origin `z` runs in now. -/
def LastEnd (x : Machine P) (z : StrandId) (o : ObjId) : Prop :=
  ChildEvents.lastOf x z =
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
  {T : CellDomain} {m : Machine P} {b : MemberSite P} {key : MemberKey}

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
