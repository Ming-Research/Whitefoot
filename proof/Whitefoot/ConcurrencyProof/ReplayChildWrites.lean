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
-/

namespace Kernel
namespace ChildWrites

open ReplaySides

variable {C P Q : Type} {z : StrandId}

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
