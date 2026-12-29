import Whitefoot.SafetyProof.SourceBirth
import Fixtures.MemberEntry

namespace Probe.MemberEntryCase
open Kernel Probe.Concurrency Probe.JoinHandleProof

/-- Include events inherited from the starter, even for the second sibling. -/
theorem outerHistory (i : Bool) :
    ∀ (j : Nat) (e : Event) (a : Access), (born i).trace[j]? = some e → b <+: e.origin → e.kind = .access a → False :=
  MemberEntry.birthHistory (birth i)

theorem innerHistory :
    ∀ (j : Nat) (e : Event) (a : Access), innerBirth.trace[j]? = some e → child <+: e.origin → e.kind = .access a → False :=
  MemberEntry.birthHistory childBirth

theorem batchOrder :
    (born true).joinsLater [0] = true ∧ (born true).joinsLater b = true ∧
    innerBirth.joinsLater child = true ∧ innerBirth.joinsLater [1, 1] = true ∧
    innerBirth.joinsLater [1, 2] = false ∧ 0 < (born true).trace.size ∧
    innerBirth.store.get? (v (child, 0) "r") ≠ some (.ref w) := by
  decide +kernel

/-- A second occurrence matters even when the set of object ids is unchanged. -/
theorem duplicateCount :
    handlesHeld (mach innerS) ([], 0) = 2 ∧
    handlesHeld (mach innerS) ([], 0) ≠ 1 := by
  decide +kernel

/-- Even an in-order outer frame may start a taken group. Its origin is
[0] while the strand that waits is still the entry strand. -/
def mixed : Env := { overlap := fun o _ => !o.isEmpty }
def mixedStep := go nestedAccumulation mixed []
def mixedOuter := mixedStep (mixedStep (Machine.start nestedAccumulation))
def mixedInner := mixedStep mixedOuter

theorem differentOrigin :
    MemberStart nestedAccumulation mixed mixedInner [0, 1] ⟨[0], 0, 1, true⟩ mixedInner ∧
    (mixedInner.strand? [0, 1]).map Strand.starter = some [] ∧
    mixedInner.store.get? (copyPlace ([0, 1], 0) 0) = some (.owned (u8 0)) ∧
    mixedInner.joinsLater [0, 0] = true ∧ mixedInner.joinsLater [0, 1] = true := by
  refine ⟨⟨mixedOuter, [], ?_, go_ok (by decide +kernel), .refl _, by decide +kernel,
    by decide +kernel, rfl⟩, by decide +kernel⟩
  exact .step _ (mixedStep (Machine.start nestedAccumulation)) _ (.strand [])
    (rootStep (by decide +kernel)) (.step _ mixedOuter _ (.strand []) (rootStep (by decide +kernel)) (.refl _))

theorem mixedHistory :
    ∀ (i : Nat) (e : Event) (a : Access), mixedInner.trace[i]? = some e → [0, 1] <+: e.origin →
      e.kind = .access a → False :=
  MemberEntry.birthHistory differentOrigin.1

def accumulated := go nestedAccumulation takeAll []
def outerCopies := accumulated (accumulated (Machine.start nestedAccumulation))
def innerCopies := go nestedAccumulation takeAll [0] outerCopies

theorem redirectOrder :
    stepBy nestedAccumulation takeAll outerCopies [0] = some innerCopies ∧
    (innerCopies.strand? [0, 1]).map (fun t => t.redirect.map Prod.snd) =
      some [copyPlace ([0, 1], 0) 0, copyPlace ([0], 0) 0] ∧
    (innerCopies.strand? [0, 1]).map (fun t => t.redirect.map Prod.snd) ≠
      some [copyPlace ([0], 0) 0, copyPlace ([0, 1], 0) 0] :=
  ⟨go_ok (by decide +kernel), by decide +kernel⟩

/-- This batch leaves the two handles in the starter. The launch itself
binds only integers, with a repeated name to exercise the binding fold. -/
def entries : Launch.Entries Pt :=
  [((1, 0), [("i", .owned (u8 1)), ("i", .owned (u8 2))]), ((1, 0), [])]
def withHandles : Script := ⟨[
  [fun a => .finish (.create .frozen Owned.handles (u8 3) (v a "h") (0, 1)),
   fun a => .read (v a "h") (handleOf fun o => .finish (.share o (v a "b") (0, 2))),
   fun _ => .finish (.overlap entries [] (0, 3))],
  [fun _ => .finish (.ret [])]]⟩
def advance := go withHandles takeAll []
def incoming := advance (advance (Machine.start withHandles))
def outgoing := advance incoming

theorem storedTwice :
    StoredHandlesLive outgoing ∧ HandlesCountedIn outgoing ∧
    handlesHeld outgoing ([], 0) = 2 ∧
    outgoing.store.get? (v ([0], 0) "i") = some (.owned (u8 2)) := by
  have reach : Reaches withHandles takeAll (Machine.start withHandles) incoming :=
    .step _ (advance (Machine.start withHandles)) _ (.strand []) (rootStep (by decide +kernel))
      (.step _ incoming _ (.strand []) (rootStep (by decide +kernel)) (.refl _))
  have prior : MemberEntry.Prior incoming := by
    refine ⟨?_, storedHandlesLive_of_storedHandlesLiveB (by decide +kernel),
      handlesCounted_of_handlesCountedAt (by decide +kernel)⟩
    intro r h get
    have own : incoming.store.roots.all (fun x => x.2.targets.isNone) = true := by decide +kernel
    have no : h.targets.isNone = true :=
      List.all_eq_true.mp own (r,h) (StrandLocal.mem_of_root? get)
    cases h with
    | owned v => exact owned_plain v
    | _ => cases no
  have birth : MemberStart withHandles takeAll outgoing [0] ⟨[],0,0,true⟩ outgoing :=
    ⟨incoming, [], reach, go_ok (by decide +kernel), .refl _, by decide +kernel, by decide +kernel, rfl⟩
  have h := MemberEntry.batchOfRow (b := outgoing) (st := { id := [], frames := [
      { point := (0, 2), act := ([], 0), origin := [] }], steps := 2 })
    (g := { point := (0, 2), act := ([], 0), origin := [] }) (fs := []) (es := entries)
    (cs := []) (q := (0, 3)) reach ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    (go_ok (by decide +kernel)) prior (fun _ h => nomatch h) (by
      intro e he x hx
      simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> exact ⟨by decide +kernel, owned_plain _, rfl⟩
      · cases hx)
  have res := MemberEntry.transferBatch reach (s := []) (go_ok (by decide +kernel) :
    stepBy withHandles takeAll incoming [] = some outgoing) (by decide +kernel)
    (MemberEntry.entry birth) h
  exact ⟨res.1, res.2.1, (h.held _).trans (by decide +kernel), by decide +kernel⟩

#check MemberEntry.sourceBirth

end Probe.MemberEntryCase
