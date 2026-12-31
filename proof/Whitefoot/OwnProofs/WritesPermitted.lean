module

public import Whitefoot.OwnProofs.EventCut
public import Whitefoot.OwnProofs.FrozenSteps
public import Whitefoot.OwnProofs.PartBoundaries
public import Whitefoot.OwnProofs.Receivers
public import Whitefoot.OwnProofs.ReturnStep
public import Whitefoot.OwnProofs.RunStops
public import Whitefoot.OwnProofs.WrittenUnfrozen

/-!
# An entry that permits its row's writes permits each write attempted

`WritesPermitted` says of the writes a run attempts, defined or not, that none
is at a constant or in a frozen value. Here it follows from an entry whose
arguments permit every place its row covers (`EntryArguments`): each attempted
write lies under a `writes` entry of the running row, in a binding of the
activation, or in the state of its open statement (`WriteSource.location_source`),
and no entry of a frame selects an immutable root (`RowContext.entry_ordinary`).
The destinations a return writes were written by the control of the row that
called the frame.

The statements that take the permission import this file, so it uses none of
them.
-/

@[expose] public section


namespace Kernel
namespace EventCut

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {d : RowPart C P Ty}
variable {row₁ : Row P} {s₁ : Store} {acc₁ : List RowEvent} {pre : List (Ev Ty)}

/-- No `writes` entry of the row selects a place of a constant. -/
theorem not_constant (d : RowPart C P Ty) {z : Place} (write : z ∈ writeEntryPlaces d.m.store d.b d.f.act) (c : String) :
    z.root ≠ .constant c := by
  obtain ⟨callers, stack⟩ := d.running.2.2.2.2.2
  have below := d.reached.stack d.running.2.1 d.running.2.2.1
  rw [stack] at below
  exact writesNotConstant callers [] d.f _ (OpenStates.running_agrees d.history d.running stack).2 below
    d.fn d.j d.b d.point d.body z write c

/-- A place the row could write is in no frozen value [SHARE-1]. -/
theorem stores_unfrozen {path₁ : RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row₁ s₁ acc₁}
    (S : CutRow.Standing (d.cut path₁) pre) {l : Loc Ty} (under : underRow d.R.tc (d.R.pr d.fn d.j) d.b.row true l = true) {W : Place}
    (stored : l.stored d.R.tc (d.R.val d.m d.f) (formationStore d.m.store d.store d.f.act l.known.root) d.f.act W =
      true) : W.root.isFrozen = false := by
  rcases WriteSource.location_source S.row.toRowRun (st := formationStore d.m.store d.store d.f.act l.known.root)
    under stored (fun name eq => by rw [eq]; exact RowOperands.rootSel_formationStore _ _ _ _) with
    ⟨e, mem, writes, z, hz, cover⟩ | ⟨y, _, root⟩ | ⟨y, o, _, root, _⟩
  · rw [ov_frozen_covers cover]
    exact S.row.entry_unfrozen mem writes hz
  · rw [root]
    rfl
  · rw [root]
    rfl

/-- Nor is it at a constant. -/
theorem stores_ordinary {path₁ : RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row₁ s₁ acc₁}
    (S : CutRow.Standing (d.cut path₁) pre) {l : Loc Ty} (under : underRow d.R.tc (d.R.pr d.fn d.j) d.b.row true l = true) {W : Place}
    (stored : l.stored d.R.tc (d.R.val d.m d.f) (formationStore d.m.store d.store d.f.act l.known.root) d.f.act W =
      true) : W.root.immutableB = false := by
  rcases WriteSource.location_source S.row.toRowRun (st := formationStore d.m.store d.store d.f.act l.known.root)
    under stored (fun name eq => by rw [eq]; exact RowOperands.rootSel_formationStore _ _ _ _) with
    ⟨e, mem, writes, z, hz, cover⟩ | ⟨y, _, root⟩ | ⟨y, o, _, root, _⟩
  · rw [immutable_covers cover]
    exact S.row.entry_ordinary mem writes hz
  · rw [root]
    rfl
  · rw [root]
    rfl

end EventCut

open EventCut in
/-- A write or a consumption a row attempts at any cut, whether or not it is
defined, is at no constant and in no frozen value. -/
theorem RowPart.attempt_ordinary {C P Ty : Type} [Code C P] [DecidableEq Ty] (d : RowPart C P Ty) {a : Access}
    {value : Option Held} (starts : d.row.attempt d.st.reach = .access a value) (nonread : a.kind ≠ .read) :
    a.place.root.immutableB = false := by
  obtain ⟨sa, _, index, matched, _⟩ := d.next starts
  have nonread' : sa.kind ≠ .read := by
    rw [← (matched_kind matched).1]
    exact nonread
  by_cases word : sa.isWord = true
  · obtain ⟨o, place⟩ := Access.word_of (matched_word matched word).2.1
    rw [place]
    rfl
  obtain ⟨l, hl, stored⟩ := match_stored matched (Bool.eq_false_iff.mpr word) nonread
  have under := List.all_eq_true.mp (List.all_eq_true.mp
    (nodeAccessesUnderRow d.nodeAtRow d.reached.1.2.2.2.2.2.1) sa (List.mem_of_getElem? index)) l hl
  rw [show (sa.kind != .read) = true by simpa using nonread'] at under
  cases evs : d.node.evs with
  | nil =>
    rw [evs] at index
    simp [nodeAccesses, nodeAccessesFrom] at index
  | cons e post =>
    obtain ⟨S⟩ := CutRow.standing_at (d := d.cut .entry) (pre := []) (post := post) (e := e) evs
      ⟨List.nil_prefix, rfl⟩
    exact stores_ordinary S under stored

namespace SeqRun

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m : Machine P} {s : StrandId}
  {st : Strand P} {f : Frame P}

/-- The places the control of a completed row leaves to be written. -/
private theorem pending_ordinary {store : Store} {evs : List RowEvent} {ctl : Control P} (reach : R.Reached m)
    (running : R.Running m s st f) (res : R.result m st f = .ok store evs ctl) :
    ∀ q ∈ ctl.pendingDest, q.root.immutableB = false := by
  obtain ⟨callers, stack⟩ := running.2.2.2.2.2
  obtain ⟨fn, j, b, node, a, out, at'⟩ := SharesKept.at_of reach running res
  let d : RowDone C P Ty :=
    SharesKept.contextOf reach (allAgree_of_agreeing returnAgrees R m reach) running stack res at'
  exact fun q mem => d.pendingOrdinary (show q ∈ d.ctl.pendingDest from mem)

/-- The destinations of a running frame are those its caller's row saved. -/
private theorem dests_ordinary (reach : R.Reached m) (running : R.Running m s st f) :
    ∀ q ∈ f.dests, q.root.immutableB = false := by
  obtain ⟨callers, stack⟩ := running.2.2.2.2.2
  have below := reach.stack running.2.1 running.2.2.1
  rw [stack, StackBelow] at below
  obtain ⟨_, _, saved, _⟩ := below
  cases callers with
  | nil =>
    intro q mem
    rw [saved.1] at mem
    cases mem
  | cons g rest =>
    obtain ⟨_, _, _, _, _, _, _, _, before, ran, _, res, _⟩ := saved
    exact pending_ordinary before ran res

/-- The proof from an entry whose arguments permit each write of its row. -/
theorem writesPermittedAt (reach : R.Reached m) (attempt : R.RowsAttemptTheirNode) : R.WritesPermittedAt m := by
  have run := allAgree_of_agreeing returnAgrees R m reach
  have straight : ∀ {s : StrandId} {st : Strand P}, m.strand? s = some st → ∀ p, st.reached p = p := by
    intro s st found p
    have red : st.redirect = [] :=
      ((reached_strands reach.1 reach.2.2.1).2.2 st (List.mem_of_find?_eq_some found)).redirect
    have none_ : st.reach.redirect = [] := by
      unfold Strand.reach
      split <;> exact red
    simp [Strand.reached, none_, Place.redirectBy]
  refine ⟨fun s st f running => ⟨?_, ?_, ?_⟩, ?_⟩
  · intro next u acc a value path starts nonread
    obtain ⟨fn, j, b, node, input, point, body, atNode, state⟩ := RowPart.node_of reach running
    exact (RowPart.ofPrefix reach attempt running point body atNode state path).attempt_ordinary starts nonread
  · intro u evs ctl res p mem
    rw [straight running.2.2.1]
    obtain ⟨callers, stack⟩ := running.2.2.2.2.2
    cases ctl with
    | create | share | input => exact pending_ordinary reach running res p mem
    | close handle dest next =>
      obtain ⟨x, _, _, _, eq, _⟩ := Receivers.close_ready reach run running stack res
      rw [List.mem_singleton.mp mem, eq]
      rfl
    | host => exact FrozenSteps.call_ordinary reach run running stack res p mem
    | _ => cases mem
  · intro u evs vs _ p mem
    rw [straight running.2.2.1]
    exact dests_ordinary reach running p mem
  · intro _ s st k dest writes next produced found mode p mem
    rw [straight found]
    exact FrozenSteps.waiting_ordinary reach run (List.mem_of_find?_eq_some found) mode p mem

end SeqRun
end Kernel
