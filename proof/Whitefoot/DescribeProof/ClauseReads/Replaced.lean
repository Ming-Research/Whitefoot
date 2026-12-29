import Whitefoot.DescribeProof.ClauseReads.Begins
import Whitefoot.DescribeProof.EntryArrivals
import Whitefoot.OwnProofs.StartBegun
import Whitefoot.OwnProofs.TailSteps

/-!
# The first running frame after a self transfer

The replacing activation has a write selection of its own, read from its
entry copies. Cleanup may separate that reading from the row that checked
the arguments. The caller's original write boundary continues to be tracked
separately by `Ongoing.At.along`.
-/

namespace Kernel.CallWrites

variable {C P Ty : Type} [Code C P] {R : Realized C P Ty}

/-- Track the activation starting at readiness, with the actual waiting
frames and held objects. -/
def replacing (R : Realized C P Ty) (m : Machine P) (s : StrandId) (st : Strand P) (g : Frame P)
    (below : List (Frame P)) (fn : Nat) (b : Body Ty) (pos : 0 < g.act.2) : Ongoing R where
  call := ⟨s, below.length, g.act, fn, .inl pos⟩
  body := b
  chosen := fun c => c ∈ writeEntryPlaces m.store b g.act
  held := st.holding
  below := below

variable [DecidableEq Ty]

theorem replacing_at {m : Machine P} {s : StrandId} {st : Strand P} {g : Frame P}
    {below : List (Frame P)} {fn : Nat} {b : Body Ty} (pos : 0 < g.act.2)
    (reach : R.Reached m) (run : RunningFrame R.code R.env m s st g)
    (stack : st.frames = g :: below) (point : R.nodeOf g.point = some (fn, 0))
    (body : R.prog[fn]? = some b) :
    (replacing R m s st g below fn b pos).At m := by
  have found := run.2.2.1
  have mem := List.mem_of_find?_eq_some found
  refine ⟨body, ⟨within_writes, ⟨st, found, [], g, below, stack, rfl, fun _ h => by cases h,
    ?_, rfl, 0, point⟩, ?_⟩, rfl, Ongoing.drops_empty found run.2.2.2.1,
    st, [], g, found, stack, rfl, fun _ h => by cases h, fun _ => rfl, ?_⟩
  · intro f hf eq
    have order := StackOrder.activationOrder reach mem
    rw [stack] at order
    have lt := ((List.pairwise_cons.mp order).1 f hf).2
    change f.act = g.act at eq
    rw [eq] at lt
    exact Nat.lt_irrefl _ lt
  · intro y hy ne f hf eq
    have id := ExitHistory.frame_ids reach run.2.1 hy f hf
    change f.act = g.act at eq
    rw [eq, ExitHistory.frame_ids reach run.2.1 mem g (by rw [stack]; simp), ExitOthers.strand_id found] at id
    exact ne id.symm
  · intro k d ws p v mode
    rw [run.2.2.2.2.1] at mode
    cases mode

end Kernel.CallWrites

namespace Kernel.ClauseReads

open DescribeProof CallWrites

/-- A self-tail row supplies the same argument and row checks used for
a physical return. The reference roots used for the write selection come
from the first ready machine, after all pending work. -/
theorem replacement_checked {C Ty : Type} [Code C SourcePt] [DecidableEq Ty] {A : Realized C SourcePt Ty}
    {made m : Machine SourcePt} {s : StrandId} {st y : Strand SourcePt} {f g : Frame SourcePt}
    {callers below : List (Frame SourcePt)} {store : Store} {events : List RowEvent}
    {args : List (String × Held)} {rel : List (Place × (Owned → List ObjId))}
    (before : A.Reached made) (history : A.AgreedRun made)
    (row : RanRow A.code made s st f callers store events (.tail g.point args rel))
    (after : A.Reached m) (running : RunningFrame A.code A.env m s y g)
    (stack : y.frames = g :: below) (pos : 0 < g.act.2)
    (received : EntryRows.Received m store g.act args) :
    ∃ fn b, A.prog[fn]? = some b ∧ A.nodeOf g.point = some (fn, 0) ∧
      ReadyArgs (replacing A m s y g below fn b pos) m store args ∧
      Checked (replacing A m s y g below fn b pos) store args (A.rootTy st.frames store) := by
  obtain ⟨live, z, found, _, pending, mode, _⟩ := row.ready
  obtain rfl := Option.some.inj (row.found.symm.trans found)
  have run : RunningFrame A.code A.env made s st f :=
    ⟨before.2.2.1, live, row.found, pending, mode, callers, row.frames⟩
  have ran : A.result made st f = .ok store events (.tail g.point args rel) := row.ran
  obtain ⟨fn, j, b, node, a, left, at'⟩ := SharesKept.at_of before run ran
  let d := SharesKept.contextOf before history run row.frames ran at'
  have ctl : d.ctl = .tail g.point args rel := rfl
  have enter : A.nodeOf g.point = some (fn, 0) := TailSteps.enters (d := d) ctl
  have under := replacing_at pos after running stack enter at'.body
  have ready := received.readyArgs under rfl after running rfl
  have free : ∀ x v, (Root.binding g.act x, v) ∉ store.roots := by
    intro x v old
    have none := received.bindings.fresh x
    unfold Store.root? at none
    have no := List.find?_eq_none.mp (Option.map_eq_none_iff.mp none) _ old
    simp at no
  have bind := TailSteps.entry_bindings (d := d) ctl free
  refine ⟨fn, b, at'.body, enter, ready, bind, d.tailRanges ctl,
    TailSteps.rows_apart (d := d) ctl bind, (d.tailValues rowBoundarySelected ctl).1, ?_⟩
  intro c chosen
  change c ∈ writeEntryPlaces m.store b g.act at chosen
  unfold writeEntryPlaces at chosen
  obtain ⟨e, inRow, hc⟩ := List.mem_flatMap.mp chosen
  split at hc
  · rename_i cat
    obtain ⟨T, param⟩ := rowParameter (reached_rows before) (List.mem_of_getElem? at'.body) inRow
    obtain ⟨u, _, copy, _⟩ := entry_pair bind.names bind.copies param
    rw [received.bindings.placed _ _ copy] at hc
    exact ⟨e, inRow, beq_iff_eq.mp cat, u, copy, hc⟩
  · cases hc

/-- Identify the actual handoff and the first ready history on the same
execution. The argument typing is still relative to the transferring row. -/
theorem clearing_checked {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed} {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} {y : Strand SourcePt} {g : Frame SourcePt}
    (h : RunsAt w permits src env start received m)
    (ex : Execution (R.started src start received) env (m :: prior))
    (path : Clearing (R.started src start received) env g m prior y) (ready : Ready m y.id g) :
    let A := w.realized src env start received
    Begins (m :: prior) y.id g.act m prior ∧
    ∃ made earlier st f callers store events args rel below fn b pos,
      (made :: earlier) <:+ prior ∧
      RanRow A.code made y.id st f callers store events (.tail g.point args rel) ∧
      g.dests = f.dests ∧ y.frames = g :: below ∧
      A.prog[fn]? = some b ∧ A.nodeOf g.point = some (fn, 0) ∧
      ReadyArgs (replacing A m y.id y g below fn b pos) m store args ∧
      Checked (replacing A m y.id y g below fn b pos) store args (A.rootTy st.frames store) := by
  let A := w.realized src env start received
  refine ⟨begins_after_clearing path ex (List.suffix_refl _) ready, ?_⟩
  have pos : 0 < g.act.2 := by
    obtain ⟨made, _, _, _, _, _, _, before, _, replaced, _⟩ :=
      EntryRecords.clearing_installation path h.toLandsAt ex
    have inv := FrameStep.inv_reaches (h.toLandsAt.earlier ex before).reaches (FrameStep.inv_start A.code)
    cases replaced with
    | tail row _ _ => exact inv.first _
  obtain ⟨made, earlier, _, st, f, callers, store, events, args, rel, _, before, row, dests, _, _, bound⟩ :=
    EntryRows.clearing_received path h.toLandsAt ex ready.1
  obtain ⟨mem, below, frames⟩ := EntryRecords.clearing_top path
  have here := strand?_of_nodup (strandIds_nodup (newest_reached ex)) mem
  obtain ⟨live, z, found, _, pending, mode, _⟩ := ready
  obtain rfl := Option.some.inj (here.symm.trans found)
  have running : RunningFrame A.code A.env m y.id y g := ⟨h.reaches, live, here, pending, mode, below, frames⟩
  have runs := h.toLandsAt.earlier ex before
  obtain ⟨fn, b, body, point, begun, checked⟩ :=
    replacement_checked (A := A) runs.source runs.owned.2 row h.source running frames pos bound
  exact ⟨made, earlier, st, f, callers, store, events, args, rel, below, fn, b, pos,
    before, row, dests, frames, body, point, begun, checked⟩

end Kernel.ClauseReads
