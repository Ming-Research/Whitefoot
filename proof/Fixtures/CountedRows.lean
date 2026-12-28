import Whitefoot.OwnProofs.Arrivals

/-!
# One test of what the count of handles reads of a row

A row that exits no scope, starts nothing and releases nothing owes the count
little: it keeps the handles, gives the host none, and hands handles on at the
types it found them at. `rowCounted` tests this of one row, and
`evidence_of_rows` gives the evidence of a source (`CountSteps.SourceEvidence`)
from the test of each row that runs there.
-/

namespace OwnFixture
open Kernel

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

def rowCounted (R : Realized C P Ty) (m : Machine P) (st : Strand P) (f : Frame P) : Bool :=
  match R.result m st f with
  | .stuck _ => true
  | .ok store evs ctl =>
    decide ((storeHandles store ++ ctl.carriedHandles).Perm (storeHandles m.store)) &&
    ctl.exitReleases.isNone &&
    (ctl.hostHandles R.env f.origin (m.counts f.origin) store).isEmpty &&
    (match ctl with | .start .. => false | _ => true) &&
    match R.nodeOf f.point with
    | none => true
    | some (fn, j) =>
      (match nodeAt? R.tc R.prog R.pr fn j with
        | none => true
        | some (c, a, node) =>
          handleTypesKeptFrom (keyWidths (R.val m f)) c R.prog (rowStoreBefore R.code m st f) (RowEvent.accesses evs)
            ctl 0 0 a node.evs) &&
      match R.prog[fn]? with
      | none => true
      | some b =>
        match b.nodes[j]?, R.stateAt fn j with
        | some node, some a => (nodeReleases (ctxAt R.tc (R.pr fn) b j) a node.evs).1.isEmpty
        | _, _ => true

variable {R : Realized C P Ty} {m : Machine P}

theorem evidence_of_rows (reached : R.Reached m) (agreed : R.AgreedRun m)
    (all : ∀ s st f, RunningFrame R.code R.env m s st f → rowCounted R m st f = true) :
    CountSteps.SourceEvidence R m ∧ RowsKeepHandleTypesAt R m := by
  refine ⟨⟨reached, agreed, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro s st f fn j store evs ctl run point ok
    have kept := all s st f run
    simp only [rowCounted, ok, point, Bool.and_eq_true, decide_eq_true_eq] at kept
    refine ⟨kept.1.1.1.1, fun b node a body at_ state x t mem => ?_⟩
    have none_ := kept.2.2
    rw [body] at none_
    dsimp only at none_
    rw [at_, state] at none_
    rw [List.isEmpty_iff.mp none_] at mem
    cases mem
  · intro s st f fn j b node a store evs ctl rel run _ _ _ _ ok exits
    have kept := all s st f run
    simp only [rowCounted, ok, Bool.and_eq_true] at kept
    rw [exits] at kept
    exact (Bool.false_ne_true kept.1.1.1.2).elim
  · intro s st f store evs ctl run ok
    have kept := all s st f run
    simp only [rowCounted, ok, Bool.and_eq_true] at kept
    exact List.isEmpty_iff.mp kept.1.1.2
  · intro s st f store evs ctl run ok
    have kept := all s st f run
    simp only [rowCounted, ok, Bool.and_eq_true] at kept
    cases ctl with
    | start => exact (Bool.false_ne_true kept.1.2).elim
    | _ => trivial
  · intro s st f fn j c a node store evs ctl run point at_ ok
    have kept := all s st f run
    simp only [rowCounted, ok, point, Bool.and_eq_true] at kept
    have types := kept.2.1
    rw [at_] at types
    exact types

end OwnFixture
