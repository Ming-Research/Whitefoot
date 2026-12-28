import Whitefoot.OwnProofs.Arrivals

/-!
# One test of what the count of handles reads of a row

A row that starts nothing owes the count little: it keeps the handles, gives
the host none, hands handles on at the types it found them at, and leaves in
each temporary its node releases a value of the release's type. Where it leaves
scopes, each release's walk ends the handles of the value it meets.
`rowCounted` tests this of one row. That a release's walk is its type's walk is
an equation between functions, which no test of a run decides, so it is taken
apart, for the points `walks` names. `evidence_of_exits` gives the evidence of
a source (`CountSteps.SourceEvidence`) from both, and `evidence_of_rows` from
the test alone where no row leaves a scope.
-/

namespace OwnFixture
open Kernel

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- Each walk of an exit ends the handles of the value it meets. -/
def exitWalksEnd (store : Store) (rel : List (Place × (Owned → List ObjId))) : Bool :=
  (List.range rel.length).all fun k =>
    match rel[k]? with
    | none => true
    | some (q, w) =>
      match (store.releasedBefore rel k).get? q with
      | some (.owned v) => decide ((w v).Perm v.handles)
      | _ => true

theorem exitWalksEnd_at {store : Store} {rel : List (Place × (Owned → List ObjId))}
    (ok : exitWalksEnd store rel = true) {k : Nat} {q : Place} {w : Owned → List ObjId} (found : rel[k]? = some (q, w)) {v : Owned}
    (got : (store.releasedBefore rel k).get? q = some (.owned v)) : (w v).Perm v.handles := by
  have h := List.all_eq_true.mp ok k (List.mem_range.mpr (List.getElem?_eq_some_iff.mp found).1)
  simp only [found, got] at h
  exact of_decide_eq_true h

/-- Each temporary among the releases holds a value of its release's type. -/
def tempsFit (tc : TypeCells Ty) (b : Body Ty) (store : Store) (act : ActId) (rels : List (Loc Ty × Ty)) : Bool :=
  rels.all fun e =>
    match e.1 with
    | .path ⟨.binding x, []⟩ =>
      (b.decl? x).isSome ||
        match store.root? (.binding act x) with
        | some (.owned v) => fitsTy tc e.2 v
        | _ => true
    | _ => true

omit [DecidableEq Ty] in
theorem tempsFit_at {tc : TypeCells Ty} {b : Body Ty} {store : Store} {act : ActId} {rels : List (Loc Ty × Ty)}
    (ok : tempsFit tc b store act rels = true) {x : String} {t : Ty} (mem : ((bindingLoc x : Loc Ty), t) ∈ rels)
    (none_ : b.decl? x = none) {v : Owned} (got : store.root? (.binding act x) = some (.owned v)) :
    fitsTy tc t v = true := by
  have h := List.all_eq_true.mp ok _ mem
  simp only [bindingLoc, none_, got, Option.isSome_none, Bool.false_or] at h
  exact h

def rowCounted (R : Realized C P Ty) (m : Machine P) (st : Strand P) (f : Frame P)
    (walks : P → Bool := fun _ => false) : Bool :=
  match R.result m st f with
  | .stuck _ => true
  | .ok store evs ctl =>
    decide ((storeHandles store ++ ctl.carriedHandles).Perm (storeHandles m.store)) &&
    (match ctl.exitReleases with
      | none => true
      | some rel => walks f.point && exitWalksEnd store rel) &&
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
        | some node, some a => tempsFit R.tc b store f.act (nodeReleases (ctxAt R.tc (R.pr fn) b j) a node.evs).1
        | _, _ => true

variable {R : Realized C P Ty} {m : Machine P}

theorem evidence_of_exits {walks : P → Bool} (reached : R.Reached m) (agreed : R.AgreedRun m)
    (same : ∀ (st : Strand P) (f : Frame P) (store : Store) (evs : List RowEvent) (ctl : Control P)
      (rel : List (Place × (Owned → List ObjId))), walks f.point = true → R.result m st f = .ok store evs ctl →
      ctl.exitReleases = some rel → ∀ (fn j : Nat) (b : Body Ty) (node : Node Ty) (a : AState Ty),
      R.nodeOf f.point = some (fn, j) → R.prog[fn]? = some b → b.nodes[j]? = some node → R.stateAt fn j = some a →
      ∀ (k : Nat) (q : Place) (w : Owned → List ObjId), rel[k]? = some (q, w) →
        ∃ l t, (nodeReleases (ctxAt R.tc (R.pr fn) b j) a node.evs).1[k]? = some (l, t) ∧ w = releaseWalk R.tc t)
    (all : ∀ s st f, RunningFrame R.code R.env m s st f → rowCounted R m st f walks = true) :
    CountSteps.SourceEvidence R m ∧ RowsKeepHandleTypesAt R m := by
  refine ⟨⟨reached, agreed, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro s st f fn j store evs ctl run point ok
    have kept := all s st f run
    simp only [rowCounted, ok, point, Bool.and_eq_true, decide_eq_true_eq] at kept
    refine ⟨kept.1.1.1.1, fun b node a body at_ state x t mem none_ v got => ?_⟩
    have fits := kept.2.2
    rw [body] at fits
    dsimp only at fits
    rw [at_, state] at fits
    exact tempsFit_at fits mem none_ got
  · intro s st f fn j b node a store evs ctl rel run point body at_ state ok exits k q w found
    have kept := all s st f run
    simp only [rowCounted, ok, Bool.and_eq_true] at kept
    have ends := kept.1.1.1.2
    rw [exits] at ends
    have ends := Bool.and_eq_true_iff.mp ends
    exact ⟨same st f store evs ctl rel ends.1 ok exits fn j b node a point body at_ state k q w found,
      fun _ got => exitWalksEnd_at ends.2 found got⟩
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

theorem evidence_of_rows (reached : R.Reached m) (agreed : R.AgreedRun m)
    (all : ∀ s st f, RunningFrame R.code R.env m s st f → rowCounted R m st f = true) :
    CountSteps.SourceEvidence R m ∧ RowsKeepHandleTypesAt R m :=
  evidence_of_exits (walks := fun _ => false) reached agreed
    (fun _ _ _ _ _ _ no => (Bool.false_ne_true no).elim) all

end OwnFixture
