import Whitefoot.OwnProofs.WholeRuns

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
the test and prefix origins where no row leaves a scope.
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

/-- `look` gives the node a point stands for as `nodeAt?` does, from which a
walk of many machines can read the analysis's states as a literal. -/
def rowCounted (R : Realized C P Ty) (m : Machine P) (st : Strand P) (f : Frame P)
    (walks : P → Bool := fun _ => false)
    (look : Nat → Nat → Option (Ctx Ty × AState Ty × Node Ty) := nodeAt? R.tc R.prog R.pr) : Bool :=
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
      match look fn j with
      | none => true
      | some (c, a, node) =>
        handleTypesKeptFrom (keyWidths (R.val m f)) c R.prog (rowStoreBefore R.code m st f) (RowEvent.accesses evs)
            ctl 0 0 a node.evs &&
          tempsFit R.tc c.body store f.act (nodeReleases c a node.evs).1

variable {R : Realized C P Ty} {m : Machine P}

omit [DecidableEq Ty] in
theorem prefixOrigins_of_no_handles (none_ : ∀ t, R.tc.frozenType t = none) :
    PrefixHandleOriginsOn R m (·.frames) (RunningFrame R.code R.env m) := by
  intro s st f run n u cut q o t head
  have absent : ∀ a : Option Ty, a.bind R.tc.frozenType = none := by
    intro a
    cases a <;> simp [none_]
  unfold RowEdit.handleHead at head
  rw [absent] at head
  split at head <;> contradiction

/-- The private return must transfer the same handles even when there
is no source node. A missing handle contradicts the row premise alone. -/
example {s : StrandId} {st : Strand P} {f : Frame P} {out : Store} {events : List RowEvent}
    {values : List Owned} {o : ObjId} (run : R.run.Running m s st f)
    (ran : R.result m st f = .ok out events (.ret values))
    (lost : o ∈ storeHandles m.store) (gone : o ∉ storeHandles out)
    (missing : o ∉ (Control.ret values : Control P).carriedHandles) :
    ¬ R.run.RowsKeepHandlesAt m := by
  intro keeps
  have perm := (keeps s st f out events (.ret values) run ran).1
  exact missing ((List.mem_append.mp (perm.mem_iff.mpr lost)).resolve_left gone)

theorem evidence_of_exits {walks : P → Bool} {look : Nat → Nat → Option (Ctx Ty × AState Ty × Node Ty)}
    (looks : look = nodeAt? R.tc R.prog R.pr) (reached : R.run.Reached m) (agreed : R.run.AgreedRun m)
    (origins : PrefixHandleOriginsOn R m (·.frames) (RunningFrame R.code R.env m))
    (same : ∀ (st : Strand P) (f : Frame P) (store : Store) (evs : List RowEvent) (ctl : Control P)
      (rel : List (Place × (Owned → List ObjId))), walks f.point = true → R.result m st f = .ok store evs ctl →
      ctl.exitReleases = some rel → ∀ (fn j : Nat) (b : Body Ty) (node : Node Ty) (a : AState Ty),
      R.nodeOf f.point = some (fn, j) → R.prog[fn]? = some b → b.nodes[j]? = some node → R.stateAt fn j = some a →
      ∀ (k : Nat) (q : Place) (w : Owned → List ObjId), rel[k]? = some (q, w) →
        ∃ l t, (nodeReleases (ctxAt R.tc (R.pr fn) b j) a node.evs).1[k]? = some (l, t) ∧ w = releaseWalk R.tc t)
    (all : ∀ s st f, RunningFrame R.code R.env m s st f → rowCounted R m st f walks look = true) :
    CountSteps.SourceEvidence R.run m ∧ R.run.RowsKeepHandleTypesAt m := by
  subst looks
  have all : ∀ s st f, R.run.Running m s st f → rowCounted R m st f walks = true :=
    fun s st f run => all s st f (Realized.run_running.mp run)
  refine ⟨⟨reached, agreed, ?_, ?_, ?_, ?_⟩, ?_, fun s st f run => origins s st f (Realized.run_running.mp run)⟩
  · intro s st f store evs ctl run ok
    change R.result m st f = .ok store evs ctl at ok
    have kept := all s st f run
    simp only [rowCounted, ok, Bool.and_eq_true, decide_eq_true_eq] at kept
    refine ⟨kept.1.1.1.1, fun fn j point b node a body at_ state x t mem none_ v got => ?_⟩
    change R.nodeOf f.point = some (fn, j) at point
    simp only [point] at kept
    change R.prog[fn]? = some b at body
    change R.stateAt fn j = some a at state
    have found : nodeAt? R.tc R.prog R.pr fn j = some (ctxAt R.tc (R.pr fn) b j, a, node) := by
      simp [nodeAt?, body, Realized.ins_of_stateAt body state, at_, ctxAt]
    have both := kept.2
    rw [found] at both
    exact tempsFit_at (Bool.and_eq_true_iff.mp both).2 mem none_ got
  · intro s st f fn j b node a store evs ctl rel run point body at_ state ok exits k q w found
    change R.result m st f = .ok store evs ctl at ok
    have kept := all s st f run
    simp only [rowCounted, ok, Bool.and_eq_true] at kept
    have ends := kept.1.1.1.2
    rw [exits] at ends
    have ends := Bool.and_eq_true_iff.mp ends
    exact ⟨same st f store evs ctl rel ends.1 ok exits fn j b node a point body at_ state k q w found,
      fun _ got => exitWalksEnd_at ends.2 found got⟩
  · intro s st f store evs ctl run ok
    change R.result m st f = .ok store evs ctl at ok
    have kept := all s st f run
    simp only [rowCounted, ok, Bool.and_eq_true] at kept
    exact List.isEmpty_iff.mp kept.1.1.2
  · intro s st f store evs ctl run ok
    change R.result m st f = .ok store evs ctl at ok
    have kept := all s st f run
    simp only [rowCounted, ok, Bool.and_eq_true] at kept
    cases ctl with
    | start => exact (Bool.false_ne_true kept.1.2).elim
    | _ => trivial
  · intro s st f fn j c a node store evs ctl run point at_ ok
    change R.nodeOf f.point = some (fn, j) at point
    change nodeAt? R.tc R.prog R.pr fn j = some (c, a, node) at at_
    change R.result m st f = .ok store evs ctl at ok
    have kept := all s st f run
    simp only [rowCounted, ok, point, Bool.and_eq_true] at kept
    have both := kept.2
    rw [at_] at both
    exact (Bool.and_eq_true_iff.mp both).1

theorem evidence_of_rows (reached : R.run.Reached m) (agreed : R.run.AgreedRun m)
    (origins : PrefixHandleOriginsOn R m (·.frames) (RunningFrame R.code R.env m))
    (all : ∀ s st f, RunningFrame R.code R.env m s st f → rowCounted R m st f = true) :
    CountSteps.SourceEvidence R.run m ∧ R.run.RowsKeepHandleTypesAt m :=
  evidence_of_exits (walks := fun _ => false) rfl reached agreed origins
    (fun _ _ _ _ _ _ no => (Bool.false_ne_true no).elim) all

/-- A mismatched walk fails at the creation row even without a later
machine or any source node at that point. -/
example {s : StrandId} {st : Strand P} {f : Frame P} {out : Store} {events : List RowEvent}
    {kind : ObjKind} {walk : Owned → List ObjId} {v : Owned} {dest : Place} {next : P} {ty : Ty}
    (law : LawfulCells R.tc) (running : R.run.Running m s st f)
    (ran : R.result m st f = .ok out events (.create kind walk v dest next))
    (mapped : R.nodeOf.creationType R.prog f.point kind = some ty)
    (fit : fitsTy R.tc ty v = true) (bad : ¬ (walk v).Perm v.handles) :
    ¬ R.run.creationsWalkAt m := by
  intro walks
  exact bad (CountRows.creation_visits_of_fit law walks running ran mapped fit).1

#print axioms Kernel.CountRows.creation_visits_of_fit
#print axioms Kernel.CountControls.creation_moves
#print axioms Kernel.CountRows.binding_moves

end OwnFixture
