module

public import Whitefoot.DescribeProof.Complete
public import Whitefoot.DescribeProof.Expressions.ReadsValid
public import Whitefoot.DescribeProof.Since
public import Whitefoot.OwnProofs.PartBoundaries
public import Whitefoot.OwnProofs.RowStops

/-!
# A read of a row at an arrival on its edge (part L8, #2033)

An act that reads a root asks that a reference its place holds is valid at the
arrival (`holderValid`). A row of an accepted program that reads a binding
or takes it finds an owned value there or a reference valid in the trace of its
records (`row_reads_valid`, from `EventCut.read_valid`). The arrival counts as valid
what that trace does (`ValidWith`), and holds a reference only where the row's
store does not hold an owned value (`KeepsComplete`), so the act's condition
holds where the row makes the act's read (`holder_valid`).
-/

@[expose] public section


namespace Kernel
namespace DescribeProof

open Others

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed} {w : Witness R} {permits : HostPermits}
  {m : Machine SourcePt} {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {row : Row SourcePt}
  {u : Store} {acc : List RowEvent} {value : Option Held}

/-- The frame a ready strand executes is one that part L4's statements speak
of. -/
theorem row_runs (h : RunsAt w permits src env start received m) (ready : Ready m s f)
    (found : m.strand? s = some strand) : (w.realized src env start received).run.Reached m ∧
      (w.realized src env start received).run.Running m s strand f := by
  obtain ⟨live, st, there, _, pending, mode, callers, frames⟩ := ready
  have same : strand = st := Option.some.inj (found.symm.trans there)
  subst same
  exact ⟨h.source, Realized.run_running.mpr ⟨h.reaches, live, found, pending, mode, callers, frames⟩⟩

/-- What a row does next is defined, wherever it came to stand. -/
theorem row_goes (h : RunsAt w permits src env start received m) (tries : AttemptsMatch w src env start received) (ready : Ready m s f)
    (found : m.strand? s = some strand)
    (path : RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store row u acc) :
    row.StartsDefined strand.reach u := by
  obtain ⟨good, run⟩ := row_runs h ready found
  obtain ⟨fn, j, b, node, input, point, body, atNode, state⟩ := RowPart.node_of good run
  exact RowStops.part_goes partBoundariesHold laterAccessesDefined
    (RowPart.ofPrefix good tries.attempts run point body atNode state path)
    tries.headers h.ownership.named h.ownership.states

/-- Where a row reads a place, the read finds a value, and the row goes on with
it. -/
theorem row_reads (h : RunsAt w permits src env start received m) (tries : AttemptsMatch w src env start received) (ready : Ready m s f)
    (found : m.strand? s = some strand) {p : Place} {k : Held → Row SourcePt}
    (path : RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store (.read p k) u acc) :
    ∃ held, u.get? (p.redirectBy strand.reach.redirect) = some held ∧
      RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store (k held) u
        (acc ++ [.access { kind := .read, place := p.redirectBy strand.reach.redirect } none]) := by
  obtain ⟨added, next, t, step⟩ : ∃ added next t, RowAdvance strand.reach (.read p k) u
      { kind := .read, place := p.redirectBy strand.reach.redirect } added next t :=
    row_goes h tries ready found path
  cases step with
  | read _ defined holds => exact ⟨_, holds, .step path (.read rfl defined holds)⟩

/-- Where a row takes a place, there is a value to take, and the row goes on with
it. -/
theorem row_consumes (h : RunsAt w permits src env start received m) (tries : AttemptsMatch w src env start received) (ready : Ready m s f)
    (found : m.strand? s = some strand) {p : Place} {k : Held → Row SourcePt} {mark : Bool}
    (path : RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store (.consume p k mark) u acc) :
    ∃ held t, u.get? (p.redirectBy strand.reach.redirect) = some held ∧
      u.put (p.redirectBy strand.reach.redirect) none = some t ∧
      RowAdvance strand.reach (.consume p k mark) u
        { kind := .consume, place := p.redirectBy strand.reach.redirect, updateTarget := mark }
        [.access { kind := .consume, place := p.redirectBy strand.reach.redirect, updateTarget := mark }
          (if mark then some held else none)] (k held) t := by
  obtain ⟨added, next, t, step⟩ : ∃ added next t, RowAdvance strand.reach (.consume p k mark) u
      { kind := .consume, place := p.redirectBy strand.reach.redirect, updateTarget := mark } added next t :=
    row_goes h tries ready found path
  cases step with
  | consume _ defined holds put => exact ⟨_, t, holds, put, .consume rfl defined holds put⟩

/-- Where a row reads or takes a binding of its activation next, the binding
holds an owned value, or a reference that is valid in the trace of the row's
records. -/
theorem row_reads_valid (h : RunsAt w permits src env start received m) (tries : AttemptsMatch w src env start received) (ready : Ready m s f)
    (found : m.strand? s = some strand)
    (path : RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store row u acc) {x : String}
    {kind : AccessKind} (unwritten : kind ≠ .write)
    (starts : row.attempt strand.reach = .access { kind, place := Place.binding f.readAct x } value)
    {held : Held} (holds : u.get? (Place.binding f.readAct x) = some held) :
    held.targets = none ∨
      Kernel.refValid (m.emit s (acc.map RowEvent.toEvKind)).trace (.binding f.readAct x) = true := by
  rw [read_ready h.toLandsAt ready] at starts holds ⊢
  obtain ⟨good, run⟩ := row_runs h ready found
  obtain ⟨fn, j, b, node, input, point, body, atNode, state⟩ := RowPart.node_of good run
  have valid := EventCut.read_valid
    (RowPart.ofPrefix good tries.attempts run point body atNode state path)
    tries.headers h.ownership.named h.ownership.states starts ⟨unwritten, rfl, holds⟩
  refine valid.imp_right fun now => ?_
  have record : m.record = true := ExitHistory.recording good
  have trace : (m.emit s (acc.map RowEvent.toEvKind)).trace =
      Creation.appendEvents m.trace s (m.originOf s) (acc.map RowEvent.toEvKind) := by
    unfold Machine.emit
    rw [ite_eq_left record]
    rfl
  rw [trace]
  exact now.1

/-- Such a reference also selects, in the row's store, what the binding is declared to
refer to. -/
theorem row_reads_typed (h : RunsAt w permits src env start received m) (tries : AttemptsMatch w src env start received) (ready : Ready m s f)
    (found : m.strand? s = some strand)
    (path : RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store row u acc) {x : String}
    {kind : AccessKind} (unwritten : kind ≠ .write)
    (starts : row.attempt strand.reach = .access { kind, place := Place.binding f.readAct x } value)
    {held : Held} (holds : u.get? (Place.binding f.readAct x) = some held) :
    held.targets = none ∨ ∃ fn j b t z, w.nodeOf f.point = some (fn, j) ∧ (R.bodies src)[fn]? = some b ∧
      b.decl? x = some (t, .ref) ∧ held.sel? = some z ∧
        RowEdit.selectionPlaced (R.cells src) u
          ((w.realized src env start received).run.rootTy strand.frames u) t z = true := by
  rw [read_ready h.toLandsAt ready] at starts holds
  obtain ⟨good, run⟩ := row_runs h ready found
  obtain ⟨fn, j, b, node, input, point, body, atNode, state⟩ := RowPart.node_of good run
  have valid := EventCut.read_valid
    (RowPart.ofPrefix good tries.attempts run point body atNode state path)
    tries.headers h.ownership.named h.ownership.states starts ⟨unwritten, rfl, holds⟩
  refine valid.imp_right fun now => ?_
  obtain ⟨_, held', t, z, root, decl, sel, placed⟩ := now
  have here : u.get? (Place.binding f.act x) = some held' := root
  obtain rfl := Option.some.inj (holds.symm.trans here)
  exact ⟨fn, j, b, t, z, point, body, decl, sel, placed⟩

/-- A read of an act at a root that is a binding of the activation finds no
reference the arrival counts as ended, where the row reads or takes the binding,
or a place below it, next. -/
theorem holder_valid (h : RunsAt w permits src env start received m) (tries : AttemptsMatch w src env start received) (ready : Ready m s f)
    (found : m.strand? s = some strand)
    (path : RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store row u acc)
    {st : State (R.setting src)} {a : ArrivalAt (R.setting src)} (keeps : KeepsComplete u a.store)
    (valid : ValidWith m s f.readAct acc st a) {root : String} (inside : ∃ ver, (root, ver) ∈ st.roots)
    (place : a.place root = some (Place.binding f.readAct root)) {below : Path}
    {kind : AccessKind} (unwritten : kind ≠ .write)
    (starts : row.attempt strand.reach = .access { kind, place := ⟨.binding f.readAct root, below⟩ } value)
    {held : Held} (holds : u.get? ⟨.binding f.readAct root, below⟩ = some held) : holderValid a root = true := by
  unfold holderValid
  rw [place, Option.all_some]
  cases now : a.store.get? (Place.binding f.readAct root) with
  | none => rfl
  | some other =>
    rw [Option.all_some, Bool.or_eq_true]
    have there : a.store.root? (.binding f.readAct root) = some other := now
    cases below with
    | nil =>
      have here : u.root? (.binding f.readAct root) = some held := holds
      rcases row_reads_valid h tries ready found path unwritten starts holds with none_ | now
      · exact .inl (by rw [keeps.kinds _ _ _ here there none_]; rfl)
      · obtain ⟨ver, mem⟩ := inside
        have kept := List.all_eq_true.mp valid (root, ver) mem
        rw [Bool.or_eq_true, Bool.not_eq_true'] at kept
        rcases kept with ended | kept
        · rw [now] at ended
          cases ended
        · exact .inr kept
    | cons i rest =>
      cases here : u.root? (.binding f.readAct root) with
      | none => simp [Store.get?, here] at holds
      | some whole =>
        cases whole with
        | owned v => exact .inl (by rw [keeps.kinds _ _ _ here there rfl]; rfl)
        | _ => simp [Store.get?, here] at holds

end DescribeProof
end Kernel
