module

public import Whitefoot.DescribeProof.Entries
public import Whitefoot.DescribeProof.JoinStarts
public import Whitefoot.DescribeProof.StartedInterval

/-!
# Arguments of the particular start named by a join

The join supplies a symbolic start. Recover the entry for that occurrence,
keeping both its arguments and the valuation that covers their evaluation.
-/

@[expose] public section


namespace Kernel.DescribeProof.EntryRows

open _root_.Kernel.DescribeProof.Formed

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
  {env : Env} {start : EntryStart} {received : start.Formed}
  {made : Machine SourcePt} {earlier : List (Machine SourcePt)} {s : StrandId}
  {strand : Strand SourcePt} {g : Frame SourcePt} {store : Store} {events : List RowEvent}
  {entry : SourcePt} {args : List (String × Held)} {acts : List (Act (R.setting src))}
  {info : CallInfo (R.setting src)}

/-- Unlike the existential symbolic call in `row_passes`, keep the
specific start and its actual parameters. -/
theorem start_passes (h : RunsAt w permits src env start received made)
    (covered : RunsCovered) (described : R.Described src env start (made :: earlier))
    (calls : CallsTake R src env start made earlier)
    {callers : List (Frame SourcePt)} {dest : Option Place} {resume : SourcePt}
    {walk : Option (Owned → List ObjId)}
    (row : RanRow (R.started src start received) made s strand g callers store events
      (.start entry args dest resume walk))
    (stands : R.InSource src g.point)
    (listed : (SPt.of g.point, acts, info) ∈ (R.symbolic src).starts) :
    ∃ st inputs a1 values, PassedTo R src made earlier s g strand store events
      (.start entry args dest resume walk) entry args st acts info inputs a1 values := by
  have caller := Others.ready_plain h row.ready
  obtain ⟨inputs, st, walked, state⟩ := ready_state h.static covered described row.ready stands
  obtain ⟨fn, hf, named, s0, atStmt, e, fired, _, rowed, starts⟩ :=
    EntryCalls.row_fired h.accepts h.reads caller state
      (source_begins (ph := 0) caller (by exact fun no => no) row.ran)
  have owed : (SPt.of g.point, acts, info) ∈ (R.symbolic src).owedCalls := List.mem_append.2 (.inr listed)
  obtain ⟨names, given, _⟩ := EntryCalls.owed_enters h.reads caller hf named atStmt fired (.inl ⟨_, rowed, starts.call⟩)
    (EntryCalls.start_ordinary rowed starts) owed
  obtain ⟨a1, values, taken⟩ := (calls.starts described s g strand row.ready row.found acts info st inputs
    listed state walked store events entry args dest resume walk row.ran).2
  have transfer := owed_transfer h.reads owed state
  rw [← List.append_nil acts] at transfer
  obtain ⟨well, folds, covers⟩ := transfer_covers covered R src h.accepts h.reads h.laws h.sound transfer state
    (traced_run walked.traced) taken.1
  exact ⟨st, inputs, a1, values, row.ready, row.found, row.ran, .inr (.inl ⟨_, _, _, rfl⟩), names,
    state, walked.traced, owed, given, taken, well, folds, covers⟩

/-- Prefixing an ordinary binding for a saved reference never adds
the trailing dereference marker. -/
theorem plain_saved {x : String} (plain : referentBinding x = none) :
    referentBinding (entryName x) = none := by
  change referentBinding ("$in" ++ x) = none
  have off : constantOfRoot ("$in" ++ x) = none := by
    unfold constantOfRoot
    rw [String.toList_append, show "$in".toList = ['$', 'i', 'n'] by decide]
    rfl
  unfold referentBinding at *
  rw [String.toList_append, List.reverse_append, off]
  cases h : x.toList.reverse with
  | nil => rfl
  | cons c rest =>
    rw [h] at plain
    by_cases eq : c = '^'
    · subst c
      cases plain
    · simp [eq]

/-- All names bound by a supplied call denote bindings, including
the copies kept for entry reads. -/
theorem PassedTo.plain_arguments (h : RunsAt w permits src env start received made)
    {c : Control SourcePt} {st : State (R.setting src)} {inputs values : SValuation → Prop}
    {a1 : ArrivalAt (R.setting src)}
    (passed : PassedTo R src made earlier s g strand store events c entry args st acts info inputs a1 values)
    (outside : ¬ R.InSource src entry) :
    ∀ x v, (x, v) ∈ args → referentBinding x = none := by
  rcases passed.binds h.accepts h.reads (Others.ready_plain h passed.ready) with
    ⟨fn, hf, rfl⟩ | ⟨offset, t, there, _, hs, xs, passes, rfl⟩
  · refine absurd ?_ outside
    show ((R.source src).fn? (entryOf fn).fn).isSome = true
    rw [(entry_point fn).1]
    exact Option.isSome_iff_exists.2 ⟨fn, found_fn h.reads hf⟩
  obtain ⟨_, _, _, _, _, _, agrees⟩ := h.declarations _ _ _ there
  have plain : ∀ a ∈ xs, referentBinding a.1 = none := by
    intro a ha
    exact (agrees.plain _ (by rw [← passArgs_names _ _ _ passes]; exact List.mem_map.2 ⟨a, ha, rfl⟩)).1
  intro x v mem
  unfold boundArgs at mem
  rcases List.mem_append.1 mem with direct | saved
  · exact plain _ direct
  obtain ⟨a, ha, eq⟩ := List.mem_map.1 saved
  rw [← (Prod.mk.inj eq).1]
  exact plain_saved (plain a (List.mem_filter.1 ha).1)

end Kernel.DescribeProof.EntryRows

namespace Kernel

open DescribeProof DescribeProof.EntryRows DescribeProof.Formed

/-- From the start to the join of a supplied function. This works for
a waiting library function even when it has no operation table row. -/
theorem suppliedStarted : RowsPassArguments → EntryArgumentsApart → BeforeReads fun R src env start _ prior =>
    ∀ ms s act made earlier g args acts info, R.StartRow src ms s act made earlier g args acts info →
    ∀ (next : Machine SourcePt) t y under n later k rs atEnd, (next :: made :: earlier) <:+ (n :: later) →
      next.strand? s ≠ made.strand? s → made.strand? t = none → next.strand? t = some y →
      FrameReturns R src prior t under n later k rs atEnd → under.frames = [k] →
      (∀ fn ∈ (R.source src).fns, fn.name ≠ info.callee) →
      ∃ f : Frame SourcePt, ∃ sig ty written, Signed R src f.point info sig ∧
        SuppliedRuns (R := R) src env start next t y f n t under k info.callee sig ty written ∧
        ∀ x v, (x, v) ∈ args → ∃ p,
          (arrivalRead (R.setting src) (R.history src) referentBinding none t f next).place x = some p ∧
            next.store.get? p = some v := by
  intro passes apart covered formed typed others rows ways references R w permits src env start received
    h free m prior so ms s act made earlier g args acts info launch next t y under n later k rs atEnd
    sub changed absent born ret alone supplied
  have first := soFar_before so (sub.trans ret.before)
  have before := soFar_before first (List.suffix_refl _)
  have described := first.before _ (List.suffix_refl _)
  have runs := h.runsAt free (newest_reached before.execution)
  obtain ⟨strand, store, events, entry, dest, resume, walk, found, ran⟩ := launch.row
  obtain ⟨_, z, lookup, _, _, _, callers, frames⟩ := id launch.ready
  obtain rfl := Option.some.inj (found.symm.trans lookup)
  have row : RanRow (R.started src start received) made s strand g callers store events
      (.start entry args (some dest) resume walk) := ⟨launch.ready, found, frames, ran⟩
  obtain ⟨f, ready, point, fresh, bound, kept⟩ :=
    started_entry h free covered so row sub changed absent born ret alone
  subst entry
  have calls := (rows covered formed typed others R w permits src env start received h free made earlier before).calls
  have enters : Entering (.start f.point args (some dest) resume walk) f.point args := .inr (.inl ⟨_, _, _, rfl⟩)
  obtain ⟨st, inputs, a1, values, passed⟩ := start_passes runs covered described calls row
    (enters_source h free runs.reaches row enters) launch.given
  rcases passed.names with ⟨fn, mem, _, named⟩ | ⟨offset, targetFn, there, kind, _⟩
  · exact (supplied fn mem named).elim
  obtain ⟨_, _, _, _, _, _, agrees⟩ := h.declarations _ _ _ there
  have mark := (agrees.entered _ kind).2.1
  have same := kept _ mark
  have outside := h.placed.supplied f.point (by rw [mark]; rfl)
  have here := soFar_before so ret.before
  obtain ⟨_, z, lookup, _, _, _, rest, stack⟩ := id ready
  obtain rfl := Option.some.inj (born.symm.trans lookup)
  have last := supplied_outside (f := f) h free here.execution sub born
    (by rw [stack]; exact List.mem_cons_self) mark ret.running (by rw [alone]; exact List.mem_cons_self) same
  have gives := passes covered formed typed others rows R w permits src env start received h free made earlier
    before described s g strand passed.ready passed.found st acts info inputs passed.state passed.owed passed.traced
    store events _ f.point args passed.ran passed.enters a1 values passed.taken
  obtain ⟨sig, ty, written, signed, run, argsAt⟩ := supplied_return h free here.execution sub
    (references covered formed ways R w permits src env start received h free made earlier before)
    (apart passes covered formed typed others rows ways references R w permits src env start received h free
      next (made :: earlier) first) bound passed gives ready born fresh outside ret same last
  exact ⟨f, sig, ty, written, signed, run, fun x v mem =>
    ⟨Place.binding f.act x, argsAt x v mem (passed.plain_arguments runs outside x v mem)⟩⟩

/-- The child is born at this start and the given last return belongs
to its activation. Retain the bindings before projecting to a table row. -/
theorem joinedEntriesMeet : JoinedEntriesMeet := by
  intro passes apart covered formed typed others rows ways references R w permits src env start received
    h free m prior so made earlier s g t under n later k rs atEnd before _ ret alone
    n0 later0 g0 args0 acts0 info0 launch created table
  obtain ⟨next, sub, absent, born⟩ := created
  obtain ⟨y, found⟩ := Option.isSome_iff_exists.mp born
  have changed := (JoinStarts.created_step so.execution before launch sub).2
  have order := JoinStarts.created_suffix so.execution (sub.trans before) absent ret.before ret.running
  have supplied : ∀ fn ∈ (R.source src).fns, fn.name ≠ info0.callee := by
    intro fn mem eq
    apply table
    rw [← eq]
    exact h.reads.rows.source fn mem
  obtain ⟨f, sig, ty, written, _, run, args⟩ := suppliedStarted passes apart covered formed typed others
    rows ways references R w permits src env start received h free m prior so
    (made :: earlier) s g.readAct n0 later0 g0 args0 acts0 info0 launch next t y under n later k rs atEnd
    order changed absent found ret alone supplied
  exact ⟨next, t, y, f, sig, ty, written, run, args⟩

/-- What returned calls guarantee, from what their callees guarantee, the way on
from the return, and that a join is in the reach of its start. -/
theorem returnsGiveGuarantees (passed : RowsPassArguments) (apart : EntryArgumentsApart)
    (entered : SuppliedEntriesMeet) (objects : ObjectStatesKept)
    (frames : FramesAgree) (storage : ParametersReachStorage) (led : CallPlacesLed)
    (resolve : DescribeProof.Returns.WrittenPartsResolve) (lengths : DescribeProof.Returns.LengthsFollowed)
    (apartAfter : DescribeProof.Returns.TransferWritesApartAfter)
    (reach : JoinsReachTheirStarts) (callees : CalleesGuarantee) (on : ReturnsGoOn) :
    ReturnsGiveGuarantees := by
  intro _ suppliedReads closed inPlace parts windows back writes covered formed typed others rows ways references reads R w
    permits src env start received h free m prior so
  have entries := entered passed apart
  have closes := closed objects entered
  have gives := callees frames storage led resolve lengths apartAfter reach suppliedReads entries closes inPlace
  exact DescribeProof.returnGives
    (gives writes covered formed typed others rows ways references reads R w permits src env start received h free m
      prior so)
    (on gives reach (joinedEntriesMeet passed apart) parts windows back writes covered formed typed others rows ways
      references reads R w permits src env start received h free m prior so)

#print axioms joinedEntriesMeet

end Kernel
