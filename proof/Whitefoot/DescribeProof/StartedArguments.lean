import Whitefoot.DescribeProof.StartedInterval

/-!
# Arguments of the particular start named by a join

The join supplies a symbolic start. Recover the entry for that occurrence,
keeping both its arguments and the valuation that covers their evaluation.
-/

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
    (covered : StepStaysCovered) (described : R.Described src env start (made :: earlier))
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
  obtain ⟨inputs, st, traced, state⟩ := ready_state h.static covered described row.ready stands
  obtain ⟨fn, hf, named, s0, atStmt, e, fired, placed⟩ :=
    EntryCalls.row_fired h.accepts h.reads caller state
      (source_begins (ph := 0) caller (by exact fun no => no) row.ran)
  have owed : (SPt.of g.point, acts, info) ∈ (R.symbolic src).owedCalls := List.mem_append.2 (.inr listed)
  obtain ⟨names, given, _⟩ := EntryCalls.owed_enters h.reads caller hf named atStmt fired (.inl placed) owed
  obtain ⟨a1, values, taken⟩ := (calls.starts described s g strand row.ready row.found acts info st inputs
    listed state traced store events entry args dest resume walk row.ran).2
  have transfer := owed_transfer h.reads owed state
  rw [← List.append_nil acts] at transfer
  obtain ⟨well, folds, covers⟩ := transfer_covers covered R src h.accepts h.reads h.laws h.sound transfer state
    (traced_run traced) taken.1
  exact ⟨st, inputs, a1, values, row.ready, row.found, row.ran, .inr ⟨_, _, _, rfl⟩, names,
    state, traced, owed, given, taken, well, folds, covers⟩

/-- Prefixing an ordinary binding for a saved reference never adds
the trailing dereference marker. -/
theorem plain_saved {x : String} (plain : referentBinding x = none) :
    referentBinding (entryName x) = none := by
  change referentBinding ("$in" ++ x) = none
  unfold referentBinding at *
  rw [String.toList_append, List.reverse_append]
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
