module

public import Whitefoot.DescribeProof.WaysKept.HostWait
public import Whitefoot.DescribeProof.WaysKept.HostEvents

/-!
# Occupancy through the host's actual writes [HOST-2, HOST-3]

A host can produce fewer values than it has write targets. For every
pair it does produce, a surviving reference excludes a strict ancestor
write. A write at the selected place supplies a new owned value.
-/

@[expose] public section


namespace Kernel.WaysKept

open SerialMemberCalls DescribeProof Others FrameSteps ReadyArrivalsProof

private theorem puts_present {pairs : List (Place × Held)} {a b : Store} {z : Place}
    (puts : Puts a pairs b) (plain : ∀ x ∈ pairs, ∃ u, x.2 = .owned u)
    (spares : ∀ x ∈ pairs, x.1.covers z = true → x.1 = z)
    (present : (ownedAt a z).isSome = true) : (ownedAt b z).isSome = true := by
  induction pairs generalizing a with
  | nil =>
    obtain rfl := puts
    exact present
  | cons x xs ih =>
    obtain ⟨u, _, put, rest⟩ := puts
    refine ih rest (fun y hy => plain y (List.mem_cons_of_mem _ hy))
      (fun y hy => spares y (List.mem_cons_of_mem _ hy)) ?_
    by_cases over : x.1.covers z = true
    · obtain ⟨v, hv⟩ := plain x List.mem_cons_self
      unfold ownedAt
      rw [← spares x List.mem_cons_self over, StateProof.get?_put_self put, hv]
      rfl
    · have same := head_eq (RowKept.Edit.head (.inr ⟨_, put⟩) over)
      simpa only [Option.isSome_map, present] using congrArg Option.isSome same

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits}

/-- The store a host call's values are put into holds at each declared target what the
row left there, and no binding of the caller was made between the two. -/
theorem host_produced (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    {ms prior : List (Machine SourcePt)} (ex : Execution (R.started src start received) env ms)
    {now : Machine SourcePt} (within : (now :: prior) <:+ ms)
    {s : StrandId} {act : ActId} {made last : Machine SourcePt}
    {earlier : List (Machine SourcePt)} {g : Frame SourcePt} {strand : Strand SourcePt}
    {store : Store} {events : List RowEvent} {fn : HostFn} {args : List Owned} {waits : Bool}
    {dest : Place} {writes : List Place} {next : SourcePt} {v : Held} {values : List Held}
    (row : CallRow R src prior s act made earlier g strand store events (.host fn args waits dest writes next))
    (ok : HostWrote (now :: prior) s made earlier g strand store events fn args waits dest writes next v values last) :
    ∃ before : Machine SourcePt,
      (∀ p ∈ writes, before.store.get? p = store.get? p) ∧
      SerialRowStore.Wrote before last ((writes.map strand.reached).zip values) ∧
      ∀ x, lastBind before.trace (.binding act x) = lastBind made.trace (.binding act x) := by
  have sub := (List.suffix_cons now prior).trans within
  have reach := newest_reached (execution_suffix ms made earlier ex (row.before.trans sub))
  have reached := ((h.runsAt free reach).owned).1
  have inv := FrameStep.inv_start (P := SourcePt) (R.started src start received)
  obtain ⟨before, timing, wrote⟩ := host_writes (ms := now :: prior)
    (FrameStep.inv_reaches reach inv).record
    (fun b l suffix => (FrameStep.inv_reaches (newest_reached (execution_suffix ms b l ex
      (((List.suffix_cons last (b :: l)).trans suffix).trans sub))) inv).record) ok
  have calls : (Control.host fn args waits dest writes next).Calls := trivial
  have binds : ∀ x, lastBind before.trace (.binding act x) = lastBind made.trace (.binding act x) := by
    intro x
    rcases timing with rfl | ⟨later, _, suffix, lt, _⟩
    · exact row_unbound (R := (w.realized src env start received).run) (u := store) reached s
        (calls_bind_none calls row.row) act x
    · exact (called_quiet h free ex sub calls row
        ((List.suffix_cons last (before :: later)).trans suffix) lt).1 x
  refine ⟨before, ?_, wrote, binds⟩
  rcases timing with rfl | ⟨later, st, suffix, lt, delayed, running, mode, _⟩
  · rw [Machine.afterRow_store]
    exact fun _ _ => rfl
  subst waits
  obtain ⟨⟨_, step⟩, _⟩ := execution_tail (execution_suffix ms last (before :: later) ex (suffix.trans sub))
  exact host_wait_store h free ex sub row ((List.suffix_cons last (before :: later)).trans suffix)
    lt (running_of_stepAt step) running mode

/-- Compare the store at production with the one at the call on all
declared targets. Only the actual writes appear in the trace. -/
theorem host_production (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    {ms prior : List (Machine SourcePt)} (ex : Execution (R.started src start received) env ms)
    {now : Machine SourcePt} (within : (now :: prior) <:+ ms)
    {s : StrandId} {act : ActId} {made last : Machine SourcePt}
    {earlier : List (Machine SourcePt)} {g : Frame SourcePt} {strand : Strand SourcePt}
    {store : Store} {events : List RowEvent} {fn : HostFn} {args : List Owned} {waits : Bool}
    {dest : Place} {writes : List Place} {next : SourcePt} {v : Held} {values : List Held}
    {params : List (RootEntry (R.setting src).toRelSetting)}
    (row : CallRow R src prior s act made earlier g strand store events (.host fn args waits dest writes next))
    (given : HostGives R src made g strand store fn args writes params v values)
    (ok : HostWrote (now :: prior) s made earlier g strand store events fn args waits dest writes next v values last)
    {x : String} {held : Held} (root : made.store.root? (.binding act x) = some held)
    (valid : refValid last.trace (.binding act x) = true)
    (targets : held.targets = some (heldPlaces held)) :
    ∃ before : Machine SourcePt,
      (∀ p ∈ writes, before.store.get? p = store.get? p) ∧
      SerialRowStore.Wrote before last ((writes.map strand.reached).zip values) ∧
      ∀ z d : Place, d.covers z = true → (z ∈ heldPlaces held ∧ d ≠ z) ∨ z ∈ held.support.places →
        ∀ pair ∈ (writes.map strand.reached).zip values, pair.1.covers d ≠ true := by
  have sub := (List.suffix_cons now prior).trans within
  have reach := newest_reached (execution_suffix ms made earlier ex (row.before.trans sub))
  obtain ⟨i, _, bound, _⟩ := ExitHistory.recordedAt ((h.runsAt free reach).owned).1 _ _ _ root targets
  have quiet := host_quiet h free ex sub row given ok
  obtain ⟨before, same, wrote, binds⟩ := host_produced h free ex within row ok
  exact ⟨before, same, wrote, fun _ _ above hz =>
    host_spares (h := held) wrote valid ((quiet x).trans bound) (OtherSteps.last_below ((binds x).trans bound)) above hz⟩

/-- A target below a declared host write stays occupied through both
the wait and production, even if the answer omits that write. -/
theorem host_write_present (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    {ms prior : List (Machine SourcePt)} (ex : Execution (R.started src start received) env ms)
    {now : Machine SourcePt} (within : (now :: prior) <:+ ms)
    {s : StrandId} {act : ActId} {made last : Machine SourcePt}
    {earlier : List (Machine SourcePt)} {g : Frame SourcePt} {strand : Strand SourcePt}
    {store : Store} {events : List RowEvent} {fn : HostFn} {args : List Owned} {waits : Bool}
    {dest : Place} {writes : List Place} {next : SourcePt} {v : Held} {values : List Held}
    {params : List (RootEntry (R.setting src).toRelSetting)}
    (row : CallRow R src prior s act made earlier g strand store events (.host fn args waits dest writes next))
    (given : HostGives R src made g strand store fn args writes params v values)
    (ok : HostWrote (now :: prior) s made earlier g strand store events fn args waits dest writes next v values last)
    {x : String} {held : Held} (root : made.store.root? (.binding act x) = some held)
    (valid : refValid last.trace (.binding act x) = true)
    {z : Place} (mem : z ∈ heldPlaces held) (present : (ownedAt store z).isSome = true)
    {p : Place} (listed : p ∈ writes) (over : p.covers z = true) :
    (ownedAt last.store z).isSome = true := by
  obtain ⟨before, same, wrote, spares⟩ := host_production h free ex within row given ok root valid
    (held_targets (h := held) (z := z) (List.mem_append_left _ mem))
  refine puts_present wrote.puts ?_ ?_ ?_
  · obtain ⟨_, _, _, _, _, passed, fit, _⟩ := given
    rw [← passed.2.2.2.2]
    intro pair hx
    obtain ⟨_, _, b, _, rfl, _⟩ := host_pair_typed fit hx
    exact ⟨b, rfl⟩
  · intro pair hx over
    refine Classical.byContradiction fun ne => ?_
    exact spares z pair.1 over (.inl ⟨mem, ne⟩) pair hx (ov_covers_refl _)
  · unfold ownedAt
    rw [get_below (same p listed) over]
    exact present

end Kernel.WaysKept
