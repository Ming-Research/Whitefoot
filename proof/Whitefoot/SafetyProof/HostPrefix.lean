module

public import Whitefoot.ConcurrencyProof.FrameSites
public import Whitefoot.ConcurrencyProof.StepEvents
public import Whitefoot.ConcurrencyProof.StrandTrace
public import Whitefoot.DescribeProof.HostOutcome
public import Whitefoot.DescribeProof.HeldReferences.ReturnedValid
public import Whitefoot.SafetyProof.ReturnPrefix

/-! # History before a host result is delivered

For immediate calls the event at the recorded offset determines the
step, outcome and values actually paired with the write destinations.
For a delayed call the production machine is already in the path. -/

@[expose] public section

namespace Kernel.DescribeProof

open ReadyArrivalsProof

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
    {received : start.Formed} {u made seen atEnd : Machine SourcePt}
    {prior earlier : List (Machine SourcePt)} {s origin : StrandId} {act : ActId}
    {g : Frame SourcePt} {strand : Strand SourcePt} {store : Store} {events : List RowEvent}
    {fn : HostFn} {args : List Owned} {dest : Place} {writes : List Place}
    {next : SourcePt} {v : Held} {values : List Held}

private theorem same_pairs (ps : List Place) (xs ys : List Held)
    (eq : (ps.zip xs).map Prod.snd = (ps.zip ys).map Prod.snd) :
    ps.zip xs = ps.zip ys := by
  induction ps generalizing xs ys with
  | nil => cases xs <;> cases ys <;> rfl
  | cons p ps ih =>
    cases xs with
    | nil =>
      cases ys with
      | nil => rfl
      | cons => cases eq
    | cons x xs =>
      cases ys with
      | nil => cases eq
      | cons y ys =>
        rw [List.zip_cons_cons, List.zip_cons_cons, List.map_cons, List.map_cons] at eq
        obtain ⟨same, rest⟩ := List.cons.inj eq
        have xy : x = y := same
        rw [List.zip_cons_cons, List.zip_cons_cons, xy, ih xs ys rest]

private theorem same_answer {after result : Machine SourcePt} {w : Held} {ws : List Held}
    (one : hostNowEnd? after seen s origin strand events fn args v (writes.zip values) = some atEnd)
    (two : hostNowEnd? after seen s origin strand events fn args w (writes.zip ws) = some result) :
    atEnd = result := by
  have same : v = w ∧ writes.zip values = writes.zip ws := by
    unfold hostNowEnd? at one two
    dsimp only at one two
    split at one
    · rename_i first
      split at two
      · rename_i second
        have kind := congrArg Event.kind (Option.some.inj (first.symm.trans second))
        change EvKind.hostNow fn args (after.counts origin).hostCalls v
          ((writes.zip values).map Prod.snd) (RowEvent.accesses events) =
          .hostNow fn args (after.counts origin).hostCalls w
          ((writes.zip ws).map Prod.snd) (RowEvent.accesses events) at kind
        obtain ⟨_, _, _, value, answers, _⟩ := EvKind.hostNow.inj kind
        exact ⟨value, same_pairs _ _ _ answers⟩
      · cases two
    · cases one
  rw [same.1, same.2] at one
  exact Option.some.inj (one.symm.trans two)

private theorem immediate_turn {source : StepSource}
    (step : stepAt (R.started src start received) env made source = some seen)
    (ready : Ready made s g) (record : made.record = true)
    (run : hostNowEnd? (made.afterRow s store events) seen s g.origin strand events fn args
      v (writes.zip values) = some atEnd) :
    stepBy (R.started src start received) env made s = some seen := by
  unfold hostNowEnd? at run
  dsimp only at run
  split at run
  case isFalse => cases run
  rename_i logged
  have size : made.trace.size ≤ (made.afterRow s store events).trace.size := by
    simpa using (HeldReferences.afterRow_grows (s := s) (t := store) (evs := events) record).length_le
  have mem := StrandTrace.mem_events (u := made) (n := seen) size logged
  have own : s = source.concerns := by
    rcases StepEvents.source step mem with ⟨same, _⟩ | ⟨_, _, bad⟩
    · exact same
    · cases bad
  cases source with
  | strand t =>
    have eq : s = t := own
    subst t
    exact step
  | host t =>
    have eq : s = t := own
    subst t
    obtain ⟨_, st, found, _, _, mode, _⟩ := ready
    obtain ⟨_, _, _, _, _, _, _, look, _, waiting, _⟩ := Strands.stepAt_host step
    cases found.symm.trans look
    rw [mode] at waiting
    cases waiting
  | terminate =>
    obtain ⟨status, _, _, _, _, _, _, trace⟩ := stepAt_terminate step
    have append := congrArg Array.toList (trace record)
    rw [Array.toList_push] at append
    rw [StepCounts.stepEvents_append append] at mem
    cases List.mem_singleton.mp mem

theorem host_return_prefix {waits : Bool}
    (ex : Execution (R.started src start received) env (u :: prior))
    (row : CallRow R src prior s act made earlier g strand store events
      (.host fn args waits dest writes next))
    (wrote : HostWrote (u :: prior) s made earlier g strand store events fn args waits
      dest writes next v values atEnd) :
    atEnd.trace.toList <+: u.trace.toList := by
  cases waits
  · simp only [HostWrote, Bool.false_eq_true, ↓reduceIte] at wrote
    obtain ⟨seen, path, run⟩ := wrote
    have pair := execution_suffix _ seen (made :: earlier) ex path
    obtain ⟨⟨source, step⟩, past⟩ := pair
    have record := (FrameReach.struct_reaches (newest_reached past)).inv.record
    have turn := immediate_turn step row.ready record run
    obtain ⟨result, last, answer, write, _, trace, rec_, _⟩ :=
      HostCalls.now_wrote (c := R.started src start received) row.ready row.running record row.row turn
    have eq := same_answer run answer
    have more := ObjectPlaces.tracePrefix (newest_reached (execution_suffix _ seen _ ex path))
      (ObjectsMade.reaches_between _ _ ex path)
    rw [trace] at more
    rw [eq]
    exact (FrameSites.write_grows rec_ write).2.trans more
  · simp only [HostWrote, ↓reduceIte, List.tail_cons] at wrote
    obtain ⟨_, _, _, _, within, _⟩ := wrote
    have path := within.trans (List.suffix_cons u prior)
    exact ObjectPlaces.tracePrefix (newest_reached (execution_suffix _ atEnd _ ex path))
      (ObjectsMade.reaches_between _ _ ex path)

#print axioms host_return_prefix

end Kernel.DescribeProof
