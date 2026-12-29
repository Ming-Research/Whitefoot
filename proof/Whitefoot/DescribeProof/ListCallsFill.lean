import Whitefoot.DescribeProof.Forms.ListReady
import Whitefoot.DescribeProof.HostOutcome
import Whitefoot.RowActsStatements.ListCalls

/-!
# Slots of a returned list across calls without a body (#2192)

The call's arguments and the writes through them are compared separately.
The destination write follows both, including for a waiting host.
-/

namespace Kernel.DescribeProof.ListCalls

open FormsProof.ListStage ReadyArrivalsProof

/-- Starting with the slots left by argument evaluation, carry each earlier
slot through both waits and the actual prefix of host writes. The result
write itself leaves the frame ready at the next stage. -/
theorem host_filled {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
    {w : Witness R} {permits : HostPermits} (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} (ex : Execution (R.started src start received) env (m :: prior))
    {s : StrandId} {f : Frame SourcePt} (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    {made : Machine SourcePt} {earlier : List (Machine SourcePt)} {g : Frame SourcePt} {strand : Strand SourcePt}
    {store : Store} {events : List RowEvent} {fn : HostFn} {args : List Owned} {waits : Bool} {i : Nat}
    {writes : List Place} {next : SourcePt}
    (row : CallRow R src prior s f.readAct made earlier g strand store events
      (.host fn args waits (listSlot f.readAct i) writes next))
    (same : next.caller = g.point.caller) (straight : strand.redirect = [])
    (slots : Earlier f.readAct i made.store store)
    (apart : ∀ j, j < i → ∀ p ∈ writes, p.overlaps (listSlot f.readAct j) = false)
    {v : Owned} (answer : env.inputs.hostOutcome g.origin (made.counts g.origin).hostCalls = .owned v)
    {ty : Option (R.setting src).Ty}
    (typed : ∀ t, ty = some t → typedHeld (R.setting src) (.owned v) t = true) :
    Filled (R.setting src) f.readAct i made.store m.store ty := by
  obtain ⟨_, _, _, before, after, first, puts, second, put⟩ :=
    HostCalls.host_arrived h free ex ready arrives row same
  have mine : f.readAct.1 = s := by
    rw [Others.read_ready h free (newest_reached ex) ready]
    exact ready_own h free (newest_reached ex) ready
  rw [Strand.reached_nil straight, answer] at put
  refine delivery_filled (slots.kept ?_) typed put
  intro j lt
  have written : after.get? (listSlot f.readAct j) = _ :=
    second.get? (r := .binding f.readAct s!"#list{j}") [] mine
  refine written.trans ((HostCalls.puts_apart _ _ puts ?_).trans
    (first.get? (r := .binding f.readAct s!"#list{j}") [] mine))
  intro p mem
  obtain ⟨q, inWrites, rfl⟩ := List.mem_map.mp mem
  rw [Strand.reached_nil straight]
  exact apart j lt q inWrites

end Kernel.DescribeProof.ListCalls
