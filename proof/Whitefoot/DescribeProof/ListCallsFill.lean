import Whitefoot.DescribeProof.InPlaceReturns
import Whitefoot.DescribeProof.Forms.ListHolding
import Whitefoot.DescribeProof.Forms.ListReady
import Whitefoot.DescribeProof.HostOutcome
import Whitefoot.RowActsStatements.ListCalls

/-!
# Slots of a returned list across calls without a body (#2192)

The call's arguments and the writes through them are compared separately.
The destination write follows both, including for a waiting host.
-/

namespace Kernel.DescribeProof.ListCalls

open FormsProof.ListStage ReadyArrivalsProof FormsProof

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

/-- An operation that delivers its item by a direct jump has no releases
pending. The last ready row of the activation therefore sees the write. -/
theorem goto_store {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
    {w : Witness R} {permits : HostPermits} (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} (ex : Execution (R.started src start received) env (m :: prior))
    {s : StrandId} {f : Frame SourcePt} (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    {made : Machine SourcePt} {earlier : List (Machine SourcePt)} {g : Frame SourcePt} {strand : Strand SourcePt}
    {store : Store} {events : List RowEvent} {next : SourcePt}
    (row : CallRow R src prior s f.readAct made earlier g strand store events (.goto next))
    (same : next.caller = g.point.caller) : m.store = store := by
  obtain ⟨n, sub, step, live, _⟩ := left_by h free ex ready arrives row
  have ran : execRow strand.reach (Code.rowAt (R.started src start received) g.point g.act) made.store [] =
      .ok store events (.goto next) := row.row
  obtain ⟨st, rest, found, mode, frames, idle, saved, _⟩ := goto_step row.ready row.running ran step
  rcases List.suffix_cons_iff.mp sub with eq | shorter
  · injection eq with here _
    exact here ▸ saved
  · have own : ({ g with point := next } : Frame SourcePt).readAct = f.readAct := by
      rw [← row.own]
      change next.callAct?.getD g.act = g.point.callAct?.getD g.act
      unfold SourcePt.callAct?
      rw [same]
    apply False.elim
    apply row.last n _ shorter (Nat.lt_succ_self _) _ own
    refine ⟨live, st, found, ?_, idle, mode, rest, frames⟩
    obtain ⟨_, z, hz, going, _⟩ := row.ready
    obtain rfl := Option.some.inj (row.running.symm.trans hz)
    obtain ⟨sid, _, _, callers, _, _, _, raw, rfl⟩ := row_step row.ready row.running ran step
    simp only [applyControl] at raw
    cases raw
    change Strands.strandAt (Strands.setL (made.afterRow s store events).strands
      { strand with steps := strand.steps + 1, frames := { g with point := next } :: callers }) s = some st at found
    rw [Machine.afterRow_strands, Strands.strandAt_setL_self
      (st := { strand with steps := strand.steps + 1, frames := { g with point := next } :: callers })
      row.running rfl] at found
    cases found
    exact going

/-- Use the very walk that evaluated the operation, with the list row's
continuation. Its only remaining action is the write to the item's slot. -/
theorem in_place_filled {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
    {w : Witness R} {permits : HostPermits} (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} (ex : Execution (R.started src start received) env (m :: prior))
    {s : StrandId} {f : Frame SourcePt} (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    {made : Machine SourcePt} {earlier : List (Machine SourcePt)} {g : Frame SourcePt} {strand : Strand SourcePt}
    {store : Store} {events : List RowEvent} {next : SourcePt}
    (row : CallRow R src prior s f.readAct made earlier g strand store events (.goto next))
    (same : next.caller = g.point.caller)
    {fn : SourceFn} {stmt e : Tree} {scope : List (String × String)} {fuel i : Nat}
    (named : (R.source src).fn? g.point.fn = some fn)
    (read : statementRead (R.params src) (R.source src) fn g.point = some (stmt, scope, fuel))
    (item : (rowExprs stmt).head? = some e)
    (shape : Code.rowAt (R.code src) g.point g.act =
      withExpr (R.params src) (R.source src) g.readAct scope fuel e fun value =>
        .write (listSlot f.readAct i) value (.finish (.goto next)))
    (straight : strand.redirect = [])
    {callee : String} {targs : List String} {u : Store} {own : List RowEvent} {v : Owned}
    (called : CalledInPlace R src made s g callee targs u own v)
    (sc : ScopePlain scope) {ty : Option (R.setting src).Ty}
    (typed : ∀ t, ty = some t → typedHeld (R.setting src) (.owned v) t = true) :
    Filled (R.setting src) f.readAct i made.store m.store ty := by
  rw [goto_store h free ex ready arrives row same]
  obtain ⟨_, _, _, _, _, _, _, found, named', read', item', ⟨_, decl, here, _⟩, _, walk⟩ := called
  cases row.running.symm.trans found
  cases named.symm.trans named'
  cases read.symm.trans read'
  cases item.symm.trans item'
  have reach := newest_reached (execution_suffix _ made earlier ex (row.before.trans (List.suffix_cons _ _)))
  have plain := (machine_plain h free reach).store
  have direct : strand.reach.redirect = [] := by unfold Strand.reach; split <;> exact straight
  have kept := operation_slots sc direct plain decl here walk
  rw [row.own] at kept
  have slots : Earlier f.readAct i made.store u := fun j _ => kept j
  have ran := row.row
  have evaluated := walk (fun value => .write (listSlot f.readAct i) value (.finish (.goto next))) []
  rw [shape, evaluated, execRow] at ran
  dsimp only at ran
  split at ran
  · rename_i written _ put
    change u.put (strand.reached (listSlot f.readAct i)) (some (.owned v)) = some written at put
    rw [Strand.reached_nil straight] at put
    rw [execRow] at ran
    cases ran
    exact delivery_filled slots typed put
  · cases ran

/-- A host target supplies the declared result type directly. No postcondition
or fact about another call's return is needed to type its list slot. -/
theorem host_item {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
    {w : Witness R} {permits : HostPermits} (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} (ex : Execution (R.started src start received) env (m :: prior))
    {s : StrandId} {f : Frame SourcePt} (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    {made : Machine SourcePt} {earlier : List (Machine SourcePt)} {g : Frame SourcePt} {strand : Strand SourcePt}
    {store : Store} {events : List RowEvent} {fn : HostFn} {args : List Owned} {waits : Bool} {i : Nat}
    {writes : List Place} {next : SourcePt}
    {dest : Place} (row : CallRow R src prior s f.readAct made earlier g strand store events
      (.host fn args waits dest writes next))
    {scope : List (String × String)} {fuel : Nat} {target : CallTarget} {trees : List Tree}
    {mk : SourcePt → List Passed → SourcePt} {resume : SourcePt} {offset : Nat}
    (targetAt : (R.params src).target g.point.fn offset = some target)
    (shape : Code.rowAt (R.code src) g.point g.act = targetRow mk (R.params src) (R.source src)
      g.readAct scope fuel target trees (listSlot f.readAct i) (some resume))
    (same : resume.caller = g.point.caller) (straight : strand.redirect = []) (sc : ScopePlain scope)
    {ty : Option (R.setting src).Ty}
    (types : ∀ d, (R.stateParams src).declared target.name = some d → ∀ t, ty = some t → t = d.resultTy) :
    Filled (R.setting src) f.readAct i made.store m.store ty := by
  have reach := newest_reached (execution_suffix _ made earlier ex (row.before.trans (List.suffix_cons _ _)))
  have plain := (machine_plain h free reach).store
  have direct : strand.reach.redirect = [] := by unfold Strand.reach; split <;> exact straight
  have ran := row.row
  rw [shape] at ran
  obtain ⟨rfl, eq, ⟨names, kind⟩, slots, apart⟩ :=
    host_slots (h.contexts.names.target _ _ _ targetAt) sc direct plain ran
  cases eq
  rw [row.own] at slots apart
  obtain ⟨sig, out, written, d, declared, known, agree⟩ := h.declarations _ _ _ targetAt
  rw [← (agree.host _ _ _ kind).1] at declared
  have running : RunningFrom (R.code src) env (R.startOf src start) made s strand g := by
    obtain ⟨live, _, found, _, idle, mode, frames⟩ := row.ready
    obtain rfl := Option.some.inj (row.running.symm.trans found)
    exact ⟨reaches_started.mp reach, live, row.running, idle, mode, frames⟩
  obtain ⟨_, ⟨v, value⟩, typed, _⟩ := h.base.host.outcomes made s strand g store events fn args waits
    _ writes _ sig out written running row.row declared
  rw [value] at typed
  refine host_filled h free ex ready arrives row same straight (fun j _ => slots j)
    (fun j _ => apart j) value ?_
  intro t ht
  rw [types d known t ht, agree.result.1]
  exact typed

/-- Take the actual value and its type from the proof of the call itself.
The remaining walk writes that value to the original expression's slot. -/
theorem operation_item {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
    {w : Witness R} {permits : HostPermits} (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} (covered : StepStaysCovered)
    (so : DescribedSoFar (R := R) src env start received m prior)
    {s : StrandId} {f : Frame SourcePt} (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    {made : Machine SourcePt} {earlier : List (Machine SourcePt)} {g : Frame SourcePt} {strand : Strand SourcePt}
    {store : Store} {events : List RowEvent} {next : SourcePt}
    (row : CallRow R src prior s f.readAct made earlier g strand store events (.goto next))
    (same : next.caller = g.point.caller)
    {fn : SourceFn} {stmt e : Tree} {scope : List (String × String)} {fuel i : Nat}
    (named : (R.source src).fn? g.point.fn = some fn)
    (read : statementRead (R.params src) (R.source src) fn g.point = some (stmt, scope, fuel))
    (item : (rowExprs stmt).head? = some e)
    (shape : Code.rowAt (R.code src) g.point g.act =
      withExpr (R.params src) (R.source src) g.readAct scope fuel e fun value =>
        .write (listSlot f.readAct i) value (.finish (.goto next)))
    (straight : strand.redirect = [])
    (sc : ScopePlain scope)
    {q : SPt} {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {st : State (R.setting src)} {inputs args : SValuation → Prop} {a1 : ArrivalAt (R.setting src)}
    (at_ : ArgumentsAt R src made earlier s g q before info after st inputs a1 args)
    (given : ArgumentsGiven R src made s g st before info (R.reading src made earlier s g) inputs
      store events (.goto next) a1 args)
    {ty : Option (R.setting src).Ty} (types : ∀ t, ty = some t → t = info.resultTy) :
    Filled (R.setting src) f.readAct i made.store m.store ty := by
  obtain ⟨_, v, _, called, _, _, _, _, _, _, value, good⟩ :=
    InPlaceCalls.returned h covered free so row (by intro _ _ _ _; nofun) (by intro _ _; nofun)
      (by intro _ _ _ _ _ _; nofun) (by intro _ _ _ _; nofun) at_ given
  obtain ⟨_, _, _, held, typed⟩ := good.typed
  cases value.symm.trans held
  refine in_place_filled h free so.execution ready arrives row same named read item shape straight called sc ?_
  intro t ht
  rw [types t ht]
  exact StateProof.typedHeld_of_typed h.laws typed

end Kernel.DescribeProof.ListCalls
