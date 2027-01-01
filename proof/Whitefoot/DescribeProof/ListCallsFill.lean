module

public import Whitefoot.CallProof.HostHistory
public import Whitefoot.ConcurrencyProof.AtomicInside
public import Whitefoot.DescribeProof.KnownReferents.Proved
public import Whitefoot.DescribeProof.ListCallTypes
public import Whitefoot.DescribeProof.Forms.Start
public import Whitefoot.DescribeProof.Entries
public import Whitefoot.DescribeProof.PointEdges
public import Whitefoot.DescribeProof.RootTypes.Rows
public import Whitefoot.DescribeProof.InPlaceReturns
public import Whitefoot.DescribeProof.Forms.ListHolding
public import Whitefoot.DescribeProof.Forms.ListReady
public import Whitefoot.DescribeProof.HostOutcome
public import Whitefoot.RowActsStatements.ListCalls

/-!
# Slots of a returned list across calls without a body (#2192)

The call's arguments and the writes through them are compared separately.
The destination write follows both, including for a waiting host.
-/

@[expose] public section


namespace Kernel.DescribeProof.ListCalls

open FormsProof.ListStage ReadyArrivalsProof FormsProof Others

/-- The row's own trace supplies the state used to find its continuation.
Only the expression rules are needed for the arguments at that continuation. -/
theorem call_inputs {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
    {w : Witness R} {permits : HostPermits} (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} (covered : StepStaysCovered) (formed : AcceptedCodeFormed)
    (expressions : EveryDescribed ExpressionsTake)
    (so : DescribedSoFar (R := R) src env start received m prior)
    {s : StrandId} {act : ActId} {made : Machine SourcePt} {earlier : List (Machine SourcePt)}
    {g : Frame SourcePt} {strand : Strand SourcePt} {store : Store} {events : List RowEvent} {c : Control SourcePt}
    (row : CallRow R src prior s act made earlier g strand store events c) :
    ∃ st inputs, R.stateAt src (SPt.of g.point) = some st ∧
      VersionsFollowStore (R.symbolic src) (R.derives src) (SPt.of g.point) (R.reading src made earlier s g) inputs ∧
      R.SlotsHold src g (R.reading src made earlier s g) inputs ∧
      ∀ q before info after, SymCode.into (R.symbolic src) q = .continuation (SPt.of g.point) before info after →
        c.evaluatesArguments = true → ∃ a1 args,
          ArgumentsAt R src made earlier s g q before info after st inputs a1 args ∧
          ArgumentsGiven R src made s g st before info (R.reading src made earlier s g) inputs store events c a1 args := by
  have prefixSo := soFar_before so row.before
  have described := so.before _ row.before
  have plain := Others.ready_plain (h.runsAt free (newest_reached prefixSo.execution)) row.ready
  obtain ⟨inputs, walked, follow, slots, started⟩ :=
    described.1 s g row.ready (SiteCode.has_of_ran h.contexts.sites plain row.row)
  obtain ⟨st, _, state, _⟩ := covered (R.setting src) (R.symbolic src) (R.derives src) _ _ _ h.laws h.sound
    h.accepts.headers (formed R src h.accepts h.reads) (traced_run walked.traced)
  refine ⟨st, inputs, state, follow, slots, ?_⟩
  intro q before info after into evaluates
  have walks := expressions R w permits src env start received h free made earlier prefixSo
  obtain ⟨_, a1, args, given⟩ := walks.calls.calls described s g strand row.ready row.running q before info after
    st inputs into state walked store events c row.row evaluates
  exact ⟨a1, args, ⟨into, state, walked, given.1, given.2.1, given.2.2.1, given.2.2.2.1, started⟩, given⟩

/-- A declared operation is carried by the list edge even when no body
is entered. In the second row the expression reads the held arguments. -/
private theorem list_call {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source}
    {fn : SourceFn} {p : SourcePt} {rd : ActReads σ} {fuel : Nat} {es : List Tree} {i : Nat} {second : Bool}
    {e : Tree} {dc : DeclaredCall σ} {ed : SymEdge σ}
    (listed : listedExpr rd.names es i second = some e)
    (decl : declaredCall? prm sp src fn.name e = some dc)
    (mem : ed ∈ listEdges prm sp src fn p rd fuel es i second) :
    ∃ c, ed.call = some c ∧ c.info.resultTy = dc.decl.resultTy := by
  revert mem
  unfold listEdges
  extract_lets nm value
  intro mem
  have deliver : ∀ r leaves, ed ∈ value r e leaves →
      ∃ c, ed.call = some c ∧ c.info.resultTy = dc.decl.resultTy := by
    intro r leaves edge
    simp only [value, decl] at edge
    split at edge
    · rename_i given
      unfold mkEdge at edge
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 edge
      exact ⟨_, rfl, (RootTypes.info_result given).2⟩
    · cases edge
  unfold listedExpr at listed
  split at mem
  · cases mem
  · rename_i x there
    simp only [there, Option.bind_some] at listed
    split at mem
    · rename_i whole
      simp only [whole, Option.some.injEq] at listed
      subst e
      exact deliver _ _ mem
    · rename_i move held
      simp only [held] at listed
      split at mem
      · rename_i yes
        simp only [yes, ↓reduceIte, Option.some.injEq] at listed
        subst e
        exact deliver _ _ mem
      · rename_i no
        simp [no] at listed

theorem list_continuation {R : Reader} {src : SourceProgram} (accepts : R.Accepts src) (reads : R.Reads src)
    {p : SourcePt} (caller : p.caller = none) {st : State (R.setting src)} (state : R.stateAt src (SPt.of p) = some st)
    {fn : SourceFn} (hf : fn ∈ (R.source src).fns) (named : p.fn = fn.name)
    {s0 : Tree} (stands : stmtAt fn.body p.pos = some s0) {es : List Tree} {i : Nat} {second : Bool}
    (stage : listStage? (R.params src) (R.source src) fn.name s0.stmt p.phase = some (es, i, second))
    {e : Tree} {dc : DeclaredCall (R.setting src)} (listed : listedExpr (scopeAt fn p.pos) es i second = some e)
    (decl : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name e = some dc) :
    ∃ q before info after, SymCode.into (R.symbolic src) q = .continuation (SPt.of p) before info after ∧
      info.resultTy = dc.decl.resultTy := by
  obtain ⟨g, hg, named', _, _, ed, mem, at_⟩ := Formed.point_edge accepts reads caller state
  obtain rfl : g = fn := Formed.same_of_nodup_map reads.functionKeys g hg fn hf (named'.symm.trans named)
  subst at_
  have edge := (Formed.edge_from mem).1
  unfold symEdgesOf at edge
  simp only [stands, stage] at edge
  obtain ⟨c, called, typed⟩ := list_call (mem := edge) listed decl
  obtain ⟨q, after, into, _⟩ := Formed.edge_into accepts reads hg mem called
  exact ⟨q, _, _, after, into, typed⟩

/-- Starting with the slots left by argument evaluation, carry each earlier
slot through both waits and the actual prefix of host writes. The result
write itself leaves the frame ready at the next stage. -/
theorem host_slot_values {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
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
    (apart : ∀ j, j < i → ∀ p ∈ writes, p.overlaps (listSlot f.readAct j) = false) :
    Earlier f.readAct i made.store m.store ∧
      m.store.get? (listSlot f.readAct i) = some (env.inputs.hostOutcome g.origin (made.counts g.origin).hostCalls) := by
  obtain ⟨_, _, _, _, _, before, after, first, puts, second, _, _, put⟩ :=
    HostCalls.host_arrived h free ex ready arrives row same
  have mine : f.readAct.1 = s := by
    rw [Others.read_ready (h.lands free ex) ready]
    exact ready_own (h.lands free ex) ready
  rw [Strand.reached_nil straight] at put
  refine ⟨?_, StateProof.get?_put_self put⟩
  intro j lt
  refine (earlier_slot put lt).trans (Eq.trans ?_ (slots j lt))
  have written : after.get? (listSlot f.readAct j) = _ :=
    second.get? (r := .binding f.readAct s!"#list{j}") [] mine
  refine written.trans ((HostCalls.puts_apart _ _ puts ?_).trans
    (first.get? (r := .binding f.readAct s!"#list{j}") [] mine))
  intro p mem
  obtain ⟨q, inWrites, rfl⟩ := List.mem_map.mp mem
  rw [Strand.reached_nil straight]
  exact apart j lt q inWrites

/-- The exact delivered value has the declared type of the list item. -/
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
  obtain ⟨old, written⟩ := host_slot_values h free ex ready arrives row same straight slots apart
  rw [answer] at written
  exact ⟨old, v, written, typed⟩

/-- An operation that delivers its item by a direct jump has no releases
pending. The last ready row of the activation therefore sees the write. -/
theorem goto_arrival {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
    {w : Witness R} {permits : HostPermits} (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} (ex : Execution (R.started src start received) env (m :: prior))
    {s : StrandId} {f : Frame SourcePt} (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    {made : Machine SourcePt} {earlier : List (Machine SourcePt)} {g : Frame SourcePt} {strand : Strand SourcePt}
    {store : Store} {events : List RowEvent} {next : SourcePt}
    (row : CallRow R src prior s f.readAct made earlier g strand store events (.goto next))
    (same : next.caller = g.point.caller) :
    f = { g with point := next } ∧ m.store = store ∧ m.trace = (made.afterRow s store events).trace ∧
      R.Moment src m prior s f m.view [] := by
  obtain ⟨n, sub, step, live, _⟩ := left_by (h.lands free ex) ex ready arrives row
  have ran : execRow strand.reach (Code.rowAt (R.started src start received) g.point g.act) made.store [] =
      .ok store events (.goto next) := row.row
  obtain ⟨st, rest, found, mode, frames, idle, saved, trace⟩ := goto_step row.ready row.running ran step
  rcases List.suffix_cons_iff.mp sub with eq | shorter
  · injection eq with here tail
    subst n
    obtain ⟨_, st', found', _, _, run, callers, top⟩ := ready
    obtain rfl := Option.some.inj (found'.symm.trans found)
    refine ⟨(List.cons.inj (top.symm.trans frames)).1, saved, trace,
      .inr ⟨made, earlier, g, strand, store, events, .goto next, row, rfl, m, prior, List.suffix_refl _, ?_,
        ⟨_, _, _, found', run, top, rfl⟩, ?_, rfl⟩⟩
    · rw [← tail]
      exact Nat.lt_succ_self _
    · intro x between _ after lt
      rw [← tail, List.length_cons] at lt
      exact absurd lt (Nat.not_lt.mpr after)
  · have own : ({ g with point := next } : Frame SourcePt).readAct = f.readAct :=
      (HostCalls.readAct_after g same).trans row.own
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
theorem in_place_put {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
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
    (sc : ScopePlain scope) :
    Earlier f.readAct i made.store m.store ∧
      u.put (listSlot f.readAct i) (some (.owned v)) = some m.store ∧
      events = own ++ [.access { kind := .write, place := listSlot f.readAct i } none] := by
  rw [(goto_arrival h free ex ready arrives row same).2.1]
  obtain ⟨_, _, _, _, _, _, _, found, named', read', item', ⟨_, decl, here, _⟩, _, walk⟩ := called
  cases row.running.symm.trans found
  cases named.symm.trans named'
  cases read.symm.trans read'
  cases item.symm.trans item'
  have reach := newest_reached (execution_suffix _ made earlier ex (row.before.trans (List.suffix_cons _ _)))
  have plain := (machine_plain h.static (fun u src before step => h.contexts.places u _ src before (free u before) step) reach).store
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
    refine ⟨fun j lt => (earlier_slot put lt).trans (slots j lt), put, ?_⟩
    let p := listSlot f.readAct i
    change own ++ RowEvent.ofWrite { kind := .write, place := strand.reached p }
      (strand.reached p) (.owned v) = _
    rw [Strand.reached_nil straight]
    rfl
  · cases ran

/-- Read back the value delivered by the operation at the next ready frame. -/
theorem in_place_written {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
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
    (sc : ScopePlain scope) :
    Earlier f.readAct i made.store m.store ∧
      m.store.get? (listSlot f.readAct i) = some (.owned v) := by
  obtain ⟨slots, put, _⟩ := in_place_put h free ex ready arrives row same named read item shape straight called sc
  exact ⟨slots, StateProof.get?_put_self put⟩

/-- The type-only list interface forgets the identity of the delivered value.
The continuation uses `in_place_written` directly to compare the named result. -/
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
  obtain ⟨slots, written⟩ := in_place_written h free ex ready arrives row same named read item shape straight called sc
  exact ⟨slots, v, written, typed⟩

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
  have plain := (machine_plain h.static (fun u src before step => h.contexts.places u _ src before (free u before) step) reach).store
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
    InPlaceCalls.returned (h.lands free so.execution) covered so row (by intro _ _ _ _; nofun) (by intro _ _; nofun)
      (by intro _ _ _ _ _ _; nofun) (by intro _ _ _ _; nofun) at_ given
  obtain ⟨_, _, _, held, typed⟩ := good.typed
  cases value.symm.trans held
  refine in_place_filled h free so.execution ready arrives row same named read item shape straight called sc ?_
  intro t ht
  rw [types t ht]
  exact StateProof.typedHeld_of_typed h.laws typed

/-- A call with a later arrival did not terminate execution. -/
theorem not_ended {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
    {w : Witness R} {permits : HostPermits} (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} (ex : Execution (R.started src start received) env (m :: prior))
    {s : StrandId} {f : Frame SourcePt} (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    {made : Machine SourcePt} {earlier : List (Machine SourcePt)} {g : Frame SourcePt} {strand : Strand SourcePt}
    {store : Store} {events : List RowEvent} {c : Control SourcePt}
    (row : CallRow R src prior s f.readAct made earlier g strand store events c) :
    ∀ fn args status dest, c ≠ .endExecution fn args status dest := by
  rintro fn args status dest rfl
  obtain ⟨_, _, step, live, _⟩ := left_by (h.lands free ex) ex ready arrives row
  have ran : execRow strand.reach (Code.rowAt (R.started src start received) g.point g.act) made.store [] =
      .ok store events (.endExecution fn args status dest) := row.row
  obtain ⟨_, _, _, _, _, _, _, raw, rfl⟩ := row_step row.ready row.running ran step
  simp only [applyControl] at raw
  split at raw
  · cases raw
  · cases raw
    simp only [commit, Machine.setCounts, HostHistory.emit_ended] at live
    cases live

/-- The two forms of delivery share the source type. Only an operation
needs the symbolic continuation to find the value produced in this row. -/
theorem delivered {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
    {w : Witness R} {permits : HostPermits} (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} (covered : StepStaysCovered) (formed : AcceptedCodeFormed)
    (expressions : EveryDescribed ExpressionsTake)
    (so : DescribedSoFar (R := R) src env start received m prior)
    {s : StrandId} {f : Frame SourcePt} (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    {made : Machine SourcePt} {earlier : List (Machine SourcePt)} {g : Frame SourcePt} {strand : Strand SourcePt}
    {store : Store} {events : List RowEvent} {c : Control SourcePt}
    (row : CallRow R src prior s f.readAct made earlier g strand store events c)
    (noBody : ∀ entry given dests resume, c ≠ .call entry given dests resume)
    {fn : SourceFn} {s0 : Tree} {st : State (R.setting src)} {inputs : SValuation → Prop}
    (here : Here R src made earlier s g strand fn s0 st inputs)
    {pi : PosInfo} (pos : posInfo fn g.point.pos = some pi) (plain : SourceNames.InfoPlain pi)
    (scope : pi.scope = scopeAt fn g.point.pos) (stmt : pi.stmt = s0.stmt)
    {es : List Tree} {i : Nat} {second : Bool} {e value : Tree}
    (stage : listStage? (R.params src) (R.source src) g.point.fn pi.stmt g.point.phase = some (es, i, second))
    (item : es[i]? = some e) {dc : DeclaredCall (R.setting src)}
    (decl : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name e = some dc)
    (listed : listedExpr pi.scope es i second = some value)
    (shape : Code.rowAt (R.code src) g.point g.act =
      listRow (fun q _ => q) (R.params src) (R.source src) g.point g.readAct pi es i second) :
    Filled (R.setting src) f.readAct i made.store m.store ((R.stateParams src).exprTy fn g.point.pos e) := by
  have atStmt := stage
  rw [stmt] at atStmt
  obtain ⟨written, typed⟩ := item_type h.reads here.mem (here.listed h.accepts h.reads).2.2 here.stands atStmt item decl
  obtain ⟨tree, dc', read, head, sc, declared, same⟩ := read_item pos plain stage item written decl listed
  have atPoint := declared
  rw [← here.named] at atPoint
  have ran := row.row
  rcases delivery_row item listed (h.reads.direct _ _) atPoint g.readAct with ⟨_, _, body⟩ | ⟨_, trees, _, target, known, host⟩ | op
  · rw [shape, body] at ran
    exact False.elim (own_execRow_finishes (Q := fun x => c ≠ x) strand.reach
      (OwedRows.callRow_ends_at (fun _ _ _ _ _ _ => noBody _ _ _ _)) ran rfl)
  · have hostShape := shape.trans host
    rw [hostShape] at ran
    have hosted : ∃ fn args waits dest writes next, c = .host fn args waits dest writes next := by
      apply Classical.byContradiction
      intro no
      have over := not_ended h free so.execution ready arrives row
      refine own_execRow_finishes (Q := fun x => c ≠ x) strand.reach ?_ ran rfl
      apply RowFinishes.of_withAtoms
      intro hs
      exact RowFinishes.of_enterTarget noBody (fun a b d l u n eq => no ⟨a, b, d, l, u, n, eq⟩) over
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hosted
    refine host_item (mk := fun q _ => q) (resume := { g.point with phase := afterListed es.length i })
      (fuel := pi.fuel) (trees := trees) h free so.execution ready arrives row target ?_ rfl here.plain sc ?_
    · rw [← row.own]
      exact hostShape
    · intro d found t ht
      cases found.symm.trans known
      rw [same]
      exact Option.some.inj (ht.symm.trans typed)
  · have opShape := shape.trans op
    rw [opShape] at ran
    have jump := own_execRow_finishes
      (Q := fun x => x = .goto { g.point with phase := afterListed es.length i }) strand.reach
      (RowFinishes.of_withExpr fun v => .write _ v _ (.finish _ rfl)) ran
    subst c
    obtain ⟨_, _, state, _, _, take⟩ := call_inputs h free covered formed expressions so row
    rw [scope] at listed
    rw [here.named] at atStmt
    obtain ⟨q, before, info, after, into, result⟩ :=
      list_continuation h.accepts h.reads here.caller state here.mem here.named here.stands atStmt listed declared
    obtain ⟨_, _, at_, given⟩ := take q before info after into (by
      simp only [Control.evaluatesArguments, here.caller])
    refine operation_item h free covered so ready arrives row rfl here.fn_ read head ?_ here.plain sc at_ given ?_
    · exact opShape.trans (by rw [row.own])
    · intro t ht
      rw [result, same]
      exact Option.some.inj (ht.symm.trans typed)

/-- Releases and steps of other strands do not advance this frame beyond
the destination of its scope exit before the next ready arrival. -/
theorem exit_point {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
    {w : Witness R} {permits : HostPermits} (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} (ex : Execution (R.started src start received) env (m :: prior))
    {s : StrandId} {f : Frame SourcePt} (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    {made : Machine SourcePt} {earlier : List (Machine SourcePt)} {g : Frame SourcePt} {strand : Strand SourcePt}
    {store : Store} {events : List RowEvent} {next : SourcePt} {rel : List (Place × (Owned → List ObjId))}
    {names : List String}
    (row : CallRow R src prior s f.readAct made earlier g strand store events (.scopeExit names rel next)) :
    f.point = next := by
  obtain ⟨_, sub, step, _, _⟩ := left_by (h.lands free ex) ex ready arrives row
  have reach := newest_reached (execution_suffix _ made earlier ex (row.before.trans (List.suffix_cons _ _)))
  have own := (Others.read_ready (h.runsAt free reach).toLandsAt row.ready).symm.trans row.own
  obtain ⟨_, _, found, mode, frames, _⟩ :=
    exit_step (ExitHistory.recording (h.runsAt free reach).source) row.ready row.running row.row step
  obtain ⟨_, last, _, top, _⟩ :=
    runs_since (R := w.realized src env start received) (act := f.readAct) found mode frames own prior m ex (h.lands free ex).landed sub ready.1
      fun n rest suffix size frame act there => row.last n rest suffix (by simp only [List.length_cons] at size; omega)
        frame ((Others.read_ready (h.lands free (execution_suffix _ n rest ex (suffix.trans (List.suffix_cons _ _)))) there).trans act) there
  obtain ⟨_, _, now, _, _, _, _, stack⟩ := ready
  cases last.symm.trans now
  exact congrArg Frame.point (List.cons.inj (stack.symm.trans top)).1

/-- A call that enters no body fills its own list slot and preserves all
earlier ones. This uses the expression rules at the machine that made
the call, independently of the rules for returns. -/
theorem _root_.Kernel.listCallsFill : ListCallsFill := by
  intro covered formed roots ways select typed led keys writes expressions others
    R w permits src env start received h free m prior so s f ready arrives made earlier g strand store events c
    row noBody fn s0 es i second e named stands stage item called next
  have prefixSo := soFar_before so row.before
  have reach := newest_reached prefixSo.execution
  have caller := Others.ready_plain (h.runsAt free reach) row.ready
  obtain ⟨strand0, fn0, stmt0, _, _, here⟩ := here_of (h.runsAt free reach) covered (so.before _ row.before) row.ready
    (SiteCode.has_of_ran h.contexts.sites caller row.row)
  have strand0Eq := Option.some.inj (here.at_.symm.trans row.running)
  subst strand0
  have fn0Eq := Option.some.inj (here.fn_.symm.trans named)
  subst fn0
  have stmt0Eq := Option.some.inj (here.stands.symm.trans stands)
  subst stmt0
  obtain ⟨_, _, step, _, _⟩ := left_by (h.lands free so.execution) so.execution ready arrives row
  have source := here.row row.row (fun q eq => here.ordinary (Others.plainReady (h.runsAt free (reach.tail (s := .strand s) step))) step (eq ▸ row.row))
  have phase : g.point.phase ≠ 2 := by
    intro two
    simp [listStage?, two] at stage
  have shape := source.resolve_right (fun h => phase h.1)
  obtain ⟨pi, pos, scope, stmt⟩ : ∃ pi, posInfo fn g.point.pos = some pi ∧
      pi.scope = scopeAt fn g.point.pos ∧ pi.stmt = s0.stmt := by
    unfold posInfo
    rw [stands, Option.map_some]
    exact ⟨_, rfl, rfl, rfl⟩
  have plain := SourceNames.posInfo_plain (h.contexts.names.source _ here.mem) pos
  rw [← stmt] at stage
  unfold sourceRowOf sourceRowWith at shape
  simp only [caller, named, pos, stage] at shape
  have actual : Code.rowAt (R.code src) g.point g.act =
      listRow (fun q _ => q) (R.params src) (R.source src) g.point g.readAct pi es i second := by
    rw [here.own]
    exact shape
  cases listed : listedExpr pi.scope es i second with
  | none =>
    obtain ⟨move, hold⟩ := holding (prm := R.params src) (src := R.source src) (pt := g.point) item listed g.readAct
    have ran := row.row
    rw [actual, hold] at ran
    obtain ⟨rel, rfl⟩ := own_execRow_finishes
      (Q := fun x => ∃ rel, x = .scopeExit [] rel { g.point with phase := 20 + 2 * i + 1 }) strand.reach
      (AtomicInside.of_holdRow (fun rest => ⟨rest, rfl⟩)) ran
    have impossible := congrArg SourcePt.phase ((exit_point h free so.execution ready arrives row).symm.trans next)
    change 20 + 2 * i + 1 = afterListed es.length i at impossible
    unfold afterListed at impossible
    split at impossible <;> omega
  | some value =>
    obtain ⟨dc, decl⟩ := Option.isSome_iff_exists.mp called
    obtain ⟨earlierSlots, v, stored, fit⟩ := delivered h free covered formed
      (expressions covered formed roots ways select typed referentsKnown led keys writes others)
      so ready arrives row noBody here pos plain scope stmt stage item decl listed actual
    exact ⟨earlierSlots, .owned v, stored, fit⟩

end Kernel.DescribeProof.ListCalls
