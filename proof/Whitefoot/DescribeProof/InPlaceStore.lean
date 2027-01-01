module

public import Whitefoot.DescribeProof.Forms.SecondOperands
public import Whitefoot.DescribeProof.Forms.HandleSlot
public import Whitefoot.DescribeProof.Forms.ReferencesHome
public import Whitefoot.DescribeProof.Forms.Returning.Aside
public import Whitefoot.DescribeProof.ReturnSlots
public import Whitefoot.DescribeProof.InPlaceScopes

/-!
# The store between an operation and the next arrival (#2192)

A jump, join or scope exit keeps the objects held by the strand. After
accounting for pending releases, the strand can therefore use the same
readable roots through the wait for its next row.
-/

@[expose] public section


namespace Kernel.DescribeProof.InPlaceCalls

open ReadyArrivalsProof FormsProof Arrivals StrandLocal Others

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {m made n : Machine SourcePt} {prior earlier : List (Machine SourcePt)} {s : StrandId}
  {f g : Frame SourcePt} {strand st : Strand SourcePt} {store : Store} {events : List RowEvent}
  {ctl : Control SourcePt} {roots : List String} {dst : SourcePt}

private theorem holding_after (bare : made.unrecorded = made) (row : CallRow R src prior s f.readAct made earlier g strand store events ctl)
    (leads : Leads [] roots dst ctl)
    (step : stepBy (R.started src start received) env made s = some n) (found : n.strand? s = some st) :
    st.holding = strand.holding := by
  obtain ⟨sid, _, _, _, _, _, _, _, raw, rfl⟩ := bare_step bare row.ready row.running row.row step
  rw [ExitOthers.commit_strand?] at found
  have holds : ∀ (u : Machine SourcePt) (x : Strand SourcePt), (u.setStrand x).strand? s = some st →
      u.strands = made.strands → x.id = s → x.holding = strand.holding →
      st.holding = strand.holding := by
    intro u x there same id held
    have before : u.strand? s = some strand := by
      unfold Machine.strand?
      rw [same]
      exact row.running
    obtain rfl := Option.some.inj (there.symm.trans (FrameStep.strand?_setStrand_self u id before))
    exact held
  have kept := Machine.afterRow_strands made s store events
  rcases leads with ⟨rfl | rfl, _⟩ | ⟨rel, rfl⟩ <;> simp only [applyControl] at raw
  · injection raw with raw _
    subst raw
    exact holds _ _ found kept sid rfl
  · injection raw with raw _
    subst raw
    exact holds _ _ found kept sid rfl
  · split at raw
    · injection raw with raw _
      subst raw
      cases roots with
      | nil => exact holds _ _ found kept sid rfl
      | cons => exact holds _ _ found ((Machine.emit_strands _ _ _).trans kept) sid rfl
    · cases raw

theorem operation_since {w : Witness R} {permits : HostPermits}
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (m :: prior))
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    (row : CallRow R src prior s f.readAct made earlier g strand store events ctl)
    (leads : Leads [] roots dst ctl)
    (sub : (n :: made :: earlier) <:+ (m :: prior))
    (step : stepBy (R.started src start received) env made s = some n) (found : n.strand? s = some st) :
    f.point = dst ∧ SameOn (Readable id s strand.holding) (n.store.emptied st.owedPlaces) m.store := by
  rw [← holding_after (reached_bare (newest_reached (execution_suffix _ made earlier ex
    (row.before.trans (List.suffix_cons _ _))))) row leads step found]
  have empty : ∀ z : Strand SourcePt, z.pending = [] → z.owedPlaces = [] := by
    intro z none_
    rw [owedPlaces_eq, none_]
    rfl
  by_cases once : GoesAtOnce ctl
  · have reach := newest_reached (execution_suffix _ made earlier ex (row.before.trans (List.suffix_cons _ _)))
    obtain ⟨z, k, callers, here, mode, frames, act, plain⟩ :=
      runs_after (reached_bare reach) row.ready row.running row.row step once
    obtain rfl := Option.some.inj (found.symm.trans here)
    have own := (read_ready (h.runsAt free reach).toLandsAt row.ready).symm.trans row.own
    obtain ⟨last, atLast, _, stack, _, _, same⟩ :=
      store_since (R := w.realized src env start received) here mode frames plain prior m ex (h.lands free ex).landed sub ready.1
        fun x rest suffix size there => row.last x rest suffix (by simp only [List.length_cons] at size; omega)
          k ((read_ready (h.lands free (execution_suffix _ x rest ex
            (suffix.trans (List.suffix_cons _ _)))) there).trans (act.trans own)) there
    obtain ⟨_, _, now, _, pending, _, _, top⟩ := ready
    cases atLast.symm.trans now
    rw [empty _ pending] at same
    refine ⟨?_, same⟩
    have eq := (List.cons.inj (top.symm.trans stack)).1
    rw [eq]
    rcases leads with ⟨rfl | rfl, _⟩ | ⟨rel, rfl⟩
    · obtain ⟨_, _, atStep, _, next, _⟩ := goto_step row.ready row.running row.row step
      cases here.symm.trans atStep
      exact congrArg Frame.point (List.cons.inj (frames.symm.trans next)).1
    · cases once
    · obtain ⟨_, _, atStep, _, next, _⟩ :=
        exit_step (ExitHistory.recording (h.runsAt free reach).source) (reached_bare reach) row.ready row.running row.row step
      cases here.symm.trans atStep
      exact congrArg Frame.point (List.cons.inj (frames.symm.trans next)).1
  · have join : ctl = .join dst := by
      rcases leads with ⟨rfl | rfl, _⟩ | ⟨rel, rfl⟩
      · exact absurd True.intro once
      · rfl
      · exact absurd True.intro once
    subst ctl
    obtain ⟨_, _, here, _, _, frame, same, _⟩ := joined_since (h.lands free ex) ex ready arrives row sub
    obtain ⟨_, _, atStep, _, _, pending, _⟩ := join_step row.ready row.running row.row step
    cases found.symm.trans here
    cases found.symm.trans atStep
    rw [empty _ pending]
    exact ⟨congrArg Frame.point frame, same⟩

/-- Once owed releases have been accounted for, every slot of this
activation is readable through the intervening steps, including a wait. -/
theorem operation_slots_since {w : Witness R} {permits : HostPermits}
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (m :: prior))
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    (row : CallRow R src prior s f.readAct made earlier g strand store events ctl)
    (leads : Leads [] roots dst ctl)
    (sub : (n :: made :: earlier) <:+ (m :: prior))
    (step : stepBy (R.started src start received) env made s = some n) (found : n.strand? s = some st) :
    f.point = dst ∧ ∀ name, m.store.get? (Place.binding f.readAct name) =
      (n.store.emptied st.owedPlaces).get? (Place.binding g.readAct name) := by
  obtain ⟨point, same⟩ := operation_since h free ex ready arrives row leads sub step found
  refine ⟨point, fun name => ?_⟩
  rw [row.own]
  have lands := h.lands free ex
  have mine : f.readAct.1 = s := by
    rw [read_ready lands ready]
    exact ready_own lands ready
  exact same.get? (r := .binding f.readAct name) [] mine

variable {w : Witness R} {permits : HostPermits} {fn : SourceFn} {s0 : Tree}
  {initial S : State (R.setting src)} {inputs args out : SValuation → Prop} {a b : ArrivalAt (R.setting src)}
  {d : SymEdge (R.setting src)} {first : List (Act (R.setting src))} {aside : List String}

/-- A root read after cleanup is either at this activation's own binding
or was already readable at the start of the row. -/
theorem operation_store {own extra : List String} (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (m :: prior))
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    (row : CallRow R src prior s f.readAct made earlier g strand store events ctl)
    (here : Here R src made earlier s g strand fn s0 initial inputs)
    (kept : OthersKeep R src env made earlier)
    (going : GoingCut R src made earlier s g S args (some a) strand.reach d store events ctl
      first own extra roots aside b out)
    (fromRow : ∀ r ∈ (S.applyAll first).roots, referentBinding r.1 = none ∨ ∃ y ∈ initial.roots, y.1 = r.1) :
    f.point = d.dst ∧ (OwnPlaces g.readAct (S.applyAll first) b →
      SameOn (ReadUnder ((S.applyAll first).applyAll ((extra ++ roots).map Act.leave)) b) b.store m.store) := by
  have before := execution_suffix _ made earlier ex (row.before.trans (List.suffix_cons _ _))
  have reach := newest_reached before
  have recording := ExitHistory.recording (h.runsAt free reach).source
  obtain ⟨n, sub, step, _⟩ := left_by (h.lands free ex) ex ready arrives row
  obtain ⟨z, _, found, _, _, _, beside⟩ :=
    end_step recording (reached_bare reach) row.ready row.running here.reach_plain row.row step going.toGoingFrom
  obtain ⟨dst, same⟩ := operation_since (roots := own ++ roots) h free ex ready arrives row going.leads sub step found
  refine ⟨dst, fun places => ?_⟩
  have ended : ∀ x ∈ goneNames S d own roots,
      ∀ y ∈ ((S.applyAll first).applyAll ((extra ++ roots).map Act.leave)).roots, y.1 ≠ x := by
    intro x mem
    have off := (mem_gone.mp mem).2
    rw [← State.applyAll_append]
    rw [going.ordered] at off
    exact off
  refine (end_same (extra := extra) (gone := extra ++ roots) beside (fun _ mem => List.mem_append_left _ mem)
    going.left.apart ended places).trans (sameOn_fewer same ?_)
  have mine : g.readAct.1 = s := by rw [here.own]; exact ready_own (h.runsAt free reach).toLandsAt row.ready
  obtain ⟨_, z, foundZ, _, _, _, callers, frames⟩ := row.ready
  obtain rfl := Option.some.inj (row.running.symm.trans foundZ)
  rintro x (⟨k, rfl⟩ | ⟨y, mem, p, at_, root⟩)
  · exact True.intro
  rw [← root]
  rw [← State.applyAll_append] at mem
  rw [going.places] at at_
  rcases fromRow y (left_roots mem).1 with own | ⟨r, hr, eq⟩
  · rw [reading_place own] at at_
    obtain rfl := Option.some.inj at_
    exact mine
  · rw [← eq] at at_
    exact placed_readable (R := R) (src := src) (f := g) (state := initial)
      (stores_within (h.lands free before) before) mine
      (fun o no => kept.apart s g _ callers o foundZ frames no initial here.state) r hr p at_

open _root_.Kernel.DescribeProof.Formed (liveEdges walkLeaves)

/-- The marker for an outcome or a scrutinee is private at the cut
immediately after the operation. Operand evaluation only removes references,
and the plain store at this cut excludes both targets and support places in
the reserved binding. Changing the history to the prefix history is harmless. -/
theorem operation_spares (h : DescribePremises w permits src env start received)
    (known : CodeKnown R src) (plain : made.Plain)
    (here : Here R src made earlier s g strand fn s0 initial inputs)
    (others : OthersKeep R src env made earlier)
    {q : SPt} {info : CallInfo (R.setting src)} {after : List (Act (R.setting src))}
    (at_ : ArgumentsAt R src made earlier s g q first info after initial inputs a args)
    (operands : Formed.OperandActs first) {next : Row SourcePt}
    (path : RowPrefix strand.reach (Code.rowAt (R.code src) g.point g.act) made.store next a.store events)
    {name : String} (reserved : name ∈ temporaryStarts) (pos : SPos) :
    let b := { a with history := R.history src (made.afterRow s a.store events).trace }
    b.place (binderName name pos) = some (Place.binding g.readAct (binderName name pos)) ∧
    Spares (callContinuation (R.setting src) (initial.applyAll first) info) g.readAct b (binderName name pos) := by
  change a.place (binderName name pos) = some (Place.binding g.readAct (binderName name pos)) ∧ _
  refine ⟨by rw [at_.place]; exact reading_place (binder_own _ _), ?_⟩
  obtain ⟨_, pre, formed, _⟩ := continuation_formed h.accepts h.reads known at_
  have cov := acts_covered h.laws at_.taken here.wellFormed pre here.admits
  have refs := eaten_references at_.taken operands cov.2
  have before := caller_roots h.laws operands.rootless cov.1 formed
  have clean := (prefix_plain (SiteCode.rowAt_plain h.contexts.names g.point g.act) plain.store path).2.1
  intro y mem p atPlace v get ref
  change a.place y.1 = some p at atPlace
  obtain ⟨old, member, eq⟩ := before y mem
  rw [at_.place, ← eq] at atPlace
  have home := others.placed s g here.ready initial here.state old member p atPlace
    (.inr ⟨v, refs p v get ref, ref⟩)
  refine ⟨by rw [home, eq] <;> rfl, fun target inside => ?_⟩
  exact open_root (acting_reserved reserved pos) (clean.get get target (List.mem_append.mpr inside))

/-- At a listed operation the destination is the next stage of this
activation. The operation walk fixes the value, and the shared stage rule
carries its name and the earlier names through the remaining acts. -/
theorem operation_list_slots (h : DescribePremises w permits src env start received)
    (known : CodeKnown R src) (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (m :: prior))
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    {xs : List Tree} {i : Nat} {second : Bool}
    (stage : listStage? (R.params src) (R.source src) fn.name s0.stmt g.point.phase = some (xs, i, second))
    (row : CallRow R src prior s f.readAct made earlier g strand store events
      (.goto { g.point with phase := afterListed xs.length i }))
    (here : Here R src made earlier s g strand fn s0 initial inputs)
    {stmt e : Tree} {scope : List (String × String)} {fuel : Nat}
    (read : statementRead (R.params src) (R.source src) fn g.point = some (stmt, scope, fuel))
    (item : (rowExprs stmt).head? = some e)
    (shape : Code.rowAt (R.code src) g.point g.act =
      withExpr (R.params src) (R.source src) g.readAct scope fuel e fun value =>
        .write (listSlot f.readAct i) value (.finish (.goto { g.point with phase := afterListed xs.length i })))
    (sc : ScopePlain scope)
    {c : SymCall (R.setting src)}
    (live : d ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) fn) (source : d.src = g.point)
    (edge : d ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn g.point)
    (call : d.call = some c)
    (original : ∃ x, xs[i]? = some x ∧
      (declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name x).isSome = true)
    {a1 a2 : ArrivalAt (R.setting src)}
    (at_ : ArgumentsAt R src made earlier s g d.callPoint d.acts c.info (walkLeaves d c.after).2 initial inputs a1 args)
    {targs : List String} {own : List RowEvent} {r : Owned}
    (called : CalledInPlace R src made s g c.info.callee targs a1.store own r)
    {result : RootEntry (R.setting src).toRelSetting}
    (typed : ResultEntry (R.setting src) c.info result) (value : result.held = .owned r)
    (taken : ActsTaken (R.setting src) (callContinuation (R.setting src) (initial.applyAll d.acts) c.info)
      (walkLeaves d c.after).2 a2 b (FromCall (initial.applyAll d.acts) c.info a1 a2 (.owned r) args) out)
    {v : SValuation} (admitted : out v) :
    slotsAgree (R.setting src)
      ((callContinuation (R.setting src) (initial.applyAll d.acts) c.info).applyAll
        (walkLeaves d c.after).2).readMeasures v (R.reading src m prior s f) f.readAct
      (hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src)
        (Code.rowAt (R.code src) f.point f.act) f.point f.readAct) = true := by
  have point : f.point = { g.point with phase := afterListed xs.length i } :=
    congrArg Frame.point (ListCalls.goto_arrival h free ex ready arrives row rfl).1
  obtain ⟨old, written⟩ := ListCalls.in_place_written h free ex ready arrives row rfl
    here.fn_ read item shape here.plain called sc
  have listed := (CallLanding.stage_call_lands here.caller here.stands edge call stage original).2
  refine delivered_list_slots (prior := prior) (a2 := a2) (b := b) (out := out) h known row.own stage point live source
    listed at_ typed here old (written.trans (congrArg some value.symm)) ?_ admitted
  rw [value]
  exact taken

/-- A list stage or a deferred return ends with an owned slot write. A reference
recorded before it cannot select the reserved destination. -/
theorem slot_write_valid {name : String} {act : ActId} {own : List RowEvent}
    (un : Unreferred m.trace (.binding act name)) (recording : made.record = true)
    (trace : m.trace = (made.afterRow s store events).trace)
    (last : events = own ++ [.access { kind := .write, place := Place.binding act name } none])
    (u : Store) (root : Root) :
    refValid m.trace root = refValid (made.afterRow s u own).trace root := by
  let o := ({ made with store := store } : Machine SourcePt).originOf s
  have pushed : m.trace = (made.afterRow s u own).trace.push
      ⟨s, Creation.written (Place.binding act name), o, false⟩ := by
    rw [trace, last, afterRow_more recording, afterRow_events, afterRow_events]
    apply Array.ext'
    simp [Creation.written, RowEvent.toEvKind, o]
  rw [pushed] at un ⊢
  apply valid_write_apart
  intro j ts base found
  have quiet : OtherSteps.Unbinding (⟨s, Creation.written (Place.binding act name), o, false⟩ : Event) :=
    fun _ _ _ h => nomatch h
  exact last_apart un ((OtherSteps.last_unbinding quiet).trans found)

/-- The validity comparison at the operation prefix survives writing a
reserved result slot. Use the actual row before any owed releases. -/
theorem slot_write_valid_as
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) made)
    (ran : execRow strand.reach (Code.rowAt (R.code src) g.point g.act) made.store [] = .ok store events ctl)
    {name : String} (reserved : ¬ OpenName name) {own : List RowEvent}
    (last : events = own ++ [.access { kind := .write, place := Place.binding g.readAct name } none])
    (valid : ValidAs made s g.readAct own S a) :
    ValidAs made s g.readAct events S a := by
  have plain := BoundRoots.reached_plain h free reach
  have un := row_unreferred (f := g) (strand := strand) h.static plain ran reserved (s := s) (act := g.readAct)
  have logged := ExitHistory.recording (h.runsAt free reach).source
  intro r mem
  have same := slot_write_valid (m := made.afterRow s store events) (s := s) (store := store)
    un logged rfl last store (.binding g.readAct r.1)
  rw [afterRow_events, afterRow_events] at same
  exact (valid r mem).trans same.symm

/-- Replaying the operation with a final control isolates the operand
events. A held binding can occur inside the offset of a borrow. -/
theorem operation_spends {reach : StrandReach} {prm : RowParams} {src : Source}
    {act : ActId} {scope : List (String × String)} {fuel : Nat} {e : Tree}
    {σ : StateSetting} {sp : SourceStateParams σ} {caller : String} {dc : DeclaredCall σ}
    {x y : String} (straight : reach.redirect = []) (there : scope.lookup x = some y)
    (used : ∃ a ∈ operandsOf e, UsesSlot x a)
    (decl : declaredCall? prm sp src caller e = some dc) (inside : dc.endsRow = false)
    (ctl : Control SourcePt) :
    Spends reach (.binding act y)
      (withExpr prm src act scope fuel e fun _ => Row.finish ctl) := by
  rcases declared_cases decl with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ |
    ⟨ck, _, _, _, _, _, kids, _, resolved, _⟩
  · cases inside
  · cases inside
  simp only [operandsOf, kids] at used
  simp only [withExpr, kids, resolved]
  refine spends_slots straight there used fun hs => ?_
  split
  · unfold fromResult
    split
    · exact quiet_finish _
    · exact quiet_outside _
  · exact quiet_outside _

/-- Relate the expression actually called to each operand saved by this move. -/
theorem second_operation_uses {scope : List (String × String)} {original x e : Tree}
    {move : PartMove} {z : String × Tree} (moved : partMove? scope original = some move)
    (kids : RowKids x original) (W : RootTypes.Written x)
    (item : (rowExprs move.stmt).head? = some e) (held : z ∈ move.held) :
    ∃ a ∈ operandsOf e, UsesSlot z.1 a := by
  have used := second_operands moved kids W z held
  have head : (rowExprs move.stmt).headD x = e := by
    cases rows : rowExprs move.stmt with
    | nil => rw [rows] at item; cases item
    | cons a as => rw [rows] at item; exact Option.some.inj item
  rw [head] at used
  exact used

/-- The operation consumes each held operand in the rewritten expression.
Only the events after the operation need a separate no-binding argument.
This applies to both a listed item and an ordinary second row. -/
theorem operation_held_unselected (index : Option Nat)
    (here : Here R src made earlier s g strand fn s0 initial inputs)
    {callee : String} {targs : List String} {u : Store} {own : List RowEvent} {v : Owned}
    (called : CalledInPlace R src made s g callee targs u own v)
    {original x : Tree} {move : PartMove} {name : String × String}
    (moved : partMove? (scopeAt fn g.point.pos) original = some move)
    (kids : RowKids x original) (W : RootTypes.Written x)
    (rewritten : ∃ fuel, statementRead (R.params src) (R.source src) fn g.point =
      some (move.stmt, move.savedNames g.point.pos index ++ scopeAt fn g.point.pos, fuel))
    (member : name ∈ move.savedNames g.point.pos index) (recorded : made.record = true)
    {suffix : List RowEvent} (later : ∀ ev ∈ suffix, ¬ Binds ev) :
    Unselected (made.emit s ((own ++ suffix).map RowEvent.toEvKind)).trace (.binding g.readAct name.2) := by
  obtain ⟨_, _, stmt, scope, fuel, e, _, running, named, read, item, ⟨_, decl, inside, _⟩, _, walk⟩ := called
  cases here.at_.symm.trans running
  cases here.fn_.symm.trans named
  obtain ⟨_, eq⟩ := rewritten
  obtain ⟨stmtEq, rest⟩ := Prod.mk.inj (Option.some.inj (eq.symm.trans read))
  have scopeEq := (Prod.mk.inj rest).1
  subst stmt
  subst scope
  obtain ⟨z, held, rfl⟩ := List.mem_map.1 member
  have used := second_operation_uses moved kids W item held
  have lookup : (move.savedNames g.point.pos index ++ scopeAt fn g.point.pos).lookup z.1 =
      some (binderName (saveKey index z.1) g.point.pos) := by
    cases index with
    | none => exact held_lookup (move := move) (scope := scopeAt fn g.point.pos) g.point.pos held
    | some i =>
      exact listed_lookup (move := move) (scope := scopeAt fn g.point.pos)
        (listedItem (scopeAt fn g.point.pos) i x) g.point.pos held
  have spends := operation_spends (act := g.readAct) (fuel := fuel) here.reach_plain
    lookup used decl inside (.ret [])
  have ran := walk (fun _ => .finish (.ret [])) []
  simp only [execRow, List.nil_append] at ran
  obtain ⟨pre, val, more, splitAt, quiet⟩ := spends _ _ _ _ _ ran
  rw [splitAt, List.append_assoc, List.cons_append]
  refine unselected_emit recorded rfl rfl rfl rfl ?_
  intro ev mem
  exact (List.mem_append.1 mem).elim (quiet ev) (later ev)

/-- A nonlisted second row reads the rewritten statement and the bindings
introduced by its holding row. Its later events may include releases. -/
theorem second_operation_spent (h : DescribePremises w permits src env start received)
    (here : Here R src made earlier s g strand fn s0 initial inputs)
    (unlisted : listStage? (R.params src) (R.source src) fn.name s0.stmt g.point.phase = none)
    {callee : String} {targs : List String} {u : Store} {own : List RowEvent} {v : Owned}
    (called : CalledInPlace R src made s g callee targs u own v)
    {x : Tree} {move : PartMove} {name : String × String}
    (moved : partMove? (scopeAt fn g.point.pos) s0.stmt = some move)
    (kids : RowKids x s0.stmt) (member : name ∈ move.names g.point.pos)
    (recorded : made.record = true) {suffix : List RowEvent} (later : ∀ ev ∈ suffix, ¬ Binds ev) :
    Unselected (made.emit s ((own ++ suffix).map RowEvent.toEvKind)).trace (.binding g.readAct name.2) := by
  obtain ⟨pi, info, st, sc⟩ : ∃ pi, posInfo fn g.point.pos = some pi ∧ pi.stmt = s0.stmt ∧
      pi.scope = scopeAt fn g.point.pos := by
    unfold posInfo
    rw [here.stands]
    exact ⟨_, rfl, rfl, rfl⟩
  have inRow : x ∈ rowExprs s0.stmt := by rw [kids.rows]; exact List.mem_cons_self
  have W := RootTypes.row_written (RootTypes.root_of (RootTypes.stmt_derived h.reads here.mem here.stands)) inRow
  have ordinary : ¬ (stagedList? (R.params src) (R.source src) fn.name s0.stmt).isSome = true := by
    intro active
    obtain ⟨_, _, _, _, _, _, _, running, named, read, _⟩ := called
    cases here.at_.symm.trans running
    cases here.fn_.symm.trans named
    simp only [statementRead, info, Option.bind_eq_bind, Option.bind_some, here.named, st, unlisted,
      active, ↓reduceIte] at read <;> cases read
  refine operation_held_unselected none here called moved kids W ⟨pi.fuel, ?_⟩ member recorded later
  simp only [statementRead, info, Option.bind_eq_bind, Option.bind_some, here.named, st, unlisted,
    ite_eq_right ordinary, sc, moved]
  <;> rfl

/-- At a rewritten list stage the names come from the original item's
part move. Only the owned slot write follows the operand events. -/
private theorem listed_spent (h : DescribePremises w permits src env start received)
    (here : Here R src made earlier s g strand fn s0 initial inputs)
    {xs : List Tree} {i : Nat} {second : Bool}
    (stage : listStage? (R.params src) (R.source src) fn.name s0.stmt g.point.phase = some (xs, i, second))
    {callee : String} {targs : List String} {u : Store} {own : List RowEvent} {v : Owned}
    (called : CalledInPlace R src made s g callee targs u own v)
    (recorded : made.record = true) (trace : m.trace = (made.afterRow s store events).trace)
    (last : events = own ++ [.access { kind := .write, place := listSlot g.readAct i } none])
    {x : Tree} {move : PartMove} {name : String × String}
    (found : xs[i]? = some x)
    (moved : partMove? (scopeAt fn g.point.pos) (.node "return_stmt" [x]) = some move)
    (member : name ∈ move.savedNames g.point.pos (some i)) :
    Unselected m.trace (.binding g.readAct name.2) := by
  obtain ⟨pi, info, st, sc⟩ : ∃ pi, posInfo fn g.point.pos = some pi ∧ pi.stmt = s0.stmt ∧
      pi.scope = scopeAt fn g.point.pos := by
    unfold posInfo
    rw [here.stands]
    exact ⟨_, rfl, rfl, rfl⟩
  obtain ⟨returns, exprs, _⟩ := EntryCalls.stage_facts stage
  have inRow : x ∈ rowExprs s0.stmt := by
    rw [SourceStarts.return_rows returns, ← exprs]
    exact List.mem_of_getElem? found
  have W := RootTypes.row_written (RootTypes.root_of (RootTypes.stmt_derived h.reads here.mem here.stands)) inRow
  have kids : RowKids x (.node "return_stmt" [x]) := .returns _ (by simp [W.prod])
  rw [trace, afterRow_events, last]
  refine operation_held_unselected (some i) here called moved kids W ⟨pi.fuel, ?_⟩ member recorded ?_
  · simp only [statementRead, info, Option.bind_eq_bind, Option.bind_some, here.named, st, stage, found,
      sc, listedItem, moved] <;> rfl
  · intro ev mem
    obtain rfl := List.mem_singleton.1 mem
    exact id

/-- Compare a held operand at the point of its leave. The reference
records and the exclusion of the temporary must use the same trace. -/
theorem spent_history_left {σ : StateSetting} {first current : State σ}
    {b : ArrivalAt σ} {act : ActId} {t : History} {x : String}
    (before : RootsFrom first current) (bound : RefsLast first act t b)
    (valid : ∀ root, σ.refValid b.history root = refValid t root)
    (loc : b.place x = some (Place.binding act x)) (off : Unselected t (.binding act x)) :
    historyLeft current b b x = true := by
  refine history_left_at_return fun y mem _ p atPlace v get ref ok q sel => ?_
  obtain ⟨y', prev, eq⟩ := before y mem
  rw [← eq] at atPlace
  obtain ⟨rfl, recordedAt⟩ := bound y' prev p atPlace v get ref
  rw [valid] at ok
  obtain ⟨j, isLast⟩ := recordedAt ok
  rw [ArrivalAt.leaving, loc]
  exact fun hit => off _ j _ _ isLast ok q sel (List.mem_singleton.1 hit)

/-- A listed operation delivers into the reserved slot without changing
the other roots. The remaining history obligation concerns only the
operands actually consumed by the rewritten item. -/
theorem operation_list_receives (h : DescribePremises w permits src env start received)
    (known : CodeKnown R src) (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (m :: prior))
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    {xs : List Tree} {i : Nat} {second : Bool}
    (stage : listStage? (R.params src) (R.source src) fn.name s0.stmt g.point.phase = some (xs, i, second))
    (row : CallRow R src prior s f.readAct made earlier g strand store events
      (.goto { g.point with phase := afterListed xs.length i }))
    (here : Here R src made earlier s g strand fn s0 initial inputs)
    {stmt e : Tree} {scope : List (String × String)} {fuel : Nat}
    (read : statementRead (R.params src) (R.source src) fn g.point = some (stmt, scope, fuel))
    (item : (rowExprs stmt).head? = some e)
    (shape : Code.rowAt (R.code src) g.point g.act =
      withExpr (R.params src) (R.source src) g.readAct scope fuel e fun value =>
        .write (listSlot f.readAct i) value (.finish (.goto { g.point with phase := afterListed xs.length i })))
    (sc : ScopePlain scope)
    {c : SymCall (R.setting src)}
    (live : d ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) fn) (source : d.src = g.point)
    (edge : d ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn g.point)
    (call : d.call = some c)
    (original : ∃ x, xs[i]? = some x ∧
      (declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name x).isSome = true)
    {a1 : ArrivalAt (R.setting src)}
    (at_ : ArgumentsAt R src made earlier s g d.callPoint d.acts c.info (walkLeaves d c.after).2 initial inputs a1 args)
    (others : OthersKeep R src env made earlier) :
    Receives R src m prior s f made earlier g d c initial a1 args := by
  intro own r targs called b S vs T _ result typed held _ follow
  obtain ⟨_, _, trace, moment⟩ := ListCalls.goto_arrival h free ex ready arrives row rfl
  obtain ⟨_, put, last⟩ := ListCalls.in_place_put h free ex ready arrives row rfl
    here.fn_ read item shape here.plain called sc
  have same : SameOn (· ≠ (listSlot f.readAct i).root) b.store m.store := sameOn_put put
  have land := (CallLanding.stage_call_lands here.caller here.stands edge call stage original).1
  obtain ⟨_, pre, formed, _⟩ := continuation_formed h.accepts h.reads known at_
  have cov := acts_covered h.laws at_.taken here.wellFormed pre here.admits
  have refs := eaten_references at_.taken land.arguments.operands cov.2
  have before := caller_roots h.laws land.arguments.rootless cov.1 formed
  have reach := newest_reached ex
  have logged := ExitHistory.recordedAt (h.runsAt free reach).source
  have plain := BoundRoots.reached_plain h free reach
  have madeReach := newest_reached (execution_suffix _ made earlier ex (row.before.trans (List.suffix_cons _ _)))
  have recorded := ExitHistory.recording (h.runsAt free madeReach).source
  have valid (root : Root) : (R.setting src).refValid b.history root = refValid m.trace root :=
    (h.validity _ _).1.trans (slot_write_valid (reserved_unreferred (act := f.readAct) plain
      (list_name_reserved i)) recorded trace last a1.store root).symm
  have place : b.place = (R.reading src made earlier s g).place := at_.place
  have apart : ∀ y ∈ initial.roots, ∀ p, b.place y.1 = some p → p.root ≠ (listSlot f.readAct i).root := by
    intro y mem p loc
    rw [place] at loc
    rw [← row.own]
    exact ListStage.slot_unplaced h others here i y mem p loc
  have whole : ∀ y ∈ initial.roots, ∀ p, b.place y.1 = some p → ∀ v, m.store.get? p = some v →
      v.targets.isNone = false → p = .binding f.readAct y.1 := by
    intro y mem p loc v get ref
    have old := refs p v ((same.get? p.path (apart y mem p loc)).symm.trans get) ref
    rw [place] at loc
    rw [← row.own]
    exact others.placed s g here.ready initial here.state y mem p loc (.inr ⟨v, old, ref⟩)
  have bound : RefsLast initial f.readAct m.trace b := placed_refs logged same apart whole
  obtain ⟨none, old, out, taken, versions⟩ := listed_leaves (a2 := b) h known stage at_ here land
    (fun x move name found moved member _ => by
      have off : Unselected m.trace (.binding f.readAct name.2) := by
        rw [← row.own]
        exact listed_spent h here stage called recorded trace (by rw [row.own]; exact last) found moved member
      obtain ⟨⟨z, _⟩, _, rfl⟩ := List.mem_map.1 member
      have loc : b.place (binderName (listedKey i z) g.point.pos) =
          some (Place.binding f.readAct (binderName (listedKey i z) g.point.pos)) := by
        rw [place, ← row.own]
        exact reading_place (binder_own _ _)
      exact spent_history_left before bound valid loc off) follow
  refine ⟨b, out, m.view, [], taken, ⟨rfl, rfl, rfl, fun _ _ _ _ => rfl⟩, moment, ?_,
    fun _ _ _ _ mem => absurd mem List.not_mem_nil⟩
  rw [none]
  refine taken_result (S := T) h.validity (fun _ _ => valid _) logged same
    (fun _ eq => nomatch eq) ?_ ?_ ?_ (fun _ mem => absurd mem List.not_mem_nil) versions ?_
  · intro y mem p loc
    obtain ⟨y', prev, eq⟩ := old y mem
    rw [← eq] at loc
    exact apart y' prev p loc
  · intro y mem p loc
    obtain ⟨y', prev, eq⟩ := old y mem
    rw [← eq] at loc ⊢
    exact whole y' prev p loc
  · intro x v get _ q mem
    have member : q ∈ v.places := List.mem_append_left _ (by cases v <;> exact mem)
    have open_ := plain.store (.binding f.readAct x) v get q member
    exact fun eq => list_name_reserved i (open_.named f.readAct _ eq)
  · intro v hv _
    exact operation_list_slots h known free ex ready arrives stage row here read item shape sc live source
      edge call original at_ called typed held taken hv

/-- Finish the acts of a statement that resumes after an operation, with
the slot comparison for its destination. The edge used for the row proof and
the original call edge share a destination and the same scope ends. -/
theorem operation_walk_order {own extra : List String} (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) (known : CodeKnown R src)
    (ex : Execution (R.started src start received) env (m :: prior))
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    (row : CallRow R src prior s f.readAct made earlier g strand store events ctl)
    (here : Here R src made earlier s g strand fn s0 initial inputs)
    (kept : OthersKeep R src env made earlier)
    {e : SymEdge (R.setting src)} {c : SymCall (R.setting src)}
    (live : e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) fn)
    (source : e.src = g.point) (dst : d.dst = e.dst) (caller : d.dst.caller = g.point.caller)
    (called : e.call = some c)
    {given : ArrivalAt (R.setting src)} {domain values : SValuation → Prop}
    (at_ : ArgumentsAt R src made earlier s g e.callPoint e.acts c.info (walkLeaves e c.after).2 initial domain given values)
    {taken late : List (Act (R.setting src))}
    (held : List String)
    (spent : ∀ x ∈ held, referentBinding x = none ∧
      Unselected (made.emit s (events.map RowEvent.toEvKind)).trace (.binding g.readAct x))
    (split : walkLeaves e c.after = (late, first ++ taken))
    {order : List String} (whole : taken ++ late = order.map Act.leave)
    (perm : order.Perm (extra ++ roots ++ held))
    (slots : SlotsAfterLeaves R src m prior s f
      ((callContinuation (R.setting src) (initial.applyAll e.acts) c.info).applyAll first) taken b out) :
    let C := callContinuation (R.setting src) (initial.applyAll e.acts) c.info
    GoingCut R src made earlier s g C args (some a) strand.reach d store events ctl
      first own extra roots aside b out →
    Opening.Closed first → a.sameBut b →
    (∀ v, out v → CoversUnder (R.setting src) (C.applyAll first) b v →
      versionsFollow (R.setting src) (C.applyAll first) v b = true) →
    let T := (C.applyAll (walkLeaves e c.after).2).readMeasures
    ∃ last vs view gone, ActsTaken (R.setting src) C (walkLeaves e c.after).2 a last args vs ∧
      a.sameBut last ∧ R.Moment src m prior s f view gone ∧
      TakenAt R src m prior s f T (walkLeaves e c.after).1 last vs view gone ∧
      ∀ U, R.stateAt src (SPt.of f.point) = some U →
        ∀ x ∈ (T.applyAll (walkLeaves e c.after).1).roots, Root.binding f.readAct x.1 ∈ gone →
          ∃ ver, (x.1, ver) ∈ U.roots := by
  intro C going closed same follow
  obtain ⟨_, pre, before, cont, origin⟩ := call_continues_of_reads h.accepts h.reads h.laws at_.into at_.state
  obtain ⟨_, _, info, after⟩ := continuation_formed h.accepts h.reads known at_
  rw [split] at after
  change C.actsFormed (first ++ taken) = true at after
  rw [actsFormed_append, Bool.and_eq_true] at after
  have wf := acts_wellFormed h.laws cont after.1
  have original := caller_roots h.laws (before_rootless h.reads at_.into) before info
  have fromRow : ∀ r ∈ (C.applyAll first).roots, referentBinding r.1 = none ∨ ∃ y ∈ initial.roots, y.1 = r.1 := by
    intro r mem
    rcases closed_roots h.laws closed cont after.1 r mem with own | ⟨y, hy, eq⟩
    · exact .inl own
    obtain ⟨z, hz, name⟩ := original y hy
    exact .inr ⟨z, hz, name.trans eq⟩
  have named := states_referents h.laws known.formed known.states _ _ here.state
  have starts : FormalsNamed C :=
    (named.acts h.laws (StateProof.Extend.wellFormed_iff.1 here.wellFormed) pre).same origin.known
  have ends := starts.acts h.laws (StateProof.Extend.wellFormed_iff.1 cont) after.1
  have formal : ∀ x ∈ order, (C.applyAll first).formal? x = none := by
    intro x mem
    have mem := perm.mem_iff.1 mem
    apply ends.own
    exact (List.mem_append.1 mem).elim (going.bound x) fun hx => (spent x hx).1
  have priorRoot : ∀ y ∈ (C.applyAll (first ++ order.map Act.leave)).roots,
      y ∈ (C.applyAll d.acts).roots := by
    intro y mem
    obtain ⟨beforeLeave, away⟩ := left_roots mem
    rw [going.ordered, State.applyAll_append, leaves_roots, List.mem_filter]
    refine ⟨beforeLeave, ?_⟩
    simp only [Bool.not_eq_true']
    exact Bool.eq_false_iff.2 fun hy => away (perm.mem_iff.2 (List.mem_append_left _ (List.contains_iff_mem.1 hy)))
  obtain ⟨point, saved⟩ := operation_store h free ex ready arrives row here kept going fromRow
  obtain ⟨present, U, state, fewer⟩ := operation_next (roots := order) h.accepts h.reads known here.mem live source
    (dst.symm.trans point.symm) called at_ split whole
  have moment := operation_moment h free ex ready arrives row going caller point state (by
    intro x mem
    obtain ⟨y, atY, sameName⟩ := fewer x mem
    exact ⟨y, priorRoot y atY, sameName⟩)
  have reach := newest_reached (execution_suffix _ made earlier ex (row.before.trans (List.suffix_cons _ _)))
  obtain ⟨places, holds, leaves⟩ := operation_cleanup h free reach here kept row.row going fromRow
    (fun x mem => present x (perm.mem_iff.2 (List.mem_append_left _ (List.mem_append_right _ mem)))) held spent
  have survive := fun U (atU : R.stateAt src (SPt.of f.point) = some U) =>
    going.kept_versions (T := U) (by rw [← point]; exact atU)
  refine finish_walk (own := own) (names := order) (roots := roots)
    h.laws split whole going.along.taken same wf formal follow ?_ moment ?_ holds
    (sameOn_fewer (saved places) ?_) slots
  · exact fun U atU x mem y hy eq => survive U atU x mem y (priorRoot y hy) eq
  · rw [← row.own]
    exact fun rest p => leaves rest (p.trans (perm.map _))
  · rintro x (constant | ⟨y, mem, p, loc, root⟩)
    · exact .inl constant
    rw [← State.applyAll_append] at mem
    have beforeLeaves := priorRoot y mem
    rw [going.ordered, State.applyAll_append] at beforeLeaves
    exact .inr ⟨y, beforeLeaves, p, loc, root⟩

theorem operation_walk_with {own extra : List String} (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) (known : CodeKnown R src)
    (ex : Execution (R.started src start received) env (m :: prior))
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    (row : CallRow R src prior s f.readAct made earlier g strand store events ctl)
    (here : Here R src made earlier s g strand fn s0 initial inputs)
    (kept : OthersKeep R src env made earlier)
    {e : SymEdge (R.setting src)} {c : SymCall (R.setting src)}
    (live : e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) fn)
    (source : e.src = g.point) (dst : d.dst = e.dst) (caller : d.dst.caller = g.point.caller)
    (called : e.call = some c)
    {given : ArrivalAt (R.setting src)} {domain values : SValuation → Prop}
    (at_ : ArgumentsAt R src made earlier s g e.callPoint e.acts c.info (walkLeaves e c.after).2 initial domain given values)
    {taken late : List (Act (R.setting src))}
    (held : List String)
    (spent : ∀ x ∈ held, referentBinding x = none ∧
      Unselected (made.emit s (events.map RowEvent.toEvKind)).trace (.binding g.readAct x))
    (split : walkLeaves e c.after = (late, first ++ taken)) (whole : taken ++ late = (extra ++ roots ++ held).map Act.leave)
    (slots : SlotsAfterLeaves R src m prior s f
      ((callContinuation (R.setting src) (initial.applyAll e.acts) c.info).applyAll first) taken b out) :
    let C := callContinuation (R.setting src) (initial.applyAll e.acts) c.info
    GoingCut R src made earlier s g C args (some a) strand.reach d store events ctl
      first own extra roots aside b out →
    Opening.Closed first → a.sameBut b →
    (∀ v, out v → CoversUnder (R.setting src) (C.applyAll first) b v →
      versionsFollow (R.setting src) (C.applyAll first) v b = true) →
    let T := (C.applyAll (walkLeaves e c.after).2).readMeasures
    ∃ last vs view gone, ActsTaken (R.setting src) C (walkLeaves e c.after).2 a last args vs ∧
      a.sameBut last ∧ R.Moment src m prior s f view gone ∧
      TakenAt R src m prior s f T (walkLeaves e c.after).1 last vs view gone ∧
      ∀ U, R.stateAt src (SPt.of f.point) = some U →
        ∀ x ∈ (T.applyAll (walkLeaves e c.after).1).roots, Root.binding f.readAct x.1 ∈ gone →
          ∃ ver, (x.1, ver) ∈ U.roots := by
  exact operation_walk_order (own := own) (extra := extra) (roots := roots) h free known ex ready arrives
    row here kept live source dst caller called at_ held spent split whole (.refl _) slots

/-- Finish the acts of a statement that resumes after an operation, with
the slot comparison for its destination. The edge used for the row proof and
the original call edge share a destination and the same scope ends. -/
theorem operation_walk {own extra : List String} (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) (known : CodeKnown R src)
    (ex : Execution (R.started src start received) env (m :: prior))
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    (row : CallRow R src prior s f.readAct made earlier g strand store events ctl)
    (here : Here R src made earlier s g strand fn s0 initial inputs)
    (kept : OthersKeep R src env made earlier)
    {e : SymEdge (R.setting src)} {c : SymCall (R.setting src)}
    (live : e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) fn)
    (source : e.src = g.point) (dst : d.dst = e.dst) (caller : d.dst.caller = g.point.caller)
    (called : e.call = some c)
    {given : ArrivalAt (R.setting src)} {domain values : SValuation → Prop}
    (at_ : ArgumentsAt R src made earlier s g e.callPoint e.acts c.info (walkLeaves e c.after).2 initial domain given values)
    {taken late : List (Act (R.setting src))}
    (split : walkLeaves e c.after = (late, first ++ taken)) (whole : taken ++ late = (extra ++ roots).map Act.leave)
    (slots : SlotsAfterLeaves R src m prior s f
      ((callContinuation (R.setting src) (initial.applyAll e.acts) c.info).applyAll first) taken b out) :
    let C := callContinuation (R.setting src) (initial.applyAll e.acts) c.info
    GoingCut R src made earlier s g C args (some a) strand.reach d store events ctl
      first own extra roots aside b out →
    Opening.Closed first → a.sameBut b →
    (∀ v, out v → CoversUnder (R.setting src) (C.applyAll first) b v →
      versionsFollow (R.setting src) (C.applyAll first) v b = true) →
    let T := (C.applyAll (walkLeaves e c.after).2).readMeasures
    ∃ last vs view gone, ActsTaken (R.setting src) C (walkLeaves e c.after).2 a last args vs ∧
      a.sameBut last ∧ R.Moment src m prior s f view gone ∧
      TakenAt R src m prior s f T (walkLeaves e c.after).1 last vs view gone ∧
      ∀ U, R.stateAt src (SPt.of f.point) = some U →
        ∀ x ∈ (T.applyAll (walkLeaves e c.after).1).roots, Root.binding f.readAct x.1 ∈ gone →
          ∃ ver, (x.1, ver) ∈ U.roots := by
  exact operation_walk_with (own := own) (extra := extra) (roots := roots) h free known ex ready arrives
    row here kept live source dst caller called at_ [] (fun _ mem => by cases mem)
    split (by rw [List.append_nil]; exact whole) slots

end Kernel.DescribeProof.InPlaceCalls
