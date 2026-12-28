import Whitefoot.DescribeProof.Forms.Returning.CallSlots
import Whitefoot.DescribeProof.Forms.Returning.ListOrigin
import Whitefoot.DescribeProof.Forms.Returning.Group
import Whitefoot.DescribeProof.Forms.ListTypes
import Whitefoot.DescribeProof.Forms.ListValues
import Whitefoot.DescribeProof.AfterReturn
import Whitefoot.DescribeProof.Entries
import Whitefoot.DescribeProof.Others
import Whitefoot.DescribeProof.Forms.ListReady
import Whitefoot.DescribeProof.Forms.Returning.ListTypes

/-!
# Completed list items along one execution (#2124)

Count machines rather than completed items. A holding row can keep the
count unchanged and a call can take many steps before its result arrives.
The comparison for a completed item includes the write and all cleanup
up to the ready machine. No valuation crosses from one prefix to another.
-/

namespace Kernel.FormsProof.ListStage

open DescribeProof

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {fn : SourceFn} {pos : SPos} {es : List Tree}
  {s : StrandId} {f : Frame SourcePt} {m : Machine SourcePt} {prior : List (Machine SourcePt)}

/-- A predecessor at the same return. Its row either held operands for
this item or delivered it, possibly through a callee. -/
def ListPredecessor {σ : StateSetting} (sp : SourceStateParams σ) (fn : SourceFn) (pos : SPos) (es : List Tree)
    (s : StrandId) (f : Frame SourcePt) (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  ∃ n earlier g, (n :: earlier) <:+ prior ∧ Ready n s g ∧
    g.point.fn = fn.name ∧ g.point.pos = pos ∧ g.point.caller = none ∧ g.readAct = f.readAct ∧
    let i := count es.length g.point.phase
    (f.point.phase = 20 + 2 * i + 1 ∧ Earlier f.readAct i n.store m.store) ∨
    (f.point.phase = afterListed es.length i ∧ ∃ e, es[i]? = some e ∧
      ValueFilled σ f.readAct i n.store m.store (sp.exprTy fn pos e))

/-- Transport the holding or completing step across the actual cleanup
interval. The previous ready frame rules out every intervening turn of
this activation, even if the strand executed other work. -/
theorem predecessor_after_cleanup
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (m :: prior))
    (ready : Ready m s f)
    {n n1 : Machine SourcePt} {earlier : List (Machine SourcePt)} {g : Frame SourcePt}
    (left : LeftFrom prior s f.readAct n earlier g)
    (name : g.point.fn = fn.name) (place : g.point.pos = pos) (plain : g.point.caller = none)
    (sub : (n1 :: n :: earlier) <:+ (m :: prior)) {st : Strand SourcePt}
    (found : n1.strand? s = some st) (mode : st.mode = .run)
    {callers : List (Frame SourcePt)} (frames : st.frames = f :: callers)
    (cleanup : Arrivals.CleanupOnly st.pending)
    {i : Nat} (index : count es.length g.point.phase = i)
    (delivery :
      (f.point.phase = 20 + 2 * i + 1 ∧ Earlier g.readAct i n.store (n1.store.emptied st.owedPlaces)) ∨
      (f.point.phase = afterListed es.length i ∧ ∃ e, es[i]? = some e ∧
        ValueFilled (R.setting src) g.readAct i n.store (n1.store.emptied st.owedPlaces)
          ((R.stateParams src).exprTy fn pos e))) :
    ListPredecessor (R.stateParams src) fn pos es s f m prior := by
  have kept := slots_since h free ex sub found mode frames cleanup ready fun x rest before size =>
    left.2.2.2 x rest before (by simp only [List.length_cons] at size; omega) f rfl
  refine ⟨n, earlier, g, left.1, left.2.1, name, place, plain, left.2.2.1, ?_⟩
  dsimp only
  rw [index]
  rw [left.2.2.1] at delivery
  rcases delivery with ⟨phase, same⟩ | ⟨phase, e, item, made⟩
  · exact .inl ⟨phase, same.kept fun j _ => kept j⟩
  · exact .inr ⟨phase, e, item, made.kept fun j _ => kept j⟩

/-- After a row that goes on at once only cleanup and steps of other
strands come before the next arrival, whose frame its step left. -/
theorem arrived_at_once
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (m :: prior))
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    {n : Machine SourcePt} {earlier : List (Machine SourcePt)}
    {g : Frame SourcePt} {strand : Strand SourcePt} {store : Store} {events : List RowEvent}
    {ctl : Control SourcePt}
    (row : CallRow R src prior s f.readAct n earlier g strand store events ctl)
    (once : Arrivals.GoesAtOnce ctl) :
    ∃ n1 st1 callers, (n1 :: n :: earlier) <:+ (m :: prior) ∧ stepBy (R.code src) env n s = some n1 ∧
      n1.strand? s = some st1 ∧ st1.mode = .run ∧ st1.frames = f :: callers ∧
      Arrivals.CleanupOnly st1.pending := by
  obtain ⟨n1, sub, step, _, _⟩ := left_by h free ex ready arrives row
  obtain ⟨st1, g1, callers, found, mode, frames, act, cleanup⟩ :=
    Arrivals.runs_after (c := R.started src start received) row.ready row.running row.row step once
  have reach : ∀ {x rest}, (x :: rest) <:+ prior →
      Reaches (R.started src start received) env (Machine.start (R.started src start received)) x := fun {x rest} there =>
    newest_reached (execution_suffix (m :: prior) x rest ex (there.trans (List.suffix_cons m prior)))
  have own : g.act = f.readAct := (Others.read_ready h free (reach row.before) row.ready).symm.trans row.own
  obtain ⟨st, seen, _, stack, _⟩ :=
    Arrivals.store_since (R := w.realized src env start received)
      (fun _ reach => Others.owned_reached h free reach) found mode frames cleanup prior m ex sub ready.1
      fun x rest before size is => row.last x rest before (by simp only [List.length_cons] at size; omega) g1
        ((Others.read_ready h free (reach before) is).trans (act.trans own)) is
  obtain ⟨_, actual, there, _, _, _, _, top⟩ := id ready
  obtain rfl := Option.some.inj (there.symm.trans seen)
  have resumed := (List.cons.inj (top.symm.trans stack)).1
  rw [← resumed] at frames
  exact ⟨n1, st1, callers, sub, (stepBy_started (R.started src start received) env n s).symm.trans step,
    found, mode, frames, cleanup⟩

/-- A completed item followed only by cleanup and steps of other strands.
Use the actual successor to identify the frame at the new arrival. -/
theorem predecessor_filled
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (m :: prior))
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    {n : Machine SourcePt} {earlier : List (Machine SourcePt)}
    {g : Frame SourcePt} {strand : Strand SourcePt} {store : Store} {events : List RowEvent}
    {ctl : Control SourcePt} {i : Nat} {e : Tree}
    (row : CallRow R src prior s f.readAct n earlier g strand store events ctl)
    (once : Arrivals.GoesAtOnce ctl)
    (name : g.point.fn = fn.name) (plain : g.point.caller = none)
    (index : count es.length g.point.phase = i) (item : es[i]? = some e)
    (fills : WritesValue R src env n s g strand i es.length ((R.stateParams src).exprTy fn g.point.pos e)) :
    ListPredecessor (R.stateParams src) fn g.point.pos es s f m prior := by
  obtain ⟨n1, st1, callers, sub, step, found, mode, frames, cleanup⟩ := arrived_at_once h free ex ready arrives row once
  obtain ⟨on, filled⟩ := fills _ _ _ row.row n1 st1 step found
  simp only [Strand.goesOn, mode, frames, List.head?_cons, Option.some.injEq] at on
  exact predecessor_after_cleanup h free ex ready
    ⟨row.before, row.ready, row.own, row.last⟩ name rfl plain sub found mode frames cleanup index
    (.inr ⟨congrArg (fun x : Frame SourcePt => x.point.phase) on, e, item, filled⟩)

/-- A row that holds the operands of an item leaves the older slots. -/
def KeepsSlots (R : Reader) (src : SourceProgram) (env : Env) (m : Machine SourcePt) (s : StrandId)
    (f : Frame SourcePt) (strand : Strand SourcePt) (i : Nat) : Prop :=
  ∀ t events ctl, execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok t events ctl →
    ∀ m1 st1, stepBy (R.code src) env m s = some m1 → m1.strand? s = some st1 →
      Earlier f.readAct i m.store (m1.store.emptied st1.owedPlaces)

/-- Only cleanup follows a row that held an item's operands. -/
theorem predecessor_held
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (m :: prior))
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    {n : Machine SourcePt} {earlier : List (Machine SourcePt)}
    {g : Frame SourcePt} {strand : Strand SourcePt} {store : Store} {events : List RowEvent}
    {ctl : Control SourcePt} {i : Nat}
    (row : CallRow R src prior s f.readAct n earlier g strand store events ctl)
    (once : Arrivals.GoesAtOnce ctl)
    (name : g.point.fn = fn.name) (plain : g.point.caller = none)
    (index : count es.length g.point.phase = i) (phase : f.point.phase = 20 + 2 * i + 1)
    (keeps : KeepsSlots R src env n s g strand i) :
    ListPredecessor (R.stateParams src) fn g.point.pos es s f m prior := by
  obtain ⟨n1, st1, callers, sub, step, found, mode, frames, cleanup⟩ := arrived_at_once h free ex ready arrives row once
  exact predecessor_after_cleanup h free ex ready
    ⟨row.before, row.ready, row.own, row.last⟩ name rfl plain sub found mode frames cleanup index
    (.inl ⟨phase, keeps _ _ _ row.row n1 st1 step found⟩)

/-- Both creation and sharing use the type of the source item even when
a previous holding row rewrote its operand. -/
theorem predecessor_object
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    {n : Machine SourcePt} {earlier : List (Machine SourcePt)}
    {g : Frame SourcePt} {strand : Strand SourcePt} {store : Store} {events : List RowEvent}
    {ctl : Control SourcePt} {i : Nat} {second : Bool} {s0 e stmt value a : Tree}
    {st0 : State (R.setting src)} {inputs : SValuation → Prop} {rd : ActReads (R.setting src)}
    {written : Tree → Tree} {gone : List String} {op : ObjectOp}
    (row : CallRow R src prior s f.readAct n earlier g strand store events ctl)
    (once : Arrivals.GoesAtOnce ctl)
    (here : Here R src n earlier s g strand fn s0 st0 inputs)
    (others : OthersKeep R src env n earlier)
    (expressions : ExpressionsTake R src env start n earlier) (writes : WritesTake R src env start n earlier)
    (stageAt : listStage? (R.params src) (R.source src) g.point.fn s0.stmt g.point.phase = some (es, i, second))
    (item : es[i]? = some e)
    (form : ValueRow (actReads (R.params src) (R.stateParams src) (R.source src) fn g.point)
      g.point.pos s0.stmt e second stmt rd written value gone)
    (object : objectOf (R.params src) (R.source src) value = some (op, [a])) :
    ListPredecessor (R.stateParams src) fn g.point.pos es s f m prior :=
  predecessor_filled h free so.execution ready arrives row once here.named here.caller
    (stage (pt := g.point) (s0 := s0) stageAt).2.2.1 item
    (by
      intro t evs control ran m1 st1 step found
      obtain ⟨on, filled⟩ := object_filled h free (soFar_before so row.before) others here expressions writes
        stageAt item form object t evs control ran m1 st1 step found
      exact ⟨on, filled.value⟩)

/-- The bindings that leave on an ordinary item's edge are unselected
once its row has read them. -/
def LeavesSpent (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt))
    (s : StrandId) (f : Frame SourcePt) (strand : Strand SourcePt) (names : List (String × String))
    (value : Tree) (gone : List String) (i n : Nat) : Prop :=
  ∀ fuel t evs ctl, execRow strand.reach
    (withExpr (Q := SourcePt) (R.params src) (R.source src) f.readAct names fuel value fun h =>
      .write (listSlot f.readAct i) h (.finish (.goto { f.point with phase := afterListed n i })))
    m.store [] = .ok t evs ctl →
    ∀ z ∈ gone, (R.reading src m prior s f).place z = some (.binding f.readAct z) ∧
      referentBinding z = none ∧ Unselected (m.emit s (evs.map RowEvent.toEvKind)).trace (.binding f.readAct z)

/-- An ordinary expression writes a Held, over the operands as written or
as the row before held them. The later read of the slot supplies ownership
when the return packs its components. -/
theorem predecessor_ordinary
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    {n : Machine SourcePt} {earlier : List (Machine SourcePt)}
    {g : Frame SourcePt} {strand : Strand SourcePt} {store : Store} {events : List RowEvent}
    {ctl : Control SourcePt} {i : Nat} {second : Bool} {s0 e stmt value : Tree}
    {st0 : State (R.setting src)} {inputs : SValuation → Prop} {rd : ActReads (R.setting src)}
    {written : Tree → Tree} {gone : List String}
    (row : CallRow R src prior s f.readAct n earlier g strand store events ctl)
    (once : Arrivals.GoesAtOnce ctl)
    (here : Here R src n earlier s g strand fn s0 st0 inputs)
    (others : OthersKeep R src env n earlier)
    (expressions : ExpressionsTake R src env start n earlier) (writes : WritesTake R src env start n earlier)
    (stageAt : listStage? (R.params src) (R.source src) g.point.fn s0.stmt g.point.phase = some (es, i, second))
    (item : es[i]? = some e)
    (form : ValueRow (actReads (R.params src) (R.stateParams src) (R.source src) fn g.point)
      g.point.pos s0.stmt e second stmt rd written value gone)
    (original : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name e = none)
    (undeclared : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name value = none)
    (object : objectOf (R.params src) (R.source src) value = none)
    (spent : LeavesSpent R src n earlier s g strand rd.names value gone i es.length) :
    ListPredecessor (R.stateParams src) fn g.point.pos es s f m prior :=
  predecessor_filled h free so.execution ready arrives row once here.named here.caller
    (stage (pt := g.point) (s0 := s0) stageAt).2.2.1 item (by
      intro t evs control ran m1 st1 step found
      have reach := newest_reached (soFar_before so row.before).execution
      have jumps : PlainJump R src n g strand := fun _ _ _ jump => here.ordinary h free reach
        ((stepBy_started (R.started src start received) env n s).trans step) jump
      obtain ⟨type, inside, name⟩ := ordinary_source here h.accepts h.reads h.laws stageAt item form original object
      have filled := (ordinary_row h free reach others here expressions writes jumps stageAt item form undeclared
        object inside name spent).2 t evs control ran m1 st1 step found
      rw [type] at filled
      exact filled)

/-- At the first ready point after the call, use the continuation's
result and the slot comparison at the same covered valuation. -/
theorem resumed_typed (h : DescribePremises w permits src env start received)
    {strand : Strand SourcePt} {s0 e : Tree} {st0 : State (R.setting src)}
    {inputs : SValuation → Prop} {i : Nat}
    (here : Here R src m prior s f strand fn s0 st0 inputs)
    (ret : s0.stmt.prod = "return_stmt") (exprs : s0.stmt.kids.filter (·.prod == "expr") = es)
    (item : es[i]? = some e) (phase : f.point.phase = afterListed es.length i)
    (original : (declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name e).isSome = true)
    (held : ∀ move, partMove? (scopeAt fn f.point.pos) (.node "return_stmt" [e]) = some move →
      (declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name
        ((rowExprs move.stmt).headD e)).isSome = true) :
    ∀ value, m.store.get? (listSlot f.readAct i) = some (.owned value) →
      ∀ t, (R.stateParams src).exprTy fn f.point.pos e = some t → typedHeld (R.setting src) (.owned value) t = true := by
  have later : f.point.phase ≠ 0 := by rw [phase]; unfold afterListed; split <;> omega
  obtain ⟨x, name⟩ : ∃ x, (listedValues (R.params src) (R.stateParams src) (R.source src) fn.name
      f.point.pos (scopeAt fn f.point.pos) es)[i]? = some x :=
    ⟨_, listed_name _ _ _ _ _ _ item⟩
  have inside := here.return_typed h.accepts h.reads ret (e := e) (by rw [exprs]; exact List.mem_of_getElem? item)
  obtain ⟨producer, back⟩ := call_origin (pt := f.point) h.reads h.laws here.mem inside
    here.stands ret exprs item phase name original held
  have source : ∀ ed ∈ Formed.liveEdges (R.params src) (R.stateParams src) (R.source src) fn,
      ed.dst = f.point → ed.src.pos = f.point.pos ∧ ed.src.phase = producer ∧ SlotOrigin.Supplies x ed := by
    intro ed live dst
    obtain ⟨pos, ph, passed, c, call, result, _⟩ := back ed live dst
    exact ⟨pos, ph, passed, .inl ⟨c, call, result⟩⟩
  obtain ⟨v, hv, covered⟩ := here.admits
  obtain ⟨_, _, _, typed⟩ := here.supplied_value (B := fun _ => True) h.accepts h.reads h.laws
    later producer x (fun _ => trivial) source v hv
  have slots := of_slots here.fn_ here.stands ret exprs (here.slots st0 here.state v hv covered)
  have lt : i < count es.length f.point.phase := by
    rw [phase, finished_count (List.getElem?_eq_some_iff.mp item).1]
    exact Nat.lt_succ_self _
  intro value got t ty
  refine typed _ t (slots i lt x name (.owned value) got)
    (here.call_result_type h.accepts h.reads h.laws later producer x t ?_)
  intro ed live dst
  obtain ⟨pos, ph, passed, c, call, result, type⟩ := back ed live dst
  exact ⟨pos, ph, passed, c, call, result, type t ty⟩

/-- A source or supplied body returns to the saved list stage. The
argument walk and the callee each preserve the older slots in their own
interval. The continuation types the value actually written back. -/
theorem predecessor_after_call
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (covered : StepStaysCovered) (so : DescribedSoFar (R := R) src env start received m prior)
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    {made atEnd : Machine SourcePt} {earlier : List (Machine SourcePt)}
    {g k : Frame SourcePt} {strand : Strand SourcePt} {store : Store} {events : List RowEvent}
    {entry resume : SourcePt} {given : List (String × Held)} {rs : List Owned}
    {i : Nat} {e : Tree}
    (name : g.point.fn = fn.name) (place : g.point.pos = pos) (plain : g.point.caller = none)
    (index : count es.length g.point.phase = i) (item : es[i]? = some e)
    (next : resume.phase = afterListed es.length i)
    (row : CallRow R src prior s f.readAct made earlier g strand store events
      (.call entry given [listSlot g.act i] resume))
    (ends : CalleeEnds R src prior s g.act earlier k rs atEnd)
    (arguments : Earlier g.act i made.store store)
    {current : Strand SourcePt} {s0 : Tree} {st0 : State (R.setting src)}
    {inputs : SValuation → Prop}
    (here : Here R src m prior s f current fn s0 st0 inputs)
    (atPos : f.point.pos = pos) (ret : s0.stmt.prod = "return_stmt")
    (exprs : s0.stmt.kids.filter (·.prod == "expr") = es)
    (original : (declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name e).isSome = true)
    {second : Bool} {stmt value : Tree} {rd : ActReads (R.setting src)}
    {written : Tree → Tree} {gone : List String} {dc : DeclaredCall (R.setting src)}
    (form : ValueRow (actReads (R.params src) (R.stateParams src) (R.source src) fn g.point)
      g.point.pos s0.stmt e second stmt rd written value gone)
    (declared : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name value = some dc) :
    ListPredecessor (R.stateParams src) fn pos es s f m prior := by
  have ex := so.execution
  have body := body_keeps_slots h covered free so row ends
  obtain ⟨got, kept⟩ := returned_list_slot h free ex ready arrives plain row ends
  have resumed := (returned_writes h free ex ready arrives row ends).1
  have phase : f.point.phase = afterListed es.length i := by rw [resumed]; exact next
  have held : ∀ move, partMove? (scopeAt fn f.point.pos) (.node "return_stmt" [e]) = some move →
      (declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name
        ((rowExprs move.stmt).headD e)).isSome = true := by
    intro move moved
    rw [atPos, ← place] at moved
    cases form with
    | direct none_ => exact absurd (none_.symm.trans moved) (by simp)
    | held pm moves _ =>
      obtain rfl := Option.some.inj (moves.symm.trans moved)
      exact Option.isSome_iff_exists.2 ⟨dc, declared⟩
  have typed := resumed_typed h here ret exprs item phase original held
  rw [atPos] at typed
  have own : g.act = f.readAct := ((SourcePt.reading_plain plain).1 _).symm.trans row.own
  rw [own] at arguments body
  refine ⟨made, earlier, g, row.before, row.ready, name, place, plain, row.own, ?_⟩
  dsimp only
  rw [index]
  refine .inr ⟨phase, e, item, Filled.value ⟨?_, _, got, typed _ got⟩⟩
  exact fun j lt => (kept j lt).trans ((body j lt).trans (arguments j lt))

private theorem other_step (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    {n : Machine SourcePt} {earlier : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: n :: earlier))
    (ready : Ready m s f) (was : Ready n s f) (same : m.strand? s = n.strand? s) :
    ∀ j, m.store.get? (listSlot f.readAct j) = n.store.get? (listSlot f.readAct j) := by
  have both : (∃ from_, stepAt (R.started src start received) env n from_ = some m) ∧
      Execution (R.started src start received) env (n :: earlier) := ex
  obtain ⟨⟨_, step⟩, prev⟩ := both
  have reach := newest_reached prev
  obtain ⟨owned, run⟩ := Others.owned_reached h free reach
  rw [Others.read_ready h free reach was]
  obtain ⟨live, st, found, _, _, _, _, frames⟩ := was
  have busy : st.frames ≠ [] := by rw [frames]; exact List.cons_ne_nil _ _
  have kept := Others.unread_kept owned run (Others.owned_reached h free (newest_reached ex)).1
    step ready.1 found same busy
  have own : f.act.1 = s := by
    refine (ExitHistory.frame_ids owned live (List.mem_of_find?_eq_some found) f ?_).trans
      (ExitOthers.strand_id found)
    rw [frames]
    exact List.mem_cons_self
  exact fun _ => StrandLocal.get?_same kept own

/-- The local predecessor obligation for arrivals at one return.
An unchanged strand is handled by the execution induction itself. -/
def ListArrivals (R : Reader) (src : SourceProgram) (env : Env) (start : EntryStart)
    (received : start.Formed) (fn : SourceFn) (pos : SPos) (es : List Tree) (s : StrandId) : Prop :=
  ∀ n earlier g, DescribedSoFar (R := R) src env start received n earlier →
      R.Described src env start (n :: earlier) → Ready n s g →
      g.point.fn = fn.name → g.point.pos = pos → g.point.caller = none →
      count es.length g.point.phase ≠ 0 → Reader.Arrives (n :: earlier) s g →
      ListPredecessor (R.stateParams src) fn pos es s g n earlier

theorem occupied_of_arrivals (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (arrivals : ListArrivals R src env start received fn pos es s)
    {m : Machine SourcePt} {prior : List (Machine SourcePt)} {f : Frame SourcePt}
    (so : DescribedSoFar (R := R) src env start received m prior)
    (now : R.Described src env start (m :: prior)) (ready : Ready m s f)
    (name : f.point.fn = fn.name) (place : f.point.pos = pos) (plain : f.point.caller = none) :
    Occupied (R.stateParams src) fn pos es f.readAct m.store (count es.length f.point.phase) := by
  generalize size : prior.length = len
  induction len using Nat.strongRecOn generalizing m prior f with
  | _ len ih =>
    by_cases zero : count es.length f.point.phase = 0
    · rw [zero]
      exact Occupied.start
    rcases same_or_arrives so.execution ready with ⟨n, earlier, rfl, was, same⟩ | launch | arrives
    · have sub := List.suffix_refl (n :: earlier)
      have old := ih earlier.length (by rw [← size]; exact Nat.lt_succ_self _)
        (soFar_before so sub) (so.before _ sub) was name place plain rfl
      exact old.keep fun j _ => other_step h free so.execution ready was same j
    · obtain ⟨_, _, _, _, _, launched⟩ := launch
      simp [SourcePt.callAct?, plain] at launched
    · obtain ⟨n, earlier, g, sub, was, called, atPos, caller, act, delivery⟩ :=
        arrivals m prior f so now ready name place plain zero arrives
      have old := ih earlier.length (by have := sub.length_le; simp only [List.length_cons] at this; omega)
        (soFar_before so sub) (so.before _ sub) was called atPos caller rfl
      rw [act] at old
      rcases delivery with ⟨phase, same⟩ | ⟨phase, e, item, filled⟩
      · rw [phase, held_count]
        exact old.keep same
      · rw [phase]
        refine old.finish filled.1 item ?_
        intro v stored
        obtain ⟨_, value, got, typed⟩ := filled.owned stored
        obtain rfl := Held.owned.inj (Option.some.inj (stored.symm.trans got))
        exact typed

end Kernel.FormsProof.ListStage
