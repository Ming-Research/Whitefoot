module

public import Whitefoot.DescribeProof.Forms.SetResult
public import Whitefoot.DescribeProof.Expressions.EdgeTypes
public import Whitefoot.DescribeProof.Forms.RootsApart
public import Whitefoot.DescribeProof.Forms.SpentRows
public import Whitefoot.DescribeProof.Forms.Returning.SpentForms
public import Whitefoot.DescribeProof.Forms.SecondRow
public import Whitefoot.DescribeProof.InPlaceAssignment
public import Whitefoot.DescribeProof.Forms.SecondValues
public import Whitefoot.DescribeProof.InPlaceOpening
public import Whitefoot.DescribeProof.InPlacePropagation

/-!
# Events after a second-row operation

The operand walk has consumed the held names. A write of an owned
result cannot bind a reference. Releases on a scope exit belong to
the control, so the end of control still needs its own evidence.
-/

@[expose] public section


namespace Kernel.DescribeProof.InPlaceCalls

open FormsProof

variable {reach : StrandReach}

theorem quiet_operation_edge (prm : RowParams) (fn : SourceFn) (act : ActId)
    (pos : SPos) (phase : Nat) (names : List String) (target : Option Arrival)
    (rel : List (Place × (Owned → List ObjId))) (ends : List String := []) :
    Quiet reach (edge (fun q _ => q) prm posInfo fn act pos phase names target rel ends) := by
  unfold edge
  split
  · exact quiet_outside _
  · dsimp only
    split <;> exact quiet_finish _

theorem quiet_binding (prm : RowParams) (fn : SourceFn) (pt : SourcePt) (act : ActId)
    (dest : SPos) (x : String) (v : Owned) :
    Quiet reach (.write (Place.binding act (binderName x dest)) (.owned v)
      (bindingEdge prm fn pt act dest)) :=
  quiet_owned_write _ _ (quiet_operation_edge _ _ _ _ _ _ _ _)

theorem quiet_discard (prm : RowParams) (fn : SourceFn) (pt : SourcePt) (act : ActId) :
    Quiet reach (assignmentEdge prm fn pt act []) :=
  quiet_operation_edge _ _ _ _ _ _ _ _

/-- Replaying the operation up to a control records no writes. The
target walk and the displaced value are outside this prefix. -/
private theorem dry_operation {prm : RowParams} {src : Source} {σ : StateSetting}
    {sp : SourceStateParams σ} {caller : String} {dc : DeclaredCall σ} {e : Tree}
    (decl : declaredCall? prm sp src caller e = some dc) (inside : dc.endsRow = false)
    (act : ActId) (scope : List (String × String)) (fuel : Nat) (ctl : Control SourcePt) :
    Dry reach (withExpr prm src act scope fuel e fun _ => .finish ctl) := by
  rcases declared_cases decl with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ |
    ⟨ck, _, _, _, _, _, kids, _, resolved, _⟩
  · cases inside
  · cases inside
  simp only [withExpr, kids, resolved]
  refine (dry_operands (P := SourcePt) (r := reach)).atoms prm src act scope fuel _ _
    (fun _ => .outside "") fun hs => ?_
  split
  · unfold fromResult
    split
    · exact dry_finish _
    · exact dry_operands.outside _
  · exact dry_operands.outside _

/-- The temporary may record a reference. Its machine name differs
from every held operand name, and the final write goes to the target. -/
private theorem assignment_closes (straight : reach.redirect = [])
    (prm : RowParams) (src : Source) (fn : SourceFn) (pt : SourcePt)
    (act : ActId) (scope : List (String × String)) (fuel : Nat)
    (p : Tree) (old : Option TargetValue) (x : String) (v : Held) :
    ClosesOff reach (.binding act (binderName x pt.pos))
      (withPlace prm src act scope fuel p fun q =>
        assignmentRow old act q.place v (assignmentEdge prm fn pt act)) := by
  refine ((closes_operands (P := SourcePt) (r := reach)
    (X := .binding act (binderName x pt.pos))).operands prm src act scope fuel).2.1
    p _ (fun _ => .outside "") ?_
  intro q
  unfold assignmentRow
  split
  · exact closes_operands.outside _
  · exact closes_write straight leaves_edge
  · refine closes_operands.read (l := fun _ => .outside "") _ fun saved => ?_
    refine closes_temporary straight machine_displaced ?_ (closes_write straight leaves_edge)
    intro eq
    exact binder_ne_displaced x pt.pos (Root.binding.inj eq).2.symm

/-- The local statement uses phase zero. Its call acquires the leaves
of the saved operands when the edge is lifted back to the actual point. -/
theorem second_resumed_walk {R : Reader} {src : SourceProgram} {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
    {st : State (R.setting src)} {inputs : SValuation → Prop} {a : ArrivalAt (R.setting src)}
    {fn : SourceFn} {names extra held : List String} {first before : List (Act (R.setting src))}
    {k : Nat} {target : Option Arrival} {r : StrandReach} {t : Store}
    {events : List RowEvent} {ctl : Control SourcePt}
    {e : SymEdge (R.setting src)} {c actual : SymCall (R.setting src)}
    (mem : e ∈ mkEdge fn (opening f.point) names k target before (some c) [])
    (called : (leaving f.point held e).call = some actual)
    (within_ : Formed.Within first)
    (went : WentCut R src m prior s f st inputs (some a) r
      (mkEdge fn (opening f.point) names k target c.after none []) first [] extra t events ctl)
    (only : ∀ x ∈ extra, ActsOnly x) :
    ∃ (d : SymEdge (R.setting src)) (roots : List String), ∃ taken late aside b out,
      d.dst = (leaving f.point held e).dst ∧ d.passed = (leaving f.point held e).passed ∧
      Formed.walkLeaves (leaving f.point held e) actual.after = (late, first ++ taken) ∧
      taken ++ late = (extra ++ roots ++ held).map Act.leave ∧
      GoingCut R src m prior s f st inputs (some a) r d t events ctl first [] extra roots aside b out := by
  obtain ⟨gone, shape, _⟩ := resumed_edge mem
  obtain ⟨d, roots, aside, b, out, dst, passed, suffix, going⟩ := resumed_walk mem shape went only
  simp only [leaving, shape, Option.some.injEq] at called
  subst actual
  obtain ⟨taken, late, split, whole⟩ := split_call_leaves
    (e := leaving f.point held e) within_ (extra ++ roots ++ held)
  refine ⟨d, roots, taken, late, aside, b, out, ?_, ?_, ?_, whole, going⟩
  · simpa only [leaving, shape] using dst
  · simpa only [leaving, shape] using passed
  · change c.after ++ gone.map Act.leave = first ++ (extra ++ roots).map Act.leave at suffix
    rw [List.map_append, ← List.append_assoc, ← suffix] at split
    exact split

/-- Convert the saved pairs to the exact list of names appended by
open_second. Each name is an owned binding of the current activation. -/
theorem second_spent_names {m : Machine SourcePt} {s : StrandId} {f : Frame SourcePt}
    {move : PartMove} {events : List RowEvent}
    (off : ∀ name ∈ move.names f.point.pos,
      Unselected (m.emit s (events.map RowEvent.toEvKind)).trace (.binding f.readAct name.2)) :
    ∀ x ∈ move.held.map (fun z => binderName z.1 f.point.pos), referentBinding x = none ∧
      Unselected (m.emit s (events.map RowEvent.toEvKind)).trace (.binding f.readAct x) := by
  intro x mem
  obtain ⟨⟨n, atom⟩, held, rfl⟩ := List.mem_map.1 mem
  exact ⟨binder_own _ _, off (n, binderName n f.point.pos) (List.mem_map.2 ⟨(n, atom), held, rfl⟩)⟩

/-- The control following the target write determines which prefix to
replay. This also covers an occupied target whose old value is a reference. -/
theorem second_assignment_unselected {R : Reader} {src : SourceProgram}
    {w : Witness R} {permits : HostPermits} {env : Env} {start : EntryStart} {received : start.Formed}
    {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
    {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree} {initial : State (R.setting src)}
    {inputs : SValuation → Prop} {move : PartMove} {x e : Tree} {dc : DeclaredCall (R.setting src)}
    {p : Tree}
    {store : Store} {events : List RowEvent} {ctl : Control SourcePt}
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (m :: prior))
    (here : Here R src m prior s f strand fn s0 initial inputs)
    (moved : partMove? (scopeAt fn f.point.pos) s0.stmt = some move)
    (kids : RowKids x s0.stmt) (item : (rowExprs move.stmt).head? = some e)
    (decl : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name e = some dc)
    (inside : dc.endsRow = false)
    (phase : f.point.phase = afterPartMove) (kind : move.stmt.prod = "set_stmt")
    (target : move.stmt.kids.find? (·.prod == "place") = some p)
    (expr : move.stmt.kids.find? (·.prod == "expr") = some e)
    (ordinary : ∀ q, ctl = .goto q → q.caller = none)
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events ctl) :
    let scope := move.names f.point.pos ++ scopeAt fn f.point.pos
    let old := (R.params src).displaced (R.source src) (opening f.point) f.readAct
    ∃ fuel, statementRead (R.params src) (R.source src) fn f.point = some (move.stmt, scope, fuel) ∧
      Code.rowAt (R.code src) f.point f.act =
        (withExpr (R.params src) (R.source src) f.readAct scope fuel e fun v =>
          withPlace (R.params src) (R.source src) f.readAct scope fuel p fun q =>
            assignmentRow old f.readAct q.place v (assignmentEdge (R.params src) fn f.point f.readAct)) ∧
      ∀ name ∈ move.names f.point.pos,
        Unselected (m.emit s (events.map RowEvent.toEvKind)).trace (.binding f.readAct name.2) := by
  intro scope old
  have listed : listStage? (R.params src) (R.source src) f.point.fn s0.stmt f.point.phase = none := by
    rw [phase, here.named]
    exact RootTypes.second_unstaged _ _ _ _
  obtain ⟨pi, rd, fuel, opened, stmt, scopeEq, read⟩ := open_second_read (sp := R.stateParams src)
    here.caller here.fn_ here.stands phase listed
      (second_choice here.stands here.named phase listed moved (here.listed h.accepts h.reads).1)
  have sourceRow := (here.row ran ordinary).resolve_right (by simp [phase, afterPartMove])
  have shape : Code.rowAt (R.code src) f.point f.act =
      withExpr (R.params src) (R.source src) f.readAct scope fuel e fun v =>
        withPlace (R.params src) (R.source src) f.readAct scope fuel p fun q =>
          assignmentRow old f.readAct q.place v (assignmentEdge (R.params src) fn f.point f.readAct) := by
    have decl' := decl
    rw [← here.named] at decl'
    obtain ⟨call, object, library⟩ := operation_path decl' inside
    have update : updateOf (R.params src) (R.source src) move.stmt = none := by simp [updateOf, expr, call]
    have updated : targetUpdateOf? (R.params src) (R.source src) f.point.fn move.stmt = none := by
      simp [targetUpdateOf?, expr, library]
    rw [sourceRow, opened.row f.act, ← here.own]
    simp only [stmtRow, opening, Formed.early0, stmt, kind, target, expr, update, updated, call, object,
      library, opened.next, scopeEq, opened.fuels, BEq.rfl, Nat.reduceBEq,
      Bool.false_eq_true, ↓reduceIte] <;> rfl
  refine ⟨fuel, read, shape, ?_⟩
  intro name member
  obtain ⟨z, held, rfl⟩ := List.mem_map.1 member
  have mem : x ∈ rowExprs s0.stmt := by rw [kids.rows]; exact List.mem_cons_self
  have W := RootTypes.row_written (RootTypes.root_of (RootTypes.stmt_derived h.reads here.mem here.stands)) mem
  have used := second_operation_uses moved kids W item held
  exact spent_walk h free (newest_reached ex) here.ready here.at_ here.reach_plain
    (ends_expr (R.params src) (R.source src) f.readAct scope fuel e)
    (operation_spends here.reach_plain (held_lookup (scope := scopeAt fn f.point.pos) f.point.pos held)
      used decl inside)
    (dry_operation decl inside f.readAct scope fuel)
    (assignment_closes here.reach_plain (R.params src) (R.source src) fn f.point f.readAct scope fuel p old z.1)
    shape ran

/-- An operation supplies the scrutinee itself. In this case each
selected field is written by value, including out-of-order binders. -/
private theorem arm_writes_owned (prm : RowParams) (src : Source) (act : ActId)
    (pos : SPos) (k : Nat) (arm : Option Tree) (v : Owned) :
    ∀ pair ∈ armWrites prm src act pos k arm none v, ∃ w, pair.2 = .owned w := by
  intro pair mem
  unfold armWrites at mem
  split at mem
  · split at mem
    · obtain ⟨⟨field, binder⟩, _, found⟩ := List.mem_filterMap.1 mem
      obtain ⟨_, _, part⟩ := Option.bind_eq_some_iff.1 found
      obtain ⟨w, _, rfl⟩ := Option.map_eq_some_iff.1 part
      exact ⟨w, rfl⟩
    · cases mem
  · cases mem

private theorem quiet_owned_writes {writes : List (Place × Held)} {next : Row SourcePt}
    (owned : ∀ pair ∈ writes, ∃ w, pair.2 = .owned w) (rest : Quiet reach next) :
    Quiet reach (writeAll writes next) := by
  induction writes with
  | nil => exact rest
  | cons pair tail ih =>
    obtain ⟨p, h⟩ := pair
    obtain ⟨w, eq⟩ := owned (p, h) List.mem_cons_self
    change h = .owned w at eq
    subst h
    exact quiet_owned_write p w (ih fun a mem => owned a (List.mem_cons_of_mem _ mem))

/-- The selected branch and the operand exclusion use the same operation
and the same successful execution, prior to taking the goto. -/
theorem second_match_target {R : Reader} {src : SourceProgram}
    {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
    {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree} {initial : State (R.setting src)}
    {inputs : SValuation → Prop} {move : PartMove} {e : Tree} {dc : DeclaredCall (R.setting src)}
    {store u : Store} {events own : List RowEvent} {ctl : Control SourcePt}
    {targs : List String} {v : Owned}
    (here : Here R src m prior s f strand fn s0 initial inputs)
    (phase : f.point.phase = afterPartMove)
    (moved : partMove? (scopeAt fn f.point.pos) s0.stmt = some move)
    (is : Matches move.stmt e) (item : (rowExprs move.stmt).head? = some e)
    (decl : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name e = some dc)
    (inside : dc.endsRow = false)
    (called : CalledInPlace R src m s f dc.callee targs u own v)
    (spent : SecondSpent m s f move own)
    (ordinary : ∀ q, ctl = .goto q → q.caller = none)
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events ctl) :
    let names := move.names f.point.pos ++ scopeAt fn f.point.pos
    ∃ fuel, statementRead (R.params src) (R.source src) fn f.point = some (move.stmt, names, fuel) ∧
      Code.rowAt (R.code src) f.point f.act =
        withExpr (R.params src) (R.source src) f.readAct names fuel e
          (dispatched (R.params src) (R.source src) f.readAct fn (opening f.point) move.stmt []
            (followingWith fn.body f.point.pos) none) ∧
    ∃ k q, selectArm (R.params src) (R.source src) (armsOf move.stmt) v = .ok k ∧
      testTarget posInfo fn f.point.pos 0 ((boundIn move.stmt k (f.point.pos ++ [k])).map (·.2))
        move.stmt k (testEdge fn.body f.point.pos move.stmt (followingWith fn.body f.point.pos) k) = some q ∧
      ctl = .goto { fn := f.point.fn, pos := q.1.1, phase := q.1.2 } ∧
      ∀ name ∈ move.names f.point.pos,
        Unselected (m.emit s (events.map RowEvent.toEvKind)).trace (.binding f.readAct name.2) := by
  intro names
  have listed : listStage? (R.params src) (R.source src) f.point.fn s0.stmt f.point.phase = none := by
    rw [phase, here.named]
    exact RootTypes.second_unstaged _ _ _ _
  obtain ⟨pi, rd, fuel, opened, stmt, scope, read⟩ := open_second_read (sp := R.stateParams src)
    here.caller here.fn_ here.stands phase listed (m := move) (by
      have prod := Formed.partMove_prod moved
      rcases is with ⟨kind, _⟩ | ⟨kind, _⟩ <;>
        simp [statementMove?, stagedList?, prod.symm.trans kind, moved])
  have sourceRow := (here.row ran ordinary).resolve_right (by simp [phase, afterPartMove])
  rw [← here.named] at decl
  obtain ⟨call, object, library⟩ := operation_path decl inside
  have test : Matches pi.stmt e := by rw [stmt]; exact is
  have shape : Code.rowAt (R.code src) f.point f.act =
      withExpr (R.params src) (R.source src) f.readAct names fuel e
        (dispatched (R.params src) (R.source src) f.readAct fn (opening f.point) move.stmt []
          (followingWith fn.body f.point.pos) none) := by
    rw [sourceRow, opened.row f.act, ← here.own, opening,
      test.row (call_not_through decl) call object library, stmt, scope, opened.fuels, opened.next]
  have run := operation_continuation here.at_ ran here.fn_ read item shape called
  obtain ⟨k, q, selected, target, control⟩ := operation_match_target run
  refine ⟨fuel, read, shape, k, q, selected, target, control, ?_⟩
  unfold dispatched at run
  dsimp only [opening] at target
  simp only [opening, selected, List.append_nil, target] at run
  have writes := arm_writes_owned (R.params src) (R.source src) f.readAct f.point.pos k
    (armsOf move.stmt)[k]? v
  obtain ⟨suffix, rfl, quiet⟩ := quiet_owned_writes (reach := strand.reach) writes
    (next := goOn (opening f.point) (some q)) (quiet_finish _) _ _ _ _ _ run
  exact fun name mem => spent name mem suffix quiet

private theorem quiet_single_slot (slots : List Place) (v : Owned) {next : Row SourcePt}
    (rest : Quiet reach next) :
    Quiet reach (writeAll (slots.zip [.owned v]) next) := by
  cases slots with
  | nil => exact rest
  | cons p ps =>
    have empty : ps.zip ([] : List Held) = [] := by cases ps <;> rfl
    simp only [List.zip_cons_cons, empty, writeAll]
    exact quiet_owned_write _ _ rest

theorem quiet_returning (prm : RowParams) (src : Source) (fn : SourceFn)
    (pt : SourcePt) (act : ActId) (stmt : Tree) (v : Owned) :
    Quiet reach (returningRow prm src fn pt act stmt [.owned v]) := by
  unfold returningRow
  split
  · exact quiet_outside _
  split
  · apply quiet_single_slot
    split <;> exact quiet_operation_edge _ _ _ _ _ _ _ _
  split
  · exact quiet_single_slot _ _ (quiet_finish _)
  split
  · exact quiet_finish _
  · exact quiet_single_slot _ _ (quiet_finish _)

theorem quiet_settling (prm : RowParams) (src : Source) (fn : SourceFn)
    (pt : SourcePt) (act : ActId) (stmt : Tree) (x : String) (target : Option Arrival) (v : Owned) :
    Quiet reach (settling prm src fn pt act stmt x target (.owned v)) := by
  unfold settling
  rw [propagateCont]
  split
  · apply quiet_owned_write
    split <;> exact quiet_operation_edge _ _ _ _ _ _ _ _
  · exact quiet_returning _ _ _ _ _ _ _
  · exact quiet_outside _

/-- Use the actual suffix after the operation. The scope walk adds
any consumptions owed by the control to this trace. -/
theorem SecondSpent.after_operation {R : Reader} {src : SourceProgram}
    {made : Machine SourcePt} {s : StrandId}
    {g : Frame SourcePt} {move : PartMove} {own events : List RowEvent}
    {strand : Strand SourcePt} {store u : Store} {ctl : Control SourcePt}
    {fn : SourceFn} {stmt e : Tree} {scope : List (String × String)} {fuel : Nat}
    {resume : Held → Row SourcePt} {callee : String} {targs : List String} {v : Owned}
    (spent : SecondSpent made s g move own) (found : made.strand? s = some strand)
    (row : execRow strand.reach (Code.rowAt (R.code src) g.point g.act) made.store [] = .ok store events ctl)
    (resolved : (R.source src).fn? g.point.fn = some fn)
    (read : statementRead (R.params src) (R.source src) fn g.point = some (stmt, scope, fuel))
    (item : (rowExprs stmt).head? = some e)
    (shape : Code.rowAt (R.code src) g.point g.act =
      withExpr (R.params src) (R.source src) g.readAct scope fuel e resume)
    (called : CalledInPlace R src made s g callee targs u own v)
    (quiet : Quiet strand.reach (resume (.owned v))) :
    ∀ name ∈ move.names g.point.pos,
      Unselected (made.emit s (events.map RowEvent.toEvKind)).trace (.binding g.readAct name.2) := by
  have ran := operation_continuation found row resolved read item shape called
  obtain ⟨suffix, rfl, later⟩ := quiet _ _ _ _ _ ran
  exact fun name member => spent name member suffix later

section SecondArrival

open Arrivals
open _root_.Kernel.DescribeProof.Formed (liveEdges walkLeaves)

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {m made : Machine SourcePt} {prior earlier : List (Machine SourcePt)} {s : StrandId}
  {f g : Frame SourcePt} {strand : Strand SourcePt} {store : Store} {events : List RowEvent}
  {ctl : Control SourcePt} {w : Witness R} {permits : HostPermits} {fn : SourceFn} {s0 : Tree}
  {initial : State (R.setting src)} {inputs domain args : SValuation → Prop}
  {a : ArrivalAt (R.setting src)} {move : PartMove} {ed e : SymEdge (R.setting src)}
  {c actual : SymCall (R.setting src)} {before : List (Act (R.setting src))}

/-- A second row runs the local statement at its opening point, but its
continuation and the history used to remove held names belong to the
actual edge. Keep the valuation from that call through both sets of leaves. -/
theorem second_receives {names : List String} {k : Nat} {target : Option Arrival}
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) (known : CodeKnown R src)
    (ex : Execution (R.started src start received) env (m :: prior))
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    (row : CallRow R src prior s f.readAct made earlier g strand store events ctl)
    (here : Here R src made earlier s g strand fn s0 initial inputs)
    (kept : OthersKeep R src env made earlier) (writes : WritesTake R src env start made earlier)
    (mem : ed ∈ mkEdge fn (opening g.point) names k target before (some c) [])
    (lift : e = leaving g.point (move.held.map fun z => binderName z.1 g.point.pos) ed)
    (live : e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) fn)
    (call : e.call = some actual)
    (at_ : ArgumentsAt R src made earlier s g e.callPoint e.acts actual.info
      (walkLeaves e actual.after).2 initial domain a args)
    (empty : hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src)
      (Code.rowAt (R.code src) f.point f.act) f.point f.readAct = [])
    (resume : ∀ own r targs, CalledInPlace R src made s g actual.info.callee targs a.store own r →
      let b := { a with history := R.history src (made.afterRow s a.store own).trace }
      let S := callContinuation (R.setting src) (initial.applyAll e.acts) actual.info
      let vs := FromCall (initial.applyAll e.acts) actual.info a b (.owned r) args
      EdgeFrom R src made earlier s g S b vs →
      ∀ result, ResultEntry (R.setting src) actual.info result → result.held = .owned r →
      (∃ v, vs v ∧ CoversUnder (R.setting src) S b v) →
      (∀ name ∈ move.names g.point.pos,
        Unselected (made.emit s (events.map RowEvent.toEvKind)).trace (.binding g.readAct name.2)) ∧
      ∃ first extra, Formed.Within first ∧ Opening.Closed first ∧ (∀ x ∈ extra, ActsOnly x) ∧
        WentCut R src made earlier s g S vs (some b) strand.reach
          (mkEdge fn (opening g.point) names k target c.after none []) first [] extra store events ctl) :
    Receives R src m prior s f made earlier g e actual initial a args := by
  have ends : e.src = g.point ∧ e.dst.caller = none := by
    obtain ⟨_, shape, _⟩ := resumed_edge mem
    rw [lift, leaving, shape]
    obtain ⟨⟨⟨pos, ph⟩, passed⟩, _, eq⟩ := List.mem_map.mp mem
    rw [← eq]
    exact ⟨rfl, rfl⟩
  intro own r targs called b S vs T origin result typed held admits follow
  obtain ⟨off, first, extra, within_, closed, only, went⟩ := resume own r targs called origin result typed held admits
  have lifted := call
  rw [lift] at lifted
  obtain ⟨d, roots, taken, late, aside, last, out, dst, _, split, whole, going⟩ :=
    second_resumed_walk mem lifted within_ went only
  rw [← lift] at dst split
  have arg := at_
  rw [split] at arg
  change ArgumentsAt R src made earlier s g e.callPoint e.acts actual.info
    (first ++ taken) initial domain a args at arg
  have onEdge : FormsProof.OnEdge R src g S first := ⟨taken, after_listed arg⟩
  obtain ⟨_, _, _, wf, _⟩ := call_continues_of_reads h.accepts h.reads h.laws arg.into arg.state
  obtain ⟨same, versions⟩ := write_keeps h.accepts h.reads h.laws writes here.ready wf admits follow
    going.along onEdge within_ closed (show b.place = _ from at_.place)
  exact operation_walk_with (extra := extra) h free known ex ready arrives row here kept live
    ends.1 dst (by rw [dst, ends.2, here.caller]) call at_ _ (second_spent_names (move := move) (f := g) off)
    split whole (SlotsAfterLeaves.empty empty) going closed same versions

/-- The local statement acts precede both its own leaves and those added
by the holding row. The argument valuation belongs to the lifted edge. -/
theorem second_arguments_before_leaves {names : List String} {k : Nat} {target : Option Arrival}
    (mem : ed ∈ mkEdge fn (opening g.point) names k target before (some c) [])
    (lift : e = leaving g.point (move.held.map fun z => binderName z.1 g.point.pos) ed)
    (call : e.call = some actual)
    (at_ : ArgumentsAt R src made earlier s g e.callPoint e.acts actual.info
      (walkLeaves e actual.after).2 initial domain a args)
    {first : List (Act (R.setting src))} {extra : List String}
    (steps : c.after = first ++ extra.map Act.leave)
    (within_ : Formed.Within first) :
    actual.info = c.info ∧ ∃ taken, ArgumentsAt R src made earlier s g e.callPoint e.acts actual.info
      (first ++ taken) initial domain a args := by
  obtain ⟨gone, localCall, _⟩ := resumed_edge mem
  have lifted := call
  simp only [lift, leaving, localCall, Option.some.injEq] at lifted
  subst actual
  obtain ⟨taken, late, split, _⟩ := split_call_leaves (e := e) within_
    (extra ++ gone ++ move.held.map fun z => binderName z.1 g.point.pos)
  simp only [List.map_append, ← List.append_assoc] at split
  refine ⟨rfl, taken, ?_⟩
  dsimp only at at_
  rw [steps, split] at at_
  exact at_

theorem second_arguments {names : List String} {k : Nat} {target : Option Arrival}
    (mem : ed ∈ mkEdge fn (opening g.point) names k target before (some c) [])
    (lift : e = leaving g.point (move.held.map fun z => binderName z.1 g.point.pos) ed)
    (call : e.call = some actual)
    (at_ : ArgumentsAt R src made earlier s g e.callPoint e.acts actual.info
      (walkLeaves e actual.after).2 initial domain a args)
    (within_ : Formed.Within c.after) :
    actual.info = c.info ∧ ∃ taken, ArgumentsAt R src made earlier s g e.callPoint e.acts actual.info
      (c.after ++ taken) initial domain a args := by
  exact second_arguments_before_leaves (extra := []) mem lift call at_
    (by rw [List.map_nil, List.append_nil]) within_

/-- The operation resumes with a write, then ends the supplied operand
bindings before the lexical roots. Only lexical roots request releases. -/
private theorem binding_cut {S : State (R.setting src)} {vs out : SValuation → Prop}
    {b last : ArrivalAt (R.setting src)} {es : List RowEvent}
    {first : List (Act (R.setting src))} {dest : SPos} {ends : List String}
    (named : g.point.fn = fn.name)
    (mem : ed ∈ mkEdge fn (opening g.point) [] 0 (followingWith fn.body dest) before (some c) [])
    (released : ReleasesLeaving (R.params src) g.readAct)
    (bound : ∀ x ∈ ends, referentBinding x = none)
    (own : NamesOwn fn.params)
    (within_ : Formed.Within first)
    (along : AlongFrom R src made earlier s g S vs (some b) first last out)
    (valid : ValidAs made s g.readAct es (S.applyAll first) last)
    (places : last.place = (R.reading src made earlier s g).place) :
    Does strand.reach (fun t ev control =>
      ∃ (gone : List String) (d : SymEdge (R.setting src)) last out,
        ed.call = some { c with after := c.after ++ gone.map Act.leave } ∧
        d.dst = ed.dst ∧ d.dst.caller = none ∧
        GoingCut R src made earlier s g S vs (some b) strand.reach d t ev control
          first [] [] (ends ++ gone) [] last out)
      True (edge (fun q _ => q) (R.params src) posInfo fn g.readAct g.point.pos 0 []
        (followingWith fn.body dest) [] ends) last.store es := by
  unfold mkEdge at mem
  dsimp only [opening] at mem
  unfold edge
  cases h : (followingWith fn.body dest).map (throughCompletion fn.body g.point.pos 0) with
  | none => exact does_outside fun _ => trivial
  | some q =>
    obtain ⟨⟨pos, ph⟩, passed⟩ := q
    rw [h] at mem
    simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton] at mem
    subst ed
    let gone := leavingRootsBy posInfo fn g.point.pos 0 pos ph []
    let d : SymEdge (R.setting src) := { src := g.point, k := 0, dst := { fn := g.point.fn, pos, phase := ph },
      passed, acts := first ++ (ends ++ gone).map Act.leave }
    have go : ∀ control, Leads [] (ends ++ gone) d.dst control →
        leftOwed strand.reach (S.applyAll d.acts) g.readAct control = [] →
        GoingCut R src made earlier s g S vs (some b) strand.reach d last.store es control
          first [] [] (ends ++ gone) [] last out := by
      intro control leads owed
      exact {
        ordered := rfl
        only := fun _ hx => by cases hx
        acts := ⟨ends ++ gone, rfl, .refl _⟩
        early := fun _ hx => (within_.leaves hx).elim
        leaves := fun _ root _ eq => (within_.leaves (root := root) (by rw [eq]; simp)).elim
        bound := by
          intro x hx
          change x ∈ ends ++ gone at hx
          exact (List.mem_append.1 hx).elim (bound x) fun hg =>
            (leaving_own own g.point.pos 0 pos ph x hg).1
        extras := fun _ hx => by cases hx
        leads
        hidden := fun _ hx => by cases hx
        along
        places := congrFun places
        left := by rw [owed]; exact .same valid [] }
    simp only [List.nil_append]
    have dst : d.dst = { fn := fn.name, pos, phase := ph } := by
      change ({ fn := g.point.fn, pos, phase := ph } : SourcePt) = _
      rw [named]
    split
    · rename_i empty _
      exact does_finish ⟨gone, d, last, out, rfl, rfl, rfl, go _ (.inl ⟨.inl (congrArg Control.goto dst.symm), empty⟩) rfl⟩
    · refine does_finish ⟨gone, d, last, out, rfl, rfl, rfl, go _ (.inr ⟨_, by rw [dst]⟩) ?_⟩
      unfold leftOwed
      refine owed_first strand.reach (names := ends ++ gone) (first := []) (rel := (R.params src).release
        { fn := fn.name, pos := g.point.pos, phase := 0 } g.readAct gone)
        (fun _ hx => by cases hx) fun x hx => ?_
      obtain ⟨n, hn, eq⟩ := released _ _ x hx
      refine ⟨n, List.mem_append_right ends hn, by rw [eq]; rfl, fun y hy same => ?_⟩
      change y ∈ (S.applyAll (first ++ (ends ++ gone).map Act.leave)).roots at hy
      exact (left_roots hy).2 (List.mem_append_right ends (same ▸ hn))

/-- A rewritten let or give declares the result before the held names leave. -/
theorem second_binding_receives {x ver : String} {dest : SPos} {expr : Tree} {fuel : Nat} {scope : List (String × String)}
    {callee : String} {targs : List String} {u : Store} {own : List RowEvent} {r : Owned}
    (operation : CalledInPlace R src made s g callee targs u own r)
    (spent : SecondSpent made s g move own)
    (read : statementRead (R.params src) (R.source src) fn g.point = some (move.stmt, scope, fuel))
    (item : (rowExprs move.stmt).head? = some expr)
    (ends pending : List String)
    (order : (move.held.map fun z => binderName z.1 g.point.pos).Perm (ends ++ pending))
    (shape : Code.rowAt (R.code src) g.point g.act =
      withExpr (R.params src) (R.source src) g.readAct scope fuel expr fun v =>
        .write (Place.binding g.readAct (binderName x dest)) v
          (edge (fun q _ => q) (R.params src) posInfo fn g.readAct g.point.pos 0 []
            (followingWith fn.body dest) [] ends))
    (bind : c.after = [.declare x (binderName x dest) c.info.result ver])
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) (known : CodeKnown R src)
    (ex : Execution (R.started src start received) env (m :: prior))
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    (row : CallRow R src prior s f.readAct made earlier g strand store events ctl)
    (here : Here R src made earlier s g strand fn s0 initial inputs)
    (kept : OthersKeep R src env made earlier) (writes : WritesTake R src env start made earlier)
    (mem : ed ∈ mkEdge fn (opening g.point) [] 0 (followingWith fn.body dest) before (some c) [])
    (lift : e = leaving g.point (move.held.map fun z => binderName z.1 g.point.pos) ed)
    (live : e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) fn)
    (call : e.call = some actual)
    (at_ : ArgumentsAt R src made earlier s g e.callPoint e.acts actual.info
      (walkLeaves e actual.after).2 initial domain a args)
    (empty : hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src)
      (Code.rowAt (R.code src) f.point f.act) f.point f.readAct = [])
    : Receives R src m prior s f made earlier g e actual initial a args := by
  intro ev value ts called b S vs T origin result typed held admits follow
  have off := spent.after_operation here.at_ row.row here.fn_ read item shape operation
    (quiet_owned_write _ _ (quiet_operation_edge _ _ _ _ _ _ _ _ ends))
  have spentNames := second_spent_names (move := move) (f := g) off
  have bound : ∀ x ∈ ends, referentBinding x = none :=
    fun x hx => (spentNames x (order.mem_iff.2 (List.mem_append_left _ hx))).1
  have within_ : Formed.Within c.after := by rw [bind]; exact Formed.within_one rfl
  obtain ⟨same, taken, atWrite⟩ := second_arguments mem lift call at_ within_
  have acts : c.after = [.declare x (binderName x dest) actual.info.result ver] := by rw [same, bind]
  have closed : Opening.Closed c.after := by
    rw [acts]
    exact Opening.closed_cons (Opening.opening_binder (σ := R.setting src) x x dest actual.info.result ver) Opening.closed_nil
  have post : ∃ (gone : List String) (d : SymEdge (R.setting src)) last out,
      ed.call = some { c with after := c.after ++ gone.map Act.leave } ∧
      d.dst = ed.dst ∧ d.dst.caller = none ∧
      GoingCut R src made earlier s g S vs (some b) strand.reach d store events ctl
        c.after [] [] (ends ++ gone) [] last out := by
    obtain ⟨exec, stood⟩ := stood_after_call (a := a) (st := S) h.validity here.at_ here.fn_ read item shape called
    have ran := row.row
    rw [exec] at ran
    unfold vs at origin ⊢
    rw [← held] at origin ran stood ⊢
    let first : List (Act (R.setting src)) := [.declare x (binderName x dest) actual.info.result ver]
    let post := fun t ev ctl =>
      ∃ (gone : List String) (d : SymEdge (R.setting src)) last out,
        ed.call = some { c with after := c.after ++ gone.map Act.leave } ∧
        d.dst = ed.dst ∧ d.dst.caller = none ∧
        GoingCut R src made earlier s g S (FromCall (initial.applyAll e.acts) actual.info a b result.held args)
          (some b) strand.reach d t ev ctl first [] [] (ends ++ gone) [] last out
    have finished : post store events ctl := by
      rw [acts] at atWrite
      refine (after_binding (Post := post) (result := result) (x := x) (pos := dest) (ver := ver) (tail := taken)
        h.accepts h.reads h.laws writes here.ready here.at_ here.reach_plain atWrite origin rfl typed stood ?_).1 _ _ _ ran
      intro d out es more valid placed
      exact binding_cut here.named mem
        (fun pt gone _ member => h.reads.places.releases.leaving pt g.readAct gone member)
        bound (params_own h.reads here.mem) (Formed.within_one rfl) more valid (placed.trans at_.place)
    obtain ⟨gone, d, last, out, shape', dst, caller, going⟩ := finished
    exact ⟨gone, d, last, out, shape', dst, caller, by rw [acts]; exact going⟩
  obtain ⟨gone, d, last, out, shape', dst, caller, going⟩ := post
  let saved := move.held.map fun z => binderName z.1 g.point.pos
  have srcEq : e.src = g.point := by simp only [lift, leaving, shape']
  have dstEq : d.dst = e.dst := by simp only [lift, leaving, shape', dst]
  have after : actual.after = c.after ++ (gone ++ saved).map Act.leave := by
    have eq := call
    simp only [lift, leaving, shape', Option.some.injEq] at eq
    rw [← eq, List.map_append, ← List.append_assoc] <;> rfl
  obtain ⟨taken', late, split, whole⟩ := split_call_leaves (e := e) within_ (gone ++ saved)
  rw [← after] at split
  have perm : (gone ++ saved).Perm ((ends ++ gone) ++ pending) := by
    refine (order.append_left gone).trans ?_
    rw [← List.append_assoc]
    exact List.perm_append_comm.append_right pending
  have onEdge : FormsProof.OnEdge R src g S c.after := ⟨taken, after_listed atWrite⟩
  obtain ⟨_, _, _, wf, _⟩ := call_continues_of_reads h.accepts h.reads h.laws atWrite.into atWrite.state
  obtain ⟨keeps, versions⟩ := write_keeps h.accepts h.reads h.laws writes here.ready wf admits follow
    going.along onEdge within_ closed (show b.place = _ from at_.place)
  exact operation_walk_order (extra := []) (own := []) (roots := ends ++ gone) h free known ex ready arrives
    row here kept live srcEq dstEq (caller.trans here.caller.symm) call at_ pending
    (fun y hy => spentNames y (order.mem_iff.2 (List.mem_append_right _ hy))) split whole perm
    (SlotsAfterLeaves.empty empty) going closed keeps versions

/-- Discard has no post-call action before the leaves. The concrete
edge still runs at local phase zero, including on the second row. -/
theorem second_discard_receives {expr : Tree} {fuel : Nat} {scope : List (String × String)}
    {callee : String} {targs : List String} {u : Store} {own : List RowEvent} {r : Owned}
    (operation : CalledInPlace R src made s g callee targs u own r)
    (spent : SecondSpent made s g move own)
    (read : statementRead (R.params src) (R.source src) fn g.point = some (move.stmt, scope, fuel))
    (item : (rowExprs move.stmt).head? = some expr)
    (shape : Code.rowAt (R.code src) g.point g.act =
      withExpr (R.params src) (R.source src) g.readAct scope fuel expr fun _ =>
        assignmentEdge (R.params src) fn g.point g.readAct [])
    (discard : c.after = [])
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) (known : CodeKnown R src)
    (ex : Execution (R.started src start received) env (m :: prior))
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    (row : CallRow R src prior s f.readAct made earlier g strand store events ctl)
    (here : Here R src made earlier s g strand fn s0 initial inputs)
    (kept : OthersKeep R src env made earlier) (writes : WritesTake R src env start made earlier)
    (mem : ed ∈ mkEdge fn (opening g.point) [] 0 (followingWith fn.body g.point.pos) before (some c) [])
    (lift : e = leaving g.point (move.held.map fun z => binderName z.1 g.point.pos) ed)
    (live : e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) fn)
    (call : e.call = some actual)
    (at_ : ArgumentsAt R src made earlier s g e.callPoint e.acts actual.info
      (walkLeaves e actual.after).2 initial domain a args)
    (empty : hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src)
      (Code.rowAt (R.code src) f.point f.act) f.point f.readAct = [])
    : Receives R src m prior s f made earlier g e actual initial a args := by
  refine second_receives h free known ex ready arrives row here kept writes mem lift live call at_ empty ?_
  intro ev value ts called b S vs origin result typed held _
  have off := spent.after_operation here.at_ row.row here.fn_ read item shape operation
    (quiet_discard _ _ _ _)
  refine ⟨off, [], [], Formed.within_nil, Opening.closed_nil, (fun _ no => nomatch no), ?_⟩
  obtain ⟨exec, stood⟩ := stood_after_call (a := a) (st := S) h.validity here.at_ here.fn_
    read item shape called
  have ran := row.row
  rw [exec] at ran
  have along := after_call origin (show b.place = _ from at_.place)
  rw [discard]
  suffices Does strand.reach (WentCut R src made earlier s g S vs (some b) strand.reach
      (mkEdge fn (opening g.point) [] 0 (followingWith fn.body g.point.pos) [] none []) [] [] [])
      True (assignmentEdge (R.params src) fn g.point g.readAct []) a.store ev from this.1 _ _ _ ran
  exact does_edge_cut (a := b) (pt := opening g.point) (k := 0) (owns := []) (hidden := []) (established := [])
    (extra := []) (first := []) (target := followingWith fn.body g.point.pos)
    (prm := R.params src) here.named rfl
    (fun pt gone _ member => h.reads.places.releases.leaving pt g.readAct gone member)
    (fun _ member => by cases member) (fun _ member => by cases member)
    (fun q ph x member => (leaving_own (params_own h.reads here.mem) g.point.pos 0 q ph x member).1)
    (fun _ member => by cases member) Formed.within_nil (congrFun at_.place)
    along (.same stood.valid []) (fun _ member => member)

/-- A local following edge can enter atomic completion. Use the destination
of the resumed edge to determine its slots before appending held leaves. -/
theorem second_following {dest : SPos} {pi : PosInfo} {rd : ActReads (R.setting src)} {fuel : Nat}
    (h : DescribePremises w permits src env start received)
    (covered : RunsCovered) (formed : AcceptedCodeFormed)
    (free : RaceFreeRuns (R.started src start received) env)
    (known : CodeKnown R src) (parts : ∀ p q, PartsFollow (R.symbolic src) (R.derives src) p q)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (reads : ReadsThere R src m prior)
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    (row : CallRow R src prior s f.readAct made earlier g strand store events ctl)
    (here : Here R src made earlier s g strand fn s0 initial inputs)
    (phase : g.point.phase = afterPartMove)
    (moved : partMove? (scopeAt fn g.point.pos) s0.stmt = some move)
    (opened : OpenAt (R.params src) (R.stateParams src) (R.source src) fn g.point s0 pi rd fuel move.written
      (move.held.map fun x => binderName x.1 g.point.pos))
    (edges : stmtEdges (R.params src) (R.stateParams src) (R.source src) fn (opening g.point) pi.stmt rd fuel =
      mkEdge fn (opening g.point) [] 0 (followingWith fn.body dest) before (some c) [])
    (ret : move.stmt.prod ≠ "return_stmt") (passed : propagated? move.stmt = none)
    (take : ∀ d ∈ mkEdge fn (opening g.point) [] 0 (followingWith fn.body dest) before (some c) [],
      FollowsAt d.dst ctl ∧
      let edge := leaving g.point (move.held.map fun z => binderName z.1 g.point.pos) d
      ∀ call, edge.call = some call → edge ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) fn →
      ∀ {domain a args}, ArgumentsAt R src made earlier s g edge.callPoint edge.acts call.info
        (walkLeaves edge call.after).2 initial domain a args →
      Here R src made earlier s g strand fn s0 initial domain →
      hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src)
        (Code.rowAt (R.code src) f.point f.act) f.point f.readAct = [] →
      Receives R src m prior s f made earlier g edge call initial a args) :
    OperationReturns R src m prior s f made earlier g store events ctl := by
  have nonempty := opened.some_ (here.listed h.accepts h.reads).1
  have lifted := opened.edges _ edges (by
    intro d member
    obtain ⟨⟨⟨pos, ph⟩, pass⟩, _, eq⟩ := List.mem_map.mp member
    rw [← eq]
    exact ⟨rfl, fun none_ => absurd none_ (Option.some_ne_none _)⟩)
  rw [edges] at nonempty
  obtain ⟨d, mem⟩ := List.exists_mem_of_ne_nil _ nonempty
  let saved := move.held.map fun z => binderName z.1 g.point.pos
  let edge := leaving g.point saved d
  have member : edge ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn g.point := by
    rw [lifted]
    exact List.mem_map.2 ⟨d, mem, rfl⟩
  obtain ⟨_, shape, localEdge, localMem, same, _⟩ := resumed_edge mem
  have destEq : edge.dst = localEdge.dst := by simp only [edge, leaving, shape, same]
  have landing : TakeLanded fn g.point edge := by
    have lands := mk_takes (fun _ found => .inl (following_came found)) localEdge localMem
    unfold TakeLanded
    rw [destEq]
    exact lands
  have empty := taking_slots h.contexts.names.source h.reads here.mem here.fn_ here.stands
    (by rw [← Formed.partMove_prod moved]; exact ret) (by rw [RootTypes.rowStmt_some moved]; exact passed)
    landing f.act
  have noExit : edge.exit = none := by
    obtain ⟨⟨⟨pos, ph⟩, pass⟩, _, eq⟩ := List.mem_map.mp mem
    simp only [edge, leaving, shape]
    rw [← eq]
  obtain ⟨next, resume⟩ := take d mem
  obtain ⟨call, called⟩ : ∃ call, edge.call = some call := by simp [edge, leaving, shape]
  rw [← same, ← destEq] at next
  exact following_arrival h covered formed free known parts so reads ready arrives row here member called
    noExit landing.2.1 (by simp [phase, afterPartMove]) empty next (resume call called)

/-- A discarded operation on a rewritten statement follows the ordinary
successor of the statement. Only the lifted call appears in the program. -/
theorem second_discard_returns {child : Tree} {rest : List Tree} {dc : DeclaredCall (R.setting src)}
    {targs : List String} {u : Store} {own : List RowEvent} {r : Owned}
    (h : DescribePremises w permits src env start received)
    (covered : RunsCovered) (formed : AcceptedCodeFormed)
    (free : RaceFreeRuns (R.started src start received) env)
    (known : CodeKnown R src) (parts : ∀ p q, PartsFollow (R.symbolic src) (R.derives src) p q)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (reads : ReadsThere R src m prior)
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    (row : CallRow R src prior s f.readAct made earlier g strand store events ctl)
    (here : Here R src made earlier s g strand fn s0 initial inputs)
    (kept : OthersKeep R src env made earlier) (writes : WritesTake R src env start made earlier)
    (ordinary : ∀ q, ctl = .goto q → q.caller = none)
    (phase : g.point.phase = afterPartMove)
    (listed : listStage? (R.params src) (R.source src) g.point.fn s0.stmt g.point.phase = none)
    (moved : partMove? (scopeAt fn g.point.pos) s0.stmt = some move)
    (kind : move.stmt.prod = "expr_stmt") (kids : move.stmt.kids = child :: rest)
    (decl : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name (.node "expr" [child]) = some dc)
    (inside : dc.endsRow = false)
    (op : CalledInPlace R src made s g dc.callee targs u own r)
    (spent : SecondSpent made s g move own) :
    OperationReturns R src m prior s f made earlier g store events ctl := by
  obtain ⟨pi, rd, fuel, opened, statement, scope, read⟩ :=
    open_second_read (sp := R.stateParams src) here.caller here.fn_ here.stands phase listed
      (second_choice here.stands here.named phase listed moved (here.listed h.accepts h.reads).1)
  have nonempty := opened.some_ (here.listed h.accepts h.reads).1
  obtain ⟨before, info, edges⟩ := discard_edges (pt := opening g.point) (stmt := pi.stmt) (child := child) (rest := rest) rfl
    (by rw [statement, kind]) (by rw [statement, kids]) decl inside nonempty
  have rowShape : Code.rowAt (R.code src) g.point g.act =
      withExpr (R.params src) (R.source src) g.readAct (move.names g.point.pos ++ scopeAt fn g.point.pos)
        fuel (.node "expr" [child]) fun _ => assignmentEdge (R.params src) fn g.point g.readAct [] := by
    have atRow := (here.row row.row ordinary).resolve_right (by simp [phase, afterPartMove])
    have path := decl
    rw [← here.named] at path
    obtain ⟨call, object, library⟩ := operation_path path inside
    obtain ⟨spawn, noStart, _⟩ := operation_unmarked path inside
    rw [atRow, opened.row, here.own]
    simp only [stmtRow, opening, Formed.early0, statement, kind, kids, call, spawn, object,
      library, noStart, opened.next, scope, opened.fuels, ↓reduceIte] <;> rfl
  have passed := row_unpropagated h.reads here.mem here.stands (by rw [← Formed.partMove_prod moved, kind]; decide)
  rw [RootTypes.rowStmt_some moved] at passed
  refine second_following h covered formed free known parts so reads ready arrives row here phase moved opened
    edges (by rw [kind]; decide) passed ?_
  intro d mem
  refine ⟨?_, ?_⟩
  · refine own_execRow_finishes strand.reach ?_ row.row
    rw [rowShape]
    exact RowFinishes.of_withExpr fun _ => following_finishes (pt := opening g.point) here.named rfl mem g.readAct []
  intro edge call called live domain a args at_ current slots
  have item : (rowExprs move.stmt).head? = some (.node "expr" [child]) := by simp [rowExprs, kind, kids]
  exact second_discard_receives op spent read item rowShape rfl h free known so.execution ready arrives
    row current kept writes mem rfl live called at_ slots

/-- An ordinary declaration and a give both write the binder selected
by the statement before following its destination. -/
theorem second_binding_returns {expr : Tree} {x : String} {dest : SPos} {dc : DeclaredCall (R.setting src)}
    {targs : List String} {u : Store} {own : List RowEvent} {r : Owned}
    (h : DescribePremises w permits src env start received)
    (covered : RunsCovered) (formed : AcceptedCodeFormed)
    (free : RaceFreeRuns (R.started src start received) env)
    (known : CodeKnown R src) (parts : ∀ p q, PartsFollow (R.symbolic src) (R.derives src) p q)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (reads : ReadsThere R src m prior)
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    (row : CallRow R src prior s f.readAct made earlier g strand store events ctl)
    (here : Here R src made earlier s g strand fn s0 initial inputs)
    (kept : OthersKeep R src env made earlier) (writes : WritesTake R src env start made earlier)
    (ordinary : ∀ q, ctl = .goto q → q.caller = none)
    (phase : g.point.phase = afterPartMove)
    (listed : listStage? (R.params src) (R.source src) g.point.fn s0.stmt g.point.phase = none)
    (moved : partMove? (scopeAt fn g.point.pos) s0.stmt = some move)
    (binds : BindsResult fn g.point.pos move.stmt expr x dest)
    (passed : propagated? move.stmt = none) (item : (rowExprs move.stmt).head? = some expr)
    (decl : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name expr = some dc)
    (inside : dc.endsRow = false)
    (op : CalledInPlace R src made s g dc.callee targs u own r)
    (spent : SecondSpent made s g move own) :
    OperationReturns R src m prior s f made earlier g store events ctl := by
  obtain ⟨pi, rd, fuel, opened, statement, scope, read⟩ :=
    open_second_read (sp := R.stateParams src) here.caller here.fn_ here.stands phase listed
      (second_choice here.stands here.named phase listed moved (here.listed h.accepts h.reads).1)
  have nonempty := opened.some_ (here.listed h.accepts h.reads).1
  rw [statement] at nonempty
  obtain ⟨before, info, ver, edges⟩ := binding_edges (pt := opening g.point) rfl binds passed decl inside nonempty
  let saved := move.held.map fun z => binderName z.1 g.point.pos
  let ends := if move.stmt.prod = "let_stmt" then saved.reverse else []
  let pending := if move.stmt.prod = "let_stmt" then [] else saved
  have order : saved.Perm (ends ++ pending) := by
    unfold ends pending
    split
    · rw [List.append_nil]
      exact (List.reverse_perm saved).symm
    · exact .refl _
  have rowShape : Code.rowAt (R.code src) g.point g.act =
      withExpr (R.params src) (R.source src) g.readAct (move.names g.point.pos ++ scopeAt fn g.point.pos)
        fuel expr fun v => .write (Place.binding g.readAct (binderName x dest)) v
          (edge (fun q _ => q) (R.params src) posInfo fn g.readAct g.point.pos 0 []
            (followingWith fn.body dest) [] ends) := by
    have atRow := (here.row row.row ordinary).resolve_right (by simp [phase, afterPartMove])
    have path := decl
    rw [← here.named] at path
    obtain ⟨call, object, library⟩ := operation_path path inside
    obtain ⟨spawn, noStart, _⟩ := operation_unmarked path inside
    rw [atRow, opened.row, here.own]
    cases binds with
    | give _ _ kind init rhs =>
      have nil : ends = [] := by simp [ends, kind]
      rw [nil]
      simp only [stmtRow, opening, Formed.early0, statement, kind, init, rhs, call, object, library, scope,
        opened.fuels, Nat.reduceBEq, Bool.or_self, Bool.false_eq_true, ↓reduceIte] <;> rfl
    | ordinary _ _ _ _ kind form noValue kids right rhs =>
      obtain ⟨pi0, found, _, sc, _⟩ := position_info here.stands
      have eq : savedOperandEnds posInfo fn g.point.pos (move.names g.point.pos ++ scopeAt fn g.point.pos) = ends := by
        simp only [savedOperandEnds, found, sc, List.length_append, Nat.add_sub_cancel, List.take_left,
          ends, kind, ↓reduceIte, PartMove.names, List.map_map, saved] <;> rfl
      simp only [stmtRow, opening, Formed.early0, statement, kind, form, noValue, kids, right, rhs, call,
        spawn, object, library, noStart, opened.next, scope, opened.fuels, eq, Nat.zero_ne_one, beq_iff_eq, ↓reduceIte] <;> rfl
  rw [← statement] at edges
  refine second_following h covered formed free known parts so reads ready arrives row here phase moved opened
    edges (by rcases binds.kind with kind | kind <;> simp [kind]) passed ?_
  intro d mem
  refine ⟨?_, ?_⟩
  · refine own_execRow_finishes strand.reach ?_ row.row
    rw [rowShape]
    exact RowFinishes.of_withExpr fun _ => .write _ _ _
      (following_finishes (pt := opening g.point) here.named rfl mem g.readAct [] ends)
  intro edge call called live domain a args at_ current slots
  exact second_binding_receives (ver := ver) op spent read item ends pending order rowShape rfl h free known so.execution ready arrives
    row current kept writes mem rfl live called at_ slots

open RootTypes in
/-- A held operand changes the expression read by the row, but the
assignment still targets the original place. Recover the declaration
before reading the source type equation, and use roots after the call. -/
theorem second_assignment_typed {p expr original : Tree} {dc : DeclaredCall (R.setting src)}
    {q : SPt} {info : CallInfo (R.setting src)} {after tail : List (Act (R.setting src))}
    {fuel : Nat} {tag resultName site : String} {nm : String → String}
    (h : DescribePremises w permits src env start received)
    (here : Here R src made earlier s g strand fn s0 initial inputs)
    (moved : partMove? (scopeAt fn g.point.pos) s0.stmt = some move)
    (listed : listStage? (R.params src) (R.source src) fn.name s0.stmt g.point.phase = none)
    (kids : RowKids original s0.stmt)
    (kind : move.stmt.prod = "set_stmt")
    (target : move.stmt.kids.find? (·.prod == "place") = some p)
    (rhs : move.stmt.kids.find? (·.prod == "expr") = some expr)
    (decl : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name expr = some dc)
    (at_ : ArgumentsAt R src made earlier s g q before info (after ++ tail) initial domain a args) :
    let rd := heldReads move g.point.pos (scopeReads (R.params src) (R.stateParams src) (R.source src) fn g.point.pos)
    let S := callContinuation (R.setting src) (initial.applyAll before) info
    callInfoOf rd fuel dc nm resultName site = some (before, info) →
    targetActs rd fuel tag info.result p = some after →
    Walked fn g.point.pos move.written p ∧ p.prod = "place" ∧ SlotsApart S ∧
    ∀ done act, done ++ [act] = after → act.WritesTyped (S.applyAll done) := by
  intro rd S built writes
  have oldKind := (Formed.partMove_prod moved).symm.trans kind
  obtain ⟨p', e', read⟩ := set_second h.reads here.mem here.stands oldKind moved
  have hp := Option.some.inj (read.target.symm.trans target)
  have he := Option.some.inj (read.expr.symm.trans rhs)
  subst p' e'
  have rows := kids.rows
  simp only [rowExprs, oldKind, read.expr0, Option.toList_some, List.cons.injEq, and_true] at rows
  have orig : move.written expr = original := rows
  subst original
  have inside := (here.listed h.accepts h.reads).2.2
  have written := row_written (root_of (stmt_derived h.reads here.mem here.stands))
    (e := move.written expr) (by rw [kids.rows]; exact List.mem_cons_self)
  obtain ⟨d, originalDecl, same⟩ := ListCalls.moved_declaration (dc := dc) moved kids written
    (by simp only [rowExprs, kind, rhs, Option.toList_some, List.headD_cons]; exact decl)
  have whole := unguarded (grown_at h.reads here.mem here.stands) (.inl (by rw [oldKind]; decide))
  have live : Listed.erased true s0.stmt.prod = false := by rw [oldKind]; decide
  have place := found_prod read.target0
  have there := kid_place inside here.stands whole (List.mem_of_find?_eq_some read.target0) live place
  have et := kid_typed inside here.stands whole (List.mem_of_find?_eq_some read.expr0) live (found_prod read.expr0)
  have declared := ListCalls.declared_expr_type h.reads here.mem et (found_prod read.expr0) originalDecl
  obtain ⟨rootTy, pageTy, map⟩ := RootTypes.map_read h.reads here.mem
  obtain ⟨wf, typed⟩ := (RootTypes.coded R src h.accepts h.reads h.laws here.mem).rows
    g.point here.named initial here.state here.caller
  obtain ⟨_, pre, call⟩ := call_transfer h.accepts h.reads at_.into at_.state
  have quiet : Formed.Rootless before := RootTypes.info_rootless (fun _ _ ⟨_, _⟩ arg => Formed.atom_rootless arg) built
  obtain ⟨well, kept⟩ := RootTypes.call_typed h.laws wf typed pre (silent_wanted (rootless_silent quiet)) call
  refine ⟨read.walked there, place, typed_slots_apart h.reads here.mem well kept, ?_⟩
  have mem : move ∈ heldMoves (R.params src) (R.source src) fn g.point.pos g.point.phase := by
    unfold heldMoves
    rw [here.stands]
    dsimp only
    rw [listed]
    apply Option.mem_toList.2
    simp [statementMove?, stagedList?, oldKind, moved]
  have rooted : Rooted rd (nameTy (R.stateParams src) fn g.point.pos move rootTy) S := by
    rcases (held_at h.reads here.mem map well kept mem).same with readHeld | gone
    · exact second_rooted h.reads here.mem map inside well kept mem readHeld
    refine rooted_by none (words h.reads here.mem) inside (roots_typed h.reads here.mem map.toMapGiven well kept)
      read.atoms (fun _ free => nameTy_scope free) ?_ read.names read.refers
    intro x atom named ver ty lookup _
    rw [save_index here.stands listed, Option.map_none] at gone
    rw [gone (x, atom) (StateProof.mem_of_lookup _ named)] at lookup
    cases lookup
  have fit : Each Fit p := ((typed_fit h.reads here.mem _ there).kid (k := .node "atom" [p])
    List.mem_cons_self).kid List.mem_cons_self
  have base := read.place_typed (prm := R.params src) (src := R.source src) fit
    (written_place h.reads h.laws here.mem map (scope_walks (prm := R.params src) (sp := R.stateParams src)
      (src := R.source src) (f := fn) (pos := g.point.pos)).types (written_none rfl) rfl place there)
  intro done act last
  have formed := after_prefix h.accepts h.reads at_
  unfold targetActs at writes
  obtain ⟨⟨as, addr⟩, found, rest⟩ := Option.bind_eq_some_iff.1 writes
  dsimp only at rest
  obtain ⟨act', gives, rest⟩ := Option.bind_eq_some_iff.1 rest
  cases rest
  obtain ⟨rfl, eq⟩ := List.append_inj' last rfl
  cases eq
  refine RootTypes.target_written h.laws found gives well formed rooted base fun ty has => ?_
  have expected := target_passed inside here.stands h.reads.types here.mem oldKind read.target0 read.expr0 ty has
  apply (RootTypes.keeps_acts h.laws well (RootTypes.formed_append formed).1).value
  rw [RootTypes.callContinuation_value h.laws (RootTypes.applyAll_wf h.laws wf pre) call, (RootTypes.info_result built).2, ← same, ← declared, expected]

open RootTypes in
/-- The held operands leave only after the target walk and any release
of the displaced value. Use the local point for the write and the
lifted call point for the continuation valuation. -/
theorem second_assignment_receives {p expr original : Tree} {dc : DeclaredCall (R.setting src)}
    {pi : PosInfo} {fuel : Nat} {info : CallInfo (R.setting src)} {after : List (Act (R.setting src))}
    {tag resultName site : String} {nm : String → String}
    (moved : partMove? (scopeAt fn g.point.pos) s0.stmt = some move)
    (listed : listStage? (R.params src) (R.source src) fn.name s0.stmt g.point.phase = none)
    (kids : RowKids original s0.stmt)
    (kind : move.stmt.prod = "set_stmt")
    (target : move.stmt.kids.find? (·.prod == "place") = some p)
    (rhs : move.stmt.kids.find? (·.prod == "expr") = some expr)
    (decl : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name expr = some dc)
    (off : ∀ name ∈ move.names g.point.pos,
      Unselected (made.emit s (events.map RowEvent.toEvKind)).trace (.binding g.readAct name.2))
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) (known : CodeKnown R src)
    (ex : Execution (R.started src start received) env (m :: prior))
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    (row : CallRow R src prior s f.readAct made earlier g strand store events ctl)
    (here : Here R src made earlier s g strand fn s0 initial inputs)
    (kept : OthersKeep R src env made earlier) (writes : WritesTake R src env start made earlier)
    (mem : ed ∈ mkEdge fn (opening g.point) [] 0 (followingWith fn.body g.point.pos) before
      (some { info, after, applies := dc.applies }) [])
    (lift : e = leaving g.point (move.held.map fun z => binderName z.1 g.point.pos) ed)
    (live : e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) fn)
    (call : e.call = some actual)
    (at_ : ArgumentsAt R src made earlier s g e.callPoint e.acts actual.info
      (walkLeaves e actual.after).2 initial domain a args)
    (empty : hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src)
      (Code.rowAt (R.code src) f.point f.act) f.point f.readAct = [])
    :
    let rd := heldReads move g.point.pos (scopeReads (R.params src) (R.stateParams src) (R.source src) fn g.point.pos)
    AtRow R src env start made earlier s g initial strand fn (opening g.point) pi rd fuel move.written →
    RowOrigin R src g fn rd g.point.pos move.written p →
    callInfoOf rd fuel dc nm resultName site = some (before, info) →
    targetActs rd fuel tag info.result p = some after →
    statementRead (R.params src) (R.source src) fn g.point = some (move.stmt, rd.names, fuel) →
    Code.rowAt (R.code src) g.point g.act =
      (withExpr (R.params src) (R.source src) g.readAct rd.names fuel expr fun v =>
        withPlace (R.params src) (R.source src) g.readAct rd.names fuel p fun q =>
          assignmentRow ((R.params src).displaced (R.source src) (opening g.point) g.readAct)
            g.readAct q.place v (assignmentEdge (R.params src) fn g.point g.readAct)) →
    Receives R src m prior s f made earlier g e actual initial a args := by
  intro rd rowAt sourceOrigin built write read shape
  refine second_receives h free known ex ready arrives row here kept writes mem lift live call at_ empty ?_
  intro ev value ts called b S vs origin result typed held admits
  have rootless := Formed.target_rootless write
  refine ⟨off, after, [], rootless.within, Opening.closed_rootless rootless, (fun _ no => nomatch no), ?_⟩
  obtain ⟨same, taken, atWrite⟩ := second_arguments mem lift call at_ rootless.within
  have acts : e.acts = before := by
    obtain ⟨_, localCall, _⟩ := resumed_edge mem
    rw [lift, FormsProof.leaving, localCall]
    obtain ⟨⟨⟨pos, ph⟩, passed⟩, _, eq⟩ := List.mem_map.mp mem
    exact (congrArg SymEdge.acts eq).symm
  change actual.info = info at same
  rw [← same, ← acts] at built
  rw [← same] at write
  obtain ⟨inside, place, slots, fits⟩ :=
    second_assignment_typed h here moved listed kids kind target rhs decl atWrite built write
  have item : (rowExprs move.stmt).head? = some expr := by simp [rowExprs, kind, rhs]
  obtain ⟨exec, stood⟩ := stood_after_call (a := a) (st := S) h.validity here.at_ here.fn_ read item shape called
  have ran := row.row
  rw [exec] at ran
  unfold vs at origin admits ⊢
  rw [← held] at origin admits ran stood ⊢
  have reach := newest_reached (execution_suffix _ made earlier ex (row.before.trans (List.suffix_cons _ _)))
  exact assignment_follow (own := ev) h free reach atWrite typed write rowAt rfl sourceOrigin
    inside place slots fits origin admits stood ran

/-- The held-operand row is read at the opening point of its rewritten
statement. Every edge there has a call, so the code's chain for the lifted
edge begins with the same acts; the held names leave after the call. -/
theorem opened_call_row {pi : PosInfo} {rd : ActReads (R.setting src)} {fuel : Nat}
    (h : DescribePremises w permits src env start received)
    (here : Here R src made earlier s g strand fn s0 initial inputs)
    (phase : g.point.phase = afterPartMove)
    (moved : partMove? (scopeAt fn g.point.pos) s0.stmt = some move)
    (held : (none, move) ∈ heldRows (R.params src) (R.source src) fn g.point.pos)
    (opened : OpenAt (R.params src) (R.stateParams src) (R.source src) fn g.point s0 pi rd fuel move.written
      (move.held.map fun x => binderName x.1 g.point.pos))
    (stmt : pi.stmt = move.stmt)
    (calls : ∀ d ∈ stmtEdges (R.params src) (R.stateParams src) (R.source src) fn (opening g.point) pi.stmt rd fuel,
      d.call ≠ none)
    (expressions : ExpressionsTake R src env start made earlier) (writes : WritesTake R src env start made earlier) :
    AtRow R src env start made earlier s g initial strand fn (opening g.point) pi rd fuel move.written := by
  obtain ⟨some_, listed, inside⟩ := here.listed h.accepts h.reads
  have edges := opened.edges _ rfl (fun a mem => by
    refine ⟨?_, fun none_ => absurd none_ (calls a mem)⟩
    rw [stmt] at mem
    exact ((Formed.stmtEdges_fine (f := fn) (pt := opening g.point) (R.params src) (R.stateParams src)
      (R.source src) move.stmt rd fuel (by simp [Formed.prodAt, opening, here.stands, Formed.partMove_prod moved])
      (Formed.partMove_binds (f := fn) here.stands moved)).2.1 a mem).1)
  exact {
    ready := here.ready
    at_ := here.at_
    fn_ := here.fn_
    plain := here.reach_plain
    named := here.named
    pos := rfl
    released := fun pt gone _ mem => h.reads.places.releases.leaving pt g.readAct gone mem
    bindings := fun q ph => leaving_own (params_own h.reads here.mem) _ _ q ph
    scope := opened.scope
    fuels := opened.fuels
    next := opened.next
    laws := h.laws
    wellFormed := here.wellFormed
    formed := fun acts after mem => by
      have all := here.formed _ mem
      rw [actsFormed_append, Bool.and_eq_true] at all
      exact all.1
    listed := fun d mem => by
      obtain ⟨acts, begins, kept, transfer⟩ := listed (leaving g.point (move.held.map fun x => binderName x.1 g.point.pos) d)
        (by rw [edges]; exact List.mem_map.2 ⟨d, mem, rfl⟩)
      refine ⟨acts, ?_, kept, transfer⟩
      cases call : d.call with
      | none => exact absurd call (calls d mem)
      | some c =>
        unfold leaving at begins
        rw [call] at begins
        exact begins
    some_ := opened.some_ some_
    ordinary := here.after_start (by simp [phase, afterPartMove])
    opening := fun _ => .inr ⟨phase, move, held, inside, stmt, rfl⟩
    expressions, writes
    reads := opened.reads }

/-- A set on the second row uses the actual held scope for both the
expression and the target. The lifted edge supplies the argument history. -/
theorem second_assignment_returns {expr p original : Tree} {dc : DeclaredCall (R.setting src)}
    {pi : PosInfo} {fuel : Nat}
    (h : DescribePremises w permits src env start received)
    (covered : RunsCovered) (formed : AcceptedCodeFormed)
    (free : RaceFreeRuns (R.started src start received) env)
    (known : CodeKnown R src) (parts : ∀ p q, PartsFollow (R.symbolic src) (R.derives src) p q)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (reads : ReadsThere R src m prior)
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    (row : CallRow R src prior s f.readAct made earlier g strand store events ctl)
    (here : Here R src made earlier s g strand fn s0 initial inputs)
    (kept : OthersKeep R src env made earlier) (writes : WritesTake R src env start made earlier)
    (ordinary : ∀ q, ctl = .goto q → q.caller = none)
    (phase : g.point.phase = afterPartMove)
    (listed : listStage? (R.params src) (R.source src) g.point.fn s0.stmt g.point.phase = none)
    (moved : partMove? (scopeAt fn g.point.pos) s0.stmt = some move)
    (kids : RowKids original s0.stmt)
    (kind : move.stmt.prod = "set_stmt")
    (target : move.stmt.kids.find? (·.prod == "place") = some p)
    (rhs : move.stmt.kids.find? (·.prod == "expr") = some expr)
    (passed : propagated? move.stmt = none)
    (decl : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name expr = some dc)
    (inside : dc.endsRow = false) (statement : pi.stmt = move.stmt) :
    let rd := RootTypes.heldReads move g.point.pos
      (RootTypes.scopeReads (R.params src) (R.stateParams src) (R.source src) fn g.point.pos)
    OpenAt (R.params src) (R.stateParams src) (R.source src) fn g.point s0 pi rd fuel move.written
      (move.held.map fun x => binderName x.1 g.point.pos) →
    AtRow R src env start made earlier s g initial strand fn (opening g.point) pi rd fuel move.written →
    statementRead (R.params src) (R.source src) fn g.point = some (move.stmt, rd.names, fuel) →
    OperationReturns R src m prior s f made earlier g store events ctl := by
  intro rd opened rowAt read
  have item : (rowExprs move.stmt).head? = some expr := by simp [rowExprs, kind, rhs]
  obtain ⟨n, actualRead, shape, off⟩ := second_assignment_unselected h free
    (execution_suffix _ made earlier so.execution (row.before.trans (List.suffix_cons _ _))) here moved kids item decl inside phase kind target rhs ordinary row.row
  have eq : n = fuel := congrArg (fun x => x.2.2) (Option.some.inj (actualRead.symm.trans read))
  subst n
  have nonempty := opened.some_ (here.listed h.accepts h.reads).1
  rw [statement] at nonempty
  obtain ⟨before, info, after, built, write, edges⟩ :=
    assignment_edges (name := g.point.fn) (pos := g.point.pos) (caller := g.point.caller) kind target rhs decl inside nonempty
  rw [← statement] at edges
  have sourceOrigin := (opening_set_origins h.accepts h.reads h.laws here opened
    (p := p) (e := expr) (by rw [statement]; exact kind) (by rw [statement]; exact target)
    (by rw [statement]; exact rhs)).2
  refine second_following h covered formed free known parts so reads ready arrives row here phase moved opened
    edges (by simp [kind]) passed ?_
  intro d mem
  refine ⟨?_, ?_⟩
  · refine own_execRow_finishes strand.reach ?_ row.row
    rw [shape]
    exact assignment_finishes (pt := opening g.point) here.named rfl mem
  intro edge call called live domain a args at_ current slots
  rw [here.named] at listed
  exact second_assignment_receives moved listed kids kind target rhs decl off h free known so.execution
    ready arrives row current kept writes mem rfl live called at_ slots rowAt sourceOrigin built write read shape

/-- The held-operand assignment, with the row, its reads and its origin
recovered from the statement. -/
theorem second_set_returns {expr p original : Tree} {dc : DeclaredCall (R.setting src)}
    (h : DescribePremises w permits src env start received)
    (covered : RunsCovered) (formed : AcceptedCodeFormed)
    (free : RaceFreeRuns (R.started src start received) env)
    (known : CodeKnown R src) (parts : ∀ p q, PartsFollow (R.symbolic src) (R.derives src) p q)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (reads : ReadsThere R src m prior)
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    (row : CallRow R src prior s f.readAct made earlier g strand store events ctl)
    (here : Here R src made earlier s g strand fn s0 initial inputs)
    (kept : OthersKeep R src env made earlier)
    (expressions : ExpressionsTake R src env start made earlier) (writes : WritesTake R src env start made earlier)
    (ordinary : ∀ q, ctl = .goto q → q.caller = none)
    (phase : g.point.phase = afterPartMove)
    (moved : partMove? (scopeAt fn g.point.pos) s0.stmt = some move)
    (held : (none, move) ∈ heldRows (R.params src) (R.source src) fn g.point.pos)
    (kids : RowKids original s0.stmt)
    (kind : move.stmt.prod = "set_stmt")
    (target : move.stmt.kids.find? (·.prod == "place") = some p)
    (rhs : move.stmt.kids.find? (·.prod == "expr") = some expr)
    (passed : propagated? move.stmt = none)
    (decl : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name expr = some dc)
    (inside : dc.endsRow = false) :
    OperationReturns R src m prior s f made earlier g store events ctl := by
  have listed : listStage? (R.params src) (R.source src) g.point.fn s0.stmt g.point.phase = none := by
    rw [here.named, phase]
    exact RootTypes.second_unstaged _ _ _ _
  obtain ⟨pi, opened, stmt, _, read⟩ :=
    open_second_held (sp := R.stateParams src) here.caller here.fn_ here.stands phase listed
      (second_choice here.stands here.named phase listed moved (here.listed h.accepts h.reads).1)
  have nonempty := opened.some_ (here.listed h.accepts h.reads).1
  rw [stmt] at nonempty
  obtain ⟨_, _, _, _, _, edges⟩ :=
    assignment_edges (name := g.point.fn) (pos := g.point.pos) (caller := g.point.caller) kind target rhs decl inside nonempty
  have rowAt := opened_call_row h here phase moved held opened stmt (fun d mem none_ => by
    rw [stmt] at mem
    obtain ⟨_, call, _⟩ := resumed_edge (Eq.mp (congrArg (fun es => d ∈ es) edges) mem)
    rw [none_] at call
    cases call) expressions writes
  exact second_assignment_returns h covered formed free known parts so reads ready arrives row here kept writes
    ordinary phase listed moved kids kind target rhs passed decl inside stmt opened rowAt read

end SecondArrival

end Kernel.DescribeProof.InPlaceCalls
