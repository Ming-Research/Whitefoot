import Whitefoot.DescribeProof.Forms.RootsApart
import Whitefoot.DescribeProof.Forms.SpentRows
import Whitefoot.DescribeProof.Forms.SecondRow
import Whitefoot.DescribeProof.InPlaceAssignment
import Whitefoot.DescribeProof.Forms.SecondValues
import Whitefoot.DescribeProof.InPlaceOpening
import Whitefoot.DescribeProof.InPlacePropagation

/-!
# Events after a second-row operation

The operand walk has consumed the held names. A write of an owned
result cannot bind a reference. Releases on a scope exit belong to
the control, so the end of control still needs its own evidence.
-/

namespace Kernel.DescribeProof.InPlaceCalls

open FormsProof

variable {reach : StrandReach}

theorem quiet_operation_edge (prm : RowParams) (fn : SourceFn) (act : ActId)
    (pos : SPos) (phase : Nat) (names : List String) (target : Option Arrival)
    (rel : List (Place × (Owned → List ObjId))) :
    Quiet reach (edge (fun q _ => q) prm posInfo fn act pos phase names target rel) := by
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
    refine closes_temporary straight (by decide +kernel) ?_ (closes_write straight leaves_edge)
    intro eq
    exact binder_ne_displaced x pt.pos (Root.binding.inj eq).2.symm

/-- The control following the target write determines which prefix to
replay. This also covers an occupied target whose old value is a reference. -/
theorem second_assignment_history {R : Reader} {src : SourceProgram}
    {w : Witness R} {permits : HostPermits} {env : Env} {start : EntryStart} {received : start.Formed}
    {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
    {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree} {initial : State (R.setting src)}
    {inputs : SValuation → Prop} {move : PartMove} {x e : Tree} {dc : DeclaredCall (R.setting src)}
    {p : Tree} {name : String × String}
    {store : Store} {events : List RowEvent} {ctl : Control SourcePt}
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (here : Here R src m prior s f strand fn s0 initial inputs)
    (moved : partMove? (scopeAt fn f.point.pos) s0.stmt = some move)
    (kids : RowKids x s0.stmt) (item : (rowExprs move.stmt).head? = some e)
    (decl : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name e = some dc)
    (inside : dc.endsRow = false) (member : name ∈ move.names f.point.pos)
    (phase : f.point.phase = afterPartMove) (kind : move.stmt.prod = "set_stmt")
    (target : move.stmt.kids.find? (·.prod == "place") = some p)
    (expr : move.stmt.kids.find? (·.prod == "expr") = some e)
    (ordinary : ∀ q, ctl = .goto q → q.caller = none)
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events ctl)
    {next : Machine SourcePt} {current : State (R.setting src)} {b : ArrivalAt (R.setting src)}
    (ends : EndsQuiet m next s events) (before : RootsFrom initial current)
    (bound : RefsLast initial f.readAct next.trace b)
    (valid : ∀ root, (R.setting src).refValid b.history root = refValid next.trace root)
    (place : b.place = (R.reading src m prior s f).place) :
    historyLeft current b b name.2 = true := by
  refine second_history ends before bound valid place member ?_
  obtain ⟨z, held, rfl⟩ := List.mem_map.1 member
  have mem : x ∈ rowExprs s0.stmt := by rw [kids.rows]; exact List.mem_cons_self
  have W := RootTypes.row_written (RootTypes.root_of (RootTypes.stmt_derived h.reads here.mem here.stands)) mem
  have used := second_operation_uses moved kids W item held
  let scope := move.names f.point.pos ++ scopeAt fn f.point.pos
  have listed : listStage? (R.params src) (R.source src) f.point.fn s0.stmt f.point.phase = none := by
    rw [phase, here.named]
    exact RootTypes.second_unstaged _ _ _ _
  obtain ⟨pi, rd, fuel, opened, stmt, scopeEq, _⟩ := open_second_read (sp := R.stateParams src)
    here.caller here.fn_ here.stands phase listed moved
  have sourceRow := (here.row ran ordinary).resolve_right (by simp [phase, afterPartMove])
  let old := (R.params src).displaced (R.source src) (opening f.point) f.readAct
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
  exact spent_walk h free (newest_reached so.execution) here.ready here.at_ here.reach_plain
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
    ∃ k q, selectArm (R.params src) (R.source src) (armsOf move.stmt) v = .ok k ∧
      testTarget posInfo fn f.point.pos 0 ((boundIn move.stmt k (f.point.pos ++ [k])).map (·.2))
        move.stmt k (testEdge fn.body f.point.pos move.stmt (followingWith fn.body f.point.pos) k) = some q ∧
      ctl = .goto { fn := f.point.fn, pos := q.1.1, phase := q.1.2 } ∧
      ∀ name ∈ move.names f.point.pos,
        Unselected (m.emit s (events.map RowEvent.toEvKind)).trace (.binding f.readAct name.2) := by
  have listed : listStage? (R.params src) (R.source src) f.point.fn s0.stmt f.point.phase = none := by
    rw [phase, here.named]
    exact RootTypes.second_unstaged _ _ _ _
  obtain ⟨pi, rd, fuel, opened, stmt, scope, read⟩ := open_second_read (sp := R.stateParams src)
    here.caller here.fn_ here.stands phase listed moved
  let names := move.names f.point.pos ++ scopeAt fn f.point.pos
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
  refine ⟨k, q, selected, target, control, ?_⟩
  unfold dispatched at run
  simp only [selected, List.append_nil, target] at run
  have writes := arm_writes_owned (R.params src) (R.source src) f.readAct f.point.pos k
    (armsOf move.stmt)[k]? v
  obtain ⟨suffix, rfl, quiet⟩ := quiet_owned_writes (reach := strand.reach) writes
    (next := goOn (opening f.point) (some q)) (quiet_finish _) _ _ _ _ _ run
  exact fun name mem => spent name mem suffix quiet

theorem quiet_condition (pt : SourcePt) (first other : Option Arrival) (v : Owned) :
    Quiet reach (branchRow pt first other (.owned v)) := by
  have go (q : Option Arrival) : Quiet reach (goOn pt q) := by
    cases q
    · exact quiet_outside _
    · exact quiet_finish _
  unfold branchRow
  split
  · exact go first
  · exact go other
  · exact quiet_outside _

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
  unfold returningRow routeReturn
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

/-- Use the recorded row, including its actual suffix, to discharge the
history comparison. No equality between the operand and row traces is needed. -/
theorem SecondSpent.after_operation {R : Reader} {src : SourceProgram}
    {made next : Machine SourcePt} {earlier : List (Machine SourcePt)} {s : StrandId}
    {g : Frame SourcePt} {move : PartMove} {own events : List RowEvent}
    {strand : Strand SourcePt} {store u : Store} {ctl : Control SourcePt}
    {fn : SourceFn} {stmt e : Tree} {scope : List (String × String)} {fuel : Nat}
    {resume : Held → Row SourcePt} {callee : String} {targs : List String} {v : Owned}
    {first current : State (R.setting src)} {b : ArrivalAt (R.setting src)}
    (spent : SecondSpent made s g move own) (found : made.strand? s = some strand)
    (row : execRow strand.reach (Code.rowAt (R.code src) g.point g.act) made.store [] = .ok store events ctl)
    (resolved : (R.source src).fn? g.point.fn = some fn)
    (read : statementRead (R.params src) (R.source src) fn g.point = some (stmt, scope, fuel))
    (item : (rowExprs stmt).head? = some e)
    (shape : Code.rowAt (R.code src) g.point g.act =
      withExpr (R.params src) (R.source src) g.readAct scope fuel e resume)
    (called : CalledInPlace R src made s g callee targs u own v)
    (quiet : Quiet strand.reach (resume (.owned v))) (ends : EndsQuiet made next s events)
    (before : RootsFrom first current) (bound : RefsLast first g.readAct next.trace b)
    (valid : ∀ root, (R.setting src).refValid b.history root = refValid next.trace root)
    (place : b.place = (R.reading src made earlier s g).place)
    {name : String × String} (member : name ∈ move.names g.point.pos) :
    historyLeft current b b name.2 = true := by
  have ran := operation_continuation found row resolved read item shape called
  obtain ⟨suffix, rfl, later⟩ := quiet _ _ _ _ _ ran
  exact second_history ends before bound valid place member (spent name member suffix later)

end Kernel.DescribeProof.InPlaceCalls
