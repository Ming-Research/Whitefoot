module

public import Whitefoot.DescribeProof.Forms.ListHolding
public import Whitefoot.DescribeProof.Forms.ListRows
public import Whitefoot.DescribeProof.Forms.Start

/-!
# The slots of a returned list while a call's arguments are read (#2124)

A row that calls a body reads the call's arguments and then ends in the call.
The reads consume no slot of the list (`arguments_kept`), and nothing after
them writes (`Rests`). So the store at the call has the slots of the items
before it as the row found them (`call_keeps`).
-/

@[expose] public section


namespace Kernel.FormsProof.ListStage

open DescribeProof SourceCopies

section Rows

variable {P : Type} {r : StrandReach} {u t : Store} {acc events : List RowEvent} {ctl : Control P}

variable (r) in
/-- However the row ends, it leaves the store as it is. -/
def Rests (row : Row P) : Prop := ∀ u acc t events c, execRow r row u acc = .ok t events c → t = u

theorem Rests.same {row : Row P} (rests : Rests r row) (ran : execRow r row u acc = .ok t events ctl) : t = u :=
  rests _ _ _ _ _ ran

theorem rests_finish (c : Control P) : Rests r (.finish c) := by
  intro u acc t events c' ran
  rw [execRow] at ran
  cases ran
  rfl

theorem rests_outside (why : String) : Rests r (.outside why : Row P) := by
  intro u acc t events c' ran
  rw [execRow] at ran
  cases ran

theorem rests_enter {mk : SourcePt → List Passed → P} {target : CallTarget} {hs : List Held} {dest : Place}
    {resume : Option P} : Rests r (enterTarget mk target hs dest resume) := by
  unfold enterTarget withPassed
  repeat' first
    | exact rests_outside _
    | exact rests_finish _
    | split
    | dsimp only

end Rows

variable {R : Reader} {program : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 e stmt value : Tree}
  {st0 : State (R.setting program)} {inputs : SValuation → Prop} {es : List Tree} {i : Nat} {second : Bool}
  {rd : ActReads (R.setting program)} {written : Tree → Tree} {gone : List String} {t : Store}
  {events : List RowEvent} {ctl : Control SourcePt}

/-- **A stage whose value is a call keeps the older slots up to the call.** -/
theorem call_keeps (premises : DescribePremises w permits program env start received)
    (free : RaceFreeRuns (R.started program start received) env)
    (reach : Reaches (R.started program start received) env (Machine.start (R.started program start received)) m)
    (here : Here R program m prior s f strand fn s0 st0 inputs) (jumps : PlainJump R program m f strand)
    (stageAt : listStage? (R.params program) (R.source program) f.point.fn s0.stmt f.point.phase = some (es, i, second))
    (item : es[i]? = some e)
    (form : ValueRow (actReads (R.params program) (R.stateParams program) (R.source program) fn f.point)
      f.point.pos s0.stmt e second stmt rd written value gone)
    (calls : (callOf (R.params program) (R.source program) value).isSome = true ∨
      (instanceOf? (R.params program) (R.source program) f.point.fn none value).isSome = true)
    (ran : execRow strand.reach (Code.rowAt (R.code program) f.point f.act) m.store [] = .ok t events ctl) :
    Earlier f.act i m.store t := by
  have phase := (stage_phase stageAt).2
  unfold leavePhase at phase
  rcases here.source_or_blocked (by unfold runLeavePhase; omega) jumps with ⟨role, row⟩ | blocked
  rotate_left
  · exact ((blocked (fun _ _ _ => False) False).ok ran).elim
  obtain ⟨pi, info, stmtEq, scope, _, _⟩ := position_info here.stands
  have base : pi.scope =
      (actReads (R.params program) (R.stateParams program) (R.source program) fn f.point).names := scope
  have clean := SourceNames.posInfo_plain (premises.contexts.names.source fn here.mem) info
  have sc := clean.scope.plain
  rw [base] at sc
  have single := listStage_clean (stmtEq ▸ clean.stmt : s0.stmt.Clean) stageAt e (List.mem_of_getElem? item)
  have names : ScopePlain rd.names ∧ value.Clean := by
    cases form with
    | direct => exact ⟨sc, single⟩
    | held move moves later =>
      obtain ⟨moved, held, _⟩ := SourceNames.partMove_plain sc (SourceNames.single single) moves
      refine ⟨(SourceNames.heldNames held f.point.pos).append sc, ?_⟩
      cases rows : rowExprs move.stmt with
      | nil => exact single
      | cons x xs => exact SourceNames.rowExprs_clean moved x (by rw [rows]; exact List.mem_cons_self)
  have straight : strand.reach.redirect = [] := here.reach_plain
  have plain := (reached_plain premises free reach).store
  rw [row] at ran
  unfold sourceRowOf sourceRowWith at ran
  simp only [here.caller, here.fn_, info, stmtEq, stageAt] at ran
  unfold listRow at ran
  rw [base] at ran
  cases called : callOf (R.params program) (R.source program) value with
  | some x =>
    obtain ⟨g, as⟩ := x
    have run : ∃ next, execRow strand.reach (callRow (fun q _ => q) (R.params program) (R.source program) f.act
        rd.names pi.fuel g as [listSlot f.act i] (some next)) m.store [] = .ok t events ctl := by
      cases form with
      | direct none_ =>
        simp only [item, none_, called] at ran
        exact ⟨_, ran⟩
      | held move moves later =>
        simp only [item, moves, later, ↓reduceIte, called] at ran
        exact ⟨_, ran⟩
    obtain ⟨next, run⟩ := run
    unfold callRow withArgs at run
    obtain ⟨hs, v, more, _, rest, same⟩ := arguments_kept
      ⟨names.1, fun a ha => by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
        exact SourceNames.callTrees called names.2 b hb⟩ straight plain run
    have done : t = v := by
      refine Rests.same ?_ rest
      first
        | exact rests_finish _
        | (dsimp only
           split
           exact rests_finish _)
    rw [done]
    exact fun j _ => same j
  | none =>
    cases inst : instanceOf? (R.params program) (R.source program) f.point.fn none value with
    | none =>
      rw [called, inst] at calls
      rcases calls with bad | bad <;> simp at bad
    | some x =>
      obtain ⟨target, as⟩ := x
      have run : ∃ next, execRow strand.reach (targetRow (fun q _ => q) (R.params program) (R.source program) f.act
          rd.names pi.fuel target as (listSlot f.act i) (some next)) m.store [] = .ok t events ctl := by
        cases form with
        | direct none_ =>
          simp only [item, none_, called, inst] at ran
          exact ⟨_, ran⟩
        | held move moves later =>
          simp only [item, moves, later, ↓reduceIte, called, inst] at ran
          exact ⟨_, ran⟩
      obtain ⟨next, run⟩ := run
      unfold targetRow at run
      obtain ⟨hs, v, more, _, rest, same⟩ := arguments_kept
        ⟨names.1, SourceNames.instanceTrees inst names.2⟩ straight plain run
      rw [Rests.same rests_enter rest]
      exact fun j _ => same j

end Kernel.FormsProof.ListStage
