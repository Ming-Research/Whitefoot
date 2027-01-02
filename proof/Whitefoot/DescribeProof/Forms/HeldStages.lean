module

public import Whitefoot.DescribeProof.Forms.Closed
public import Whitefoot.DescribeProof.Forms.HeldSources
public import Whitefoot.DescribeProof.Forms.ListHolding
public import Whitefoot.DescribeProof.Forms.StageForms

/-!
# The list slots after the first row of a stage that moves a part (part L8, #2122)

The first of the two rows an item of a returned list has where it moves a part
holds the item's operands and fills no slot. Its edge goes to the second row,
which reads the slots of the items before it (`hold_edges`). The row and the
releases it leaves keep these slots (`hold_keeps`), and the acts of the edge
keep the content of the names they hold, so the slots agree there
(`hold_slots`).
-/

@[expose] public section


namespace Kernel.FormsProof.ListStage

open DescribeProof DescribeProof.Formed

section Acts

variable {σ : StateSetting}

theorem held_naming {rd : ActReads σ} {fuel : Nat} {pos : SPos} {nm : String → String} :
    ∀ (ops : List (String × Tree)) {holds : List (List (Act σ))}, ops.mapM (heldActs rd fuel pos nm) = some holds →
      ∀ act ∈ holds.flatten, naming act = true
  | [], holds, gives => by
    have none_ : holds = [] := by simpa using gives.symm
    subst none_
    exact fun _ mem => nomatch mem
  | (x, a) :: ops, holds, gives => by
    obtain ⟨one, more, rfl, first, others⟩ := DomainAtom.mapM_cons_some gives
    obtain ⟨as, v, atom, rfl, _⟩ := heldActs_some first
    intro act mem
    rw [List.flatten_cons] at mem
    rcases List.mem_append.1 mem with mem | mem
    · rcases List.mem_append.1 mem with mem | mem
      · exact rootless_naming (atom_rootless atom) act mem
      · rw [List.mem_singleton.1 mem] <;> rfl
    · exact held_naming ops others act mem

/-- No act of a part move's first row changes what a name stands for. -/
theorem part_naming {rd : ActReads σ} {fuel : Nat} {pos : SPos} {move : PartMove} {nm : String → String}
    {acts : List (Act σ)} (gives : partMoveActs rd fuel pos move nm = some acts) :
    ∀ act ∈ acts, naming act = true := by
  obtain ⟨holds, held, rfl⟩ := partMoveActs_some gives
  intro act mem
  rcases List.mem_append.1 mem with mem | mem
  · exact held_naming _ held act mem
  · obtain ⟨_, _, rfl⟩ := List.mem_map.1 mem
    rfl

end Acts

section Hold

variable {R : Reader} {program : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m m1 : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 item : Tree}
  {st0 : State (R.setting program)} {inputs out : SValuation → Prop} {es : List Tree} {i : Nat} {move : PartMove}
  {e : SymEdge (R.setting program)} {t : Store} {events : List RowEvent} {ctl : Control SourcePt}
  {made : List (Act (R.setting program))} {own extra roots aside : List String} {a : ArrivalAt (R.setting program)}

/-- The edge of the first row goes to the second. -/
theorem hold_edges (here : Here R program m prior s f strand fn s0 st0 inputs) (reads : R.Reads program)
    (stageAt : listStage? (R.params program) (R.source program) f.point.fn s0.stmt f.point.phase = some (es, i, false))
    (at_ : es[i]? = some item)
    (moves : partMove? (scopeAt fn f.point.pos) (.node "return_stmt" [item]) = some move)
    (mem : e ∈ symEdgesOf (R.params program) (R.stateParams program) (R.source program) fn f.point) :
    e.dst = { f.point with phase := 20 + 2 * i + 1 } ∧ ∀ op ∈ e.acts, naming op = true := by
  rw [stage_edges here stageAt] at mem
  obtain ⟨pi, info, stmt, _⟩ := position_info here.stands
  obtain ⟨ret, from_⟩ := stage_phase stageAt
  have names : (actReads (R.params program) (R.stateParams program) (R.source program) fn f.point).names =
      scopeAt fn f.point.pos := rfl
  unfold listEdges at mem
  simp only [at_, names, listedItem, ListedItem.resume, moves, Bool.false_eq_true, ↓reduceIte] at mem
  split at mem
  · next gives =>
    rw [stage_edge here.caller here.stands info (by rw [stmt]; exact ret)
      (by rw [stmt]; exact statement_grown reads here.mem here.stands) from_
      (.inr (by unfold leavePhase; omega)) []] at mem
    obtain rfl := List.mem_singleton.1 mem
    exact ⟨rfl, part_naming gives⟩
  · cases mem

/-- What the second row reads of the slots agrees with the machine after the
first. -/
theorem hold_slots (premises : DescribePremises w permits program env start received)
    (free : RaceFreeRuns (R.started program start received) env)
    (reach : Reaches (R.started program start received) env (Machine.start (R.started program start received)) m)
    (here : Here R program m prior s f strand fn s0 st0 inputs)
    (stageAt : listStage? (R.params program) (R.source program) f.point.fn s0.stmt f.point.phase = some (es, i, false))
    (at_ : es[i]? = some item)
    (moves : partMove? (scopeAt fn f.point.pos) (.node "return_stmt" [item]) = some move)
    (ran : execRow strand.reach (Code.rowAt (R.code program) f.point f.act) m.store [] = .ok t events ctl)
    (step : stepBy (R.code program) env m s = some m1)
    (edge_ : e ∈ symEdgesOf (R.params program) (R.stateParams program) (R.source program) fn f.point)
    (noCall : e.call = none) (noExit : e.exit = none)
    (going : Going R program m prior s f st0 inputs strand.reach e t events ctl made own extra roots aside a out) :
    e.dst.caller = none ∧ EdgeSlots R program s f st0 out e made a m1 := by
  obtain ⟨dst, named⟩ := hold_edges here premises.reads stageAt at_ moves edge_
  refine ⟨by rw [dst]; exact here.caller, ?_⟩
  intro st1 found v holds covers
  have earlier := (hold_keeps premises free reach here stageAt at_ moves ran step found).2
  obtain ⟨_, ordered, _⟩ := going.acts
  have on := edge_on here premises.accepts premises.reads edge_ noCall noExit ordered
    fun root mem pos => going.early root mem fn here.fn_ pos
  have formed : st0.actsFormed made = true := by
    obtain ⟨after, mem⟩ := on
    have all := here.formed _ mem
    rw [actsFormed_append, Bool.and_eq_true] at all
    exact all.1
  rw [ordered, State.applyAll_append, slots_leave (names_leave _), dst]
  refine after (b := { a with store := m1.store.emptied st1.owedPlaces }) here premises.reads stageAt
    (.inr (by omega)) ?_
  rw [held_count]
  exact keep premises.laws going.along.taken here.wellFormed formed
    (fun op mem => named op (by rw [ordered]; exact List.mem_append_left _ mem)) (before here stageAt)
    (fun j lt => earlier j lt) holds covers

end Hold

end Kernel.FormsProof.ListStage
