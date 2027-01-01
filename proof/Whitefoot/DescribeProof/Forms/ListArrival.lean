module

public import Whitefoot.DescribeProof.Forms.ResultOrigin
public import Whitefoot.DescribeProof.Forms.ListRows
public import Whitefoot.DescribeProof.Forms.ListStages

/-!
# The phase naming a returned value (#2122)

The decoder accepts phase 20 for index zero and an odd phase for any
expression. Only an incoming edge distinguishes the first expression
from a later one and a held operand from a direct evaluation.
-/

@[expose] public section


namespace Kernel.FormsProof.ListStage

open DescribeProof DescribeProof.Formed DescribeProof.RootTypes

variable {σ : StateSetting} {prm : RowParams} {src : Source} {sp : SourceStateParams σ}
  {fn : SourceFn} {pt : SourcePt} {s0 e : Tree} {es : List Tree} {i : Nat} {second : Bool}

/-- Where a direct evaluation can be reached from another point. -/
def DirectAt (fn : SourceFn) (pos : SPos) (phase : Nat) : Prop :=
  ∀ s, stmtAt fn.body pos = some s → s.stmt.prod = "return_stmt" → 20 ≤ phase →
    phase ≠ 20 ∧ ((phase - 20) % 2 = 1 → ∃ a,
      (s.stmt.kids.filter (·.prod == "expr"))[(phase - 20) / 2]? = some a ∧
      (partMove? (scopeAt fn pos) (.node "return_stmt" [a])).isSome = true)

/-- The phase-11 predecessor must have selected the whole statement at
phase zero. Testing the list decoder at phase 11 alone loses this fact. -/
def Landing (prm : RowParams) (src : Source) (fn : SourceFn) (pos : SPos) (phase : Nat) : Prop :=
  DirectAt fn pos phase ∧ (phase = afterPartMove → ∀ s, stmtAt fn.body pos = some s →
    listStage? prm src fn.name s.stmt 0 = none)

private theorem small {pos : SPos} {phase : Nat} (lt : phase < 20)
    (other : phase ≠ afterPartMove) : Landing prm src fn pos phase :=
  ⟨fun _ _ _ le => absurd le (Nat.not_le_of_gt lt), fun eq => (other eq).elim⟩

private theorem ordinary {pos : SPos} {phase : Nat} (land : RootTypes.Lands fn.body pt pos phase) :
    Landing prm src fn pos phase := by
  refine ⟨?_, fun eq => (land.2.2.1 eq).elim⟩
  intro s stands ret late
  exact (land.2.2.2.1 late (by simp [prodAt, stands, ret])).elim

private theorem listed {rd : ActReads σ} {fuel : Nat}
    (stands : stmtAt fn.body pt.pos = some s0)
    (at_ : listStage? prm src fn.name s0.stmt pt.phase = some (es, i, second))
    (names : rd.names = scopeAt fn pt.pos) :
    To (Landing prm src fn) (listEdges prm sp src fn pt rd fuel es i second) := by
  have after : ∀ a, some ((pt.pos, afterListed es.length i), ([] : List Passed)) = some a →
      Landing prm src fn (throughCompletion fn.body pt.pos pt.phase a).1.1
        (throughCompletion fn.body pt.pos pt.phase a).1.2 := by
    intro a eq
    cases eq
    unfold throughCompletion
    split
    · exact small (phase := 12) (by decide) (by decide)
    · change Landing prm src fn pt.pos (afterListed es.length i)
      unfold afterListed
      split
      · refine ⟨?_, by unfold afterPartMove; omega⟩
        intro _ _ _ _
        exact ⟨by omega, fun odd => by omega⟩
      · exact small (by decide) (by decide)
  unfold listEdges
  extract_lets nm value
  have endValue : ∀ r t leaves, To (Landing prm src fn) (value r t leaves) := by
    intro r t leaves
    simp only [value]
    split
    · split
      · exact to_mk after
      · exact to_nil
    · split
      · intro edge mem live
        obtain ⟨edge', mem', rfl⟩ := List.mem_map.1 mem
        exact to_mk after edge' mem' live
      · exact to_nil
    · exact to_nil
    · split
      · exact to_mk after
      · exact to_nil
  split
  · exact to_nil
  · next a item =>
    dsimp only [listedItem, ListedItem.resume]
    split
    · exact endValue _ _ _
    · next move moves =>
      split
      · exact endValue _ _ _
      · split
        · refine to_mk fun target eq => ?_
          cases eq
          unfold throughCompletion
          split
          · exact small (phase := 12) (by decide) (by decide)
          · change Landing prm src fn pt.pos (20 + 2 * i + 1)
            refine ⟨?_, by unfold afterPartMove; omega⟩
            intro s found _ _
            have same := Option.some.inj (found.symm.trans stands)
            subst s
            have exprs := (stage (s0 := s0) (pt := { pt with fn := fn.name }) at_).2.1
            refine ⟨by omega, fun _ => ⟨a, ?_, ?_⟩⟩
            · rw [exprs, show (20 + 2 * i + 1 - 20) / 2 = i by omega]
              exact item
            · rw [← names, moves]
              rfl
        · exact to_nil

private theorem lands_direct (prm : RowParams) (sp : SourceStateParams σ) (src : Source) :
    To (Landing prm src fn) (symEdgesOf prm sp src fn pt) := by
  unfold symEdgesOf
  split
  · exact to_nil
  · next s hs =>
    dsimp only
    have prod : prodAt fn.body pt.pos = some s.stmt.prod := by simp [prodAt, hs]
    cases stageAt : listStage? prm src fn.name s.stmt pt.phase with
    | some triple =>
      obtain ⟨es, i, second⟩ := triple
      exact listed hs stageAt rfl
    | none =>
      dsimp only
      split
      · intro edge mem live
        exact ordinary (stmtEdges_land prm sp src s.stmt _ _ prod edge mem live)
      · next move moves =>
        have prod' : prodAt fn.body pt.pos = some move.stmt.prod := by rw [partMove_prod (statementMove_some moves), prod]
        split
        · rename_i first
          split
          · intro edge mem _
            cases List.mem_singleton.1 mem
            refine ⟨fun _ _ _ late => absurd (show 20 ≤ afterPartMove from late) (by decide), ?_⟩
            intro _ t found
            change stmtAt fn.body pt.pos = some t at found
            cases Option.some.inj (found.symm.trans hs)
            rw [beq_iff_eq.mp first] at stageAt
            exact stageAt
          · exact to_nil
        · split
          · intro edge mem live
            obtain ⟨edge', mem', rfl⟩ := List.mem_map.1 mem
            have live' : edge'.exit = none := by split at live <;> exact live
            have ok := ordinary (prm := prm) (src := src) (stmtEdges_land (pt := { pt with phase := 0 }) prm sp src move.stmt _ _ prod'
              edge' mem' live')
            split <;> exact ok
          · intro edge mem live
            exact ordinary (stmtEdges_land prm sp src move.stmt _ _ prod' edge mem live)

/-- The source of a live edge was itself entered. In particular a
synthetic phase 20, or a second row without a move, cannot produce a
result even if the decoder alone accepts its phase. -/
theorem live_stage_source {edge : SymEdge σ} (live : edge ∈ liveEdges prm sp src fn)
    (stands : stmtAt fn.body edge.src.pos = some s0) (ret : s0.stmt.prod = "return_stmt")
    (late : 20 ≤ edge.src.phase) :
    edge.src.phase ≠ 20 ∧ ((edge.src.phase - 20) % 2 = 1 → ∃ a,
      (s0.stmt.kids.filter (·.prod == "expr"))[(edge.src.phase - 20) / 2]? = some a ∧
      (partMove? (scopeAt fn edge.src.pos) (.node "return_stmt" [a])).isSome = true) := by
  have seen : edge.src ∈ reachable (entryOf fn) (fnEdges prm sp src fn).2 :=
    List.contains_iff_mem.1 (List.mem_filter.1 live).2
  have source : Landing prm src fn edge.src.pos edge.src.phase := by
    rcases reachable_from _ _ _ edge.src seen with first | ⟨y, hy, mem⟩
    · rw [List.mem_singleton] at first
      rw [first, entry_phase]
      exact small (by decide) (by decide)
    · obtain ⟨prev, he, eq⟩ := List.mem_map.1 mem
      have dst : prev.dst = edge.src := (Prod.mk.inj eq).2
      have prior : prev ∈ liveEdges prm sp src fn :=
        List.mem_filter.2 ⟨he, List.contains_iff_mem.2 (by rw [(Prod.mk.inj eq).1]; exact hy)⟩
      obtain ⟨at_, alive⟩ := live_edge prior
      rw [← dst]
      exact lands_direct _ _ _ prev (edge_at _ _ _ _ at_).1 alive
  exact source.1 s0 stands ret late

variable {R : Reader} {program : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt}
  {st0 : State (R.setting program)} {inputs : SValuation → Prop}

private theorem reached (h : Here R program m prior s f strand fn s0 st0 inputs)
    (accepts : R.Accepts program) (reads : R.Reads program) (laws : StateLaws (R.setting program)) :
    Landing (R.params program) (R.source program) fn f.point.pos f.point.phase := by
  obtain ⟨settled, sig, entry, _, P, _⟩ := part_placed R program accepts reads laws h.mem
  have ordered := (code_induction P.formed (fun _ _ => True) (fun _ _ _ _ _ => trivial)
    (SPt.of f.point) st0 h.state).1
  obtain ⟨i, mem⟩ := P.only _ ordered h.named
  have back : ∀ e ∈ liveEdges (R.params program) (R.stateParams program) (R.source program) fn,
      e.dst = f.point → Landing (R.params program) (R.source program) fn f.point.pos f.point.phase := by
    intro edge member dst
    obtain ⟨at_, live⟩ := live_edge member
    rw [← dst]
    exact lands_direct _ _ _ edge (edge_at _ _ _ _ at_).1 live
  rcases machine_entry _ _ _ fn settled entry h.caller mem with
    first | ⟨_, _, _, _, edge, he, dst, _⟩ | ⟨_, _, _, edge, he, dst, _⟩
  · rw [first, entry_phase]
    exact small (by decide) (by decide)
  · exact back edge he dst
  · exact back edge he dst

/-- The actual move of a reached second row occurs in heldRows with
its original statement and restoration, even at a return statement. -/
theorem second_held (h : Here R program m prior s f strand fn s0 st0 inputs)
    (accepts : R.Accepts program) (reads : R.Reads program) (laws : StateLaws (R.setting program))
    (second : f.point.phase = afterPartMove) {move : PartMove}
    (moves : partMove? (scopeAt fn f.point.pos) s0.stmt = some move) :
    (none, move) ∈ heldRows (R.params program) (R.source program) fn f.point.pos := by
  have first := (reached h accepts reads laws).2 second s0 h.stands
  simp [heldRows, h.stands, first, moves]

theorem direct_phase (h : Here R program m prior s f strand fn s0 st0 inputs)
    (accepts : R.Accepts program) (reads : R.Reads program) (laws : StateLaws (R.setting program))
    (at_ : listStage? (R.params program) (R.source program) f.point.fn s0.stmt f.point.phase = some (es, i, second))
    (item : es[i]? = some e) (none_ : partMove? (scopeAt fn f.point.pos) (.node "return_stmt" [e]) = none) :
    f.point.phase = (if i = 0 then 0 else 20 + 2 * i) := by
  obtain ⟨ret, exprs, _, phase⟩ := stage (pt := f.point) (s0 := s0) at_
  rcases phase with ⟨zero, rfl, _⟩ | later
  · exact zero
  obtain ⟨skip, odd⟩ := (reached h accepts reads laws).1 s0 h.stands ret (by omega)
  cases second
  · simp only [Bool.false_eq_true, ↓reduceIte] at later
    split <;> omega
  · simp only [↓reduceIte] at later
    obtain ⟨a, found, moves⟩ := odd (by omega)
    rw [exprs, show (f.point.phase - 20) / 2 = i by omega, item] at found
    cases found
    rw [none_] at moves
    cases moves

/-- The hidden slot names the value made by this row, including when the
first expression of the list has its own holding row. -/
theorem value_name (h : Here R program m prior s f strand fn s0 st0 inputs)
    (accepts : R.Accepts program) (reads : R.Reads program) (laws : StateLaws (R.setting program))
    (at_ : listStage? (R.params program) (R.source program) f.point.fn s0.stmt f.point.phase = some (es, i, second))
    (item : es[i]? = some e) {stmt value : Tree} {rd : ActReads (R.setting program)}
    {written : Tree → Tree} {gone : List String}
    (form : ValueRow (actReads (R.params program) (R.stateParams program) (R.source program) fn f.point)
      f.point.pos s0.stmt e i second stmt rd written value gone) :
    (listedValues (R.params program) (R.stateParams program) (R.source program) fn.name f.point.pos (scopeAt fn f.point.pos) es)[i]? =
      some (stageName f.point (if (declaredCall? (R.params program) (R.stateParams program)
        (R.source program) fn.name e).isSome then "result" else if (objectOf (R.params program) (R.source program) e).isSome then "object" else "value")) := by
  rw [listed_name _ _ _ _ _ _ item]
  dsimp only [stageName, listedItem, ListedItem.produces, ListedItem.resume]
  cases form with
  | direct none_ =>
    have noMove : partMove? (scopeAt fn f.point.pos) (.node "return_stmt" [e]) = none := none_
    rw [noMove, direct_phase h accepts reads laws at_ item noMove]
    rfl
  | held move moves later =>
    have moved : partMove? (scopeAt fn f.point.pos) (.node "return_stmt" [e]) = some move := moves
    have phase := (stage (pt := f.point) (s0 := s0) at_).2.2.2
    rw [later] at phase
    rcases phase with ⟨_, _, bad⟩ | eq
    · cases bad
    · rw [moved, eq]
      rfl

end Kernel.FormsProof.ListStage
