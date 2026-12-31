module

public import Whitefoot.DescribeProof.Forms.Simple

/-!
# The points of objects and contexts whose row only goes on (part L8, #2123)

After its join a binding statement's starting call goes on to the next call
joined there or past the join (`joined_takes`). A creation or a share made for
nothing leaves its handle in the statement's hidden binding, and the row at its
own phase ends that binding with the release of the handle (`released_takes`).
The state has no root for the binding, so the edge has no act.
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open DescribeProof.Formed

theorem early6 : (leavePhase 0 ≤ 6) = False := eq_false (by decide)

theorem early15 : (leavePhase 0 ≤ 15) = False := eq_false (by decide)

/-- An expression statement's phases have one scope, so nothing leaves scope
between two of them. -/
theorem release_quiet {fn : SourceFn} {pos : SPos} {s0 : Tree} (stands : stmtAt fn.body pos = some s0)
    (kind : s0.stmt.prod = "expr_stmt") : leavingRootsBy posInfo fn pos 15 pos 1 [] = [] := by
  obtain ⟨pi, info, stmt, header, here⟩ : ∃ pi, posInfo fn pos = some pi ∧ pi.stmt = s0.stmt ∧
      pi.header = scopeOfPoint fn pos 2 ∧ pi.here = scopeOfPoint fn pos 0 :=
    ⟨_, by unfold posInfo; rw [stands]; rfl, rfl, rfl, rfl⟩
  have same : scopeOfPoint fn pos 2 = scopeOfPoint fn pos 0 := by simp [scopeOfPoint, stands, kind]
  have value : valueForm? s0.stmt = none := by simp [valueForm?, kind]
  simp [leavingRootsBy, pointScopeBy, info, stmt, header, here, same, value, kind, leavePhase]

section Shared

variable {R : Reader} {src : SourceProgram} {env : Env} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st0 : State (R.setting src)} {inputs held : SValuation → Prop}
  {a : ArrivalAt (R.setting src)} {strand : Strand SourcePt} {fn : SourceFn} {pi : PosInfo}
  {rd : ActReads (R.setting src)} {fuel : Nat} {name : String} {pos : SPos} {caller : Option SiteCaller}
  {acc : List RowEvent}

/-- The row past the join of a starting call. -/
theorem joined_takes (row : AtPoint R src m s f st0 strand fn ⟨name, pos, 6, caller⟩ pi rd fuel)
    (begun : Begun R src m prior s f st0 inputs strand fn ⟨name, pos, 6, caller⟩ pi acc a held) :
    Takes R src m prior s f st0 inputs strand fn ⟨name, pos, 6, caller⟩ pi rd fuel a.store acc := by
  cases binding : spawnBinding? pi.stmt with
  | none =>
    refine absurd ?_ row.some_
    simp only [stmtEdges, early6, binding, ↓reduceIte]
  | some b =>
    obtain ⟨x, ck⟩ := b
    cases block : blockAt fn.body pos.dropLast with
    | none =>
      refine absurd ?_ row.some_
      simp only [stmtEdges, early6, binding, block, ↓reduceIte]
    | some ss =>
      refine jump_takes row (hidden := [])
        (target := joinTarget fn.body pos.dropLast ss
          (siteKey ss (joinSiteOf fn.body pos.dropLast ss (pos.getLast?.getD 0) x))) (fun _ h => by cases h) ?_ ?_ begun
      · simp only [stmtEdges, early6, binding, block, ↓reduceIte]
      · simp only [stmtRow, early6, binding, block, ↓reduceIte]

/-- The row that releases a value no binding takes: a handle, or what a call of the
library gave. -/
theorem released_takes {s0 : Tree}
    (stands : stmtAt fn.body pos = some s0) (own : s0.stmt.prod = "expr_stmt") (kind : pi.stmt.prod = "expr_stmt")
    (hidden : ∀ y ∈ st0.roots, y.1 ≠ hiddenName "result" pos)
    (begun : Begun R src m prior s f st0 inputs strand fn ⟨name, pos, 15, none⟩ pi acc a held) :
    Takes R src m prior s f st0 inputs strand fn ⟨name, pos, 15, none⟩ pi rd fuel a.store acc := by
  have test : testKind? pi.stmt = none := by simp [testKind?, valueForm?, kind]
  have edges : stmtEdges (R.params src) (R.stateParams src) (R.source src) fn ⟨name, pos, 15, none⟩ pi.stmt rd fuel =
      mkEdge fn ⟨name, pos, 15, none⟩ [] 0 (some ((pos, 1), [])) [] none [] := by
    simp only [stmtEdges, early15, test, kind, Option.getD_none, ↓reduceIte]
  have quiet := release_quiet stands own
  unfold Takes
  rw [edges]
  simp only [stmtRow, early15, kind, ↓reduceIte]
  let e : SymEdge (R.setting src) :=
    { src := ⟨name, pos, 15, none⟩, k := 0, dst := { fn := name, pos, phase := 1 }, passed := []
      acts := [] ++ (leavingRootsBy posInfo fn pos 15 pos 1 []).map Act.leave, owns := [] }
  have acts : e.acts = [] ++ ([] ++ []).map Act.leave := by
    show [] ++ (leavingRootsBy posInfo fn pos 15 pos 1 []).map Act.leave = _
    rw [quiet]
    rfl
  have owed : ∀ walk, leftOwed strand.reach (st0.applyAll e.acts) f.readAct
      (.scopeExit [hiddenName "result" pos] [(Place.binding f.readAct (hiddenName "result" pos), walk)]
        ({ fn := name, pos, phase := 1 } : SourcePt)) = [] := by
    intro walk
    rw [acts]
    refine owed_first strand.reach (first := []) (fun _ h => by cases h) fun x mem => ?_
    rw [List.mem_singleton.1 mem]
    exact ⟨_, List.mem_singleton.2 rfl, rfl, hidden⟩
  have goes : ∀ walk, Does strand.reach
      (Went R src m prior s f st0 inputs strand.reach
        (mkEdge fn ⟨name, pos, 15, none⟩ [] 0 (some ((pos, 1), [])) [] none []))
      (R.SiteReached src)
      (.finish (.scopeExit [hiddenName "result" pos] [(Place.binding f.readAct (hiddenName "result" pos), walk)]
        ({ fn := name, pos, phase := 1 } : SourcePt))) a.store acc := by
    intro walk
    refine does_finish ⟨e, ?_, rfl, rfl, within_nil.opens acts, [], [hiddenName "result" pos], [], [], [], a, held, {
      acts := ⟨_, acts, .refl _⟩
      early := fun _ mem => by cases mem
      leaves := fun _ _ _ eq => by simp at eq
      bound := fun _ h => by simp at h
      leads := .inr ⟨_, rfl⟩
      extras := fun _ mem => by cases mem
      hidden := fun x mem => .inl (by
        rw [List.mem_singleton.1 mem]
        exact ⟨hidden_reserved (w := "#result") (by decide +kernel) (by decide +kernel) pos, hidden⟩)
      along := begun.along
      places := fun r => by rw [begun.along.begins]
      left := by
        rw [owed walk]
        exact .same begun.stood.valid [] }⟩
    unfold mkEdge
    rw [Option.map_some, show throughCompletion fn.body pos 15 ((pos, 1), []) = ((pos, 1), []) from stays_here stands]
    exact List.mem_singleton.2 rfl
  split
  · exact goes _
  · split
    · exact goes _
    · exact does_outside fun owner => absurd owner (by decide +kernel)

end Shared

end FormsProof

end Kernel
