module

public import Whitefoot.DescribeProof.Forms.Landing
public import Whitefoot.DescribeProof.RootTypes.Rowed

/-!
# Reading the statement at an exit (part L8, #2189)

A list stage only computes one component. A part move can end the
activation on its second row, where the statement reads the held values.
The exit description uses that statement even after the scopes are left.
-/

@[expose] public section


namespace Kernel.DescribeProof.CalleeEnds

open FormsProof RootTypes

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {f : SourceFn} {pt : SourcePt} {s0 : Tree}

/-- Neither a finished activation nor a phase with a complete result.
Phase 1 can hold a forwarded call or an object. -/
def Intermediate (es : List (SymEdge σ)) : Prop :=
  ∀ e ∈ es, e.exit = none ∧ ¬ Finishing e.dst.phase ∧ e.dst.phase ≠ 1

theorem intermediate_nil : Intermediate ([] : List (SymEdge σ)) := fun _ h => by cases h

theorem intermediate_mk (here : stmtAt f.body pt.pos = some s0)
    {est : List String} {k p : Nat} {passed : List Passed} {acts : List (Act σ)}
    {call : Option (SymCall σ)} {owns : List (String × String)}
    (away : ¬ Finishing p ∧ p ≠ 1) :
    Intermediate (mkEdge f pt est k (some ((pt.pos, p), passed)) acts call owns) := by
  intro e he
  unfold mkEdge at he
  rw [Option.map_some, Formed.stays_here here] at he
  obtain ⟨x, hx, eq⟩ := List.mem_map.1 he
  cases List.mem_singleton.1 hx
  cases call <;> cases eq <;> exact ⟨rfl, away⟩

theorem list_intermediate {rd : ActReads σ} {fuel : Nat} {es : List Tree} {i : Nat} {second : Bool}
    (here : stmtAt f.body pt.pos = some s0) :
    Intermediate (listEdges prm sp src f pt rd fuel es i second) := by
  have away : ¬ Finishing (afterListed es.length i) ∧ afterListed es.length i ≠ 1 := by
    unfold afterListed Finishing
    split <;> omega
  unfold listEdges
  extract_lets nm value
  have each : ∀ reads e leaves, Intermediate (value reads e leaves) := by
    intro reads e leaves
    simp only [value]
    split
    · split
      · exact intermediate_mk here away
      · exact intermediate_nil
    · split
      · intro edge mem
        obtain ⟨e0, he, rfl⟩ := List.mem_map.1 mem
        exact intermediate_mk here away e0 he
      · exact intermediate_nil
    · exact intermediate_nil
    · split
      · exact intermediate_mk here away
      · exact intermediate_nil
  split
  · exact intermediate_nil
  · split
    · exact each _ _ _
    · split
      · exact each _ _ _
      · split
        · exact intermediate_mk here (by unfold Finishing; omega)
        · exact intermediate_nil

theorem row_exit (here : stmtAt f.body pt.pos = some s0) :
    ExitsAs (statementExit prm sp src f pt.pos (RootTypes.rowStmt f pt.pos s0)) (symEdgesOf prm sp src f pt) := by
  unfold symEdgesOf
  rw [here]
  dsimp only
  split
  · intro e he x eq
    have none_ := (list_intermediate here e he).1
    rw [none_] at eq
    cases eq
  · split
    · next plain =>
      rw [rowStmt_none plain]
      exact stmtEdges_exit _ _ _ _ _
    · next m moved =>
      simp only [RootTypes.rowStmt, moved]
      split
      · split
        · intro e he x eq
          cases List.mem_singleton.1 he
          cases eq
        · exact continues_nil
      · split
        · apply continues_map
          · intro e
            cases e.call <;> rfl
          · exact stmtEdges_exit (pt := { pt with phase := 0 }) _ _ _ _ _
        · exact stmtEdges_exit _ _ _ _ _

theorem recorded_exit {R : Reader} {program : SourceProgram} (reads : R.Reads program)
    (hf : f ∈ (R.source program).fns) {x : ExitPoint (R.setting program)}
    (hx : x ∈ (R.symbolic program).exits) (same : x.point.fn = f.name)
    (here : stmtAt f.body x.point.pos = some s0) :
    statementExit (R.params program) (R.stateParams program) (R.source program) f x.point.pos
      (RootTypes.rowStmt f x.point.pos s0) = some ⟨x.value, x.info⟩ := by
  obtain ⟨e, he, pos, exit⟩ := ending_at reads hf hx same
  rw [← pos] at here ⊢
  exact row_exit here e he _ exit

end Kernel.DescribeProof.CalleeEnds
