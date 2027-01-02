module

public import Whitefoot.SourceRowsRealize
public import Whitefoot.StateRows
public import Whitefoot.DescribeProof.CallEdges

/-!
# The row of a transfer past a join (part L8, #2202)

A return whose expression is a self-tail transfer first joins the calls its
function starts as whole statements, and evaluates its operands in the row that
follows, at the same position (`tail_after_join`). A point the edges go on from
there has that row (`TransferAt.row`).
-/

@[expose] public section


namespace Kernel.DescribeProof

namespace CallPoints

open CallEdges

variable {prm : RowParams} {src : Source} {fn : SourceFn} {p : SourcePt} {s : Tree}

/-- After a whole-statement join, the row evaluates the same statement
and names as the argument reading. A part move has already put its values
in the hidden bindings. The transfer still uses phase 16 for releases. -/
theorem row_after_join {pi : PosInfo} {names : List (String × String)} {fuel : Nat}
    (caller : p.caller = none) (found : src.fn? p.fn = some fn)
    (info : posInfo fn p.pos = some pi) (phase : p.phase = 16)
    (stage : listStage? prm src p.fn pi.stmt p.phase = none)
    (reading : statementRead prm src fn p = some (s, names, fuel)) :
    ∃ actual : PosInfo, actual.stmt = s ∧ actual.scope = names ∧ actual.fuel = fuel ∧
      ∀ act, sourceRowOf prm src posInfo p act = stmtRow (fun q _ => q) prm src posInfo p act fn actual := by
  unfold statementRead at reading
  simp only [info, Option.bind_eq_bind, Option.bind_some, stage] at reading
  split at reading
  · cases reading
  rename_i ordinary
  have chosen : statementMove? prm src p.fn pi.scope pi.stmt = partMove? pi.scope pi.stmt :=
    by rw [statementMove?, ite_eq_right ordinary]
  cases move : partMove? pi.scope pi.stmt with
  | none =>
    simp only [move, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at reading
    refine ⟨pi, reading.1, reading.2.1, reading.2.2, fun act => ?_⟩
    unfold sourceRowOf sourceRowWith
    simp only [caller, found, info, stage, chosen, move]
  | some m =>
    simp only [move, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at reading
    refine ⟨{ pi with stmt := m.stmt, scope := m.names p.pos ++ pi.scope },
      reading.1, reading.2.1, reading.2.2, fun act => ?_⟩
    have nz : p.phase ≠ 0 := by rw [phase]; decide
    have moved : p.phase ≠ afterPartMove := by rw [phase]; decide
    unfold sourceRowOf sourceRowWith
    simp only [caller, found, info, stage, chosen, move, ite_eq_right nz, ite_eq_right moved]
    obtain ⟨n, pos, ph, c⟩ := p
    cases (show c = none from caller)
    rfl

/-- A resolved self call at the join successor takes its arguments
from the statement reading, including any held names. -/
theorem tail_after_join {pi : PosInfo} {names : List (String × String)} {fuel : Nat}
    {e : Tree} {args : List Tree} (caller : p.caller = none) (found : src.fn? p.fn = some fn)
    (info : posInfo fn p.pos = some pi) (phase : p.phase = 16)
    (stage : listStage? prm src p.fn pi.stmt p.phase = none)
    (reading : statementRead prm src fn p = some (s, names, fuel))
    (kind : s.prod = "return_stmt") (sole : s.kids.filter (·.prod == "expr") = [e])
    (resolved : tailArgs prm src fn e = some args) (outside : atomicAround fn.body p.pos = none)
    (act : ActId) :
    sourceRowOf prm src posInfo p act = tailRow (fun q _ => q) prm src posInfo p act names fuel fn args := by
  obtain ⟨actual, rfl, rfl, rfl, atRow⟩ := row_after_join caller found info phase stage reading
  rw [atRow]
  exact stmtRow_tail_after (pi := actual) kind sole resolved outside phase

end CallPoints

namespace CallEdges

variable {prm : RowParams} {src : Source} {f : SourceFn} {p : SourcePt} {s0 : Tree}

/-- No stage of a result list is past the join. -/
theorem stage_joined {caller : String} {s : Tree} {ph : Nat} (joined : ph = 16) :
    listStage? prm src caller s ph = none := by
  rw [listStage_eq]
  dsimp only
  repeat' first
    | with_reducible rfl
    | (exfalso
       omega)
    | split

/-- Rewriting a single return can change operands but cannot create
a result list. -/
theorem Rewritten.single {s e : Tree} (h : Rewritten f p s0 s)
    (sole : s.kids.filter (·.prod == "expr") = [e]) (prm : RowParams) (src : Source) (caller : String) :
    stagedList? prm src caller s0.stmt = none := by
  unfold stagedList?
  split
  · rename_i ret
    rcases h with ⟨_, rfl⟩ | ⟨m, moved, rfl⟩
    · rw [sole] <;> rfl
    · obtain ⟨_, _, one, _⟩ := SourceStarts.moved_return moved (eq_of_beq ret) sole
      rw [one] <;> rfl
  · rfl

/-- A staged statement starts at its own first item. It never runs
the ordinary second row of a partial move. -/
theorem ordinary_at_row {σ : StateSetting} {sp : SourceStateParams σ} {s : Tree}
    (stands : stmtAt f.body p.pos = some s0)
    (stage : listStage? prm src f.name s0.stmt p.phase = none)
    (row : Rowed f p s0 s) (edges : symEdgesOf prm sp src f p ≠ []) :
    stagedList? prm src f.name s0.stmt = none := by
  cases hs : stagedList? prm src f.name s0.stmt with
  | none => rfl
  | some es =>
    rcases row with ⟨zero, _⟩ | ⟨eleven, _⟩
    · simp [listStage?, hs, zero] at stage
    · simp only [symEdgesOf, stands, stage, statementMove?, hs, Option.isSome_some, ↓reduceIte] at edges
      have later := stmtEdges_later edges
      simp [eleven, afterPartMove, laterAt] at later

/-- Past the join the row reads the statement as rewritten, by the names of
the rewrite. -/
theorem rewritten_read {s e : Tree} (rewritten : Rewritten f p s0 s) (stands : stmtAt f.body p.pos = some s0)
    (joined : p.phase = 16) (sole : s.kids.filter (·.prod == "expr") = [e]) : ∃ pi, posInfo f p.pos = some pi ∧
      listStage? prm src p.fn pi.stmt p.phase = none ∧
      statementRead prm src f p = some (s, rowNames f p.pos s0, pi.fuel) := by
  obtain ⟨pi, info, st, sc⟩ : ∃ pi, posInfo f p.pos = some pi ∧ pi.stmt = s0.stmt ∧ pi.scope = scopeAt f p.pos := by
    unfold posInfo
    rw [stands]
    exact ⟨_, rfl, rfl, rfl⟩
  have stage : ∀ s : Tree, listStage? prm src p.fn s p.phase = none := fun _ => stage_joined joined
  refine ⟨pi, info, stage _, ?_⟩
  unfold statementRead
  simp only [info, Option.bind_eq_bind, Option.bind_some, stage, st, sc, rewritten.single sole prm src p.fn,
    Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  rcases rewritten with ⟨none_, rfl⟩ | ⟨m, some_, rfl⟩
  · simp only [none_, rowNames_whole none_, Option.pure_def]
  · simp only [some_, rowNames_moved some_, Option.pure_def]

theorem TransferAt.row (h : TransferAt prm src f p s0) (caller : p.caller = none) (fn_ : src.fn? p.fn = some f)
    (stands : stmtAt f.body p.pos = some s0) (act : ActId) :
    ∃ fuel s e as, Rewritten f p s0 s ∧ s.prod = "return_stmt" ∧ s.kids.filter (·.prod == "expr") = [e] ∧
      tailArgs prm src f e = some as ∧ sourceRowOf prm src posInfo p act =
        tailRow (fun q _ => q) prm src posInfo p act (rowNames f p.pos s0) fuel f as := by
  obtain ⟨joined, outside, _, s, e, as, rewritten, kind, sole, args⟩ := h
  obtain ⟨pi, info, stage, reading⟩ := rewritten_read (prm := prm) (src := src) rewritten stands joined sole
  exact ⟨pi.fuel, s, e, as, rewritten, kind, sole, args,
    CallPoints.tail_after_join caller fn_ info joined stage reading kind sole args outside act⟩

variable {σ : StateSetting} {sp : SourceStateParams σ} {pt : SourcePt}

set_option maxHeartbeats 4000000 in
/-- Each edge past the join of the function's calls has the call its row
transfers to, and ends the activation. -/
theorem stmtEdges_ended {s : Tree} {rd : ActReads σ} {fuel : Nat} (joined : pt.phase = 16) :
    ∀ ed ∈ stmtEdges prm sp src f pt s rd fuel, ed.call ≠ none ∧ ed.exit ≠ none := by
  unfold stmtEdges
  extract_lets nm nm0 next resume edge again expr? callEdgeWith callEdge taken onEdge branches
    armPattern armSteps held armEdges returned outcome outcomeArms succeeded resultTy failure failed
    exitValue ending returning returningCall objectEdge startEdge names list listed b site discarding alone
    form i moved fields apart values
  have hNil : ∀ ed ∈ ([] : List (SymEdge σ)), ed.call ≠ none ∧ ed.exit ≠ none := fun _ h => by cases h
  have hCall : ∀ (k : Nat) (dc : DeclaredCall σ) after, dc.endsRow = true →
      ∀ ed ∈ returningCall k dc after, ed.call ≠ none ∧ ed.exit ≠ none := by
    intro k dc after ends ed mem
    simp only [returningCall, ends, Bool.true_or, ↓reduceIte] at mem
    split at mem
    · simp only [ending] at mem
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 mem
      exact ⟨Option.some_ne_none _, Option.some_ne_none _⟩
    · cases mem
  clear_value callEdgeWith callEdge onEdge branches armEdges ending returning returningCall objectEdge
    startEdge edge apart site listed discarding alone
  rw [ite_eq_right (show ¬ leavePhase 0 ≤ pt.phase by rw [joined]; decide)]
  split
  all_goals first
    | with_reducible exact hNil
    | (exfalso
       omega)
    | (repeat' first
         | with_reducible exact hNil
         | with_reducible exact hCall _ _ _ (declared_tail_ends (by assumption))
         | split
         | dsimp only)

theorem symEdges_ended {s0 : Tree} (stands : stmtAt f.body pt.pos = some s0) (joined : pt.phase = 16) :
    ∀ ed ∈ symEdgesOf prm sp src f pt, ed.call ≠ none ∧ ed.exit ≠ none := by
  intro ed h
  unfold symEdgesOf at h
  simp only [stands, stage_joined joined] at h
  cases moved : statementMove? prm src f.name (scopeAt f pt.pos) s0.stmt with
  | none =>
    simp only [moved] at h
    exact stmtEdges_ended joined ed h
  | some m =>
    simp only [moved] at h
    split at h
    · rename_i zero
      have zero := eq_of_beq zero
      omega
    · split at h
      · rename_i eleven
        have eleven := eq_of_beq eleven
        rw [joined] at eleven
        exact absurd eleven (by decide)
      · exact stmtEdges_ended joined ed h

end CallEdges

end Kernel.DescribeProof
