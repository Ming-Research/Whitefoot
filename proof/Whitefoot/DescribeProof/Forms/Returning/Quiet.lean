module

public import Whitefoot.DescribeProof.Forms.Returning.Points
public import Whitefoot.DescribeProof.Forms.Simple

/-!
# The rows of a return that evaluate nothing (part L8, #2124)

A return or a propagated failure out of an atomic block goes on past the
block's completion by rows of its own [SHARE-2]: phase 13 ends the statement's
binding, phase 14 joins the calls the activation started and phase 9 releases
what is in scope. `past_edges`, `exit_joining_edges` and `releasing_edges` give the
edge of each, whose only acts are the releases, and `past_takes` and
`joining_takes` the rows of phases 13 and 14. No root leaves on the way from one
to the next (`later_quiet`).
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open DescribeProof.Formed

theorem early9 : (leavePhase 0 ≤ 9) = False := eq_false (by decide)

theorem early14 : (leavePhase 0 ≤ 14) = False := eq_false (by decide)

/-! ## The scope past a completion -/

section Scopes

variable {fn : SourceFn} {pos : SPos} {s0 : Tree}

/-- An edge between two points of a statement that have one scope lets no root
leave, unless it delivers a value. -/
theorem leaving_same {p q : Nat} (stands : stmtAt fn.body pos = some s0) (kind : s0.stmt.prod ≠ "give_stmt")
    (early : ¬leavePhase 0 ≤ p) (later : (q == 0) = false)
    (same : pointScopeBy posInfo fn pos p = pointScopeBy posInfo fn pos q) :
    leavingRootsBy posInfo fn pos p pos q [] = [] := by
  obtain ⟨i, info, stmt, _⟩ := position_info (pt := { fn := fn.name, pos, phase := p }) stands
  have info : posInfo fn pos = some i := info
  have other : (i.stmt.prod == "give_stmt") = false := by
    rw [stmt]
    exact beq_eq_false_iff_ne.2 kind
  unfold leavingRootsBy
  dsimp only
  refine List.filter_eq_nil_iff.2 fun b mem => ?_
  have there : b ∈ pointScopeBy posInfo fn pos q := by
    by_cases own : (pos == pos && (p == 0 && q == 1 || p == 12)) = true
    · rw [ite_eq_left own] at mem
      cases mem
    · rw [ite_eq_right own, info] at mem
      dsimp only at mem
      rw [List.nil_append, ite_eq_right early, other, ite_eq_right Bool.false_ne_true, same] at mem
      split at mem
      · exact List.mem_of_mem_drop mem
      · exact mem
  show ¬((!List.contains (if (q == 0) = true then _ else pointScopeBy posInfo fn pos q) b) = true)
  rw [later, ite_eq_right Bool.false_ne_true, List.contains_iff_mem.2 there]
  exact Bool.false_ne_true

/-- Past the completion of the block it leaves, a statement has one scope at
the points where it joins, releases and gives back. -/
theorem later_scope {p q : Nat} (from_ : p = 14 ∨ p = 9) (to_ : q = 9 ∨ q = 4) :
    pointScopeBy posInfo fn pos p = pointScopeBy posInfo fn pos q := by
  have at_ : ∀ n, n = 14 ∨ n = 9 ∨ n = 4 → pointScopeBy posInfo fn pos n =
      match atomicAround fn.body pos with
      | some a =>
        match posInfo fn a with
        | some i => i.here
        | none => scopeOfPoint fn a 0
      | none =>
        match posInfo fn pos with
        | some i => i.header
        | none => scopeOfPoint fn pos 9 := by
    intro n is
    have early : ¬leavePhase 0 ≤ n := by
      unfold leavePhase
      omega
    have past : [4, 9, 12, 13, 14].contains n = true := by rcases is with rfl | rfl | rfl <;> rfl
    unfold pointScopeBy
    rw [ite_eq_right early, ite_eq_left past]
    cases atomicAround fn.body pos with
    | some a =>
      dsimp only
      cases posInfo fn a with
      | some i => rcases is with rfl | rfl | rfl <;> rfl
      | none => rcases is with rfl | rfl | rfl <;> rfl
    | none =>
      dsimp only
      cases posInfo fn pos with
      | some i => rcases is with rfl | rfl | rfl <;> rfl
      | none =>
        have same : scopeOfPoint fn pos n = scopeOfPoint fn pos 9 := by
          unfold scopeOfPoint
          cases stmtAt fn.body pos with
          | none => rfl
          | some t => rcases is with rfl | rfl | rfl <;> rfl
        exact same
  rw [at_ p (by omega), at_ q (by omega)]

theorem later_quiet {p q : Nat} (stands : stmtAt fn.body pos = some s0) (kind : s0.stmt.prod ≠ "give_stmt")
    (from_ : p = 14 ∨ p = 9) (to_ : q = 9 ∨ q = 4) : leavingRootsBy posInfo fn pos p pos q [] = [] :=
  leaving_same stands kind (by unfold leavePhase; omega) (by rcases to_ with rfl | rfl <;> rfl)
    (later_scope from_ to_)

/-- The one edge to another point of the same statement, on which no root
leaves. -/
theorem mkEdge_here {σ : StateSetting} {name : String} {caller : Option SiteCaller} {p q k : Nat} {acts : List (Act σ)}
    {owns : List (String × String)} (stands : stmtAt fn.body pos = some s0)
    (quiet : leavingRootsBy posInfo fn pos p pos q [] = []) :
    mkEdge fn ⟨name, pos, p, caller⟩ [] k (some ((pos, q), [])) acts none owns =
      [{ src := ⟨name, pos, p, caller⟩, k, dst := { fn := name, pos, phase := q }, passed := [], acts, owns }] := by
  unfold mkEdge
  dsimp only
  rw [Option.map_some, stays_here stands]
  simp only [Option.toList_some, List.map_cons, List.map_nil, quiet, List.append_nil]

end Scopes

section Edges

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {fn : SourceFn}
  {name : String} {pos : SPos} {caller : Option SiteCaller} {s : Tree} {rd : ActReads σ} {fuel : Nat}

theorem past_edges (kind : (testKind? s).getD s.prod = "return_stmt" ∨ (testKind? s).getD s.prod = "let_stmt") :
    stmtEdges prm sp src fn ⟨name, pos, 13, caller⟩ s rd fuel =
      mkEdge fn ⟨name, pos, 13, caller⟩ [] 0 (some ((pos, if startsWhole fn.body then 14 else 9), [])) [] none [] := by
  have quiet : ((if startsWhole fn.body then 14 else 9) == 4) = false := by split <;> rfl
  rcases kind with kind | kind <;>
    simp only [stmtEdges, early13, kind, leavesVia, Option.toList_some, List.map_cons, List.map_nil, List.isEmpty_cons,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, quiet, Bool.false_eq_true, ↓reduceIte]

theorem exit_joining_edges : stmtEdges prm sp src fn ⟨name, pos, 14, caller⟩ s rd fuel =
    mkEdge fn ⟨name, pos, 14, caller⟩ [] 0 (some ((pos, 9), [])) [] none [] := by
  have quiet : (9 == 4) = false := rfl
  simp only [stmtEdges, early14, leavesVia, Option.toList_some, List.map_cons, List.map_nil, List.isEmpty_cons,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, quiet, Bool.false_eq_true, ↓reduceIte]

/-- The acts of a return's releases at the point `pt`:
each value it releases is consumed [STOR-3]. -/
def releasingActs (prm : RowParams) (fn : SourceFn) (pt : SourcePt) (s : Tree) : List (Act σ) :=
  (releasedRoots prm pt (returnScope posInfo fn s pt.pos pt.phase [])).map fun r =>
    .write r [] .consumed s!"{pt.pos}.{pt.phase} {s!"{r} released"}"

theorem releasing_edges
    (owes : (prm.release ⟨name, pos, 9, caller⟩ ([], 0)
      (returnScope posInfo fn s pos 9 (takenAt prm src fn.name fn.body s pos 9))).isEmpty = false) :
    stmtEdges prm sp src fn ⟨name, pos, 9, caller⟩ s rd fuel =
      mkEdge fn ⟨name, pos, 9, caller⟩ [] 0 (some ((pos, 4), []))
        (releasingActs prm fn ⟨name, pos, 9, caller⟩ s) none [] := by
  have four : (4 == 4) = true := rfl
  simp only [stmtEdges, early9, leavesVia, owes, Option.toList_some, List.map_cons, List.map_nil, List.isEmpty_cons,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append, four, Bool.false_eq_true, ↓reduceIte]
  rfl

end Edges

section Rows

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st0 : State (R.setting src)} {inputs held : SValuation → Prop}
  {a : ArrivalAt (R.setting src)} {strand : Strand SourcePt} {fn : SourceFn} {pi : PosInfo}
  {rd : ActReads (R.setting src)} {fuel : Nat} {name : String} {pos : SPos} {caller : Option SiteCaller}
  {acc : List RowEvent}

/-- Past the completion of the block it leaves, a return or a propagated
failure goes on to join or to release. -/
theorem past_takes (row : AtPoint R src m s f st0 strand fn ⟨name, pos, 13, caller⟩ pi rd fuel)
    (kind : pi.stmt.prod = "return_stmt" ∨ pi.stmt.prod = "let_stmt")
    (begun : Begun R src m prior s f st0 inputs strand fn ⟨name, pos, 13, caller⟩ pi acc a held) :
    Takes R src m prior s f st0 inputs strand fn ⟨name, pos, 13, caller⟩ pi rd fuel a.store acc := by
  cases test : testKind? pi.stmt with
  | some t =>
    refine absurd ?_ row.some_
    rcases testKind_cases test with rfl | rfl <;> simp only [stmtEdges, early13, test, Option.getD_some, ↓reduceIte] <;>
      first
        | rfl
        | simp
  | none =>
    refine jump_takes row (hidden := []) (target := some ((pos, if startsWhole fn.body then 14 else 9), []))
      (fun _ h => by cases h) (past_edges (by rw [test]; exact kind)) ?_ begun
    rcases kind with kind | kind <;> simp only [stmtRow, early13, kind, ↓reduceIte]

theorem noJoin_apart :
    stuckOwner "a join in a function that starts no whole statement" ≠ some .operations := by decide +kernel

/-- A return or a propagated failure joins the calls its activation started
before it releases what is in scope [WAIT-3]. -/
theorem joining_takes {s0 : Tree} (stands : stmtAt fn.body pos = some s0) (kind : s0.stmt.prod ≠ "give_stmt")
    (begun : Begun R src m prior s f st0 inputs strand fn ⟨name, pos, 14, none⟩ pi acc a held) :
    Takes R src m prior s f st0 inputs strand fn ⟨name, pos, 14, none⟩ pi rd fuel a.store acc := by
  have steps : stmtRow (fun q _ => q) (R.params src) (R.source src) posInfo ⟨name, pos, 14, none⟩ f.readAct fn pi =
      if startsWhole fn.body then .finish (.join { fn := name, pos, phase := 9 })
      else .outside "a join in a function that starts no whole statement" := by
    simp only [stmtRow, early14, ↓reduceIte]
  unfold Takes
  rw [steps, exit_joining_edges, mkEdge_here stands (later_quiet stands kind (.inl rfl) (.inl rfl))]
  split
  · refine does_finish ⟨_, List.mem_singleton.2 rfl, rfl, rfl, rfl, [], [], [], [], [], a, held, {
      acts := ⟨[], rfl, .refl _⟩
      along := begun.along
      places := fun r => by rw [begun.along.begins]
      early := fun _ mem => by cases mem
      leaves := fun _ _ _ eq => by simp at eq
      extras := fun _ h => by cases h
      bound := fun _ h => by cases h
      leads := .inl ⟨.inr rfl, rfl⟩
      hidden := fun _ h => by cases h
      left := .same begun.stood.valid [] }⟩
  · exact does_outside fun owner => absurd owner noJoin_apart

end Rows

end FormsProof

end Kernel
