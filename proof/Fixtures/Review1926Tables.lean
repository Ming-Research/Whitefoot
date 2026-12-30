import Fixtures.TypingLimits
import Whitefoot.ConstructionReading
import Whitefoot.SafetyProof.Composition

namespace Review1926.Tables
open Kernel hiding Cell
open Probe.TypedRows
local instance : DecidableEq Ty := Ty.decEq

-- Actual nonempty key-set and handle cases (neither is a construction).
private def ks : Prelude.KeySet := {capacity := 2, bytes := 3, keys := [[], [97,98]]}
private def shared := Ty.prelude "Shared" [Ty.u64]
private def actual := Probe.TypeStops.cells
#guard actual.keySet keySetTy && fitsTy actual keySetTy ks.owned
#guard actual.handle shared && fitsTy actual shared (.handle ([],0))
#guard !fitsTy actual shared (.int 8 false 3)
#guard !fitsTy actual keySetTy (.agg true 0 (.full (.int 8 false 3) .nil))

-- The primitive/key-set exclusion is independent when no value fits.
private def dead : TypeCells Cell :=
  {cells with keySet := (· == .unit), scalar := fun t v => t != .unit && cells.scalar t v}
example : (∀ t v, dead.keySet t = true → fitsTy dead t v = true → (Prelude.KeySet.ofOwned v).isSome = true) ∧
    ¬ RowTypeTables types dead prm default := by
  constructor
  · intro t v h f
    cases t <;> cases h <;> cases v <;> cases f
  · intro law
    cases (law.primitive .unit rfl).2

-- A well-represented Bool can have the wrong *meaning*. The law is
-- deliberately about type safety, and does not identify enum alternatives.
private def items : List CTree := lit% CTree.ofTreeList (judgedItems (linesBytes [
      "fn main() -> result: u64 pure {",
      "  match True() {",
      "    else => { }",
      "  }",
      "  return 0_u64;",
      "}"]))
private def code (k : Nat) : SiteCode :=
  ⟨{ source := readSource (.node "program" (CTree.toTreeList items))
     params := { prm with callee := fun _ _ => .construction k [] } }, []⟩
private def x := { types with construction := fun _ => some Cell.truth }
private def a : ActId := ([],0)
private def pt : SourcePt := {fn := "main",pos := [0]}
theorem law (k : Nat) : RowTypeTables x cells (code k).base.params (code k).base.source where
  primitive := fun _ _ => ⟨rfl,rfl⟩
  keys := by intro _ _ h; cases h
  construction := by
    intro _ tag _ t ts _ h shape
    cases h
    exact RowTypeTables.construct shape (by simp [flagsFit,cells])
example (k : Nat) : TypedRowEnds x cells (code k) pt a [] :=
  typedRowsEnd _ _ _ _ _ _ _
    ⟨word_fits,truth_fits,(sound (code k).base.source).operation,(sound (code k).base.source).outcome⟩ (law k)
private def ok (k : Nat) :=
  match Walk.run (operandWalk x cells (code k) pt) [] with
  | .ok (.value .truth, []) => true
  | _ => false
#guard ok 0 && ok 1 && !(ok 2)
#guard match sourceOperand (code 0) pt a (fun v => .finish (.tail pt [("v",v.2)] [])) with
  | .finish (.tail _ [(_, .owned (.agg false 0 .nil))] _) => true
  | _ => false
#guard fitsTy cells .truth (.agg false 0 .nil)
#guard !fitsTy cells .truth (.agg false 2 .nil)

-- Directly connect the repaired theorem to the composition.
example {T K : Type} [DecidableEq T] {y : SourceTypes T} {b : Started SiteCode} {env : Env}
    {tc : TypeCells T} {pr : Nat → Nat → Query T → Bool} {bodies : OwnProgram T}
    {nodeOf : SourcePt → Option (Nat × Nat)} {fns : Prog T K} {r : Realization T SourcePt}
    (typed : SourceTyped y b.code tc pr bodies nodeOf fns r.site)
    (reads : ReadsTyped b env tc pr bodies nodeOf y)
    (realizes : RealizesCalls b env fns r) (operand : r.operand = sourceOperand b.code) :
    StopsExcluded b env .typing ∧ ValuesWellTyped tc b fns r env :=
  ⟨typingStopsExcluded typedRowsEnd typed reads,
   valuesWellTyped_of typedRowsEnd typed reads realizes operand⟩

#print axioms Kernel.typedRowsEnd
#print axioms Kernel.RowTypeTables.actualReading
end Review1926.Tables
