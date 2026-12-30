import Whitefoot.ConstructionReading
import Whitefoot.SafetyProof.Composition
import Fixtures.RowPrograms
import Fixtures.TypeStops
import Whitefoot.CodeProgress

/-!
# Limits of the row typing premises

The executable probes use a parsed program. The cells and call resolution
are deliberately chosen to test the universal quantifiers of `TypedRowsEnd`.
The statement assumes no derivation of these tables from declarations.
-/

namespace Probe.TypingLimits
open Kernel hiding Cell
open TypedRows

/-- Only the handle probe allows bytes to be handles. Truth is an empty struct.
Its only fitting value is the representation of false. -/
private def table (overlap : Bool) : TypeCells Cell :=
  { cells with
    handle := fun t => t == .byte && overlap
    variants := fun _ => [] }

private abbrev tc := table false

private def x : SourceTypes Cell :=
  { types with construction := fun _ => some .truth, row := fun _ _ _ => none }

/-- As in FirstCase, materialize the parsed items once. The kernel checks
the rows of this literal tree without having to run the parser. -/
private def items : List CTree := lit% CTree.ofTreeList (judgedItems (linesBytes [
      "fn main() -> result: u64 pure {",
      "  let cell = 1_u8;",
      "  atomic state = &cell when Flag() {",
      "    set state^ = 1_u64;",
      "  }",
      "  match Flag() {",
      "    else => { }",
      "  }",
      "  return 0_u64;",
      "}"]))

private def code (tag : Nat) : SiteCode :=
  ⟨{ source := readSource (.node "program" (CTree.toTreeList items))
     params := { prm with
       callee := fun _ _ => .construction tag []
       readOnlyTarget := fun _ _ _ => some false } }, []⟩

private def act : ActId := ([], 0)
private def pt : SourcePt := { fn := "main", pos := [1] }
private def dispatch : SourcePt := { fn := "main", pos := [2] }
private def tape : Tape Cell := [some (.value .byte)]
private def byte := Held.owned (.int 8 false 1)
private def store (h : Held) : Store :=
  ({ acts := [act] } : Store).setRoot (Place.binding act (binderName "cell" [0])).root (some h)

#guard fitsTy (table true) .byte (.int 8 false 1)
#guard (codeWalk x (table true) (code 2) pt act).sound tape
#guard !(codeWalk x tc (code 2) pt act).sound tape
#guard match execRow {} ((code 2).rowAt pt act) (store byte) [] with
  | .stuck why => why == "an atomic statement's handle place that holds no handle"
  | _ => false
#guard (headerWalk x tc (code 2) pt).sound []
#guard match execRow {} ((code 2).rowAt pt act) (store (.owned (.handle ([], 0)))) [] with
  | .ok _ _ (.atomicBegin _ h _) => match h.test [] with
    | .outside why => why == "a guard that is no Bool"
    | _ => false
  | _ => false
#guard match Walk.run (operandWalk x tc (code 2) dispatch) [] with
  | .ok (.value .truth, []) => true
  | _ => false

private def returned (tag : Nat) : Bool :=
  match sourceOperand (code tag) dispatch act (fun a =>
      if fitsTruth a.2 then .finish (.goto pt) else .outside "wrong tag") with
  | .finish (.goto _) => true
  | _ => false
where
  fitsTruth : Held → Bool
    | .owned v => fitsTy tc .truth v
    | _ => false

#guard returned 0 && !returned 2
#guard match execRow {} ((code 0).rowAt pt act) (store (.owned (.handle ([], 0)))) [] with
  | .ok _ _ (.atomicBegin _ h _) => match h.test [] with
    | .result false => true
    | _ => false
  | _ => false
#guard !fitsTy tc .truth (.agg false 2 .nil)
#guard fitsTy tc .truth (.agg false 0 .nil)

/-- A key set flag alone does not imply that a fitting value decodes.
Here the type has a declared field, so the field check applies. -/
private def setTable : TypeCells Cell := { tc with keySet := (· == .status) }

private def selector : Owned := .agg true 0 (.full (.int 8 false 1) .nil)

#guard fitsTy setTable .status selector
#guard (Walk.keySet setTable).sound [some (.value .status)]
#guard match Row.readKeySet (Place.binding act "set") (fun _ => .finish (.goto pt)) with
  | .read _ k => match k (.owned selector) with
    | .outside why => stuckOwner why == some .typing
    | _ => false
  | _ => false

/-- Both tables meet every condition imposed on the types and parameters.
The operation table makes no predictions. -/
private theorem tables_sound (overlap : Bool) (tag : Nat) :
    x.Sound (table overlap) (code tag).base.params (code tag).base.source where
  word := by
    intro v
    cases overlap <;> cases v <;> rfl
  truth := by
    intro v fit
    cases v with
    | agg heap tag ps =>
      cases heap <;> cases tag <;> cases ps <;> first | exact .inl rfl | cases fit
    | handle => cases overlap <;> cases fit
    | _ => cases fit
  operation := by intro _ _ _ _ _ h; cases h
  outcome := (TypedRows.sound (code tag).base.source).outcome

private theorem noKeys {point : SourcePt} {inputs : List (Access × Held)}
    {sites : List KeySite} {ts : Tape Cell} (empty : sites = [])
    (plain : expandBlocks ts [] = some ts) :
    KeyExpansion point act sites inputs ts ts [] := by
  subst sites
  exact ⟨plain, fun _ _ mem => absurd mem List.not_mem_nil⟩

private def badHandle := "an atomic statement's handle place that holds no handle"
private def badGuard := "a guard that is no Bool"
private def header : Atomic := { test := fun _ => .outside badGuard }
private def entry : SourcePt := { fn := "main", pos := [1, 0, 0] }
private def cell := Place.binding act (binderName "cell" [0])

private def beginRow : Held → Row SourcePt
  | .owned (.handle o) =>
    .write (Place.binding act (binderName "state" [1, 0])) (.ref ⟨.state o, []⟩)
      (.finish (.atomicBegin o header entry))
  | _ => .outside badHandle

private theorem reads_cell : (code 2).rowAt pt act = .read cell beginRow := by
  kernel_rfl

/-- The earlier statement, kept to check all three failures independently. -/
def WithoutTables : Prop :=
  ∀ (T : Type) [DecidableEq T] (types : SourceTypes T) (cells : TypeCells T)
    (c : SiteCode) (p : SourcePt) (a : ActId) (ts : Tape T),
    types.Sound cells c.base.params c.base.source → TypedRowEnds types cells c p a ts

/-- The ordinary row has one defined read. Its answer fits and the handle
test in the walk succeeds, yet execution refuses that same answer. -/
theorem handle_counterexample : ¬ WithoutTables := by
  intro allRows
  have rows := allRows Cell x (table true) (code 2) pt act tape (tables_sound true 2)
  have answers : RowAnswers (table true) {} ((code 2).rowAt pt act) tape (store byte) := by
    rw [reads_cell]
    intro h _ got
    have eq : some byte = some h := got
    cases eq
    exact ⟨rfl, trivial⟩
  have stopped : execRow {} ((code 2).rowAt pt act) (store byte) [] = .stuck badHandle := by
    rw [reads_cell]
    kernel_rfl
  exact rows.1 (by kernel_rfl) {} (store byte) tape [] (noKeys (by kernel_rfl) rfl)
    answers [] badHandle stopped (by decide +kernel)

/-- A handle really can begin this header. No read occurs in its test.
The walk accepts the fields of the construction at tag two. -/
theorem guard_counterexample : ¬ WithoutTables := by
  intro allRows
  have rows := allRows Cell x tc (code 2) pt act [] (tables_sound false 2)
  have may : ((code 2).rowAt pt act).MayFinish (.atomicBegin ([], 0) header entry) := by
    rw [reads_cell]
    intro Q ends
    cases ends with
    | read _ _ next =>
      have written := next (.owned (.handle ([], 0)))
      simp only [beginRow] at written
      cases written with
      | write _ _ _ done => cases done with
        | finish _ ok => exact ok
  exact rows.2.1 (by kernel_rfl) _ _ _ [] may {} [] [] (noKeys (by kernel_rfl) rfl)
    trivial [] badGuard rfl (by decide +kernel)

/-- A continuation can expose the exact operand in a control. Thus neither
another fitting value nor a stop independent of the continuation suffices. -/
theorem dispatch_counterexample : ¬ WithoutTables := by
  intro allRows
  have rows := allRows Cell x tc (code 2) dispatch act [] (tables_sound false 2)
  have walk : Walk.run (operandWalk x tc (code 2) dispatch) [] =
      .ok (.value .truth, []) := by kernel_rfl
  have operand : sourceOperand (code 2) dispatch act =
      fun k => k (none, .owned (.agg false 2 .nil)) := by kernel_rfl
  have pass := rows.2.2 (.value .truth) (by rw [walk])
  rw [operand] at pass
  let observe : Option Place × Held → Row SourcePt := fun a => .finish (.tail pt [("arg", a.2)] [])
  rcases pass observe {} {} [] [] (noKeys (by kernel_rfl) rfl) trivial [] with
    ⟨⟨place, h⟩, fit, middle, events, same⟩ | ⟨why, stuck⟩
  · have eq := same observe
    simp only [observe, execRow, RowResult.ok.injEq, Control.tail.injEq,
      List.cons.injEq, Prod.mk.injEq, true_and, and_true] at eq
    obtain ⟨_, _, rfl⟩ := eq
    cases fit
  · have eq := stuck observe
    simp only [observe, execRow] at eq
    cases eq


-- Tag zero alone does not establish the allocation flag.
private def boxed : TypeCells Cell := { tc with cell := (· == .truth) }
#guard (headerWalk x boxed (code 0) pt).sound []
#guard !(fitsTy boxed .truth (.agg false 0 .nil))
#guard fitsTy boxed .truth (.agg true 0 .nil)

theorem handle_excluded : ¬ RowTypeTables x (table true) (code 2).base.params (code 2).base.source :=
  fun law => Bool.noConfusion (law.primitive .byte rfl).1

theorem keys_excluded : ¬ RowTypeTables x setTable (code 2).base.params (code 2).base.source :=
  fun law => Bool.noConfusion (law.keys .status selector rfl rfl)

private def call : List Tree := [.node "callee" [.leaf ⟨.upper, "Flag", 0, 4⟩]]

/-- The guard and dispatch use the same tables. -/
theorem tag_excluded : ¬ RowTypeTables x tc (code 2).base.params (code 2).base.source := by
  intro law
  have bad := (law.construction call 2 [] .truth [] rfl rfl rfl).1 rfl
  cases bad

theorem allocation_excluded : ¬ RowTypeTables x boxed (code 0).base.params (code 0).base.source := by
  intro law
  have bad := (law.construction call 0 [] .truth [] rfl rfl rfl).2 [] rfl
  cases bad

theorem real_tables (c : SiteCode) : RowTypeTables types cells c.base.params c.base.source where
  primitive := fun _ _ => ⟨rfl, rfl⟩
  keys := by intro _ _ h; cases h
  construction := by intro _ _ _ _ _ _ h; cases h

example : RowTypeTables types cells calls.base.params calls.base.source := real_tables calls
example : RowTypeTables types cells loops.base.params loops.base.source := real_tables loops

theorem actual_tables (src : Source) :
    RowTypeTables TypeStops.types TypeStops.cells TypeStops.prm src :=
  RowTypeTables.actual TypeStops.inventory (fun _ => none) _ _ _ (by
    intro _ _ _ _ _ _ found; cases found)

example (p : SourcePt) (a : ActId) (ts : Tape Cell) : TypedRowEnds types cells calls p a ts :=
  typedRowsEnd Cell types cells calls p a ts (sound _) (real_tables calls)

example (p : SourcePt) (a : ActId) (ts : Tape Cell) : TypedRowEnds types cells loops p a ts :=
  typedRowsEnd Cell types cells loops p a ts (sound _) (real_tables loops)

end Probe.TypingLimits

namespace Probe.TableChecks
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

end Probe.TableChecks
