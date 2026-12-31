module

public import Whitefoot.ThirdCaseBodies
public import Whitefoot.ReadRecords.Program
public import Whitefoot.Chapter6

/-! Acceptance and composition for the heap program. The source bundle
contains one record. The environment supplies the part of the process
interface this record names. -/

@[expose] public section


namespace Kernel
namespace HeapCase
open Modules

def file : FileId := ([], "heap_run.wf")
def std : DirId := ["std"]
def process : FileId := (std ++ ["process"], "module.wfm")

def bundle : SourceProgram :=
  { stdRoot := std, main := .bundle [file], records := [(file, .source, thirdCaseBytes)],
    host := { dirs := [std, process.1], files := [(std, "modules.wfg"), process] } }

def processRecord : RecordView :=
  { items := [
      .decl { kind := .struct, name := "ExitStatus", isPublic := true, isOpaque := true,
              modifier := .nocopy, site := ⟨process, 0, 0⟩ },
      .decl { kind := .func, name := "exit_status", isPublic := true, doc := true, site := ⟨process, 0, 0⟩,
              header := { params := [{ name := "code", ty := [.prim "u8"] }],
                          results := [{ name := "result", ty := [.name ⟨.here, ["ExitStatus"]⟩ 0] }],
                          row := [.lit "pure"] } }] }

def program : Program :=
  let p := ReadRecords.readProgram bundle
  { p with graphs := [(std, { rows := [{ path := ⟨.pkg, ["process"]⟩, deps := [], site := default }] })],
           records := p.records ++ [(process, processRecord)] }

/-- The only constructed nominal types are unary. -/
def moduleParams : Params where
  ownStorageOnHeap t := match t.head? with
    | some (.head n _) => n == "Box"
    | _ => false
  partStep t := match t with
    | .head _ 1 :: rest => [rest]
    | _ => []

def types : L3Params where
  opNames := ["iadd"]
  opKind n := if n == "box_slots_new" then some .construction
    else if n == "place_back" then some .other else none
  rowSubset a b := (a.filter (· != .lit "pure")).all b.contains

/-- No nominal definitions in the source need instance visits. -/
def instances : InstanceChecks Empty where
  schedule _ _ _ := (#[], true)
  inspect p _ _ i task := match task with
    | none => chapter6InstanceCheck moduleParams types p i
    | some a => nomatch a

def supplied : DeclRef → Bool
  | .decl n _ => n.pkg == std
  | .prel _ => false

/-- Acceptance requires no diagnostic, independently of which one would
be reported first. An unfinished walk gives no verdict. -/
def verdict (fuel : Nat) (sel : Select) :=
  Modules.check moduleParams fuel sel (chapter6Judgments moduleParams types)
    instances supplied (program.typed moduleParams types)

end HeapCase
open HeapCase

def ThirdCaseRecords : Prop :=
  bundle.binds = true ∧ canonical thirdCaseTree thirdCaseBytes = true ∧ giveFailures thirdCaseTree = []

def ThirdCaseModules : Prop :=
  ∃ fuel, ∀ sel : Modules.Select, (∀ xs, sel xs = none ↔ xs = []) → verdict fuel sel = .accept

def ThirdCaseLayout : Prop :=
  input.field (.owned box) "inner" = some (0, .owned slots) ∧
  input.element (.owned slots) = some (.owned u8) ∧
  input.measurePath (.owned slots) "len" = some [Layout.len] ∧
  input.measurePath (.owned slots) "cap" = some [Layout.cap] ∧
  input.rowWrites "place_back#1" =
    [("window", { path := [], selection := .measure "len" }),
     ("window", { path := [], selection := .window "next" })] ∧
  ∀ i : Nat, (cells.subscript slots).slot 0 4 i = i

def ThirdCaseReading : Prop :=
  Check fun l _ =>
    HeadersRead l.src l.prm (stateParams l) ∧ LocalsRead l.src l.prm (stateParams l) ∧
    (l.src.fn? "total").isSome ∧ (l.src.fn? "main").isSome ∧
    l.src.expand ["ExitStatus"] = ["std", "process", "ExitStatus"] ∧
    l.src.expand ["exit_status"] = ["std", "process", "exit_status"]

def ThirdCaseContexts : Prop :=
  Check fun l _ =>
    sourceRejections l.prm l.src firstCaseTyping = [] ∧
    SeparationsRead l.src l.prm (stateParams l) ∧
    ∀ f ∈ l.src.fns, ∀ x ∈ statementsOf f, (x.2.stmt.kids.find? (·.prod == "apart_clause")) = none

def ThirdCaseAccepted : Prop :=
  ThirdCaseParses ∧ ThirdCaseRecords ∧ ThirdCaseModules ∧ ThirdCaseLayout ∧ ThirdCaseReading ∧
  ThirdCaseOwnership ∧ ThirdCaseCalls ∧ ThirdCaseComplete ∧ ThirdCaseHeaders ∧
  ThirdCaseLocal ∧ ThirdCaseRoom ∧ ThirdCaseLength ∧ ThirdCaseBounds ∧
  ThirdCaseStates ∧ ThirdCaseContexts

def ThirdCaseSafe : Prop :=
  ThirdCaseAccepted ∧ ThirdCaseNeverStuck ∧ ThirdCaseFactsHold ∧ ThirdCaseRaceFree

end Kernel
