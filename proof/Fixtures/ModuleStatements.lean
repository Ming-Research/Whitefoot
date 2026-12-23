import Fixtures.Modules
import Whitefoot.Modules.Statements

/-!
# Programs that show which premises the statements of part L13 need

A `Program` is any table of graphs, files and records, so a statement of
`Whitefoot/Modules/Statements.lean` also speaks of tables no build gives.
Each table here meets the weaker premises and fails the conclusion.
-/

namespace Kernel.Modules.Fixtures.StatementPremises

open Kernel.Modules
open Kernel.Modules.Reader (stdDir)

/-! ## A name of a module whose interface is no record of it -/

def ghost : ModId := ⟨[], ["a"]⟩

def ghostStruct : DeclView := { kind := .struct, name := "T", isPublic := true, site := default }
def ghostEnum : DeclView := { kind := .enum, name := "T", isPublic := true, site := default }

/-- The host lists no file, so `pkg::a` has no record and an empty
inventory, while the record table still holds a view at its interface's
path, which declares `T` twice. -/
def ghostInterface : Program :=
  { main := .graph [], stdRoot := ["lib"], host := {},
    graphs := [([], { rows := [row ["a"] [], row [] [pkgP ["a"]]] })],
    records := [((["a"], "module.wfm"), { items := [.decl ghostStruct, .decl ghostEnum] })] }

/-- An inventory that declares each spelling once does not by itself make a
name of another module name one declaration. -/
theorem inventory_alone_is_ambiguous :
    InventoryOnce ghostInterface ghost ∧
      Declares ghostInterface rootMod rootMain ghost "T" .typeName ghostStruct ∧
      Declares ghostInterface rootMod rootMain ghost "T" .typeName ghostEnum ∧
      ghostStruct ≠ ghostEnum := by
  refine ⟨?_, ?_, ?_, by decide⟩
  · have empty : inventory ghostInterface ghost = [] := rfl
    intro x hx
    rw [empty] at hx
    cases hx
  · exact ⟨List.mem_cons_self, rfl, rfl⟩
  · exact ⟨List.mem_cons_of_mem _ List.mem_cons_self, rfl, rfl⟩

-- The build reads no such module: its directory is absent [BUILD-1].
#guard match boundUnit ghostInterface with
  | .input _ => true
  | _ => false

/-! ## A closure that reaches a function no record declares -/

private def noChecks : InstanceChecks Empty := perFunction fun _ _ => []

private def entry (name : String) : EntryDecl := { name, path := pkgP [name], site := default }

/-- Whether an entry composes and its ended closure holds a function that
has neither a definition nor a supplied one. -/
private def undefinedReached (p : Program) (e : EntryDecl) : Bool :=
  match boundUnit p with
  | .ok u =>
    let fn := entryFunction p.ownRoot e
    composes fixtureParams probeFuel (selectFor p) [] noChecks (fun _ => false) p u e == .accept &&
      closureEnds fixtureParams probeFuel p fn &&
      (closure fixtureParams probeFuel p fn).any fun x =>
        (definitionOf p x.1.fn).isNone && match x.1.fn with
          | .decl .. => true
          | .prel _ => false
  | _ => false

private def bundleOf (items : List ItemView) : Program :=
  { main := .bundle [rootMain], stdRoot := stdDir, host := stdHost, graphs := [(stdDir, stdGraph)],
    records := [(rootMain, { items })] }

private def fnItem (name : String) (calls : List CallView) : ItemView :=
  .decl { kind := .func, name, body := true, calls, site := default }

-- The selected entry names no function of its module.
#guard undefinedReached (bundleOf []) (entry "main")
#guard !undefinedReached (bundleOf [fnItem "main" []]) (entry "main")

-- A call's function argument names a function of a module the unit lacks.
private def argumentOutside : Program :=
  bundleOf [fnItem "apply" [{ callee := .formal 0, site := default }],
    fnItem "main" [{ callee := .func (here "apply") [] [.ref (.decl ghost "g") [] []], site := default }]]

#guard undefinedReached argumentOutside (entry "main")

-- A call's own path is one of its record's references, so the unit selects
-- the library module, whose pending declaration then refuses the entry.
private def callPending : Program :=
  { bundleOf [] with
    records := [(rootMain, { items := [fnItem "main"
      [{ callee := .func (stdP ["process", "exit_status"]) [] [], site := default }]] }),
      (processFile, processInterface)] }

#guard match boundUnit callPending with
  | .ok u => u.modules.any (·.pkg == stdDir)
  | _ => false
#guard !undefinedReached callPending (entry "main")

end Kernel.Modules.Fixtures.StatementPremises
