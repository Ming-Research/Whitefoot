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

/-- So the statement needs the premises on the bound unit. -/
theorem resolution_needs_the_unit :
    ¬ ∀ (p : Program) (m : ModId) (f : FileId) (n : ModId) (name : String) (dom : Domain) (d₁ d₂ : DeclView),
      InventoryOnce p n → Declares p m f n name dom d₁ → Declares p m f n name dom d₂ → d₁ = d₂ :=
  fun h => inventory_alone_is_ambiguous.2.2.2 (h _ _ _ _ _ _ _ _ inventory_alone_is_ambiguous.1
    inventory_alone_is_ambiguous.2.1 inventory_alone_is_ambiguous.2.2.1)

-- The build reads no such module: its directory is absent [BUILD-1].
#guard match boundUnit ghostInterface with
  | .input _ => true
  | _ => false

/-! ## A closure that reaches a function no record declares -/

/-- `FunctionDeclared` as a test. -/
private def declared (p : Program) (ms : List ModId) : DeclRef → Bool
  | .prel _ => true
  | .decl n name => decide (n ∈ ms) && (inventory p n).any fun x => decide (x.2.kind = .func ∧ x.2.name = name)

private theorem declared_iff {p : Program} {ms : List ModId} {r : DeclRef} :
    declared p ms r = true ↔ FunctionDeclared p ms r := by
  cases r with
  | prel => exact ⟨fun _ => trivial, fun _ => rfl⟩
  | decl n name =>
    simp only [declared, FunctionDeclared, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]

/-- `CallArgumentsDeclared` as a test. -/
private def argumentsDeclared (p : Program) (ms : List ModId) : Bool :=
  ms.all fun m => (p.recordsOf m).all fun f => (p.view f).decls.all fun d => (d.typingIn m).calls.all fun c =>
    match c.callee with
    | .func _ _ fns => (FnArg.refsList fns).all (declared p ms)
    | _ => true

private theorem argumentsDeclared_iff {p : Program} {ms : List ModId} :
    argumentsDeclared p ms = true ↔ CallArgumentsDeclared p ms := by
  constructor
  · intro h m hm f hf d hd c hc q tys fns callee r hr
    have one := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h m hm)
      f hf) d hd) c hc
    rw [callee] at one
    exact declared_iff.mp (List.all_eq_true.mp one r hr)
  · intro h
    refine List.all_eq_true.mpr fun m hm => List.all_eq_true.mpr fun f hf => List.all_eq_true.mpr fun d hd =>
      List.all_eq_true.mpr fun c hc => ?_
    split
    · rename_i q tys fns callee
      exact List.all_eq_true.mpr fun r hr => declared_iff.mpr (h m hm f hf d hd c hc q tys fns callee r hr)
    · rfl

/-- Whether the calls' function arguments, and each of these entries, name
declared functions of a program's unit. -/
private def premises (p : Program) (es : List EntryDecl) : Option (Bool × List Bool) :=
  match boundUnit p with
  | .ok u => some (argumentsDeclared p u.modules, es.map fun e => declared p u.modules (entryFunction p.ownRoot e))
  | _ => none

-- Typed programs meet both premises of `ComposedClosureDefined`.
private def premisesHold (p : Program) (entries : Nat) : Bool :=
  let q := p.typed fixtureParams l3Fixture
  premises q (namedEntries q) == some (true, List.replicate entries true)

#guard premisesHold uncalledActual 1
#guard premisesHold unusedHelper 1
#guard premisesHold noHeapProgram 1
#guard premisesHold BundleSelection.actual 1
-- This program names no entry.
#guard premisesHold pendingChecks 0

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
  .decl { kind := .func, name, body := true, typing := [(rootMod, { calls })], site := default }

-- The selected entry names no function of its module.
#guard undefinedReached (bundleOf []) (entry "main")
#guard premises (bundleOf []) [entry "main"] == some (true, [false])
#guard !undefinedReached (bundleOf [fnItem "main" []]) (entry "main")

-- A call's function argument names a function of a module the unit lacks.
private def argumentOutside : Program :=
  bundleOf [fnItem "apply" [{ callee := .formal 0, site := default }],
    fnItem "main" [{ callee := .func (here "apply") [] [.ref (.decl ghost "g") [] []], site := default }]]

#guard undefinedReached argumentOutside (entry "main")
#guard premises argumentOutside [entry "main"] == some (false, [true])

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
