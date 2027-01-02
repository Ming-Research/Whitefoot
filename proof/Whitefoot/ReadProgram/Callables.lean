module

public import Whitefoot.Boundary
public import Whitefoot.CellTypes
public import Whitefoot.Prelude.Supplied
public import Whitefoot.ReadProgram.Constants
public import Whitefoot.StateReading
public import Whitefoot.StateRows

/-!
# What a caller reads of each function (FN-1, EFF-1, REL-3)

One reading of a function's declaration at an instance serves both chapters
that judge a call: chapter 9 takes the boundary with the row's paths, and
chapter 11 the types, the contract and the row's regions. The signature and
the row are those of the record, and chapter 6 gives the types. The record
keeps a clause as its tokens, so a contract is read from the declaration's
tree, whose names are the source's.

A function without a body in the source, as a host module declares, is read
the same way from its interface. One of the prelude has no declaration here.
-/

@[expose] public section


namespace Kernel.ReadProgram

/-- A local's declaration key names the statement or the block that binds it.
Parameters keep their own names and have the empty position. -/
def bindingPosition (fn : SourceFn) : String → String → Option SPos :=
  let positions := (statementsOf fn).flatMap fun (pos, s) =>
    pos :: (List.range (blocksOf s).length).map fun k => pos ++ [k]
  fun x key => if key == x then some [] else positions.find? (binderName x · == key)

open Modules (DeclRef Inst Site FileId ModId DeclView STok)
open ReadRecords (Unread)

/-! ## Effect rows -/

/-- An entry as the record holds it: its category, its root and its suffixes. -/
abbrev WrittenEntry := Cat × String × List String

/-- The entries of a row's tokens. -/
def writtenEntries (row : List STok) : List WrittenEntry :=
  (row.foldr (init := (([], none), [])) fun t ((after, root), done) =>
    match t, root with
    | .lit "reads", some r => (([], none), (Cat.reads, r, after) :: done)
    | .lit "writes", some r => (([], none), (Cat.writes, r, after) :: done)
    | .binder r, _ => ((after, some r), done)
    | .lit s, _ => ((s :: after, none), done)
    | .path _, _ => ((after, none), done)).2

/-- A text's characters split at each `.`. -/
def splitAtDots : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    match splitAtDots cs with
    | w :: ws => if c == '.' then [] :: w :: ws else (c :: w) :: ws
    | [] => [[c]]

/-- Whether a suffix is in brackets, and the names it writes. -/
def suffixNames (s : String) : Bool × List String :=
  (s.startsWith "[", ((splitAtDots (s.toList.filter fun c => c != '[' && c != ']')).filter (!·.isEmpty)).map String.ofList)

/-- An entry's steps from a type, each what its name selects there [EFF-1]: a
measure before a field, since the prelude declares a window's measures as its
readonly fields, and either before a part of a window [MSR-1, WIN-2]. With
them, whether the entry ends at a page count, whose word is the length's. -/
def entrySteps (inv : Inventory) : Ty → List String → Option (List RStep × Bool)
  | _, [] => some ([], false)
  | t, s :: rest =>
    let next (x : RStep) := (l3Step inv t x).bind fun u => (entrySteps inv u rest).map fun (xs, p) => (x :: xs, p)
    match suffixNames s with
    | (true, [i]) => next (.index i)
    | (true, [lo, hi]) => next (.range lo hi)
    | (false, [v, f]) => next (.payload v f)
    | (false, [n]) =>
      if (l3Step inv t (.measure n)).isSome then next (.measure n)
      else if (l3Step inv t (.field n)).isSome then next (.field n)
      else if n == "pages" then
        match rest with
        | [] => none
        | s' :: rest' =>
          match suffixNames s' with
          | (true, [i]) => (l3Step inv t (.page i)).bind fun u => (entrySteps inv u rest').map fun (xs, p) => (.page i :: xs, p)
          | (false, ["len"]) =>
            if rest'.isEmpty && (measuresOf inv t).contains .pageCount then some ([.measure "len"], true) else none
          | _ => none
      else (windowPart? n).bind fun w => next (.part w)
    | _ => none

/-- Steps that name parts and elements alone, as the states write a path. -/
def plainSteps (xs : List RStep) : Option SPath :=
  xs.mapM fun
    | .field f => some (.field f)
    | .payload v f => some (.payload v f)
    | .index i => some (.index i)
    | _ => none

/-- The region some steps from a type name: the path to the first step that is
no part and no element, what that step selects, and the rest below it. A
subscript of a run of segments selects a segment [OP-13]. -/
def regionOf (inv : Inventory) : Ty → List RStep → Option RowRegion
  | _, [] => some { path := [] }
  | t, s :: rest =>
    let below (x : SStep) := (l3Step inv t s).bind fun u =>
      (regionOf inv u rest).map fun r => { r with path := x :: r.path }
    let selects (sel : SRowSelection) := (plainSteps rest).map fun suffix => ({ path := [], selection := sel, suffix } : RowRegion)
    match s with
    | .field f => below (.field f)
    | .payload v f => below (.payload v f)
    | .index i => if (rowOf inv t).subscript.contains .segmentOffset then selects (.segment i) else below (.index i)
    | .measure m => if rest.isEmpty then selects (.measure m) else none
    | .part w => selects (.window (partWord w))
    | .page i => selects (.page i)
    | .range lo hi => selects (.interval lo hi)
    | .below .. => none

/-- An entry read at the referent of its parameter. -/
structure RowEntry where
  entry : Entry
  region : RowRegion

/-- The referent of a parameter, a range reference's being the run. -/
def referentOf : MT → Option Ty
  | .ref (.one t) => some t
  | .ref (.run p e) => some (.run p e)
  | _ => none

def readEntry (inv : Inventory) (params : List (String × MT)) : WrittenEntry → Option RowEntry
  | (cat, root, suffixes) => do
    let t ← (params.lookup root).bind referentOf
    let (steps, pageCount) ← entrySteps inv t suffixes
    let region ← regionOf inv t steps
    -- the states name a page count itself, which has no word of its own
    let region := if pageCount then { region with selection := .measure MeasureCell.pageCount.name } else region
    return { entry := { cat, root, steps, pageCount }, region }

/-! ## A function at an instance -/

/-- What a caller reads of a function at one instance, but for its contract.
`tree` is its declaration in the source's names. -/
structure Callable where
  inst : Inst
  name : String
  site : Site
  /-- Whether the source holds its body. -/
  bodied : Bool
  /-- Whether it is a function formal at an instance, whose definition is the
  function bound to it. -/
  formal : Bool := false
  params : List (String × MT)
  results : List (String × MT)
  waits : Bool
  repeatable : Bool := false
  row : List RowEntry
  tree : Option Tree
  unread : List Unread

/-- Whether the build supplies the definition. A function formal has no body in
the source, but each actual bound to it owes what a function of the source owes
at its exits, its type invariants among them [REL-3, FN-4]. -/
def Callable.supplied (c : Callable) : Bool := !c.bodied && !c.formal

/-- The declaration a call names: its definition, or, where no record defines
it, its interface's. -/
def declarationOf (p : Modules.Program) (r : DeclRef) : Option (ModId × FileId × DeclView) :=
  (Modules.definitionOf p r).orElse fun _ =>
    match r with
    | .decl m n => ((moduleDecls p m).find? fun x => x.2.kind == .func && x.2.name == n).map fun (f, d) => (m, f, d)
    | .prel _ => none

/-- The signature of `d` at an instance; `tree` is the declaration's. -/
def callableAt (b : Parts) (i : Inst) (m : ModId) (f : FileId) (d : DeclView) (bodied : Bool) (tree : Option Tree) :
    Option Callable :=
  match instanceArgs b.inv (typeBinders d.header.generics).length i.tys, instanceFns b.inv i.fns with
  | some (σ, ρ), some φ =>
    let scope := NameScope.of b.given.modules b.given.types b.raw m f d
    let typed (x : Modules.Param) := (x.name, (paramMT scope x).subst σ ρ φ)
    let params := d.header.params.map typed
    let results := d.header.results.map typed
    let written := writtenEntries d.header.row
    let row := written.map (readEntry b.inv params)
    let unread := (if (params ++ results).any fun x => x.2 matches .unread _ then [.unreadType] else []) ++
      (if row.any (·.isNone) then [.unreadRow] else []) ++ if tree.isNone then [.unbuiltDeclaration] else []
    some { inst := i, name := b.name i, site := d.site, bodied, params, results, waits := d.header.waits,
           repeatable := d.header.repeatable,
           row := row.filterMap id, tree, unread := unread.map fun form => { site := d.site, form } }
  | _, _ => none

/-! ## Contracts -/

/-- The name of the value and of the type that hold `n` results, where there are
several (`packResults`). No written name has a parenthesis. -/
def listName (n : Nat) : String := String.ofList ('(' :: List.replicate n ',')

def listId (b : Parts) (n : Nat) : DeclId := .program ⟨b.raw.ownRoot, []⟩ (listName n)

/-- The struct that holds `n` results: a field for each, of the type the struct
takes at its ordinal. Two functions whose results have the same types give one
type, whatever they name them, as FN-4 relates them. -/
def listDecl (n : Nat) : Decl where
  tparams := List.replicate n .none
  fields := (List.range n).map fun i => { name := toString i, ty := .param i }

/-- The structs of the lists of some lengths [FN-1]. -/
def listDecls (b : Parts) (ns : List Nat) : List (DeclId × Decl) :=
  ns.filterMap fun n => if n == 1 then none else some (listId b n, listDecl n)

/-- The types of a function's results, each owned. -/
def Callable.listed (c : Callable) : List Ty := c.results.filterMap fun x => MT.ownedTy? x.2

/-- What a call of a function gives as one value: its name in the contract and
its type. -/
def Callable.result (b : Parts) (c : Callable) : String × MT :=
  match c.results with
  | [r] => r
  | rs => (listName rs.length, .owned (.named (listId b rs.length) c.listed [] []))

/-- The block a declaration writes, an empty one where it writes none. -/
def writtenBlock (tree : Tree) : Option ContractBlock :=
  match ReadRecords.child? tree "contract_block" with
  | some n => RelRead.contractBlock n
  | none => some { defines := [], requires := [], ensures := [] }

/-- The contract in a setting, each result of several being a field of the one
value a call gives. `none` where the block does not read. -/
def Callable.contract (b : Parts) (σ : RelSetting) (toTy : MT → Option σ.Ty) (c : Callable) : Option Contract := do
  let block ← c.tree.bind writtenBlock
  let (result, ty) := c.result b
  let params ← c.params.mapM fun (x, t) => (toTy t).map fun u => (x, u)
  let bare := block.contract (c.params.map (·.1)) result
  let fields : List (String × Term) := match c.results with
    | [_] => []
    | rs => ((rs.map (·.1)).zip (slotNames (rs.map (·.1)))).map fun (x, slot) => (x, Term.field (.name result) slot)
  let whole : Contract := { bare with
    ensures := bare.ensures.map fun (e : Ensures) => { e with body := e.body.substMany fields } }
  return whole.measures σ params (toTy ty)

/-- What the contract leaves unread. -/
def Callable.unreadContract (c : Callable) : List Unread :=
  match c.tree.map writtenBlock with
  | some none => [{ site := c.site, form := .unreadContract }]
  | some (some block) =>
    if c.results.length != 1 && block.ensures.any (·.route.isSome) then [{ site := c.site, form := .routedResult }] else []
  | none => []

/-- The boundary chapter 9 reads. A clause names the results as they are
written, and a constant is no place, as a value parameter is none [EFF-5]. -/
def Callable.boundary (σ : RelSetting) (toTy : MT → Option σ.Ty) (constants : List String) (c : Callable) :
    Option (Boundary Ty RelClause) := do
  let params ← c.params.mapM fun (x : String × MT) =>
    match x.2 with
    | .owned type => some ({ name := x.1, mode := .owned, type } : BoundaryParam Ty)
    | .ref (.one type) => some { name := x.1, mode := .ref, type }
    | .ref (.run p e) => some { name := x.1, mode := .rangeRef, type := .run p e }
    | _ => none
  let results ← c.results.mapM fun x => MT.ownedTy? x.2
  let block ← c.tree.bind writtenBlock
  let typed ← (c.params ++ c.results).mapM fun (x, t) => (toTy t).map fun u => (x, u)
  let one := match c.results with
    | [r] => toTy r.2
    | _ => none
  let block : ContractBlock :=
               { defines := [],
                 requires := block.requires.map fun s => (s.expand block.defines).measures σ (namesTy σ typed),
                 ensures := block.ensures.map fun e =>
                   let routed := (e.route.map (Route.names σ one)).getD []
                   { e with body := (e.body.expand block.defines).measures σ (namesTy σ (routed ++ typed)) } }
  let closed := ((c.params.filter fun x => !x.2.isRef).map (·.1)) ++ constants
  return { params, results, row := c.row.map (·.entry), waits := c.waits, repeatable := c.repeatable, supplied := c.supplied,
           requires := block.requires.map (RelClause.ofRequires block closed),
           ensures := block.ensures.map (RelClause.ofEnsures block closed (c.results.map (·.1))) }

/-! ## The program's -/

/-- The program as the readers below take it: its parts, its declarations each
with the tree the source holds, that source, its constants and its functions.
`spread` numbers its offsets. `passed` holds the function formals and the
functions that are bound to one and that no body calls, and `supplied` the
functions of the prelude that are bound to one (`builtOf`). -/
structure Built where
  parts : Parts
  spread : Spread
  units : List (Piece × Option Tree)
  source : Source
  constants : List ConstEntry
  callables : List Callable
  passed : List Callable := []
  supplied : List (Prelude.Application × Prelude.Specialization) := []

/-- The program without what only its bindings name. -/
def calledOf (g : Given) (src : SourceProgram) : Built :=
  let parts := partsOf g src
  let spread := spreadOf src (unitsOf parts)
  let units := builtUnits spread (unitsOf parts)
  let callables := parts.instances.filterMap fun i => (declarationOf parts.raw i.fn).bind fun (m, f, d) =>
    let bodied := (Modules.definitionOf parts.raw i.fn).isSome
    let tree := if bodied then (units.find? fun x => x.1.inst == some i).bind (·.2) else let u := pieceOf parts i m f d; u.tree (spreadOf src [u]) 0
    callableAt parts i m f d bodied tree
  { parts, spread, units, source := assemble (units.filterMap (·.2)), constants := constantsOf parts, callables }

/-- Every function a name may find, the program's own first. -/
def Built.named (b : Built) : List Callable := b.callables ++ b.passed

/-- The numbers of results a function or a member of an interface has. -/
def Built.listLengths (b : Built) : List Nat :=
  b.named.map (·.results.length) ++ b.parts.raw.records.flatMap fun (_, r) =>
    r.decls.flatMap fun d => d.members.map (·.sig.results.length)

/-- The declarations a type may name, with the lists of results. -/
def Built.inv (b : Built) : Inventory := ⟨b.parts.inv.decls ++ listDecls b.parts b.listLengths⟩

def Built.callable? (b : Built) (fn : String) : Option Callable := b.named.find? (·.name == fn)

theorem Built.own_lookup {b : Built} {n : String} {c : Callable}
    (h : b.callables.find? (·.name == n) = some c) : b.callable? n = some c := by
  unfold Built.callable? Built.named
  rw [List.find?_append, h]
  rfl

/-- What the signatures and contracts leave unread. -/
def Built.unreadCallables (b : Built) : List Unread := b.named.flatMap fun c => c.unread ++ c.unreadContract

end Kernel.ReadProgram
