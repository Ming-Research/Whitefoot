/-!
# What the module judgments read (part L13)

Chapter 5's judgments read a program through a view of its records: the
graph records, the directory tree the host gives, and for each source record
its items, aliases, the paths and field selections it writes, the names its
public signatures mention, and what each function writes of calls and types.
The view is the interface between this part and the parts that derive and
type a record: part L2's derivation and part L3's and L6's typing project
their trees to it. A field of the view that typing gives says which rule and
part fill it; a view holds nothing computed from another module's records.

Sites are positions in the bound unit (DIAG-1, part L14): a record and a byte
span in it. Which rejection a check reports among several is DIAG-4's choice
(part L14), which `Select` in `Composition.lean` stands for.
-/

namespace Kernel.Modules

/-- A directory the host reaches, as the components of its path from a
point the reader chooses. Two bindings reach one package exactly when they
reach one `DirId` [MOD-11]. -/
abbrev DirId := List String

/-- A file: its directory and its name. -/
abbrev FileId := DirId × String

/-- A position in the bound unit: a record and a half-open byte span. -/
structure Site where
  file : FileId
  start : Nat := 0
  stop : Nat := 0
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The first component of a written path: `pkg`, `std`, an IDENT (a bound
package name or a module alias of the record), or none, for a name written
alone, which the record's own scope resolves. -/
inductive Root where
  | pkg
  | std
  | ident (name : String)
  | here
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A written path: its root and the components after it, the final name
included. -/
structure Path where
  root : Root
  comps : List String
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A module's identity: its package, which is the package's root directory
[MOD-11], and the path below that root that its graph row registers. -/
structure ModId where
  pkg : DirId
  path : List String
  deriving Repr, BEq, DecidableEq, Inhabited

/-! ## Graph records -/

/-- A `package_decl`: `package name = "location";`. -/
structure Binding where
  name : String
  location : String
  site : Site
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A `module_row`: the module it registers and its written dependencies. -/
structure Row where
  path : Path
  deps : List (Path × Site)
  site : Site
  deriving Repr, BEq, DecidableEq, Inhabited

/-- An `entry_decl`, with whether it writes `no_heap`. -/
structure EntryDecl where
  name : String
  path : Path
  noHeap : Bool := false
  site : Site
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A graph record as `graph_file` derives it [MOD-1, GRAM-2]. -/
structure GraphRecord where
  bindings : List Binding := []
  rows : List Row := []
  entries : List EntryDecl := []
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The directory tree the host gives: its directories, its regular files,
and each entry that is a symbolic link to a directory with the directory the
host reaches through it. A package's location is followed through this tree
as the host follows it [MOD-11]. -/
structure Host where
  dirs : List DirId := []
  files : List FileId := []
  links : List (DirId × DirId) := []
  deriving Repr, BEq, DecidableEq, Inhabited

/-! ## Source records -/

/-- The kind of a top-level declaration. An opaque struct is a struct. -/
inductive DeclKind where
  | func
  | struct
  | enum
  | interface
  | binding
  | constDecl
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The lookup domain a position selects: a type name, a callee, or a value.
TYPE-6 (part L3) defines the domains and which compete; this part uses the
three that its paths select. -/
inductive Domain where
  | typeName
  | callable
  | value
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The domain a declaration of this kind is looked up in. -/
def DeclKind.domain : DeclKind → Domain
  | .func => .callable
  | .constDecl => .value
  | _ => .typeName

/-- A field of a struct, or a payload field of an enum variant. -/
structure FieldView where
  name : String
  isPublic : Bool := false
  readonly : Bool := false
  payload : Bool := false
  site : Site
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A token of a written signature as MOD-15 compares it: a written path, a
binder or local name (a parameter, a generic parameter, a contract-local
binder or a contract definition), or any other token as written. -/
inductive STok where
  | path (p : Path)
  | binder (name : String)
  | lit (text : String)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A clause of a contract block, in written order. -/
inductive Clause where
  | requires (expr : List STok)
  | ensures (expr : List STok)
  | define (name : String) (expr : List STok)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A parameter: its name, its kind (value, reference or range) and type. -/
structure Param where
  name : String
  kind : String := ""
  ty : List STok
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A generic parameter: its name, kind and bounds. -/
structure Generic where
  name : String
  kind : String := ""
  bounds : List STok := []
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A function's complete signature and contract, `doc` left out. -/
structure Sig where
  params : List Param := []
  results : List Param := []
  generics : List Generic := []
  row : List STok := []
  clauses : List Clause := []
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A part of a type as typing gives it: a type parameter of the enclosing
function, by position, or a type former, named by its identity, with how many
arguments follow it in prefix order. -/
inductive TyTok where
  | param (k : Nat)
  | head (name : String) (arity : Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A type in prefix order. The type `Box<T>` written in a function with one
type parameter is `[head "Box" 1, param 0]`. -/
abbrev TyRef := List TyTok

/-- A function-kind argument: a written function path with its type
arguments, or a function-kind formal of the enclosing function, by
position. -/
inductive FnArg where
  | path (p : Path) (tys : List TyRef)
  | formal (k : Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- What an operation call is, for PROG-5's heap-allocating operations: a
construction record [OP-13], a row that grows a window [OP-10], or any other
operation. -/
inductive OpKind where
  | construction
  | growsWindow
  | other
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The callee of a call a body writes: a function-kind formal of the
enclosing function, by position; a function path with the type arguments and
function-kind arguments typing gives it; or an operation with its declared
result type before any type argument is substituted. -/
inductive Callee where
  | formal (k : Nat)
  | func (p : Path) (tys : List TyRef) (fns : List FnArg)
  | op (kind : OpKind) (result : TyRef)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A call a function's body writes, in every branch. -/
structure CallView where
  callee : Callee
  site : Site
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Where a name or field selection is written [MOD-5]. -/
inductive Role where
  | body
  | contract
  | invariant
  | certificateStep
  | effectRow
  | fnFormal
  | signature
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A declaration's identity: its module and its name, or a prelude
declaration's name. -/
inductive DeclRef where
  | decl (m : ModId) (name : String)
  | prel (name : String)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- What a use writes. `path` is a name or qualified path in the domain its
position selects; the field forms name the struct or enum whose fields they
select, which typing gives (TYPE-2, part L3), and the fields they name. -/
inductive UseKind where
  | path (domain : Domain) (p : Path)
  | field (owner : DeclRef) (name : String)
  | construct (owner : DeclRef) (named : List String)
  | destructure (owner : DeclRef) (named : List String) (rest : Bool)
  deriving Repr, BEq, DecidableEq, Inhabited

structure Use where
  kind : UseKind
  role : Role := .body
  site : Site
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A top-level declaration other than an alias. -/
structure DeclView where
  kind : DeclKind
  name : String
  isPublic : Bool := false
  /-- A function item writes its body. -/
  body : Bool := false
  /-- A function declaration ends in its `doc` entry. -/
  doc : Bool := false
  generic : Bool := false
  variants : List String := []
  fields : List FieldView := []
  header : Sig := {}
  /-- What MOD-14 reads: the names and field selections that the parameter
  and result types, bounds, effect row, contract clauses and function-kind
  formals of a function, the type of a field or the type of a const write,
  each with the field it belongs to when it is a field's type. -/
  clientNames : List (Use × Option String) := []
  /-- The calls the body writes, as template data: typing (FN-2, FN-6, part
  L6) gives each callee's type and function-kind arguments. -/
  calls : List CallView := []
  /-- The types of the function's parameters and results and of every value
  its body evaluates, binds or releases, as template data (part L3). -/
  types : List TyRef := []
  /-- Every type the declaration writes, each type argument included. -/
  written : List (TyRef × Site) := []
  site : Site
  deriving Repr, BEq, DecidableEq, Inhabited

/-- An alias: its IDENT or TYPEID, whether that is a TYPEID, and its path. -/
structure AliasView where
  name : String
  upper : Bool
  path : Path
  site : Site
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A record's items in written order. -/
inductive ItemView where
  | heap (site : Site)
  | aliasItem (a : AliasView)
  | decl (d : DeclView)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The tokens MOD-13 reads at a no-row frontier of a call: a projection of
the record's tokens onto the classes it tells apart. -/
inductive Tok where
  | pkg
  | std
  | ident (s : String)
  | colons
  | lparen
  | other
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A no-row frontier [GRAM-1] at a decision of a `call` that an `expr` or
`affine_factor` derives, or of its `callee` or `callee_path`: the tokens from
the call's first token through the end of the record, and how many of them
the call consumed. Part L2's derivation finds these. -/
structure Frontier where
  tokens : List Tok
  consumed : Nat
  /-- Whether the frontier was met in the complete derivation stage rather
  than in segment judgment's segment derivation step. -/
  complete : Bool := false
  site : Site
  deriving Repr, BEq, DecidableEq, Inhabited

/-- One source record. -/
structure RecordView where
  items : List ItemView := []
  /-- Every use written in a body, contract, invariant, certificate step,
  effect row or function-kind formal. -/
  uses : List Use := []
  /-- The spellings of the record's local declarations that would shadow a
  name of the record's scope. -/
  locals : List String := []
  frontiers : List Frontier := []
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Which program the build checks: a source bundle, its records in order
[PROG-2], or the module program whose graph record is in a directory
[MOD-1]. -/
inductive Main where
  | bundle (records : List FileId)
  | graph (root : DirId)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A program as the module judgments read it: the host's tree, the
standard library's root, the graph record each directory holds, the view of
each source record, and what the build checks. -/
structure Program where
  host : Host
  stdRoot : DirId
  graphs : List (DirId × GraphRecord)
  records : List (FileId × RecordView)
  main : Main
  deriving Repr, BEq, DecidableEq, Inhabited

/-- What the module judgments take from other parts, fixed before any
program. -/
structure Params where
  /-- The prelude's declarations [PRE-1], each with its domain. PRE-1 is
  `pending PRE-1 L13`, so its names are an input until it is modeled. -/
  prel : List (String × Domain)
  /-- Whether a type's own storage is on the heap: its row of the type
  property table [TYPE-12] (part L3). -/
  ownStorageOnHeap : TyRef → Bool
  /-- The parts a value of a type holds as itself, a field, a payload field
  or an element, private fields included: TYPE-12's Parts cell (part L3). -/
  partStep : TyRef → List TyRef
  /-- A bound on the walks over types and instances; a statement takes as a
  premise that a walk ended within it. -/
  fuel : Nat

/-! ## Rejections -/

/-- The stages of DIAG-4 in their order, the target stage left out: it adds
no source rejection. DIAG-4 (part L14) orders rejections by them. -/
inductive Stage where
  | graphFormation
  | segmentDerivation
  | completeDerivation
  | canonicalRendering
  | contractPresence
  | declarationPlacement
  | moduleForms
  | inventory
  | resolution
  | signatureClosure
  | interfaceCorrespondence
  | semantic
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A stage's place in DIAG-4's order, from 1. -/
def Stage.index : Stage → Nat
  | .graphFormation => 1
  | .segmentDerivation => 2
  | .completeDerivation => 3
  | .canonicalRendering => 4
  | .contractPresence => 5
  | .declarationPlacement => 6
  | .moduleForms => 7
  | .inventory => 8
  | .resolution => 9
  | .signatureClosure => 10
  | .interfaceCorrespondence => 11
  | .semantic => 12

/-- A rejection: the rule it cites, its site, and its payload. -/
structure Rejection where
  rule : String
  site : Site
  payload : List String := []
  deriving Repr, BEq, DecidableEq, Inhabited

end Kernel.Modules
