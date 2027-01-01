module

public import Whitefoot.Types
public import Whitefoot.Lexer
public import Whitefoot.Modules.Composition

/-!
# Name resolution (part L3)

TYPE-6 over the record view (`Modules/View.lean`): the six domains of names,
the declaration classes and their use classes, which declarations compete,
where each declaration is visible, the inventory stage's conditions 1 to 5
on every declaration event, and the one lookup that every use of a name
goes through, whose failure the rule that states the use's lookup reports.

The lookup has one path: a name written alone is looked up first among the
declarations of its function's scopes, and then by part L13's `resolveName`
among the record's aliases, the module's inventory and the prelude; a
qualified path goes to L13's `resolvePath`. A missing or inaccessible
target is L13's, an accessible target of the wrong class the role's.
The key that orders events is
DIAG-4's, which changes no verdict and for which `Select` stands.

The PRE-1 records supply the constructors, built-in bounds and callable
signatures for every module. `L3Params` supplies the operation names and
heap classifications (part L5) and the effect-row subset judgment (EFF-2,
part L6). Typing takes an operation's result from the operation table
(`opRowType`).
-/

@[expose] public section


namespace Kernel

open Modules (Program ModId FileId DeclView RecordView Site Rejection StmtW StmtKind ArmHead ArmW
  Generic Param FnSigW PlaceW PStep AtomW ExprW CallW CVTok TyW WTok ConstW CTerm Target DeclRef
  Domain FieldView MemberView BindEntry Sig STok AliasView indexed)

/-! ## Domains and declaration classes -/

-- spec TYPE-6 72f46360103a2d4e
-- spec TYPE-6 607e1deb23615391
-- spec TYPE-6 2ee9e317fac41f93
-- spec TYPE-6 5802b021c410a6bb
-- spec TYPE-6 fd117a6427b40de8
-- spec TYPE-6 bf8e09fb4d209509
/-- The six domains of names, in the domain order of TYPE-6's payloads. The
declarations each holds are the classes `DeclClass.domain` maps to it, and
the uses that select it are the roles `NameUse` gives it. -/
inductive NameDomain where
  | lexical
  | nominal
  | constructor
  | builtinBound
  | label
  | invariantName
  deriving DecidableEq, Repr, Inhabited

def NameDomain.rank : NameDomain → Nat
  | .lexical => 0
  | .nominal => 1
  | .constructor => 2
  | .builtinBound => 3
  | .label => 4
  | .invariantName => 5

def NameDomain.text : NameDomain → String
  | .lexical => "lexical name"
  | .nominal => "nominal type"
  | .constructor => "constructor"
  | .builtinBound => "built-in bound"
  | .label => "label"
  | .invariantName => "invariant name"

-- spec TYPE-6 9ceb5e026a36affe
/-- The declaration classes, in TYPE-6's closed order. -/
inductive DeclClass where
  | function
  | fnParam
  | namedConst
  | constGeneric
  | value
  | genericType
  | nominalType
  | structCtor
  | enumVariant
  | builtinBound
  | interface
  | binding
  | label
  | invariant
  | opFamily
  deriving DecidableEq, Repr, Inhabited

/-- A class's place in the closed order. -/
def DeclClass.rank : DeclClass → Nat
  | .function => 0
  | .fnParam => 1
  | .namedConst => 2
  | .constGeneric => 3
  | .value => 4
  | .genericType => 5
  | .nominalType => 6
  | .structCtor => 7
  | .enumVariant => 8
  | .builtinBound => 9
  | .interface => 10
  | .binding => 11
  | .label => 12
  | .invariant => 13
  | .opFamily => 14

def DeclClass.text : DeclClass → String
  | .function => "function"
  | .fnParam => "function parameter"
  | .namedConst => "named const"
  | .constGeneric => "const generic"
  | .value => "value"
  | .genericType => "generic type"
  | .nominalType => "nominal type"
  | .structCtor => "struct constructor"
  | .enumVariant => "enum variant"
  | .builtinBound => "built-in bound"
  | .interface => "interface"
  | .binding => "binding"
  | .label => "label"
  | .invariant => "invariant"
  | .opFamily => "operation family"

-- spec TYPE-6 72f46360103a2d4e
-- spec TYPE-6 607e1deb23615391
-- spec TYPE-6 f99e37aeb2b21999
-- spec TYPE-6 f4903811e11d9c2f
/-- The domain a class's declarations enter. Interface and binding groups
share the nominal-type domain's collisions; an invariant name is in its
own domain, so it never denotes a value, a place, a label or a callable. An
operation family is what a dotless callee spelling of the operation table
names [OP-7], in the lexical domain's callables. -/
def DeclClass.domain : DeclClass → NameDomain
  | .function | .fnParam | .namedConst | .constGeneric | .value | .opFamily => .lexical
  | .genericType | .nominalType | .interface | .binding => .nominal
  | .structCtor | .enumVariant => .constructor
  | .builtinBound => .builtinBound
  | .label => .label
  | .invariant => .invariantName

/-- The use classes: the lexical domain's callables and values, and the one
class of every other domain. -/
inductive UseClass where
  | callable
  | value
  | one
  deriving DecidableEq, Repr, Inhabited

-- spec TYPE-6 980ca0290c7d5c28
/-- A class's use class: callables are top-level functions, a generic list's
function parameters and prelude functions, values the lexical domain's
other entries, and every other domain one use class. A module alias is in
both lexical classes and any other alias in its target's [MOD-4], which
part L13's `Target.domains` gives. -/
def DeclClass.useClass (c : DeclClass) : UseClass :=
  match c with
  | .function | .fnParam | .opFamily => .callable
  | .namedConst | .constGeneric | .value => .value
  | _ => .one

-- spec TYPE-6 54c4d3e6187d4de7
/-- Whether two declarations of one spelling compete: they have one domain
and either share a use class or both enter one module's inventory. A type
parameter is of the nominal-type domain's one use class, so it competes
with every entry of that domain, groups included, and with no constructor
or built-in bound. -/
def competes (a b : DeclClass) (oneInventory : Bool) : Bool :=
  a.domain == b.domain && (a.useClass == b.useClass || oneInventory)

-- spec TYPE-6 c63feb4330569f44
-- spec TYPE-6 cf3814ca55d05290
/-- The classes a top-level declaration of this kind adds: a struct adds its
nominal type and its constructor under one spelling in one event, the two of
distinct domains, so they do not collide; an enum adds only its nominal
type, its variants belonging to it. -/
def kindClasses : Modules.DeclKind → List DeclClass
  | .func => [.function]
  | .constDecl => [.namedConst]
  | .struct => [.nominalType, .structCtor]
  | .enum => [.nominalType]
  | .interface => [.interface]
  | .binding => [.binding]

/-- What chapter 6's rules read that another part gives. -/
structure L3Params where
  /-- The distinct dotless identifier spellings of the operation table's
  families, in the order of their first occurrence (OP-17, part L5). -/
  opNames : List String
  /-- The kind of the operation a prelude callable's spelling names, when it
  is a construction record [OP-13] or a row that grows a window [OP-10]
  (part L5): its calls are operations to part L13's heap judgment. -/
  opKind : String → Option Modules.OpKind := fun _ => none
  /-- Whether an actual's declared effect row is a subset of a formal's,
  after normalization (EFF-1, EFF-2, part L6). -/
  rowSubset : List STok → List STok → Bool := fun a b => a.all b.contains

-- spec PRE-1 731706c22876c655
-- spec PRE-1 12ac40598d6944af
/-- Prelude entries whose class is finer than a module path's domain. -/
def L3Params.prelExtra (_ : L3Params) : List (String × DeclClass) :=
  (Prelude.nominals.flatMap fun (n, d) =>
    if d.isOpaque then [(n, DeclClass.structCtor)]
    else d.variants.map fun v => (v.name, DeclClass.enumVariant)) ++
  Prelude.bounds.map fun n => (n, .builtinBound)

def L3Params.prelSig (_ : L3Params) := Prelude.signature

def L3Params.exchange (_ : L3Params) (n : String) := n == "swap"

-- spec TYPE-6 63628149027eac10
/-- A reserved spelling's class and ordinal [OP-7]: an operation name's
place among the table's distinct dotless spellings, or a mode word's. -/
def reservedOf (l3 : L3Params) (s : String) : Option (String × Nat) :=
  match l3.opNames.findIdx? (· == s) with
  | some k => some ("operation name", k)
  | none => (modeWords.findIdx? (· == s)).map fun k => ("mode word", k)

/-! ## Declarations and where they are visible -/

/-- The sorts of declaration TYPE-6's visibility table lists, but a range
clause's variables and name, whose scope REL-3 gives (part L7) and which
the record view does not hold. -/
inductive DeclSort where
  | topLevel
  | alias
  | prelude
  | typeParam
  | constParam
  | fnParam
  | member
  | param
  | sigParam
  | result
  | contractDef
  | localBinding
  | armBinder
  | loopBinder
  | atomicBinder
  | label
  | headerInvariant
  | localInvariant
  | field
  deriving DecidableEq, Repr, Inhabited

/-- Where in a declaration a name may be visible. -/
inductive Region where
  /-- Throughout the records of its module, or in every module. -/
  | module
  /-- Throughout its own record. -/
  | record
  /-- Through its declaration's generic list, header and body. -/
  | generic
  /-- Through its function's contract and body. -/
  | body
  /-- In its own signature's effect row and contract. -/
  | ownSig
  /-- In its signature's postconditions. -/
  | postconditions
  /-- Through the later definitions and clauses of its contract. -/
  | contract
  /-- After the complete statement `i`, through the end of block `b`: a
  block that statement opens is still part of it. -/
  | afterStmt (i : Nat) (b : List Nat)
  /-- In block `b`, a loop's or an arm's body, after statement `i` that
  opens it. -/
  | inBlock (i : Nat) (b : List Nat)
  /-- Nowhere by an unqualified name. -/
  | nowhere
  deriving DecidableEq, Repr, Inhabited

-- spec TYPE-6 330df30c319c287d
-- spec TYPE-6 0c46bf91c7e5d61d
-- spec TYPE-6 a023281e8eb1634d
-- spec TYPE-6 fda0cf22df8f7550
-- spec TYPE-6 4f5d14ea0a2919de
-- spec TYPE-6 0fcef0426ba24553
-- spec TYPE-6 4471b91d3f0cdcee
-- spec TYPE-6 6bbde5ee14a41273
-- spec TYPE-6 e21deeb826a3f05e
-- spec TYPE-6 88dc8b5754653267
-- spec TYPE-6 6f385bfe420155a3
-- spec TYPE-6 00318ea7fa9e610e
-- spec TYPE-6 5fe619405f64cf46
-- spec TYPE-6 670896265f7ede8d
-- spec TYPE-6 bde00474a9b2f702
-- spec TYPE-6 5468b1b52a87e380
-- spec TYPE-6 26a04e6f45975836
-- spec TYPE-6 59673336150ff86f
-- spec TYPE-6 6ce5ad28899c404c
-- spec TYPE-6 d9557f0efe0784a1
/-- Where a declaration of each sort is visible, written at statement `i`
of block `b` and opening block `inner` when it is a loop or an arm. A
declaration's type parameters, parameters, fields, payload fields and
variants are owner-local: the regions below lie in their owner. A
contract definition is visible in the contract alone, never in the body,
and a result binder only in the postconditions, so a body binding may take
a result binder's spelling; a header invariant is visible in its loop's body
and a local invariant after its statement, and no label takes part in
either. -/
def DeclSort.region (s : DeclSort) (i : Nat) (b : List Nat) (inner : Nat) : Region :=
  match s with
  | .topLevel | .prelude => .module
  | .alias => .record
  | .typeParam | .constParam | .fnParam => .generic
  | .member | .field => .nowhere
  | .param => .body
  | .sigParam => .ownSig
  | .result => .postconditions
  | .contractDef => .contract
  | .localBinding | .localInvariant => .afterStmt i b
  | .armBinder | .loopBinder | .label | .headerInvariant | .atomicBinder => .inBlock i (b ++ [inner])

/-- The block a value initializer at statement `i` opens. Its statement
is complete only after every statement of that block. -/
def Region.initializerBlock (stmts : List StmtW) (i : Nat) : Option (List Nat) :=
  match stmts[i]? with
  | some s =>
    match s.kind with
    | .letValue _ inner => some (s.scope ++ [inner])
    | _ => none
  | none => none

/-- Whether a region covers statement `j` of a body. A region that starts
at a statement covers only later statements. A local binding is visible
after the complete statement that declares it, so a value initializer's
binder covers none of the block it opens, wherever the record places that
block's statements (TYPE-6, the visibility table's row for a local
binding). -/
def Region.coversStmt (stmts : List StmtW) (r : Region) (j : Nat) : Bool :=
  let sc := (stmts[j]?.map (·.scope)).getD []
  match r with
  | .module | .record | .generic | .body => true
  | .afterStmt i b =>
    decide (i < j) && b.isPrefixOf sc &&
      (Region.initializerBlock stmts i).all fun blk => (stmts.drop j).all fun s => !blk.isPrefixOf s.scope
  | .inBlock i b => decide (i < j) && b.isPrefixOf sc
  | _ => false

/-- Whether a region covers the header: a type or const parameter's
generic list and the signature after it. -/
def Region.coversHeader : Region → Bool
  | .module | .record | .generic => true
  | _ => false

def Region.covers (stmts : List StmtW) (r : Region) : Point → Bool
  | none => r.coversHeader
  | some j => r.coversStmt stmts j

/-- The scope a declaration is declared in, for redeclaration: its
function's header, the parameters of a function parameter's signature, a
block of its body, one loop header, the fields of a struct, the payload
fields of one variant, or the variants of one enum. -/
inductive ScopeKey where
  | header
  | sig (k : Nat)
  | block (b : List Nat)
  | loopHeader (i : Nat)
  | fields
  | payload (variant : String)
  | variants
  deriving DecidableEq, Repr, Inhabited

/-- A declaration a top-level declaration writes below its own name. A
field binder of an arm or a destructuring carries its field and the
binders before it in its list. -/
structure LocalDecl where
  name : String
  cls : DeclClass
  sort : DeclSort
  scope : ScopeKey
  region : Region
  point : Point
  field : Option (String × List String) := none
  site : Site
  deriving Repr, Inhabited

/-- The class of a local name's declaring construct [TYPE-6]. -/
def localClass : Modules.LocalSort → DeclClass
  | .typeParam => .genericType
  | .constParam => .constGeneric
  | .fnParam => .fnParam
  | .label => .label
  | _ => .value

/-- The sort of a local name's declaring construct. -/
def localSort : Modules.LocalSort → DeclSort
  | .typeParam => .typeParam
  | .constParam => .constParam
  | .fnParam => .fnParam
  | .sigParam => .sigParam
  | .param => .param
  | .result => .result
  | .contractDef => .contractDef
  | .binding => .localBinding
  | .atomicBinder => .atomicBinder
  | .armBinder => .armBinder
  | .loopBinder => .loopBinder
  | .label => .label

-- spec TYPE-6 2f3a20a34c97cd47
-- spec TYPE-6 52d881413ea6fc1a
/-- A local name as TYPE-6's declaration, in the scope and region its sort
gives. In a header: its generic list, a group introduction's binders taking
the class of the parameter each is written for; the parameters of each
function parameter's signature, as declarations of that signature; and its
parameters, result binders and contract definitions, the result binders
result reservations, all in one scope. In a body: binders, binder lists and
destructurings in their block, an arm's field binders in the arm's block,
and a counted loop's binder and a loop's label in the loop's header. -/
def Modules.LocalName.decl (l : Modules.LocalName) : LocalDecl :=
  let sort := localSort l.sort
  let base : LocalDecl :=
    { name := l.name, cls := localClass l.sort, sort, scope := .header, region := DeclSort.region sort 0 [] 0,
      point := none, field := l.field, site := l.site }
  match l.pos with
  | .header => base
  | .sig k => { base with scope := .sig k }
  | .stmt i sc inner =>
    { base with
      scope := match l.sort with
        | .armBinder | .atomicBinder => .block (sc ++ [inner])
        | .loopBinder | .label => .loopHeader i
        | _ => .block sc,
      region := DeclSort.region sort i sc inner, point := some i }

/-! ## The program's declarations at module level -/

/-- An unqualified prelude variant needs its declaring enum to form
the constructor identity. Lookup and callee resolution use the same row. -/
def Prelude.variantOwner (n : String) : Option (DeclId × Decl) :=
  (Prelude.constructor? n).map fun c => (.prelude c.owner, c.decl)

def DeclClass.hasVariantOwner (c : DeclClass) (n : String) : Bool :=
  match c with
  | .enumVariant => (Prelude.variantOwner n).isSome
  | _ => true

/-- PRE-1 fixes the nominal declarations. The reference-kind name Run
has no inventory row. PRE-1 declares no named const, so an advertised value
name has no class. Extra classes supply constructors and bounds only,
including when the same name already has a target. -/
def prelClasses (pr : Modules.Params) (l3 : L3Params) (s : String) : List DeclClass :=
  (pr.prel.filter (·.1 == s)).filterMap (fun x =>
    match x.2 with
    | .typeName =>
      if s == "Run" || Prelude.decls.any (·.1 == .prelude s) then some DeclClass.nominalType else none
    | .callable => some .function
    | .value => none) ++
  (l3.prelExtra.filter fun x => x.1 == s &&
    (x.2.domain == .constructor || x.2.domain == .builtinBound) &&
    x.2.hasVariantOwner x.1).map (·.2)

/-- The classes a module-level target of a lookup has. -/
def targetClasses (pr : Modules.Params) (l3 : L3Params) : Target → List DeclClass
  | .decl _ d => kindClasses d.kind
  | .variant _ _ _ => [.enumVariant]
  | .prelude n _ => prelClasses pr l3 n
  | .module _ => []

/-- The interface a group introduction names, read in its record. -/
def groupInterface (pr : Modules.Params) (p : Program) (m : ModId) (f : FileId) (g : Generic) :
    Option DeclView :=
  match g.group with
  | some q =>
    match Modules.resolvePath pr p m f .typeName q with
    | some (.decl _ d) => if d.kind == .interface then some d else none
    | _ => none
  | none => none

/-- Every declaration a top-level declaration writes below its own name. -/
def localsOf (d : DeclView) : List LocalDecl :=
  d.localDecls.map Modules.LocalName.decl

/-! ## The inventory stage: conditions 1 to 5 -/

/-- A rejection of TYPE-6 for condition `k`. -/
def type6Rej (k : Nat) (site : Site) (payload : List String) : Rejection :=
  { rule := "TYPE-6", site, payload := s!"condition {k}" :: payload }

/-- Whether a sort's declaration is in a role that OP-7's reservation
covers: a function's, a constant's, a parameter's, a result binding's, a
local binding's of any kind, a loop binding's, an atomic statement's
binding's, a contract definition's, a field binder's, a field's or a
payload field's, and not a type or const generic's, a label's, an interface
member's or an invariant's. -/
def DeclSort.reserved : DeclSort → Bool
  | .topLevel | .param | .sigParam | .result | .contractDef | .localBinding | .armBinder | .loopBinder
  | .atomicBinder | .field | .fnParam => true
  | _ => false

-- spec TYPE-6 63628149027eac10
/-- Condition 1: a declaration in a covered role whose spelling is a
reserved name, with its role, reserved class and ordinal. -/
def cond1 (l3 : L3Params) (sort : DeclSort) (name : String) (role : String) (site : Site) : Option Rejection :=
  if sort.reserved then
    (reservedOf l3 name).map fun (cls, k) => type6Rej 1 site [name, role, cls, toString k]
  else none

-- spec TYPE-6 f4aac5f18857fd60
/-- One conflict of a payload: its domain, its class and its origin. -/
def conflictText (c : DeclClass) (origin : String) : List String :=
  [c.domain.text, c.text, origin]

/-- Stable ordering by a source position or domain rank. The kernel
reduces the existing structural insertion sort. Executable judgments use
the same merge sort as the library. -/
def byRank {α : Type} (xs : List α) (rank : α → Nat) : List α :=
  Modules.sortBy (fun a b => decide (rank a < rank b)) xs

def byRankFast {α : Type} (xs : List α) (rank : α → Nat) : List α :=
  xs.mergeSort fun a b => decide (rank a ≤ rank b)

private theorem insertAtRank {α : Type} (rank : α → Nat) (a : α) (left right : List α)
    (before : ∀ b ∈ left, rank b < rank a) (after : ∀ b ∈ right, rank a ≤ rank b) :
    Modules.insertBy (fun x y => decide (rank x < rank y)) a (left ++ right) =
      left ++ a :: right := by
  induction left with
  | nil =>
    cases right with
    | nil => rfl
    | cons b bs => simp [Modules.insertBy, Nat.not_lt.mpr (after b List.mem_cons_self)]
  | cons b bs ih =>
    simp only [List.cons_append, Modules.insertBy, decide_eq_true (before b List.mem_cons_self),
      ite_true, ih (fun x h => before x (List.mem_cons_of_mem b h))]

@[csimp] theorem byRank_eq_fast : @byRank = @byRankFast := by
  funext α xs rank
  let le := fun x y : α => decide (rank x ≤ rank y)
  have trans : ∀ a b c, le a b → le b c → le a c := by
    simp only [le, decide_eq_true_eq]
    exact fun _ _ _ => Nat.le_trans
  have total : ∀ a b, (le a b || le b a) = true := by
    simp only [le, Bool.or_eq_true, decide_eq_true_eq]
    exact fun _ _ => Nat.le_total _ _
  change List.foldr (Modules.insertBy (fun x y => decide (rank x < rank y))) [] xs = xs.mergeSort le
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨l, r, whole, tail, earlier⟩ := List.mergeSort_cons trans total a xs
    have sorted := List.pairwise_mergeSort trans total (a :: xs)
    rw [whole] at sorted
    rw [List.foldr_cons, ih, tail, whole]
    apply insertAtRank
    · intro b hb
      exact Nat.lt_of_not_ge (by simpa [le] using earlier b hb)
    · intro b hb
      exact of_decide_eq_true ((List.pairwise_cons.mp (List.pairwise_append.mp sorted).2.1).1 b hb)

theorem mem_byRank {α : Type} {xs : List α} {rank : α → Nat} {x : α} :
    x ∈ byRank xs rank ↔ x ∈ xs := by
  rw [byRank_eq_fast]
  exact List.mem_mergeSort

-- spec TYPE-6 93682f791f88f2e2
/-- Condition 3: the prelude declarations a declaration of these classes
competes with, in the domain order; a declaration never shares a module's
inventory with the prelude, so they compete only within a use class. -/
def preludeConflicts (pr : Modules.Params) (l3 : L3Params) (name : String) (cs : List DeclClass) :
    List (DeclClass × String) :=
  let ps := prelClasses pr l3 name
  byRank (cs.flatMap fun c => (ps.filter fun q => competes c q false).map fun q => (q, s!"prelude::{name}"))
    (·.1.domain.rank)

-- spec TYPE-6 5b096756c6e2fb38
/-- Condition 2: an arm's field binder that is not fresh: its spelling is its
paired field's, an earlier binder's of its list, or that of a competing
lexical declaration live where its arm begins. A struct destructuring's
binder is a local binding, which conditions 4 and 5 judge. -/
def cond2 (live : List (DeclClass × String)) (l : LocalDecl) : Option Rejection :=
  match l.field with
  | none => none
  | some (fld, earlier) =>
    if l.name == fld then some (type6Rej 2 l.site [l.name, fld])
    else if earlier.contains l.name then some (type6Rej 2 l.site [l.name, "an earlier binder"])
    else
      match live.find? fun x => competes x.1 l.cls false with
      | some x => some (type6Rej 2 l.site [l.name, x.2])
      | none => none

-- spec TYPE-6 f91899a4b737cd5a
-- spec TYPE-6 653db6162b475d34
/-- Condition 4 among one owner's declarations: the later of two competing
declarations in one scope, the names of one loop header being one scope;
declarations of unrelated owners never compete. -/
def redeclaredLocal (earlier : List LocalDecl) (l : LocalDecl) : Option LocalDecl :=
  earlier.find? fun x => x.name == l.name && x.scope == l.scope && competes x.cls l.cls false

-- spec TYPE-6 5418a9d9808b96ad
-- spec TYPE-6 2ba8b07deb6e5f2d
/-- Condition 5: the declarations a nested declaration shadows: a competing
declaration of an enclosing scope live where it is declared, and every
competing declaration of its module's inventory, whatever its item order.
Disjoint expired scopes may reuse a spelling, since a declaration of an
expired scope is not live there. -/
def shadowed (stmts : List StmtW) (others : List LocalDecl) (inv : List DeclView) (sameScope : Bool)
    (l : LocalDecl) : List (DeclClass × String) :=
  (others.filter fun x => x.name == l.name && (sameScope || x.scope != l.scope) && competes x.cls l.cls false &&
      x.region.covers stmts l.point && x.point != l.point).map (fun x => (x.cls, x.name)) ++
    (inv.filter (·.name == l.name)).flatMap fun d =>
      ((kindClasses d.kind).filter fun c => competes c l.cls false).map fun c => (c, d.name)

/-- The role text of a sort, for payloads. -/
def DeclSort.text : DeclSort → String
  | .topLevel => "top-level declaration"
  | .alias => "alias"
  | .prelude => "prelude declaration"
  | .typeParam => "type parameter"
  | .constParam => "const parameter"
  | .fnParam => "function parameter"
  | .member => "interface member"
  | .param => "parameter"
  | .sigParam => "signature parameter"
  | .result => "result binder"
  | .contractDef => "contract definition"
  | .localBinding => "local binding"
  | .armBinder => "arm field binder"
  | .loopBinder => "counted-loop binder"
  | .atomicBinder => "atomic-statement binder"
  | .label => "label"
  | .headerInvariant => "header invariant"
  | .localInvariant => "local invariant"
  | .field => "field"

-- spec TYPE-6 b4453b9f9f8325f6
-- spec TYPE-6 2f3a20a34c97cd47
-- spec TYPE-6 52d881413ea6fc1a
/-- The first of conditions 1 to 5 a local declaration meets, the
declarations before it in its owner given. A result binder is a result
reservation that conditions 1, 4 and 5 judge. -/
def localCondition (pr : Modules.Params) (l3 : L3Params) (stmts : List StmtW) (inv : List DeclView)
    (all : List LocalDecl) (k : Nat) (l : LocalDecl) : Option Rejection :=
  let earlier := all.take k
  let others := all.eraseIdx k
  let live := shadowed stmts others inv false l
  match cond1 l3 l.sort l.name l.sort.text l.site with
  | some r => some r
  | none =>
    match cond2 (shadowed stmts others inv true l) l with
    | some r => some r
    | none =>
      if l.sort == .result then
        match redeclaredLocal earlier l with
        | some x => some (type6Rej 4 l.site ([l.name] ++ conflictText x.cls x.name))
        | none =>
          match live with
          | (c, o) :: _ => some (type6Rej 5 l.site ([l.name] ++ conflictText c o))
          | [] => none
      else
        match preludeConflicts pr l3 l.name [l.cls] with
        | (c, o) :: _ => some (type6Rej 3 l.site ([l.name] ++ conflictText c o))
        | [] =>
          match redeclaredLocal earlier l with
          | some x => some (type6Rej 4 l.site ([l.name] ++ conflictText x.cls x.name))
          | none =>
            match live with
            | (c, o) :: _ => some (type6Rej 5 l.site ([l.name] ++ conflictText c o))
            | [] => none

-- spec TYPE-6 2f3a20a34c97cd47
-- spec TYPE-6 f91899a4b737cd5a
/-- Conditions 1 and 4 on a struct's fields, a variant's payload fields and
an enum's variants, within their owner; a field enters no lookup
inventory. -/
def ownerConditions (l3 : L3Params) (d : DeclView) : List Rejection :=
  let groups : List (List FieldView) :=
    (d.fields.filter (!·.payload)) :: d.variants.map fun v => d.fields.filter (·.variant == some v)
  let fieldRej := groups.flatMap fun fs => (indexed fs).filterMap fun (k, x) =>
    match cond1 l3 .field x.name "field" x.site with
    | some r => some r
    | none =>
      if (fs.take k).any (·.name == x.name) then some (type6Rej 4 x.site [x.name, "field", x.name]) else none
  let variantRej := (indexed d.variants).filterMap fun (k, v) =>
    if (d.variants.take k).contains v then some (type6Rej 4 d.site [v, "variant", v]) else none
  fieldRej ++ variantRej

-- spec TYPE-6 b4453b9f9f8325f6
-- spec TYPE-6 f91899a4b737cd5a
-- spec TYPE-6 93682f791f88f2e2
-- spec TYPE-6 38bc13a70a501b1c
/-- The first of conditions 1, 3 and 4 a top-level declaration meets, the
inventory declarations before it given: two declarations of one spelling
and one domain in one module's inventory compete whatever their class.
Aliases are not judged here: MOD-4 states their collisions (part L13), as
REL-5 states the distinct invariant names of one type (part L7). -/
def topCondition (pr : Modules.Params) (l3 : L3Params) (earlier : List DeclView) (d : DeclView) :
    Option Rejection :=
  let cs := kindClasses d.kind
  match cond1 l3 .topLevel d.name "top-level declaration" d.site with
  | some r => some r
  | none =>
    match preludeConflicts pr l3 d.name cs with
    | (c, o) :: _ => some (type6Rej 3 d.site ([d.name] ++ conflictText c o))
    | [] =>
      match earlier.find? (fun x => x.name == d.name &&
          (kindClasses x.kind).any fun c => cs.any fun c' => competes c c' true) with
      | some x => some (type6Rej 4 d.site ([d.name] ++ conflictText ((kindClasses x.kind).headD .function) x.name))
      | none => none

/-- Local conditions belong to the record containing the binders. A
function signature and its definition have different lists of locals. -/
def recordLocalFaults (pr : Modules.Params) (l3 : L3Params) (decls : List DeclView)
    (d : DeclView) : List Rejection :=
  let ls := localsOf d
  ownerConditions l3 d ++ (indexed ls).filterMap fun (k, l) => localCondition pr l3 d.stmts decls ls k l

-- spec TYPE-6 22c69af72deda699
/-- TYPE-6's inventory stage over a module: each declaration event's first
condition among 1 to 5, top-level declarations in inventory order, then
each declaration's owner-local declarations. -/
def type6Inventory (pr : Modules.Params) (l3 : L3Params) (p : Program) (m : ModId) : List Rejection :=
  let inv := Modules.inventory p m
  let decls := inv.map (·.2)
  let tops := (indexed decls).filterMap fun (k, d) => topCondition pr l3 (decls.take k) d
  let owned := (moduleDecls p m).flatMap fun x => recordLocalFaults pr l3 decls x.2
  tops ++ owned

/-! ## Roles and events -/

/-- The classes of a role: a declaration, a result reservation, a lexical use
or a deferred use, in the order that breaks a tie of coordinates. -/
inductive RoleClass where
  | declaration
  | reservation
  | lexicalUse
  | deferredUse
  deriving DecidableEq, Repr, Inhabited

-- spec TYPE-6 d5afdb16cdfe0e2a
-- spec TYPE-6 5653b572a3fab758
-- spec TYPE-6 7b3c24f3461f19d6
-- spec TYPE-6 4a5ad9e79d425a16
-- spec TYPE-6 68a63df74c719844
-- spec TYPE-6 a57044f45e4bd3d0
/-- A role: the occurrence of a name in one grammar position, one event. It
has one owner, the lowest production node whose selected right side
directly contains its carrier; one class; its role ordinal, its place among
its owner's roles ordered by their carriers' coordinates and, at one
coordinate, by class; and its subtoken ordinal, zero for a complete carrier
and from one for the suffix that names T in a generic numeric literal,
whose coordinate is the suffix's bytes. Its key is DIAG-4's event key,
read from these; part L2's derivation gives the owner and the coordinate,
which the view carries as the site of what a role is written in. -/
structure RoleEvent where
  owner : Site
  cls : RoleClass
  ordinal : Nat
  subtoken : Nat := 0
  coordinate : Site
  deriving Repr, Inhabited

/-! ## Lookup -/

/-- A use of a name: the written path, the domain its role selects, the
classes it admits in order, its role, the rule whose text states its
lookup as that rule's own condition, with the condition and stage (TYPE-6
itself for the roles whose lookup no other rule states), where it is
written, and its site. -/
structure NameUse where
  path : Modules.Path
  domain : NameDomain
  admits : List DeclClass
  role : String
  rule : String := "TYPE-6"
  cond : Nat := 0
  point : Point
  site : Site
  deriving Repr, Inhabited

/-- What a lookup finds: a declaration of the function's scopes, or a
module-level target. -/
inductive Found where
  | local (l : LocalDecl)
  | target (t : Target) (c : DeclClass)
  deriving Inhabited

def Found.cls : Found → DeclClass
  | .local l => l.cls
  | .target _ c => c

/-- A module-level target's identity and class, which tell two candidates
apart. -/
def Found.key : Found → String
  | .local l => s!"local {l.name} {l.cls.text} {l.sort.text} {l.point}"
  | .target t c => s!"{t.text} {c.text}"

/-- Why a lookup fails, by the condition of TYPE-6 that describes it. -/
inductive Miss where
  /-- Condition 6: admissible candidates, none visible. -/
  | invisible (origins : List String)
  /-- Condition 7: labels of its spelling, none on an enclosing loop. -/
  | notEnclosing (origins : List String)
  /-- Condition 8: no visible admissible candidate, with the classes of the
  visible candidates of its spelling. -/
  | absent (available : List DeclClass)
  /-- A qualified path that names nothing, which MOD-5 judges (part L13). -/
  | qualified
  deriving Repr, Inhabited

/-- What a declaration's lookups read: the program, the module and record
it is in, the declaration and its locals. -/
structure NameScope where
  pr : Modules.Params
  l3 : L3Params
  p : Program
  m : ModId
  f : FileId
  d : DeclView
  locals : List LocalDecl

def NameScope.of (pr : Modules.Params) (l3 : L3Params) (p : Program) (m : ModId) (f : FileId) (d : DeclView) :
    NameScope :=
  { pr, l3, p, m, f, d, locals := localsOf d }

/-- The L13 domains a name domain reads at module level. -/
def NameDomain.moduleDomains : NameDomain → List Domain
  | .lexical => [.callable, .value]
  | .nominal | .constructor => [.typeName]
  | _ => []

/-- A qualified lexical use selects only the callable or value class its
role admits. Types and constructors use the same module domain. -/
def NameDomain.qualifiedDomains (dom : NameDomain) (admits : List DeclClass) : List Domain :=
  dom.moduleDomains.filter fun
    | .typeName => true
    | .callable => admits.any fun c => c.useClass == .callable
    | .value => admits.any fun c => c.useClass == .value

/-- The class error can cite only targets accessible at this occurrence. -/
def qualifiedMiss (sc : NameScope) (u : NameUse) : Miss :=
  if u.path.root == .std && sc.m.pkg == sc.p.stdRoot then .qualified else
  let accessible := (u.domain.qualifiedDomains u.admits).filterMap fun md =>
    if (Modules.mod5Path sc.p sc.m sc.f md u.path default).isSome then none
    else Modules.resolvePath sc.pr sc.p sc.m sc.f md u.path
  if accessible.isEmpty then .qualified else
    let cs := (accessible.flatMap (targetClasses sc.pr sc.l3)).filter (·.domain == u.domain)
    .absent (cs.mergeSort fun a b => decide (a.rank ≤ b.rank))

-- spec TYPE-6 15d0e04d52391c1f
/-- The module-level candidates of a name written alone in a domain: what
part L13's `resolveName` finds in each of the domain's L13 domains, with
its classes in that domain, and the prelude's constructors and built-in
bounds of that spelling. -/
def moduleCandidates (sc : NameScope) (dom : NameDomain) (name : String) : List Found :=
  let ts := (dom.moduleDomains.filterMap fun md => Modules.resolveName sc.pr sc.p sc.m sc.f md name).flatMap
    fun t => ((targetClasses sc.pr sc.l3 t).filter (·.domain == dom)).map fun c => Found.target t c
  -- Only constructors and built-in bounds have an independent prelude
  -- source. In particular, a nominal must follow the record's resolution.
  let extras := match dom with
    | .constructor | .builtinBound =>
      (sc.l3.prelExtra.filter fun x =>
        x.1 == name && x.2.domain == dom && x.2.hasVariantOwner x.1).map fun x =>
        Found.target (.prelude x.1 .typeName) x.2
    | _ => []
  (ts ++ extras).foldl (fun (acc : List Found) (x : Found) => if acc.any (·.key == x.key) then acc else acc ++ [x])
    []

/-- The candidates of a use of a name written alone: the locals of its
spelling in its domain visible at its point, and the module's, the
compilation root's and the prelude's declarations of that spelling in that
domain, each of a class the use admits. -/
def NameScope.candidates (sc : NameScope) (u : NameUse) : List Found :=
  match u.path.single? with
  | none => []
  | some name =>
    let visible := sc.locals.filter fun l =>
      l.name == name && l.cls.domain == u.domain && l.region.covers sc.d.stmts u.point
    (visible.map Found.local ++ moduleCandidates sc u.domain name).filter (u.admits.contains ·.cls)

-- spec TYPE-6 5e29061b1586fb44
-- spec TYPE-6 15d0e04d52391c1f
-- spec TYPE-6 c0351a0e97dd8dcc
-- spec TYPE-6 6c2eb3f707cd45e7
-- spec TYPE-6 8654837f45a90d55
/-- The one lookup. A name written alone: its candidates are the
declarations of its spelling in its domain among its declaration's locals,
every scope included, and at module level; it succeeds with exactly one
visible candidate of an admitted class. A label's candidates are the
labels of its function, and it succeeds with the one on the nearest
enclosing loop, past inner loops. A qualified path is part L13's
`resolvePath`. Only an accessible spelling can give a class error.
The lookup fixes only the
declaration the use names; the type and bound of what it names are judged
later. -/
def lookup (sc : NameScope) (u : NameUse) : Except Miss Found :=
  match u.path.single? with
  | none =>
    let targets := u.domain.moduleDomains.filterMap fun md => Modules.resolvePath sc.pr sc.p sc.m sc.f md u.path
    let ts := targets.flatMap
      fun t => ((targetClasses sc.pr sc.l3 t).filter u.admits.contains).map fun c => Found.target t c
    match ts with
    | [x] => .ok x
    | _ => .error (qualifiedMiss sc u)
  | some name =>
    let mine := sc.locals.filter fun l => l.name == name && l.cls.domain == u.domain
    let visible := mine.filter fun l => l.region.covers sc.d.stmts u.point
    if u.domain == .label then
      -- the nearest enclosing loop that carries the label: the last visible one
      match visible.getLast? with
      | some l => .ok (.local l)
      | none =>
        if mine.isEmpty then .error (.absent []) else .error (.notEnclosing (mine.map (·.name)))
    else
      let cands := (visible.map Found.local ++ moduleCandidates sc u.domain name)
      match sc.candidates u with
      | [x] => .ok x
      | _ =>
        let hidden := mine.filter fun l => u.admits.contains l.cls && !l.region.covers sc.d.stmts u.point
        if !hidden.isEmpty then .error (.invisible (hidden.map (·.sort.text)))
        else .error (.absent ((cands.map (·.cls)).mergeSort fun a b => decide (a.rank ≤ b.rank)))

-- spec TYPE-6 8f9cdbcda3a58adb
-- spec TYPE-6 6e0098b3549d0848
-- spec TYPE-6 da27538c2f0afa5a
-- spec TYPE-6 cdaff2b132ef82d2
/-- A failed lookup's rejection: the rule whose text states the role's
lookup as its own condition, at that condition, or for every other role
TYPE-6's condition 6, 7 or 8. L13 reports missing or inaccessible paths. -/
def missRejection (u : NameUse) (miss : Miss) : Option Rejection :=
  let spelling := u.path.text
  let classes := u.admits.map (·.text)
  let payload := match miss with
    | .invisible os => [spelling, u.role] ++ classes ++ os
    | .notEnclosing os => [spelling, u.role] ++ os
    | .absent av => [spelling, u.role] ++ classes ++ av.map (·.text)
    | .qualified => []
  let k := match miss with
    | .invisible _ => 6
    | .notEnclosing _ => 7
    | .absent _ => 8
    | .qualified => 0
  if k == 0 then none
  else if u.rule == "TYPE-6" then some (type6Rej k u.site payload)
  else some { rule := u.rule, site := u.site, payload := s!"condition {u.cond}" :: payload }

-- spec TYPE-6 b4bab6244b983d35
-- spec TYPE-6 33ec2ef17241f776
/-- A deferred use: a name that resolves once its owner's type is known,
judged by the rule that states its owner's member and by no domain's
lookup: an arm's or a route's variant name, a binding entry's member name,
a qualified callee's member name, a field label of a construction, an arm
or a destructuring, a field suffix's name, a payload suffix's variant and
field names, and a variant atom's variant name. No construction and no
match consults an expected type. -/
inductive Deferred where
  | armVariant (name : String)
  | entryMember (name : String)
  | calleeMember (name : String)
  | fieldLabel (name : String)
  | fieldSuffix (name : String)
  | payloadSuffix (variant field : String)
  deriving Repr, Inhabited

-- spec TYPE-6 062f021334b206ec
/-- A variant name of an admitted variant arm resolves among its enum's
variants: a source variant among its enum's declared variants. -/
def variantOf (d : DeclView) (name : String) : Option String :=
  d.variants.find? (· == name)

-- spec TYPE-6 3cc51980e08a4301
-- spec TYPE-6 be706cf5fea26384
/-- The loop a break or a continue at statement `j` resolves to: an
unlabeled one the nearest enclosing loop, ordinary or counted, by the
loop's statement index, which is its structural identity; a labeled one by
its label's lookup. `none` is condition 9's construct outside every loop. -/
def enclosingStmtLoop (stmts : List StmtW) (j : Nat) : Option Nat :=
  let sc := (stmts[j]?.map (·.scope)).getD []
  ((indexed stmts).filter fun (i, s) =>
    match s.kind with
    | .loop _ inner | .forLoop _ _ _ _ inner => decide (i < j) && (s.scope ++ [inner]).isPrefixOf sc
    | _ => false).getLast?.map (·.1)

end Kernel
