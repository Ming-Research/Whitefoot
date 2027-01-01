module

public import Whitefoot.Delivery
public import Whitefoot.ReadProgram.Callables

/-!
# The fields that clauses and rows select (MOD-5, MOD-14)

Chapter 6 resolves the fields that contracts, effect rows, invariants and
certificate steps select (`selectionUses`), and MOD-5 and MOD-14 judge those it
resolves. `Built.clauseAccess` finds each selection again in the tree of every
declaration of the bound unit and lists as unread one that chapter 6 has not
resolved and whose base has no type here, or whose field is not accessible. It
lists a construction in a clause whose fields are not all accessible too, since
no judgment sees that one. A program with either has no verdict.

Two tests apply. The module that writes a selection may access the field
[MOD-5]. In the row, the contract and the function-kind formals of a public
function its clients may access it too, in the declaring module as elsewhere
[MOD-14]. A declaration is read as written, its type parameters standing for
themselves, so a generic function needs no instance here.
-/

@[expose] public section


namespace Kernel.ReadProgram

open Modules (Site FileId ModId DeclView)
open ReadRecords (Unread child? children leaf? writes nodeSpan tokSpan)

/-! ## A selection's type -/

/-- What a step of a place or of an effect path selects. -/
inductive AccessStep where
  | field (variant : Option String) (name : String)
  | index
  | range
  | referent
  | other

/-- A `psuffix` or an `epsuffix`. -/
def accessStep (n : Tree) : AccessStep :=
  if (child? n "range_tail").isSome || (child? n "erange").isSome then .range
  else if writes n "[" then .index
  else match leaf? n .ident with
    | some x => .field ((leaf? n .typeid).map (·.text)) x.text
    | none => if writes n "^" then .referent else .other

/-- What a name after a `.` selects in a type that declares no such field: a
measure, a part of a window, the pages of a run or every segment's elements
[MSR-1, WIN-2, REF-4]. -/
def selectorType (inv : Inventory) (t : Ty) (x : String) : Option Ty :=
  ((l3Step inv t (.measure x)).orElse fun _ => (windowPart? x).bind fun w => l3Step inv t (.part w)).orElse fun _ =>
    if x == "pages" && hasPages inv t then (elementType inv t).map fun e => .run true (.run false e)
    else if x == "all" && hasSegments inv t then (elementType inv t).map (.run false)
    else none

/-- The type of a place one step on. -/
def stepType (inv : Inventory) : MT → AccessStep → Option MT
  | .ref k, .referent => (referentOf (.ref k)).map .owned
  | .owned t, .index => (l3Step inv t (.index "")).map .owned
  | .owned t, .range => (l3Step inv t (.range "" "")).map .owned
  | .owned t, .field v x =>
    match fieldOf inv t x v with
    | some (ft, _) => some (fieldMode inv t x v ft)
    | none => if v.isSome then none else (selectorType inv t x).map .owned
  | _, _ => none

/-- The first step that selects a field `sees` refuses, or one of a base with
no type. `sees` takes the field's type declaration, its variant and its
name. -/
def refusedStep (inv : Inventory) (sees : DeclId → Option String → String → Bool) : Option MT → List Tree → Option Tree
  | _, [] => none
  | t, n :: rest =>
    let s := accessStep n
    let next := t.bind (stepType inv · s)
    match s with
    | .field v x =>
      let declared : Option DeclId := match t with
        | some (.owned u) => (fieldOf inv u x v).map fun (_, _, owner) => owner
        | _ => none
      if next.isSome && declared.all (sees · v x) then refusedStep inv sees next rest else some n
    | _ => refusedStep inv sees next rest

/-! ## Who may access a field -/

/-- Who must be able to access what a selection names: the module that writes
it, and also its clients where `clients` holds. -/
structure Access where
  p : Modules.Program
  m : ModId
  clients : Bool

/-- Whether a field is accessible to a reader. A prelude type's is to all. -/
def Access.sees (r : Access) (owner : DeclId) (variant : Option String) (name : String) : Bool :=
  let decl := owner.toRef r.p.stdRoot
  match decl with
  | .prel _ => true
  | .decl n _ =>
    (n == r.m && !r.clients) ||
      (r.p.mayName r.m n &&
        (((r.p.declOf r.m decl).map (·.fields)).getD []).any fun f => f.name == name && f.variant == variant && f.isPublic)

/-- Whether a reader may construct a type, which names every field. Outside its
module a construction supplies no readonly field [MOD-5]. -/
def Access.constructs (r : Access) (inv : Inventory) (owner : DeclId) (variant : Option String) : Bool :=
  let fields : List Field := match inv.find? owner, variant with
    | some d, none => d.fields
    | some d, some v => ((d.variants.find? fun (x : Variant) => x.name == v).map fun (x : Variant) => x.fields).getD []
    | none, _ => []
  let own := match owner.toRef r.p.stdRoot with
    | .prel _ => true
    | .decl n _ => n == r.m
  fields.all fun f => r.sees owner variant f.name && (own || !f.readonly)

/-! ## The clauses -/

/-- The type of a constant that a clause reads: a named one or a const
parameter. -/
def constantType (cx : TCtx) (site : Site) (x : String) : Option MT :=
  match lookup cx.sc (placeBaseUse { base := x, site } none) with
  | .ok found => (foundTy cx found).map (·.mt)
  | .error _ => none

/-- The type of a definition's right-hand side where it is a place, for which
the name stands [REL-1]. -/
def definedType (cx : TCtx) (names : List (String × MT)) (n : Tree) : Option (String × MT) := do
  let x ← leaf? n .ident
  let p ← (child? n "relation").bind ReadRecords.definedPlace?
  let b ← child? p "pbase"
  let y ← leaf? b .ident
  let base ← (names.lookup y.text).orElse fun _ => constantType cx (nodeSpan cx.sc.f p) y.text
  let t ← (children b "psuffix" ++ children p "psuffix").foldlM (fun t s => stepType cx.inv t (accessStep s)) base
  return (x.text, t)

/-- The refused selections of a clause, `names` being the bindings it may
read and `results` the types a route without a binder chooses from. -/
def clauseFaults (r : Access) (cx : TCtx) (names : List (String × MT)) (n : Tree) (results : List MT := []) : List Tree :=
  let inv := cx.inv
  let site := nodeSpan cx.sc.f
  -- a postcondition's route names a payload field for each name it binds
  let (routed, route) : List (Option (String × MT)) × List (Option Tree) := match child? n "result_route" with
    | none => ([], [])
    | some q =>
      let variant := (leaf? q .typeid).map (·.text)
      let subject : Option MT := match leaf? q .ident with
        | some x => names.lookup x.text
        | none => variant.bind fun v => routedResult inv v results
      ((children q "fieldbind").map fun b =>
        match ((ReadRecords.leaves b).filter (satisfies · .ident)).map (·.text), subject with
        | [f, x], some (.owned u) =>
          match fieldOf inv u f variant with
          | some (ft, _, owner) => (some (x, fieldMode inv u f variant ft), if r.sees owner variant f then none else some b)
          | none => (none, some b)
        | _, _ => (none, some b)).unzip
  let env := routed.filterMap id ++ names
  route.filterMap id ++ n.subtrees.filterMap fun k =>
    if k.prod == "place" then
      (child? k "pbase").bind fun b => (leaf? b .ident).bind fun x =>
        refusedStep inv r.sees ((env.lookup x.text).orElse fun _ => constantType cx (site k) x.text)
          (children b "psuffix" ++ children k "psuffix")
    else if k.prod == "call" then
      match ((ReadRecords.readCall { file := cx.sc.f } k).1).bind (calleeOf cx.sc none) with
      | some (.construct id v) => if r.constructs inv id v then none else some k
      | _ => none
    else none

/-- The refused selections of a signature's row and contract: a `fn_decl`'s or
a `fn_sig`'s. A definition's name joins the names of the clauses after it. -/
def signatureFaults (r : Access) (cx : TCtx) (n : Tree) : List Tree :=
  let sig := (ReadRecords.readSignature .formal { file := cx.sc.f } {} n).1
  let results := sig.results.map fun x => (x.name, paramMT cx.sc x)
  let names := (sig.params.map fun x => (x.name, paramMT cx.sc x)) ++ results
  let paths := (((child? n "effects").map (children · "effect")).getD []).filterMap (child? · "effect_path")
  -- a path names the storage its parameter refers to [EFF-1]
  let rows := paths.filterMap fun q => (child? q "epbase").bind fun b => (leaf? b .ident).bind fun x =>
    refusedStep cx.inv r.sees (((names.lookup x.text).bind referentOf).map .owned) (children q "epsuffix")
  let clauses := ((child? n "contract_block").map fun k => k.kids.filter (·.prod != "")).getD []
  let names := (clauses.filter (·.prod == "contract_define")).foldl (init := names) fun names k =>
    (definedType cx names k).toList ++ names
  rows ++ clauses.flatMap fun k => clauseFaults r cx names k (results.map (·.2))

/-- A struct's or an enum's own type inside its declaration. -/
def ownType (stdRoot : Modules.DirId) (m : ModId) (d : DeclView) (fns : List String) : Ty :=
  .named (.ofRef stdRoot (.decl m d.name)) ((List.range (typeBinders d.header.generics).length).map .param)
    ((List.range (constBinders d.header.generics).length).map .param) ((List.range fns.length).map .param)

/-- The bindings of a scope with the types chapter 6 gives them, one without a
type left out. `scope` holds each by its source name and its key, which names
the position that declares it. -/
def localTypes (cx : TCtx) (f : FileId) (d : DeclView) (fn : SourceFn) (scope : List (String × String)) :
    List (String × MT) :=
  let position := bindingPosition fn
  scope.filterMap fun (x, key) => do
    let pos ← position x key
    let t ← cx.locals.lookup (← ReadBodies.localKey f d fn.body pos x)
    return (x, t.mt)

/-- The refused selections of a declaration, `n` being its node. -/
def declarationFaults (b : Parts) (m : ModId) (f : FileId) (d : DeclView) (n : Tree) : List Tree :=
  let p := b.raw
  let sc := NameScope.of b.given.modules b.given.types p m f d
  let own : Access := { p, m, clients := false }
  let shown : Access := { own with clients := d.kind == .func && d.isPublic && !p.isBundleModule m }
  let head := TCtx.of sc b.inv
  let formals := ((child? n "generics").map fun g => (children g "gparam").flatMap (children · "fn_sig")).getD []
  let types := (children n "type_invariant").flatMap fun k =>
    -- `invariant small(c): …` binds `c`, and a range clause's stands alone
    let binder := ((ReadRecords.leaves k).filter (satisfies · .ident)).getLast?
    clauseFaults own head (binder.toList.map fun x => (x.text, .owned (ownType p.stdRoot m d (fnBinders sc)))) k
  let signature := if n.prod == "fn_decl" then signatureFaults shown head n else []
  let fn := Kernel.readFn n
  let clauses := (statementsOf fn).flatMap fun (pos, s) =>
    if s.stmt.prod == "invariant_stmt" then [(scopeAt fn pos, s.stmt)] else
      (s.stmt.kids.filter fun k => k.prod == "header_invariant" || k.prod == "apart_clause").map (headerScope fn pos s, ·)
  let inside := if clauses.isEmpty then [] else
    -- the locals are typed only for a body that writes a clause
    let cx := (typeDecl sc b.inv).2
    clauses.flatMap fun (scope, k) => clauseFaults own head (localTypes cx f d fn scope) k
  signature ++ formals.flatMap (signatureFaults shown head) ++ (children n "fn_sig").flatMap (signatureFaults own head) ++
    types ++ inside

/-- Whether the typing of a declaration holds the field that the step `n`
names, at its own token. [MOD-5] and [MOD-14] then judge the selection. -/
def resolvedField (b : Parts) (m : ModId) (f : FileId) (d : DeclView) (n : Tree) : Bool :=
  match leaf? n .ident, (b.typed.view f).decls.find? (·.site == d.site) with
  | some x, some e => (e.typingIn m).uses.any fun u =>
      match u.kind with
      | .field _ _ name => u.site == tokSpan f x && name == x.text
      | _ => false
  | _, _ => false

/-- The selections of clauses and rows that no judgment sees and [MOD-5] or
[MOD-14] may refuse, each at its step, over every declaration of the bound
unit. -/
def Built.clauseAccess (b : Built) : List Unread :=
  match Modules.boundUnit b.parts.raw with
  | .ok u => u.modules.flatMap fun m => (moduleDecls b.parts.raw m).flatMap fun (f, d) =>
      let faults := ((declarationNode b.parts.trees f d).map (declarationFaults b.parts m f d)).getD []
      (faults.filter fun n => !resolvedField b.parts m f d n).map fun n =>
        { site := nodeSpan f n, form := .fieldAccess }
  | _ => []

end Kernel.ReadProgram
