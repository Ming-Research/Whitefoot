module

public import Whitefoot.BindingJudgment
public import Whitefoot.ObligationProblem.Derives
public import Whitefoot.ReadProgram.StateInputs

/-!
# The bindings of a program (FN-2, FN-3, FN-4, REL-6)

A function is bound to a formal at three kinds of place: an entry of a binding
declaration, whether or not anything uses the binding; a function argument of a
call; and a function argument inside a written type or inside another function
argument. `bindingsWritten` lists them all, each once for each concrete instance of the
function that writes it. A generic function without such an instance binds
nothing here (#2449).

A function argument that a group gives stands for an entry of a binding
declaration, or for the formals of an introduction that is passed on, and the
entry is listed where it is written. So only the arguments written `fn` are
listed at an application.

The formal is read as FN-4 reads it: a function parameter's signature at the
arguments of the application, and a member's at those of the interface. Its
contract is the one written there, whose names the grammar derives again as
every declaration's are. A formal of the caller that is passed on is an actual
by its own contract, whatever is bound to it.
-/

@[expose] public section


namespace Kernel.ReadProgram

open Modules (DeclRef Inst Site DeclView TyW)
open ReadRecords (child? nodeSpan)

/-! ## Closed arguments -/

/-- The arguments of an application, each kind in its order. -/
structure ClosedArgs where
  types : List Ty := []
  consts : List CArg := []
  fns : List FnTy := []

/-- Resolved arguments at the instance that writes them. -/
def ClosedArgs.reading (e : ClosedArgs) (xs : List XArg) : ClosedArgs where
  types := (XArg.types xs).map (·.subst e.types e.consts e.fns)
  consts := (XArg.consts xs).map (·.subst e.consts)
  fns := (XArg.fns xs).map (·.subst e.types e.consts e.fns)

/-- The instance of a declaration at some arguments. -/
def ClosedArgs.instAt (a : ClosedArgs) (r : DeclRef) : Option Inst :=
  (instsOf a.fns).map fun fs => ⟨r, a.types.map (Ty.toTyRef 0) ++ a.consts.map (CArg.toTyRef 0), fs⟩

/-! ## Formals -/

/-- A formal at closed arguments: the declaration that writes its signature,
at which instance, and the signature. `ordinal` tells the signatures of one
declaration apart. -/
structure FormalAt where
  scope : NameScope
  owner : Inst
  ordinal : Nat
  member : String
  sig : Modules.FnSigW
  site : Site
  args : ClosedArgs

/-- No instance of a function and no written name holds a space. -/
def FormalAt.name (x : FormalAt) : String := s!"{ReadRecords.instanceName x.owner} formal {x.ordinal}"

/-- The members of an interface at the arguments of an application. -/
def interfaceFormals (sc : NameScope) (r : DeclRef) (a : ClosedArgs) : Option (List FormalAt) :=
  (a.instAt r).map fun owner => (Modules.indexed sc.d.members).map fun (j, m) =>
    { scope := sc, owner, ordinal := j, member := m.name, sig := m.sig, site := m.site, args := a }

/-- The formals of a declaration at its arguments, in the order in which the
function arguments stand for them [FN-3]. -/
def formalsOf (sc : NameScope) (r : DeclRef) (a : ClosedArgs) : Option (List FormalAt) :=
  let own (k : Nat) (g : Modules.Generic) : Option (List FormalAt) :=
    if g.kind == "fn" then do
      let owner ← a.instAt r
      let sig ← g.fnSig
      return [{ scope := sc, owner, ordinal := k, member := g.name, sig, site := g.site.getD sc.d.site, args := a }]
    else if g.kind == "interface" then do
      let (ir, isc) ← groupScope sc g
      interfaceFormals isc ir
        { types := (g.binders.filter Modules.isTypeId).map fun x =>
            (Ty.param (typeParamIndex sc.d x)).subst a.types a.consts a.fns
          consts := (g.binders.filter (!Modules.isTypeId ·)).map fun x =>
            (CArg.param (constParamIndex sc.d x)).subst a.consts }
    else some []
  ((Modules.indexed sc.d.header.generics).mapM fun (k, g) => own k g).map List.flatten

/-- The signature's node in its declaration. -/
def FormalAt.node (b : Parts) (x : FormalAt) : Option Tree := do
  let d ← declarationNode b.trees x.scope.f x.scope.d
  let n ← d.subtrees.find? fun n => (n.prod == "gparam" || n.prod == "fn_sig") && nodeSpan x.scope.f n == x.site
  if n.prod == "fn_sig" then some n else child? n "fn_sig"

/-- The signature with the names of the source, as `pieceOf` writes a
function: the grammar derives it as a declaration without a body, which a `;`
ends. -/
def FormalAt.piece (b : Parts) (x : FormalAt) : Piece :=
  match x.node b with
  | some n =>
    let e : Setting :=
      { scope := x.scope, name := b.name, inst := some (x.owner, x.args.types, x.args.consts, x.args.fns) }
    let last := (n.tokens.getLast?.map (·.stop)).getD 0
    { inst := some x.owner, name := x.name, site := x.site, production := "fn_decl"
      out := named e n .ident (.lower, x.name) ++
        { toks := [{ shape := .punct, text := ";", start := last, stop := last + 1 }] } }
  | none => { name := x.name, site := x.site, production := "",
              out := { unread := [{ site := x.site, form := .unbuiltDeclaration }] } }

/-- What a caller reads of a formal. No source has its body. -/
def FormalAt.callable (b : Parts) (src : SourceProgram) (x : FormalAt) : Callable :=
  let typed (p : Modules.Param) := (p.name, (paramMT x.scope p).subst x.args.types x.args.consts x.args.fns)
  let params := x.sig.params.map typed
  let results := x.sig.results.map typed
  let row := (writtenEntries x.sig.row).map (readEntry b.inv params)
  let u := x.piece b
  let tree := u.tree (spreadOf src [u]) 0
  let unread := (if (params ++ results).any fun x => x.2 matches .unread _ then [.unreadType] else []) ++
    (if row.any (·.isNone) then [.unreadRow] else []) ++ if tree.isNone then [.unbuiltDeclaration] else []
  { inst := x.owner, name := x.name, site := x.site, bodied := false, params, results, waits := x.sig.waits
    row := row.filterMap id, tree, unread := u.out.unread ++ unread.map fun form => { site := x.site, form } }

/-- The const parameters of a formal's declaration, each with its actual, as
its contract names them. -/
def FormalAt.constants (x : FormalAt) : List ConstEntry :=
  ((constBinders x.scope.d.header.generics).zip x.args.consts).filterMap fun
    | (y, .lit n) => (constParamTy x.scope y).bind fun
        | .int w s => some ⟨.parameter x.owner y, .int w s, .int w s n⟩
        | _ => none
    | _ => none

/-! ## Actuals -/

/-- What is bound to a formal: a formal of the function that writes the
argument, a function of the program or a function of the prelude. -/
inductive ActualAt where
  | formal (x : FormalAt)
  | declared (c : Callable)
  | supplied (a : Prelude.Application) (s : Prelude.Specialization)

def ActualAt.name : ActualAt → String
  | .formal x => x.name
  | .declared c => c.name
  | .supplied a _ => a.id

/-- A function of the program at an instance, which nothing may call. -/
def callableOf (b : Built) (src : SourceProgram) (i : Inst) : Option Callable :=
  (b.callables.find? (·.inst == i)).orElse fun _ =>
    (declarationOf b.parts.raw i.fn).bind fun (m, f, d) =>
      let u := pieceOf b.parts i m f d
      callableAt b.parts i m f d (Modules.definitionOf b.parts.raw i.fn).isSome (u.tree (spreadOf src [u]) 0)

/-- An actual at the instance `e` of the function that writes it, whose own
formals are `own`. -/
def actualAt (b : Built) (src : SourceProgram) (e : ClosedArgs) (own : List FormalAt) : XArg → Option ActualAt
  | .formal k => own[k]?.map .formal
  | .entry (.prel n) args _ => do
    let a := e.reading args
    let id := b.parts.name (← a.instAt (.prel n))
    let s ← Prelude.specializationOf n a.types a.consts b.inv
    return .supplied { id, name := n, types := a.types, consts := a.consts } { s with fn := { s.fn with name := id } }
  | .entry r args _ => ((e.reading args).instAt r).bind fun i => (callableOf b src i).map .declared
  | _ => none

/-! ## Where functions are bound -/

/-- A binding at the place that writes it. One whose formal or actual does not
read has neither. -/
structure BoundAt where
  site : Site
  pair : Option (FormalAt × ActualAt)

/-- The declaration that writes arguments, at an instance of it with its own
formals. -/
structure BindingWriter where
  scope : NameScope
  args : ClosedArgs := {}
  own : List FormalAt := []

/-- The arguments written `fn` in an argument list that `sc` receives, each
beside the formal it stands for. -/
def BindingWriter.bound (w : BindingWriter) (b : Built) (src : SourceProgram) (sc : NameScope) (r : DeclRef)
    (pt : Point) (written : List (TyW × Site)) : List BoundAt :=
  let raw := written.filter fun x => x.1.head? matches some (.fnArg ..)
  if raw.isEmpty then [] else
    let read : Option (List BoundAt) := do
      let xs ← written.mapM fun (t, site) =>
        ((resolveFns w.scope pt site [t]).run' []).map (·.map fun (x : XArg) => (x, t, site))
      let formals ← formalsOf sc r (w.args.reading (xs.flatten.map (·.1)))
      let functions := xs.flatten.filter (·.1.kindOf == .fn)
      guard (formals.length == functions.length)
      return (formals.zip functions).filterMap fun (f, x, t, site) =>
        if t.head? matches some (.fnArg ..) then
          some { site, pair := (actualAt b src w.args w.own x).map (f, ·) }
        else none
    read.getD (raw.map fun x => { site := x.2, pair := none })

/-- The nominal types a written type holds that take arguments, each with the
number of function arguments written before it. -/
def appliedTypes : Nat → TyW → List (Nat × Modules.Path × Nat × TyW)
  | _, [] => []
  | k, .fnArg .. :: rest => appliedTypes (k + 1) rest
  | k, .name q (n + 1) :: rest => (k, q, n + 1, rest) :: appliedTypes k rest
  | k, _ :: rest => appliedTypes k rest

/-- The bindings a declaration writes at an instance: at the arguments of its
calls, of the functions it passes and of the types it writes. -/
def BindingWriter.all (w : BindingWriter) (b : Built) (src : SourceProgram) : List BoundAt :=
  let sc := w.scope
  let d := sc.d
  let calls := d.writtenCalls.flatMap fun (i, c) =>
    match lookup sc { path := c.callee, domain := .lexical, admits := [.function], role := "callee name",
                      point := some i, site := c.site } with
    | .ok (.target (.decl r cd) _) =>
      match scopeOf sc r cd with
      | some csc => w.bound b src csc r (some i) (callArgumentSites d i c)
      | none => []
    | _ => []
  let functions := (Modules.indexed (L3.rawTokens d)).flatMap fun (ordinal, pt, site, q, k, a, rest) =>
    match fnArgumentItems k a rest with
    | some (qualifier, items, _) =>
      match fnArgTarget sc q pt site qualifier with
      | .ok (.source r cd) =>
        match scopeOf sc r cd with
        | some csc => w.bound b src csc r pt (locatedArguments d site none 0 (ordinal + 1 + rawCount qualifier.flatten) items)
        | none => []
      | _ => []
    | none => []
  let types := ((L3.rawItems d).foldl (init := (0, [])) fun (k, out) (pt, t, site) =>
    (k + rawCount t, out ++ (appliedTypes k t).flatMap fun (first, q, n, rest) =>
      match takeItems (rest.length + 1) n rest, lookup sc (typeNameUse q pt site) with
      | some (items, _), .ok (.target (.decl r td) _) =>
        match scopeOf sc r td with
        | some tsc => w.bound b src tsc r pt (locatedArguments d site none 0 first items)
        | none => []
      | _, _ => [])).2
  calls ++ functions ++ types

/-- The entries of a binding declaration, each beside its member's formal. -/
def entriesBound (b : Built) (src : SourceProgram) (sc : NameScope) : List BoundAt :=
  let read : Option (List FormalAt) := do
    let (q, args) ← sc.d.bindsTo
    let .ok (.target (.decl r i) _) := lookup sc (bindUse q sc.d.site) | none
    let isc ← scopeOf sc r i
    let app ← (expandArgs sc none sc.d.site args).1
    interfaceFormals isc r (({} : ClosedArgs).reading app)
  sc.d.entries.map fun e =>
    { site := e.site
      pair := do
        let f ← (← read).find? (·.member == e.member)
        let [x] ← (resolveFns sc none e.site [entryItem e]).run' [] | none
        return (f, ← actualAt b src {} [] x) }

/-- The declarations that write arguments: each function with a body at each
instance of it, and each other declaration without parameters. -/
def writersOf (b : Built) : List BindingWriter :=
  let scope := NameScope.of b.parts.given.modules b.parts.given.types b.parts.raw
  let functions := b.parts.instances.filterMap fun i => do
    let (m, f, d) ← Modules.definitionOf b.parts.raw i.fn
    let (types, consts) ← instanceArgs b.parts.inv (typeBinders d.header.generics).length i.tys
    let args : ClosedArgs := { types, consts, fns := ← instanceFns b.parts.inv i.fns }
    return { scope := scope m f d, args, own := (formalsOf (scope m f d) i.fn args).getD [] }
  let others := match Modules.boundUnit b.parts.raw with
    | .ok u => u.modules.flatMap fun m => (moduleDecls b.parts.raw m).filterMap fun (f, d) =>
        if d.kind == .func || d.generic then none else some { scope := scope m f d }
    | _ => []
  functions ++ others

def bindingsWritten (b : Built) (src : SourceProgram) : List BoundAt :=
  (writersOf b).flatMap fun w => entriesBound b src w.scope ++ w.all b src

/-! ## What the judgment reads -/

/-- The program with the names that only its bindings use: each formal, and
each function that is bound and that no body calls. -/
structure NamedBindings where
  built : Built
  outer : Outer
  bound : List BoundAt

def namedOf (b : Built) (o : Outer) (src : SourceProgram) : NamedBindings :=
  let bound := bindingsWritten b src
  let pairs := bound.filterMap (·.pair)
  let formals := pairs.flatMap fun (f, a) => f :: match a with
    | .formal x => [x]
    | _ => []
  let functions := pairs.filterMap fun
    | (_, .declared c) => some c
    | _ => none
  let apps := pairs.filterMap fun
    | (_, .supplied a s) => some (a, s)
    | _ => none
  let more := ((formals.map (·.callable b.parts src)) ++ functions).foldr (init := []) fun c cs =>
    if b.callables.any (·.name == c.name) || cs.any (·.name == c.name) then cs else c :: cs
  { bound
    built := { b with callables := b.callables ++ more
                      constants := b.constants ++ formals.flatMap FormalAt.constants ++
                        functions.flatMap fun c => parameterConstants b.parts c.inst }
    outer := { o with apps := o.apps ++ apps.filter fun a => !o.apps.any (·.1.id == a.1.id) } }

/-- A formal is no function whose definition the build supplies, though the
source has no body of it: each actual owes its type invariants [REL-3]. -/
def owing {σ : StateSetting} (d : DeclaredFn σ) : DeclaredFn σ := { d with ctx := { d.ctx with supplied := false } }

/-- A binding as REL-6 judges it, in a setting with the names of both sides. -/
def BoundAt.actual (n : NamedBindings) (σ : StateSetting) (toTy : MT → Option σ.Ty) (site : String) (x : BoundAt) :
    Option (BoundActual σ) := do
  let (f, a) ← x.pair
  let whole (name : String) : Option Callable :=
    (n.built.callable? name).filter fun c => (c.unread ++ c.unreadContract).isEmpty
  let c ← whole f.name
  let sig ← signatureOf n.built n.outer σ toTy c
  let given := owing (← declaredOf n.built n.outer σ toTy c)
  let declared ← match a with
    | .formal y => (whole y.name).bind fun c => (declaredOf n.built n.outer σ toTy c).map owing
    | .declared c => (whole c.name).bind (declaredOf n.built n.outer σ toTy)
    | .supplied a s => suppliedOf σ toTy a s
  return { site, formal := { sig with ctx := given.ctx }, given, actual := a.name, declared }

/-- A place of a record as a rejection names it. -/
def siteName (s : Site) : String := "/".intercalate (s.file.1 ++ [s.file.2]) ++ ":" ++ toString s.start

/-- The bindings of a program with the setting they are judged in. -/
def bindingsOf (b : Built) (o : Outer) (prm : RowParams) (src : SourceProgram) : BindingReading :=
  let n := namedOf b o src
  let I := chapterInput n.built n.outer prm
  { setting := I.chapterSetting
    derives := ObligationProblem.derives
    bound := n.bound.map fun x =>
      (siteName x.site, x.actual n I.chapterSetting (some : MT → Option I.chapterSetting.Ty) (siteName x.site)) }

end Kernel.ReadProgram
