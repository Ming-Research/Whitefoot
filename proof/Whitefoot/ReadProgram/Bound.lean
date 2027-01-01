module

public import Whitefoot.Carried
public import Whitefoot.ReadProgram.Callables
public import Whitefoot.ReadRecords.InstanceNamesProof

/-!
# What is bound to function formals (FN-2, FN-3, FN-4)

A function is bound to a formal at three kinds of place: an entry of a binding
declaration, whether or not anything uses the binding; a function argument of a
call; and a function argument inside a written type or inside another function
argument. `bindingsWritten` lists them all, each once for each concrete
instance of the function or the type that writes it. A generic declaration
without such an instance binds nothing here (#2449).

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

/-- The characters that end a formal's name, after those of its owner's. -/
def FormalAt.ordinalChars (x : FormalAt) : List Char := ' ' :: ("formal " ++ toString x.ordinal).toList

/-- The owner's name as an instance (`ReadRecords.instanceName`), then the
ordinal. No instance and no written name has such a name. -/
def FormalAt.name (x : FormalAt) : String :=
  String.ofList ('@' :: ReadRecords.instanceChars x.owner x.ordinalChars)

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
  { inst := x.owner, name := x.name, site := x.site, bodied := false, formal := true, params, results
    waits := x.sig.waits
    repeatable := x.sig.repeatable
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
argument, an instance of a function of the program, or a function of the
prelude at its arguments. -/
inductive ActualAt where
  | formal (x : FormalAt)
  | declared (i : Inst)
  | supplied (name : String) (args : ClosedArgs)

/-- A function of the program at an instance, which nothing may call. -/
def callableOf (b : Built) (src : SourceProgram) (i : Inst) : Option Callable :=
  (declarationOf b.parts.raw i.fn).bind fun (m, f, d) =>
    let u := pieceOf b.parts i m f d
    callableAt b.parts i m f d (Modules.definitionOf b.parts.raw i.fn).isSome (u.tree (spreadOf src [u]) 0)

/-- A function of the prelude at its arguments, with the name of its instance,
as a call of it has (`applicationOf`). -/
def suppliedAt (b : Parts) (n : String) (a : ClosedArgs) : Option (Prelude.Application × Prelude.Specialization) :=
  (instsOf a.fns).bind fun fs =>
    let id := b.name ⟨.prel n, a.types.map (Ty.toTyRef 0) ++ a.consts.map (CArg.toTyRef 0), fs⟩
    (Prelude.specializationOf n a.types a.consts b.inv).map fun s =>
      ({ id, name := n, types := a.types, consts := a.consts }, { s with fn := { s.fn with name := id } })

/-- An actual at the instance `e` of the function that writes it, whose own
formals are `own`. -/
def actualAt (e : ClosedArgs) (own : List FormalAt) : XArg → Option ActualAt
  | .formal k => own[k]?.map .formal
  | .entry (.prel n) args _ => some (.supplied n (e.reading args))
  | .entry r args _ => ((e.reading args).instAt r).map .declared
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
def BindingWriter.bound (w : BindingWriter) (sc : NameScope) (r : DeclRef)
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
          some { site, pair := (actualAt w.args w.own x).map (f, ·) }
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
def BindingWriter.all (w : BindingWriter) : List BoundAt :=
  let sc := w.scope
  let d := sc.d
  let calls := d.writtenCalls.flatMap fun (i, c) =>
    match lookup sc { path := c.callee, domain := .lexical, admits := [.function], role := "callee name",
                      point := some i, site := c.site } with
    | .ok (.target (.decl r cd) _) =>
      match scopeOf sc r cd with
      | some csc => w.bound csc r (some i) (callArgumentSites d i c)
      | none => []
    | _ => []
  let functions := (Modules.indexed (L3.rawTokens d)).flatMap fun (ordinal, pt, site, q, k, a, rest) =>
    match fnArgumentItems k a rest with
    | some (qualifier, items, _) =>
      match fnArgTarget sc q pt site qualifier with
      | .ok (.source r cd) =>
        match scopeOf sc r cd with
        | some csc => w.bound csc r pt (locatedArguments d site none 0 (ordinal + 1 + rawCount qualifier.flatten) items)
        | none => []
      | _ => []
    | none => []
  let types := ((L3.rawItems d).foldl (init := (0, [])) fun (k, out) (pt, t, site) =>
    (k + rawCount t, out ++ (appliedTypes k t).flatMap fun (first, q, n, rest) =>
      match takeItems (rest.length + 1) n rest, lookup sc (typeNameUse q pt site) with
      | some (items, _), .ok (.target (.decl r td) _) =>
        match scopeOf sc r td with
        | some tsc => w.bound tsc r pt (locatedArguments d site none 0 first items)
        | none => []
      | _, _ => [])).2
  calls ++ functions ++ types

/-- The entries of a binding declaration, each beside its member's formal. -/
def entriesBound (sc : NameScope) : List BoundAt :=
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
        return (f, ← actualAt {} [] x) }

/-- A function with a body at an instance of it. -/
def functionWriter (b : Parts) (i : Inst) : Option BindingWriter := do
  let (m, f, d) ← Modules.definitionOf b.raw i.fn
  let scope := NameScope.of b.given.modules b.given.types b.raw m f d
  let (types, consts) ← instanceArgs b.inv (typeBinders d.header.generics).length i.tys
  let args : ClosedArgs := { types, consts, fns := ← instanceFns b.inv i.fns }
  return { scope, args, own := (formalsOf scope i.fn args).getD [] }

/-- The declarations that write arguments: each function with a body at each
instance of it, and each other declaration without parameters. -/
def writersOf (b : Built) : List BindingWriter :=
  let others := match Modules.boundUnit b.parts.raw with
    | .ok u => u.modules.flatMap fun m => (moduleDecls b.parts.raw m).filterMap fun (f, d) =>
        if d.kind == .func || d.generic then none
        else some { scope := .of b.parts.given.modules b.parts.given.types b.parts.raw m f d }
    | _ => []
  b.parts.instances.filterMap (functionWriter b.parts) ++ others

/-! ## Generic types at the instances a program reaches [FN-2]

A generic type writes function arguments too, in the types of its fields, and
nothing calls it. Its instances are those that the types of the program's
bodies and plain declarations lead to, by their parts and by the arguments
they write. -/

/-- The closed types a declaration names at an instance: of its parameters,
results and bindings, as it writes them, and as arguments. -/
def BindingWriter.types (w : BindingWriter) (b : Parts) : List Ty :=
  let sc := w.scope
  let d := sc.d
  let signature := (d.header.params ++ d.header.results).filterMap fun p => (paramMT sc p).referent?
  let bindings := (typeDecl sc b.inv).2.locals.filterMap (·.2.mt.referent?)
  let written := (L3.rawItems d).filterMap fun (pt, t, site) => (elabTy sc pt site t).toOption
  ((signature ++ bindings ++ written).map (·.subst w.args.types w.args.consts w.args.fns) ++ w.args.types).eraseDups

/-- The types some lead to, each once, and whether no more are left after `n`
rounds. -/
def typesReached (next : Ty → List Ty) : Nat → List Ty → List Ty → List Ty × Bool
  | _, seen, [] => (seen, true)
  | 0, seen, _ => (seen, false)
  | n + 1, seen, new =>
    let seen := seen ++ new
    typesReached next n seen ((new.flatMap next).eraseDups.filter (!seen.contains ·))

/-- The types of a type's owned parts, and its arguments. -/
def typesBelow (inv : Inventory) (t : Ty) : List Ty :=
  (stepsOf inv t).map PartStep.ty ++ match t with
    | .named _ ts _ _ => ts
    | .run _ e => [e]
    | _ => []

/-- The generic types of the bound unit that write a function argument. -/
def genericWriters (b : Parts) : List (Modules.ModId × Modules.FileId × DeclView) :=
  match Modules.boundUnit b.raw with
  | .ok u => u.modules.flatMap fun m => ((moduleDecls b.raw m).filter fun (_, d) =>
      (d.kind == .struct || d.kind == .enum) && d.generic && !(L3.rawTokens d).isEmpty).map fun (f, d) => (m, f, d)
  | _ => []

/-- Those types at each instance that some declarations reach, and whether all
of them were. The rounds are those the walk of the calls has. -/
def typeWriters (b : Parts) (ws : List BindingWriter) : List BindingWriter × Bool :=
  let decls := genericWriters b
  if decls.isEmpty then ([], true) else
    let (ts, all) := typesReached (typesBelow b.inv) b.given.fuel [] (ws.flatMap (·.types b)).eraseDups
    (ts.filterMap fun
      | .named id types consts fns => do
        let (m, f, d) ← decls.find? fun (m, _, d) => DeclId.ofRef b.raw.stdRoot (.decl m d.name) == id
        let scope := NameScope.of b.given.modules b.given.types b.raw m f d
        let args : ClosedArgs := { types, consts, fns }
        return { scope, args, own := (formalsOf scope (.decl m d.name) args).getD [] }
      | _ => none, all)

/-- Every binding of the program. Where the types of a program do not end, one
that does not read stands for the rest. -/
def bindingsWritten (b : Built) : List BoundAt :=
  let plain := writersOf b
  let (generic, all) := typeWriters b.parts plain
  ((plain ++ generic).flatMap fun w => entriesBound w.scope ++ w.all) ++
    if all then [] else [{ site := programSite b.parts.raw, pair := none }]

/-! ## Calls through a formal [FN-5]

Such a call is judged by the formal and runs the function that the instance of
its caller was given for it. The two are ends of a chain of bindings: each
binds a formal to an actual, and a formal that is passed on is the actual of
the one before. -/

/-- The formal a call in the body of a function goes through, and the function
it runs, at the instance of the caller. The two lists have one order [FN-3]. -/
def BindingWriter.through (w : BindingWriter) (pt : Nat) (c : Modules.CallW) : Option (FormalAt × FnTy) :=
  match calleeView w.scope 0 pt c with
  | some (.formal k) => (w.own[k]?).bind fun x => (w.args.fns[k]?).map (x, ·)
  | _ => none

/-- The name of an actual: that of the declaration a caller reads of it. -/
def ActualAt.name (b : Parts) : ActualAt → Option String
  | .formal x => some x.name
  | .declared i => some (b.name i)
  | .supplied n a => (suppliedAt b n a).map (·.1.id)

/-- Each formal that some bindings bind beside its actual, by their names. -/
def bindingLinks (b : Parts) (bs : List BoundAt) : List (String × String) :=
  (bs.filterMap fun x => x.pair.bind fun (f, a) => (a.name b).map (f.name, ·)).eraseDups

/-- A chain of links from one name to another. -/
inductive Chain (links : List (String × String)) : String → String → Prop
  | last {f a : String} : (f, a) ∈ links → Chain links f a
  | next {f g a : String} : (f, g) ∈ links → Chain links g a → Chain links f a

theorem Chain.mono {few many : List (String × String)} (sub : ∀ x ∈ few, x ∈ many) {f a : String}
    (h : Chain few f a) : Chain many f a := by
  induction h with
  | last link => exact .last (sub _ link)
  | next link _ ih => exact .next (sub _ link) ih

/-- The names that links lead to from some, in at most `n` rounds. Each link is
followed once. -/
def linkedFrom : Nat → List (String × String) → List String → List String
  | 0, _, _ => []
  | n + 1, links, xs =>
    let now := links.filter fun l => xs.contains l.1
    if now.isEmpty then [] else
      now.map (·.2) ++ linkedFrom n (links.filter fun l => !xs.contains l.1) (now.map (·.2))

theorem linkedFrom_chain : ∀ {n : Nat} {links : List (String × String)} {xs : List String} {a : String},
    a ∈ linkedFrom n links xs → ∃ x ∈ xs, Chain links x a
  | 0, _, _, _, h => by cases h
  | n + 1, links, xs, a, h => by
    unfold linkedFrom at h
    dsimp only at h
    split at h
    · cases h
    · rcases List.mem_append.1 h with one | more
      · obtain ⟨⟨x, y⟩, mem, rfl⟩ := List.mem_map.1 one
        obtain ⟨link, start⟩ := List.mem_filter.1 mem
        exact ⟨x, List.contains_iff_mem.1 start, .last link⟩
      · obtain ⟨y, from_, rest⟩ := linkedFrom_chain more
        obtain ⟨⟨x, z⟩, mem, rfl⟩ := List.mem_map.1 from_
        obtain ⟨link, start⟩ := List.mem_filter.1 mem
        exact ⟨x, List.contains_iff_mem.1 start, .next link (rest.mono fun _ h => (List.mem_filter.1 h).1)⟩

/-- Whether links lead from one name to another. -/
def leadsTo (links : List (String × String)) (f a : String) : Bool :=
  (linkedFrom links.length links [f]).contains a

theorem leadsTo_chain {links : List (String × String)} {f a : String} (h : leadsTo links f a = true) :
    Chain links f a := by
  obtain ⟨x, mem, chain⟩ := linkedFrom_chain (List.contains_iff_mem.1 h)
  exact List.mem_singleton.1 mem ▸ chain

/-- A link is a listed binding. -/
theorem bindingLinks_mem {b : Parts} {bs : List BoundAt} {f a : String} (h : (f, a) ∈ bindingLinks b bs) :
    ∃ x ∈ bs, ∃ formal actual, x.pair = some (formal, actual) ∧ formal.name = f ∧ actual.name b = some a := by
  obtain ⟨x, mem, got⟩ := List.mem_filterMap.1 (List.mem_eraseDups.1 h)
  obtain ⟨⟨formal, actual⟩, pair, got⟩ := Option.bind_eq_some_iff.1 got
  obtain ⟨name, named, eq⟩ := Option.map_eq_some_iff.1 got
  cases eq
  exact ⟨x, mem, formal, actual, pair, rfl, named⟩

/-! ## The program with what its bindings name -/

/-- The elements with the keys of a list, one of each. -/
def oneOfEach {A : Type} (key : A → String) (xs : List A) : List A :=
  xs.foldr (init := []) fun a as => if as.any (key · == key a) then as else a :: as

theorem oneOfEach_mem {A : Type} {key : A → String} {xs : List A} {a : A} (mem : a ∈ oneOfEach key xs) : a ∈ xs := by
  induction xs with
  | nil => exact mem
  | cons x xs ih =>
    unfold oneOfEach at mem
    rw [List.foldr_cons] at mem
    split at mem
    · exact List.mem_cons_of_mem _ (ih mem)
    · exact List.mem_cons.mpr ((List.mem_cons.mp mem).imp_right ih)

/-- The formals of some bindings: each that an actual is bound to, and each
that is passed on as an actual. -/
def formalsBound (bs : List BoundAt) : List FormalAt :=
  bs.flatMap fun x =>
    match x.pair with
    | some (f, .formal y) => [f, y]
    | some (f, _) => [f]
    | none => []

/-- The instances of the program's functions that some bindings bind. -/
def functionsBound (bs : List BoundAt) : List Inst :=
  bs.filterMap fun x =>
    match x.pair with
    | some (_, .declared i) => some i
    | _ => none

/-- The functions of the prelude that some bindings bind. -/
def suppliedBound (bs : List BoundAt) : List (String × ClosedArgs) :=
  bs.filterMap fun x =>
    match x.pair with
    | some (_, .supplied n a) => some (n, a)
    | _ => none

/-- The formals and the functions of some bindings, each name once, but for the
functions the program calls. -/
def passedBy (b : Built) (src : SourceProgram) (bs : List BoundAt) : List Callable :=
  (oneOfEach Callable.name ((formalsBound bs).map (·.callable b.parts src) ++
    (functionsBound bs).filterMap (callableOf b src))).filter fun c => !b.callables.any (·.name == c.name)

/-- The functions of the prelude that some bindings bind, each name once. -/
def suppliedBy (b : Parts) (bs : List BoundAt) : List (Prelude.Application × Prelude.Specialization) :=
  oneOfEach (·.1.id) ((suppliedBound bs).filterMap fun (n, a) => suppliedAt b n a)

/-- The constants that the contracts of those formals and functions name, but
for those of the functions the program calls. -/
def constantsBy (b : Built) (bs : List BoundAt) : List ConstEntry :=
  (oneOfEach (constantName ·.id) ((formalsBound bs).flatMap FormalAt.constants ++
    (functionsBound bs).flatMap (parameterConstants b.parts))).filter fun c =>
      !b.constants.any (constantName ·.id == constantName c.id)

/-- A program with further formals and functions, which are found after its own. -/
def Built.binding (b : Built) (passed : List Callable)
    (supplied : List (Prelude.Application × Prelude.Specialization)) (constants : List ConstEntry) : Built :=
  { b with passed, supplied, constants := b.constants ++ constants }

theorem Built.binding_passed (b : Built) (ps : List Callable)
    (ss : List (Prelude.Application × Prelude.Specialization)) (ks : List ConstEntry) :
    (b.binding ps ss ks).passed = ps := rfl

theorem Built.binding_supplied (b : Built) (ps : List Callable)
    (ss : List (Prelude.Application × Prelude.Specialization)) (ks : List ConstEntry) :
    (b.binding ps ss ks).supplied = ss := rfl

theorem Built.binding_source (b : Built) (ps : List Callable)
    (ss : List (Prelude.Application × Prelude.Specialization)) (ks : List ConstEntry) :
    (b.binding ps ss ks).source = b.source := rfl

/-- The program with the names that its bindings use and its calls may not:
each formal, whose declaration a call through it is judged by, and each
function that is bound. They are found after the program's own, so no name
that had a declaration gets another (`builtOf_own`). -/
def builtOf (g : Given) (src : SourceProgram) : Built :=
  (calledOf g src).binding (passedBy (calledOf g src) src (bindingsWritten (calledOf g src)))
    (suppliedBy (partsOf g src) (bindingsWritten (calledOf g src)))
    (constantsBy (calledOf g src) (bindingsWritten (calledOf g src)))

theorem builtOf_passed (g : Given) (src : SourceProgram) :
    (builtOf g src).passed = passedBy (calledOf g src) src (bindingsWritten (calledOf g src)) := by
  unfold builtOf
  exact Built.binding_passed ..

theorem builtOf_supplied (g : Given) (src : SourceProgram) :
    (builtOf g src).supplied = suppliedBy (partsOf g src) (bindingsWritten (calledOf g src)) := by
  unfold builtOf
  exact Built.binding_supplied ..

theorem builtOf_source (g : Given) (src : SourceProgram) : (builtOf g src).source = sourceOf g src := by
  unfold builtOf
  exact Built.binding_source ..

/-- A name of one of the program's own functions finds that function. -/
theorem builtOf_own {g : Given} {src : SourceProgram} {fn : String} {c : Callable}
    (own : (builtOf g src).callables.find? (·.name == fn) = some c) : (builtOf g src).callable? fn = some c := by
  unfold Built.callable? Built.named
  rw [List.find?_append, own]
  rfl

/-- The name of a formal is no instance's, and starts as one does. -/
theorem FormalAt.name_chars (x : FormalAt) :
    x.name.toList = '@' :: ReadRecords.instanceChars x.owner x.ordinalChars := by
  unfold FormalAt.name
  rw [String.toList_ofList]

theorem FormalAt.name_apart (x : FormalAt) (b : Parts) (i : Inst) : x.name ≠ b.name i := by
  have other : x.name ≠ ReadRecords.instanceName i := by
    intro e
    have chars := congrArg String.toList e
    rw [x.name_chars, ReadRecords.instanceName_chars] at chars
    have tail := (ReadRecords.instance_injective _ _ _ _ (List.cons.inj chars).2).2
    exact List.cons_ne_nil _ _ tail
  unfold Parts.name
  split
  · unfold ReadRecords.unitName
    split
    · intro e
      have chars := congrArg String.toList e
      rw [x.name_chars] at chars
      cases chars
    · exact other
  · exact other

/-- Where a name the setting finds comes from: a function of the program that
has a declaration, at an instance, or a formal. -/
theorem named_origin {g : Given} {src : SourceProgram} {c : Callable} (mem : c ∈ (builtOf g src).named) :
    (∃ i m f d body tree, declarationOf (partsOf g src).raw i.fn = some (m, f, d) ∧
      callableAt (partsOf g src) i m f d body tree = some c) ∨ ∃ x : FormalAt, c.name = x.name := by
  rcases List.mem_append.1 mem with own | passed
  · obtain ⟨i, _, got⟩ := List.mem_filterMap.1 own
    obtain ⟨⟨m, f, d⟩, decl, read⟩ := Option.bind_eq_some_iff.1 got
    exact .inl ⟨i, m, f, d, _, _, decl, read⟩
  · rw [builtOf_passed] at passed
    unfold passedBy at passed
    rcases List.mem_append.1 (oneOfEach_mem (List.mem_filter.1 passed).1) with formal | function
    · obtain ⟨x, _, eq⟩ := List.mem_map.1 formal
      exact .inr ⟨x, eq ▸ rfl⟩
    · obtain ⟨i, _, got⟩ := List.mem_filterMap.1 function
      obtain ⟨⟨m, f, d⟩, decl, read⟩ := Option.bind_eq_some_iff.1 got
      exact .inl ⟨i, m, f, d, _, _, decl, read⟩

theorem suppliedAt_origin {b : Parts} {n : String} {args : ClosedArgs} {a : Prelude.Application}
    {s : Prelude.Specialization} (h : suppliedAt b n args = some (a, s)) :
    (∃ i : Inst, i.fn = .prel a.name ∧ a.id = b.name i) ∧
      ∃ z, Prelude.specializationOf a.name a.types a.consts b.inv = some z ∧ s.fn.boundary = z.fn.boundary := by
  unfold suppliedAt at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨z, hz, h⟩ := Option.map_eq_some_iff.1 h
  cases h
  exact ⟨⟨_, rfl, rfl⟩, z, hz, rfl⟩

theorem supplied_origin {g : Given} {src : SourceProgram} {a : Prelude.Application} {s : Prelude.Specialization}
    (mem : (a, s) ∈ (builtOf g src).supplied) :
    (∃ i : Inst, i.fn = .prel a.name ∧ a.id = (partsOf g src).name i) ∧
      ∃ z, Prelude.specializationOf a.name a.types a.consts (partsOf g src).inv = some z ∧
        s.fn.boundary = z.fn.boundary := by
  rw [builtOf_supplied] at mem
  unfold suppliedBy at mem
  obtain ⟨⟨n, args⟩, _, got⟩ := List.mem_filterMap.1 (oneOfEach_mem mem)
  exact suppliedAt_origin got

end Kernel.ReadProgram
