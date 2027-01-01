module

public import Whitefoot.WrittenGraph
public import Whitefoot.LayoutReports

/-!
# Chapter 6's judgments on a program (part L3)

Every judgment of chapter 6, those of `Names.lean`, `Declarations.lean`,
`Typing.lean` and `Generics.lean` and TYPE-9's, MSR-1's and CONST-2's of
`Judgments.lean`, is a module judgment of part L13 at its stage of DIAG-4
(`chapter6Judgments` in `ExpansionLimit.lean`, which gives each only the
module's own records and the interfaces it reaches), and the conditions judged at a concrete instance are
the instance check of an entry's composition (`chapter6InstanceCheck`). A
program's verdict is part L13's `check` with them, on the program whose
typing-given view fields this part fills (`Program.typed`).
-/

@[expose] public section


namespace Kernel

open Modules (genericBinders Program ModId FileId DeclView Site Rejection StmtW StmtKind PlaceW PStep AtomW ExprW CallW TyW WTok
  ConstW DeclRef TyRef TyTok Callee CallView FnArg Inst OpKind indexed)

/-! ## Types as part L13 reads them -/

/-- A const argument in part L13's prefix order. A literal or name has
one token, a const parameter follows the `nt` type parameters in the
numbering, and an operation precedes its two operands. No type starts with
one of these tokens (`constToken`). -/
def CArg.toTyRef (nt : Nat) : CArg → TyRef
  | .lit n => [.const n]
  | .param j => [.param (nt + j)]
  | .named s => [.constTerm s 0]
  | .op o a b => .constTerm o 2 :: CArg.toTyRef nt a ++ CArg.toTyRef nt b

mutual
/-- A type in part L13's prefix order: a primitive or a nominal by its
spelling with its arguments, type arguments, const arguments and then function
arguments, and a type parameter by its position. -/
def Ty.toTyRef (nt : Nat) : Ty → TyRef
  | .param k => [.param k]
  | .run p e => .head (if p then "Run" else "[]") 1 :: Ty.toTyRef nt e
  | .named d ts cs fs =>
    .head d.text (ts.length + cs.length + fs.length) ::
      (Ty.toTyRefList nt ts ++ (cs.flatMap (CArg.toTyRef nt) ++ FnTy.toTyRefList nt fs))
  | t => [.head t.text 0]

def Ty.toTyRefList (nt : Nat) : List Ty → TyRef
  | [] => []
  | t :: ts => Ty.toTyRef nt t ++ Ty.toTyRefList nt ts

/-- A function argument inside a type, in the same order: its function with
the numbers of its arguments, then the arguments. -/
def FnTy.toTyRef (nt : Nat) : FnTy → TyRef
  | .param k => [.fnParam k]
  | .fn r ts cs fs =>
    .fn r (ts.length + cs.length) fs.length ::
      (Ty.toTyRefList nt ts ++ (cs.flatMap (CArg.toTyRef nt) ++ FnTy.toTyRefList nt fs))

def FnTy.toTyRefList (nt : Nat) : List FnTy → TyRef
  | [] => []
  | f :: fs => FnTy.toTyRef nt f ++ FnTy.toTyRefList nt fs
end

/-- Read one const argument in part L13's prefix order and return the
tokens following it. Subtract `nt` to recover a const parameter's index. -/
def CArg.ofTyRef (nt : Nat) : Nat → TyRef → Option (CArg × TyRef)
  | 0, _ => none
  | _ + 1, [] => none
  | fuel + 1, tok :: rest =>
    match tok with
    | .const n => some (.lit n, rest)
    | .param k => some (.param (k - nt), rest)
    | .constTerm s 0 => some (.named s, rest)
    | .constTerm o 2 =>
      (CArg.ofTyRef nt fuel rest).bind fun (a, r1) =>
        (CArg.ofTyRef nt fuel r1).map fun (b, r2) => (.op o a b, r2)
    | _ => none

/-- Whether a token starts a const argument (`CArg.toTyRef`) and not a type. -/
def constToken (nt : Nat) : TyTok → Bool
  | .const _ | .constTerm .. => true
  | .param k => decide (nt ≤ k)
  | _ => false

/-- One argument of a nominal's list, after those before it: at the first
`nT` positions a type, read by `readTy`, at the next `nC` a const argument,
read whole by `CArg.ofTyRef` with `fuel`, and after them a function argument,
read by `readFn`. -/
def Ty.readArg (nt nT nC fuel : Nat) (readTy : TyRef → Option (Ty × TyRef)) (readFn : TyRef → Option (FnTy × TyRef))
    (acc : Option (List Ty × List CArg × List FnTy × TyRef)) (j : Nat) :
    Option (List Ty × List CArg × List FnTy × TyRef) :=
  acc.bind fun (ts, cs, fs, r) =>
    if j < nT then (readTy r).map fun (t, r') => (ts ++ [t], cs, fs, r')
    else if j < nT + nC then (CArg.ofTyRef nt fuel r).map fun (c, r') => (ts, cs ++ [c], fs, r')
    else (readFn r).map fun (f, r') => (ts, cs, fs ++ [f], r')

/-- One type or const argument of a function argument's list, as its first
token tells (`constToken`). -/
def FnTy.readArg (nt fuel : Nat) (readTy : TyRef → Option (Ty × TyRef))
    (acc : Option (List Ty × List CArg × TyRef)) (_ : Nat) : Option (List Ty × List CArg × TyRef) :=
  acc.bind fun (ts, cs, r) =>
    if (r.head?.map (constToken nt)).getD false then
      (CArg.ofTyRef nt fuel r).map fun (c, r') => (ts, cs ++ [c], r')
    else (readTy r).map fun (t, r') => (ts ++ [t], cs, r')

/-- One function argument of a list, after those before it. -/
def FnTy.readNext (readFn : TyRef → Option (FnTy × TyRef)) (acc : Option (List FnTy × TyRef)) (_ : Nat) :
    Option (List FnTy × TyRef) :=
  acc.bind fun (fs, r) => (readFn r).map fun (f, r') => (fs ++ [f], r')

mutual
/-- A type from part L13's prefix order, with the tokens after it: each head
read as a primitive, a run, or the nominal of that spelling in the
inventory, whose type parameters take its first arguments, its function
parameters its last and its const parameters those between, each read whole
(`Ty.readArg`). A storage shape written without its capacity has fewer
arguments, so the function arguments are counted from the end. -/
def Ty.ofTyRef (inv : Inventory) (nt : Nat) : Nat → TyRef → Option (Ty × TyRef)
  | 0, _ => none
  | _ + 1, [] => none
  | fuel + 1, tok :: rest =>
    match tok with
    | .param k => some (.param k, rest)
    | .const n => some (.named (.prelude s!"#{n}") [] [] [], rest)
    | .constTerm .. | .fnParam _ | .fn .. => none
    | .head h a =>
      match primTy h with
      | some t => some (t, rest)
      | none =>
        if h == "[]" || h == "Run" then
          (Ty.ofTyRef inv nt fuel rest).map fun (e, r) => (.run (h == "Run") e, r)
        else
          match inv.decls.find? (·.1.text == h) with
          | none => none
          | some (d, decl) =>
            ((List.range a).foldl
              (Ty.readArg nt decl.tparams.length (a - decl.tparams.length - decl.fparams) fuel
                (fun r => Ty.ofTyRef inv nt fuel r) (fun r => FnTy.ofTyRef inv nt fuel r))
              (some ([], [], [], rest))).map fun (ts, cs, fs, r) => (.named d ts cs fs, r)

/-- A function argument inside a type, with the tokens after it. -/
def FnTy.ofTyRef (inv : Inventory) (nt : Nat) : Nat → TyRef → Option (FnTy × TyRef)
  | 0, _ => none
  | _ + 1, [] => none
  | fuel + 1, tok :: rest =>
    match tok with
    | .fnParam k => some (.param k, rest)
    | .fn r tys fns =>
      ((List.range tys).foldl (FnTy.readArg nt fuel (fun r => Ty.ofTyRef inv nt fuel r))
        (some ([], [], rest))).bind fun (ts, cs, r1) =>
          ((List.range fns).foldl (FnTy.readNext (fun r => FnTy.ofTyRef inv nt fuel r)) (some ([], r1))).map
            fun (fs, r2) => (.fn r ts cs fs, r2)
    | _ => none
end

/-- What a reader gives when it reads its whole input: none when tokens are
left after what it read. -/
def readWhole {α : Type} : Option (α × TyRef) → Option α
  | some (x, []) => some x
  | _ => none

/-- An instance's actuals read back, its type arguments and then its const
arguments, each read whole with as much fuel as it has tokens: none when
one does not read back, or leaves tokens after it, which then names no type
or value of this program, so no argument is dropped and every argument keeps
its position. -/
def instanceArgs (inv : Inventory) (nt : Nat) (tys : List TyRef) : Option (List Ty × List CArg) :=
  ((tys.take nt).mapM fun r => readWhole (Ty.ofTyRef inv 0 (r.length + 1) r)).bind fun σ =>
    ((tys.drop nt).mapM fun r => readWhole (CArg.ofTyRef 0 (r.length + 1) r)).map fun ρ => (σ, ρ)

/-- An instance's function actuals read back as a type holds them. An
instance's own key holds each as an instance, whose tokens `Inst.toTyRef`
gives. -/
def instanceFns (inv : Inventory) (fns : List Inst) : Option (List FnTy) :=
  fns.mapM fun i => readWhole (FnTy.ofTyRef inv 0 (i.toTyRef.length + 1) i.toTyRef)

/-! ## TYPE-9, MSR-1 and CONST-2 over the view -/

-- spec TYPE-9 21ab60044be41602
/-- The places a function's signature and typed body give values of types
written with its type and const parameters: each result, each value
parameter and each binding of its body. -/
def fnPlaces (cx : TCtx) : FnPlaces :=
  (cx.sc.d.header.results.filterMap fun x =>
    match paramMT cx.sc x with
    | .owned t => some (t, ValuePlace.result)
    | _ => none) ++
  cx.locals.filterMap fun ((_, pt, _), lt) =>
    match lt.mt, pt with
    | .owned t, none => some (t, ValuePlace.valueParam)
    | .owned t, some _ => some (t, ValuePlace.binding)
    | _, _ => none

/-! ## The values a body evaluates [MOD-17] -/

/-- The type of a value an expression or an atom gives, if it is owned. -/
def ownedTypeOf : Option MT → List Ty
  | some (.owned t) => [t]
  | _ => []

/-- The types of the owned results a call gives. -/
def ownedResultTypes (rs : Option (List MT)) : List Ty :=
  (rs.getD []).filterMap MT.ownedTy?

/-- The types of the owned values statement `i` evaluates: each expression
it writes and each atom of one, and each result of each call it writes. An
offset inside a place is a `u64` or a key [OP-4], which adds no type: a key
set's is its binding's. -/
def stmtValueTypes (cx : TCtx) (i : Nat) (stmt : StmtW) : List Ty :=
  (stmt.exprs.flatMap fun e =>
    ownedTypeOf (Id.run ((exprTy cx (some i) e).run {})).1 ++
      e.atoms.flatMap fun a => ownedTypeOf (Id.run ((atomTy cx (some i) a).run {})).1) ++
  stmt.calls.flatMap fun c => ownedResultTypes (Id.run ((callTy cx (some i) c).run {})).1.1

/-- The types of a function's parameters, its results and every value its
body evaluates, binds or releases, owned ones only: those of `fnPlaces`,
then each statement's in written order. A reference holds no storage of its
own [TYPE-8]. -/
def valueTypes (cx : TCtx) : List Ty :=
  (fnPlaces cx).map Prod.fst ++
    (List.range cx.sc.d.stmts.length).flatMap fun i =>
      match cx.sc.d.stmts[i]? with
      | some stmt => stmtValueTypes cx i stmt
      | none => []

abbrev LocatedQuestion := PlaceQuestion × Site

/-- Apply the instance substitution before looking at Parts. The position
in the list identifies the same field in the result template. -/
def partQuestions (inv : Inventory) (t : Ty)
    (locate : Nat → Ty → ValuePlace → Type9At × Site) : List LocatedQuestion :=
  (indexed (placeStepTys inv t)).map fun (j, u, s) =>
    let (at_, site) := locate j u s
    (⟨.value u, s, at_⟩, site)

/-- Keep the written site of each type position through FN-3 expansion.
Const and function positions do not advance the type index. -/
def callTypeSites (cx : TCtx) (i : Nat) (c : CallW) (sub : Ty → Ty) :
    List (Ty × Site) := Id.run do
  let d := cx.sc.d
  let root := d.constRoots.findIdx fun (pt, _, site) => pt == some i && site == c.site
  let depth := L3.FullArguments.bound cx.sc.p + 1
  let mut memo : BindingMemo := []
  let mut tok := 1
  let mut out := []
  for w in (if c.targs.isEmpty then c.bare else c.targs) do
    let ((some xs, _), next) := (expandArgsAt depth cx.sc (some i) c.site [w]).run memo | return []
    memo := next
    let site := (d.sitesAt root tok c.site).argument
    out := out ++ (XArg.types xs).map fun t => (sub t, site)
    tok := tok + w.length
  return out

/-- Before substitution a constructor returns the open nominal. A
function's result uses its own binder indices, even if two actuals have
the same type or one contains the other. A prelude signature is read in
its own scope, as `callTy` reads it [FN-1, TYPE-6]. -/
def resultTemplates (cx : TCtx) (callee : Option CalleeIs) : List Ty :=
  let results := fun (sc : NameScope) (xs : List Modules.Param) =>
    xs.filterMap fun x => (paramMT sc x).ownedTy?
  match callee with
  | some (.construct id _) => ((cx.inv.find? id).map (ownInstance id)).toList
  | some (.source m f d) =>
    results (NameScope.of cx.sc.pr cx.sc.l3 cx.sc.p m f d) d.header.results
  | some (.prelude n) =>
    match Prelude.signature n with
    | some sig => results (preludeScope n sig) sig.results
    | none => []
  | some (.member r iface name) =>
    match scopeOf cx.sc r iface, iface.members.find? (·.name == name) with
    | some sc, some mem => results sc mem.sig.results
    | _, _ => []
  | _ => []

/-- Follow a result's formal parameter, including through a nested type.
The placement summary names each parameter together with its destination.
A refusal already present in the template has no supplying actual. `S` is
the inventory's `placeSummaries`, here and in the definitions below. -/
def supplyingArgument (inv : Inventory) (S : PlaceTable) (args : List (Ty × Site))
    (part u : Ty) (s : ValuePlace) : Option Site := do
  if let .param k := part then return (← args[k]?).2
  guard (!part.paramsIn.isEmpty)
  let openPart := placeSumIn inv S part s
  guard openPart.refused.isNone
  let fault ← misplacedIn inv S u s
  openPart.needs.findSome? fun n => do
    let (actual, atSite) ← args[n / siteCount]?
    let dest ← ValuePlace.all[n % siteCount]?
    guard (misplacedIn inv S actual dest == some fault)
    return atSite

def resultSite (inv : Inventory) (S : PlaceTable) (site : Site) (args : List (Ty × Site))
    (template : Option Ty) (j : Nat) (u : Ty) (s : ValuePlace) : Type9At × Site :=
  let origin : Option Site := do
    let t ← template
    if let .param k := t then return (← args[k]?).2
    let (part, _) ← (placeStepTys inv t)[j]?
    supplyingArgument inv S args part u s
  match origin with
  | some atSite => (.targ, atSite)
  | none => (.call, site)

/-- Project the open result in the order in which typing adds locals.
When one formal supplies the whole enum, all its payloads come from
that same argument. Otherwise each arm selects its own named fields. -/
def bindingTemplates (inv : Inventory) (kind : StmtKind) (results : List Ty)
    (count : Nat) : List Ty :=
  match kind, results with
  | .matchS .., [.param k] => List.replicate count (.param k)
  | .matchS _ arms, [.named d ts cs fs] =>
    match inv.find? d with
    | none => []
    | some decl => arms.flatMap fun arm =>
      match arm.head with
      | .variant name binds _ =>
        match armVariant? d decl name with
        | none => []
        | some v => binds.filterMap fun (field, _) =>
          match fieldOf inv (.named d ts cs fs) field (some v) with
          | some (.run _ _, _, _) | none => none
          | some (t, _, _) => (fieldMode inv (.named d ts cs fs) field (some v) t).ownedTy?
      | _ => []
  | .letProp .., [.named _ (success :: _) _ _] => [success]
  | _, _ => results

/-- A binding checks the entire result, including its parts. Keep the
written argument of a refusal even when the binding is checked first.
An argument without its own span keeps the binding's fallback site. -/
def bindingSites (cx : TCtx) (S : PlaceTable) (i : Nat) (kind : StmtKind) (sub : Ty → Ty)
    (bindings : List LocatedQuestion) : List LocatedQuestion := Id.run do
  if bindings.isEmpty || cx.sc.d.argumentSites.isEmpty then return bindings
  let call : Option CallW := match kind with
    | .letE _ (.call c) | .give (.call c) | .letList _ c
    | .letProp _ (.call c) | .matchS (.call c) _ => some c
    | _ => none
  let some c := call | return bindings
  let callee := (Id.run ((resolveCallee cx (some i) c).run {})).1
  let templates := bindingTemplates cx.inv kind (resultTemplates cx callee) bindings.length
  let args := callTypeSites cx i c sub
  return (indexed bindings).map fun (k, q, site) =>
    let origin : Option Site := do
      let .value u := q.placed | none
      let part ← templates[k]?
      let s ← supplyingArgument cx.inv S args part u .binding
      guard (s != c.site)
      return s
    match origin with
    | some s => ({ q with at_ := .targ }, s)
    | none => (q, site)

/-- An assignment selects the place it stores into. A return supplies a
result, and the other direct deliveries bind a value. -/
def moveDestination : StmtKind → ValuePlace
  | .ret _ => .result
  | .assign p .. =>
    match p.steps.getLast? with
    | some (.field _) => .field
    | some (.payload ..) => .payloadField
    | some (.index _) => .element
    | _ => .binding
  | _ => .binding

/-- The type an exchange's first reference operand supplies. -/
def exchangeOperand (cx : TCtx) (i : Nat) (c : CallW) : Option Ty :=
  c.args.findSome? fun (_, a) => match (Id.run ((atomTy cx (some i) a).run {})).1 with
    | some (.ref (.one t)) => some t
    | _ => none

/-- Whether the type an exchange's operands have is a copy type at its
written bound [OP-11]: a parameter's bound admits copy or it does not, and no
instance of the declaration is asked again. It is the `copy` of part L5's
`judgeOp11` (`programOp11`). -/
def exchangeCopy (cx : TCtx) (i : Nat) (c : CallW) : Bool :=
  (exchangeOperand cx i c).any (decideCopy cx.inv cx.bounds)

/-- A move asks about the transferred value itself at its destination.
A reference supplies no owned value. Other intermediates contribute the
places their Parts cell assigns. -/
def intermediateQuestions (cx : TCtx) (S : PlaceTable) (i : Nat) (stmt : StmtW)
    (sub : Ty → Ty) : List LocatedQuestion :=
  let atom (a : AtomW) := (Id.run ((atomTy cx (some i) a).run {})).1
  let parts (ts : List Ty) (at_ : Type9At) (site : Site) :=
    ts.flatMap fun t => partQuestions cx.inv (sub t) (fun _ _ _ => (at_, site))
  let operand (dest : ValuePlace) (a : AtomW) : List LocatedQuestion :=
    let ts := ownedTypeOf (atom a)
    match a with
    | .move p => ts.map fun t => (moveQuestion (sub t) dest, p.site)
    | _ => parts ts .type a.site
  match stmt.kind with
  | .letDestr _ _ _ _ p true => operand .binding (.move p)
  | _ => stmt.exprs.flatMap fun e =>
    match e with
    | .atom a => operand (moveDestination stmt.kind) a
    | .infix _ l r site =>
      let ts := ownedTypeOf (Id.run ((exprTy cx (some i) e).run {})).1
      operand .valueParam l ++ operand .valueParam r ++ parts ts .call site
    | .call c =>
      let callee := (Id.run ((resolveCallee cx (some i) c).run {})).1
      let dest := match callee with
        | some (.construct _ none) => ValuePlace.field
        | some (.construct _ (some _)) => .payloadField
        | _ => .valueParam
      -- The first reference operand supplies the exchanged type.
      let exchange : List LocatedQuestion :=
        match callee with
        | some (.prelude n) =>
          if !cx.sc.l3.exchange n then [] else
          (exchangeOperand cx i c).toList.map fun t => (⟨.value (sub t), .exchangeOperand, .call⟩, c.site)
        | _ => []
      let ts := ownedResultTypes (Id.run ((callTy cx (some i) c).run {})).1.1
      let templates := resultTemplates cx callee
      let args := callTypeSites cx i c sub
      exchange ++ e.atoms.flatMap (operand dest) ++ (indexed ts).flatMap fun (k, t) =>
        partQuestions cx.inv (sub t) (resultSite cx.inv S c.site args templates[k]?)

/-- The rawArgSites index counts every function argument, including
nested ones, before filtering for exchanges. In rawItems the signatures
of function parameters immediately follow the declaration's written types.
Only those signatures belong to positions in the generic list. -/
def formalOwners (d : DeclView) : Array (Option Nat) :=
  let formals := (indexed d.header.generics).flatMap fun (i, g) =>
    (g.fnSig.toList.flatMap L3.signatureTypes).flatMap fun w =>
      (L3.rawIn none d.site w).map fun _ => some i
  if formals.isEmpty then #[] else
    let written := d.writtenTypes.flatMap fun (pt, w, s) => L3.rawIn pt s w
    (List.replicate written.length none ++ formals).toArray

/-- A raw exchange retains its statement point, its enclosing generic
parameter if any, and the original site of the written argument. -/
def rawExchanges (sc : NameScope) (sub : Ty → Ty) : List (Point × Option Nat × LocatedQuestion) :=
  let owners := formalOwners sc.d
  (indexed (L3.rawTokens sc.d)).filterMap fun (j, pt, site, q, k, a, rest) => do
    let .ok (.target (.prelude n _) _) := lookup sc (fnArgUse q pt site) | none
    guard (sc.l3.exchange n)
    let (_, items, _) ← fnArgumentItems k a rest
    let some [.ty t] := (expandArgs sc pt site items).1 | none
    return (pt, owners[j]?.getD none, ⟨.value (sub t), .exchangeOperand, .targ⟩, site)

/-- FN-3 expands each introduction separately. Resolve the exchange in
the interface, rename its binders into the enclosing declaration, then
apply the instance substitution. Order by the introduction in this
declaration, but report the written argument in the interface. -/
def introducedExchanges (sc : NameScope) (sub : Ty → Ty) : List (Nat × LocatedQuestion) :=
  (indexed sc.d.header.generics).flatMap fun (i, g) =>
    if g.kind != "interface" then [] else
    match groupScope sc g with
    | none => []
    | some (_, isc) =>
      let xs := forwardedArgs sc i g
      let rename := Ty.subst (XArg.types xs) (XArg.consts xs) (XArg.fns xs)
      (rawExchanges isc (sub ∘ rename)).map fun (_, _, q) => (i, q)

def inSourceOrder (qs : List LocatedQuestion) : List LocatedQuestion :=
  byRank qs (·.2.start)

/-- The generic list precedes ordinary parameters, results and fields.
Use each introduction's or function parameter's ordinal there. A path
inside a signature may forward an earlier group [FN-3]. -/
def headerQuestions (qs : List LocatedQuestion) (raw : List (Option Nat × LocatedQuestion))
    (members : List (Nat × LocatedQuestion)) : List LocatedQuestion :=
  let formals := raw.filterMap fun (owner, q) => owner.map (·, q)
  let other := raw.filterMap fun (owner, q) => if owner.isNone then some q else none
  let ordered := byRank (members ++ formals) Prod.fst
  ordered.map Prod.snd ++ inSourceOrder (qs ++ other)

/-- Read the exchanges a field type's function arguments write from the
declaration, and substitute the same arguments as for the stored fields
[FN-2, TYPE-9]. -/
def nominalPlacementQuestions (sc : NameScope) (σ : List Ty) (ρ : List CArg) (φ : List FnTy) :
    List LocatedQuestion :=
  let sub := Ty.subst σ ρ φ
  let fields := sc.d.fields.map fun f =>
    let t := sub (elabTy! sc none f.ty)
    let s := if f.payload then ValuePlace.payloadField else .field
    ((⟨.value t, s, .targ⟩, f.site) : LocatedQuestion)
  headerQuestions fields ((rawExchanges sc sub).map Prod.snd) (introducedExchanges sc sub)

/-- Interleave raw function arguments with the types enclosing them
before the body, then with the expressions of each statement. References
take no place, but their written types can still contain an exchange. -/
def declarationQuestions (cx : TCtx) (S : PlaceTable) (args : Option (List Ty × List CArg × List FnTy))
    (fields : List LocatedQuestion) : List LocatedQuestion :=
  let d := cx.sc.d
  let sub := match args with | some (σ, ρ, φ) => Ty.subst σ ρ φ | none => id
  let at_ := if args.isSome then Type9At.targ else .type
  let ask (t : Ty) (s : ValuePlace) (site : Site) : List LocatedQuestion :=
    match t with
    | .run .. => []
    | _ => [(⟨.value (sub t), s, at_⟩, site)]
  let header := (indexed (d.header.params ++ d.header.results)).flatMap fun (j, x) =>
    match paramMT cx.sc x with
    | .owned t =>
      let s := if j < d.header.params.length then ValuePlace.valueParam else .result
      ask t s (d.sitesAt j 0 d.site).argument
    | _ => []
  let exchanges := rawExchanges cx.sc sub
  let rawAt := fun pt => exchanges.filterMap fun (p, q) => if pt == p then some q else none
  let members := if args.isSome then introducedExchanges cx.sc sub else []
  let beforeBody := headerQuestions (fields ++ header) (rawAt none) members
  beforeBody ++ (indexed d.stmts).flatMap fun (i, stmt) =>
    -- The letValue local is recorded at the initializer, but each give
    -- supplies its binding [GIVE-1, GIVE-2]. A direct move already asks
    -- about that binding at the consumed place in intermediateQuestions.
    let bindings := match stmt.kind with
      | .letValue .. | .letE _ (.atom (.move _)) | .give (.atom (.move _)) => []
      | .give e =>
        let ts := ownedTypeOf (Id.run ((exprTy cx (some i) e).run {})).1
        ts.flatMap fun t => ask t .binding d.site
      | _ => cx.locals.flatMap fun ((_, pt, _), lt) =>
        if pt != some i then [] else
        match lt.mt with
        | .owned t => ask t .binding d.site
        | _ => []
    inSourceOrder (bindingSites cx S i stmt.kind sub bindings ++
      (rawAt (some i)).map Prod.snd ++ intermediateQuestions cx S i stmt sub)

/-- Signature and body placements for a function inspection. Nominal
fields have their own inspection at an instance. -/
def functionQuestions (cx : TCtx) (args : Option (List Ty × List CArg × List FnTy)) : List LocatedQuestion :=
  declarationQuestions cx (placeSummaries cx.inv) args []

/-- The questions of a declaration, its fields before the rest. -/
def type9QuestionsIn (sc : NameScope) (cx : TCtx) (S : PlaceTable) : List LocatedQuestion :=
  let fields := sc.d.fields.flatMap fun f =>
    match elabTy! sc none f.ty with
    | .run .. => []
    | t =>
      let s := if f.payload then ValuePlace.payloadField else .field
      [((⟨.value t, s, .type⟩, f.site) : LocatedQuestion)]
  declarationQuestions cx S none fields

/-- `type9QuestionsIn` under the placement summaries. -/
def type9Questions (sc : NameScope) (cx : TCtx) : List LocatedQuestion :=
  type9QuestionsIn sc cx (placeSummaries cx.inv)

/-- The first refusal among the questions, as a report at its site. -/
def placementReportsIn (inv : Inventory) (S : PlaceTable) (qs : List LocatedQuestion) : List Rejection :=
  (qs.findSome? fun (q, site) => (judgeType9In inv S [q]).toRejection site).toList

/-- `placementReportsIn` under the placement summaries. -/
def placementReports (inv : Inventory) (qs : List LocatedQuestion) : List Rejection :=
  placementReportsIn inv (placeSummaries inv) qs

/-- A const declaration has no function parameters. Every written function
argument must name an ordinary function or a binding's member, and its own
arguments must expand. Walk the tokens, since a function argument can stand
inside any nested nominal.
FN-3 reports any lookup failures separately at the written occurrences. -/
def initializerFunctionsResolved (sc : NameScope) (args : List TyW) : Bool :=
  (L3.rawIn none sc.d.site args.flatten).all fun (pt, site, q, n, a, rest) =>
    match fnArgumentItems n a rest with
    | some (qualifier, items, _) =>
      (fnArgTarget sc q pt site qualifier).toBool && (expandArgs sc pt site items).1.isSome
    | none => false

/-- CONST-2 uses the same lookup as a construction in a statement.
The value carries the constructed type. TYPE-5 separately judges the
complete list, including function positions, at the occurrence's site. -/
def initializerHead (sc : NameScope) (q : Modules.Path) (args : List TyW) (member : Option String) :
    Option (Ty × Option String) :=
  match typeCallee sc none q member sc.d.site with
  | .ok (some (.construct id variant)) =>
    if initializerFunctionsResolved sc args then
      (expandArgs sc none sc.d.site args).1.bind fun xs =>
        (writtenFns sc none sc.d.site args).map fun φ =>
          (.named id (XArg.types xs) (XArg.consts xs) φ, variant)
    else none
  | _ => none

def initializerConstruction (sc : NameScope) (q : Modules.Path) (args : List TyW)
    (member : Option String) (fields : List String) (vs : List CValue) : CValue :=
  match initializerHead sc q args member with
  | some (ty, variant) => .construct ty variant fields vs
  | none => .unresolved fields vs

/-- A written `cvalue` read as CONST-2's value form, with the tokens after
it: a literal with its suffix's type, a float literal at its suffix's width,
an IDENT, a list or a construction of the values that follow. -/
def cvalueOf (sc : NameScope) : List Modules.CVTok → Nat → Option (CValue × List Modules.CVTok)
  | [], _ => none
  | _, 0 => none
  | tok :: rest, fuel + 1 =>
    match tok with
    | .num n suf => some (cvalueNum n suf, rest)
    | .float t suf => some (.floatLit t (if suf == "f32" then 32 else 64), rest)
    | .unitLit => some (.unitLit, rest)
    | .str t => some (.str t, rest)
    | .ident x => some (.ident x, rest)
    | .list n =>
      ((List.range n).foldl (fun (acc : Option (List CValue × List Modules.CVTok)) _ =>
        acc.bind fun (vs, r) => (cvalueOf sc r fuel).map fun (v, r') => (vs ++ [v], r')) (some ([], rest))).map
        fun (vs, r) => (CValue.list vs, r)
    | .construct q targs variant fields =>
      ((fields.foldl (fun (acc : Option (List CValue × List Modules.CVTok)) _ =>
        acc.bind fun (vs, r) => (cvalueOf sc r fuel).map fun (v, r') => (vs ++ [v], r')) (some ([], rest)))).map
        fun (vs, r) => (initializerConstruction sc q targs variant fields vs, r)

mutual
/-- A `cvalue` with each IDENT `x` spelled `f x`. -/
def CValue.renameIdents (f : String → String) : CValue → CValue
  | .num n t => .num n t
  | .floatLit t b => .floatLit t b
  | .unitLit => .unitLit
  | .str t => .str t
  | .ident x => .ident (f x)
  | .list items => .list (CValue.renameIdentsList f items)
  | .construct t v ns values => .construct t v ns (CValue.renameIdentsList f values)
  | .unresolved ns values => .unresolved ns (CValue.renameIdentsList f values)

def CValue.renameIdentsList (f : String → String) : List CValue → List CValue
  | [] => []
  | c :: cs => CValue.renameIdents f c :: CValue.renameIdentsList f cs
end

-- spec CONST-2 4a03f5b2de71108a
/-- The const program of the const declarations `decls` of module `m`, each
with the record that declares it, for CONST-2: each written value read as a
`cvalue`, and what TYPE-6's lookup, in the declaring record's scope, finds of
each IDENT they name. An IDENT whose lookup finds a const resolves, whatever
that const's value. Each IDENT reads the const its own lookup found, spelled
as that const's name when it is the module's own, which the inventory makes
unique, and an alias of the module may bind it under another spelling
[MOD-4]; and as its identity when it is another module's, which holds `::` and
so is no IDENT a record writes, as two records of the module may alias one
spelling to two consts. Another module's const takes the type and value
`other` gives it, its module's interface's (`interfaceConstEnv`), and none
where it has none there. -/
def constProgramWith (pr : Modules.Params) (l3 : L3Params) (p : Program) (m : ModId)
    (decls : List (FileId × DeclView)) (other : ModId → ConstEnv) : ConstProgram :=
  let consts := decls.filter (·.2.kind == .constDecl)
  let items := consts.filterMap fun (f, d) =>
    let sc := NameScope.of pr l3 p m f d
    (cvalueOf sc d.cvalue (d.cvalue.length + 1)).map fun (v, _) =>
      ({ name := d.name, ty := elabTy! sc none d.constTy, value := v } : ConstItem)
  let found := consts.flatMap fun (f, d) =>
    let sc := NameScope.of pr l3 p m f d
    (d.cvalue.filterMap fun | .ident x => some x | _ => none).map fun x =>
      (d.name, x, lookup sc (cvalueIdentUse x d.site))
  let reads : List ((String × String) × String) := found.filterMap fun (c, x, r) =>
    match r with
    | .ok (.target (.decl (.decl n k) _) _) => some ((c, x), if n == m then k else (DeclRef.decl n k).text)
    | _ => none
  let spelled (c x : String) : String := (reads.lookup (c, x)).getD x
  let resolved := found.filterMap fun (c, x, r) =>
    match r with
    | .ok _ => some (c, spelled c x)
    | .error _ => none
  let visible : ConstEnv := found.filterMap fun (_, _, r) =>
    match r with
    | .ok (.target (.decl (.decl n k) _) _) =>
      if n == m then none
      else ((other n).find? (·.1 == k)).map fun (_, t, v) => ((DeclRef.decl n k).text, t, v)
    | _ => none
  let declared := found.flatMap fun (_, x, r) =>
    match r with
    | .error (.absent cs) => cs.map fun c => (x, c.text)
    | _ => []
  { items := items.map fun c => { c with value := c.value.renameIdents (spelled c.name) },
    resolved, visible, declared }

/-- The declarations of a module's interface record, each with that record:
what another module's lookups read of it [MOD-8]. -/
def interfaceDecls (p : Program) (n : ModId) : List (FileId × DeclView) :=
  (Modules.inventory p n).filter fun (f, _) => Modules.isInterface f || p.isBundleModule n

/-- The values of module `n`'s interface consts, each with its type: CONST-2's
evaluation of the consts its interface record declares, their IDENTs looked
up in that record, which sees no implementation record [MOD-3], and the
consts of the modules it names taken from their interfaces in turn. A lookup
into another module follows a row of the graph, whose dependencies are
earlier rows [MOD-1], so the chain visits distinct registered modules and
a bundle's own module: `interfaceDepth` bounds it. -/
def interfaceConstEnv (pr : Modules.Params) (l3 : L3Params) (p : Program) (inv : Inventory) :
    Nat → ModId → ConstEnv
  | 0, _ => []
  | depth + 1, n =>
    let cp := constProgramWith pr l3 p n (interfaceDecls p n) (interfaceConstEnv pr l3 p inv depth)
    evalConsts inv cp.visible cp.items

/-- The depth of `interfaceConstEnv` for CONST-2: the rows of every graph
and one more. It reads no source record, so a check given only a module's
own records and the interfaces it may read takes the same depth as the
whole program. It can be less than the number of records; only a graph
that MOD-1 rejects can hold a chain it cuts. -/
def interfaceDepth (p : Program) : Nat :=
  (p.graphs.map fun g => g.2.rows.length).sum + 1

/-- A module's const program for CONST-2: the consts of its inventory, other
modules' consts taken from their interfaces alone, and the const items that
typing found written (`TState.constWrites`): an assignment's target or an
argument at a reference parameter whose row writes it, rooted at a const
item, each with its site. -/
def constProgramOf (pr : Modules.Params) (l3 : L3Params) (p : Program) (inv : Inventory) (m : ModId)
    (written : List (String × Site)) : ConstProgram :=
  { constProgramWith pr l3 p m (Modules.inventory p m) (interfaceConstEnv pr l3 p inv (interfaceDepth p)) with
    writes := written.map (·.1) }

/-! ## The judgments of a module -/

/-- Whether a const item has no value to judge: its declared type does not
read, or a construction it writes has a list that does not read or a nominal
type with a field whose declared type does not. Each has its own report where
it is written, at CONST-2's stage. A name that finds no constructor is reported
at an earlier stage, and its item stays. -/
def constUnjudged (sc : NameScope) (inv : Inventory) : Bool :=
  (declaredTy sc sc.d.constTy).isNone ||
    sc.d.cvalue.any fun
      | .construct q args member _ =>
        match initializerHead sc q args member with
        | some (.named id _ _ _, _) => (inv.find? id).any fun decl => decl.allFields.any (!·.reads)
        | _ =>
          match typeCallee sc none q member sc.d.site with
          | .ok (some (.construct _ _)) => true
          | _ => false
      | _ => false

/-- A const program without the items that have no value to judge, nor those
that name one of them through some chain of consts, where CONST-2 refuses a
`cvalue`. Its other refusals do not read a value and stay as they are. -/
def ConstProgram.withoutUnjudged (cp : ConstProgram) (inv : Inventory) (unjudged : List String) :
    ConstProgram :=
  match judgeConst2 inv cp with
  | .reject _ _ _ (.constCondition (.noValue _ _)) _ =>
    { cp with items := cp.items.filter fun c =>
        !(constReach cp.items cp.items.length [c.name]).any unjudged.contains }
  | _ => cp

/-- FN-3 checks each raw function token at its own position, even
inside a constructor argument. FN-4 checks the call's refinement. -/
def rawArgsOf (sc : NameScope) (inv : Inventory) (d : DeclView) : List Staged :=
  ((indexed (L3.rawTokens d)).flatMap fun (ordinal, pt, site, q, k, a, rest) =>
    rawArgFaults sc inv pt site q k a rest (d.rawQualifierSites.lookup ordinal) ++
    nestedArgRefinement sc pt ordinal site q k a rest) ++
  d.writtenCalls.flatMap fun (i, c) => rawArgRefinement sc i c

/-- TYPE-8 at a nested signature's type, as at a header's
(`headerType8Faults`). -/
def signatureType8Faults (sc : NameScope) (inv : Inventory) (root : Nat) (parent : Site)
    (position : Option String) (w : TyW) : List Rejection :=
  match formTy sc none parent w with
  | .error _ => []
  | .ok t => headerType8Faults sc inv position root parent w t

/-- Each raw function has a list in rawTokens order, even when nested.
Accumulate each list and the other const type reports in reverse. -/
structure ConstType8 where
  raw : Array (List Rejection) := #[]
  types : List Rejection := []

/-- A fault belongs to the innermost active raw function, if any. -/
def ConstType8.record (seen : ConstType8) (active : List (Nat × Nat × Site))
    (fault : Option Rejection) : ConstType8 :=
  match fault, active with
  | none, _ => seen
  | some r, [] => { seen with types := r :: seen.types }
  | some r, (_, i, _) :: _ => { seen with raw := seen.raw.modify i (r :: ·) }

/-- Only the outermost type has to consume the entire remaining stream. -/
def constType8At (sc : NameScope) (inv : Inventory) (tok : Nat) (site : Site)
    (w : TyW) : Option Rejection :=
  match shapeArgs sc none site false 1 w with
  | .ok ([.ty t], tail) =>
    if tok == 0 && !tail.isEmpty then none
    else type8Fault inv (if tok == 0 then "const parameter" else "type argument") site t
  | _ => none

/-- A const parameter's children can survive a missing sibling or a
projection that drops arguments. Read one prefix at each token, with
the innermost raw function span as the fallback until its list ends. -/
def constType8Faults (sc : NameScope) (inv : Inventory) (root rawStart : Nat) (w : TyW)
    (acc : ConstType8) : ConstType8 :=
  visit 0 [] acc w
where
  visit (tok : Nat) (spans : List (Nat × Nat × Site)) (seen : ConstType8) : TyW → ConstType8
    | [] => seen
    | head :: rest =>
      let active := spans.dropWhile (fun p => p.1 <= tok)
      let parent := (active.head?.map (·.2.2)).getD sc.d.site
      match head with
      | .fnArg _ k a =>
        let i := seen.raw.size
        let site := (sc.d.rawArgSites.lookup (rawStart + i)).getD (sc.d.sitesAt root tok parent).argument
        let tail := ((takeItems (rest.length + 1) (a + k) rest).map fun p => p.2.length).getD 0
        let stop := tok + 1 + rest.length - tail
        visit (tok + 1) ((stop, i, site) :: active) { seen with raw := seen.raw.push [] } rest
      | _ =>
        let site := (sc.d.sitesAt root tok parent).argument
        visit (tok + 1) active (seen.record active (constType8At sc inv tok site (head :: rest))) rest

-- spec TYPE-8 acc21b2701511f6b
-- spec TYPE-8 7a5b27870c590870
-- spec TYPE-8 616a256b916854d6
/-- TYPE-8 for written items beyond the declaration parameters, results and
fields that `headerFaults` judges. Function formals and interface members
use each signature type's position. A const parameter contributes its whole
declared type, and a const item contributes its type arguments.
An explicit type argument is judged whole. An item with no
elaborated type of its own contributes no form here. A group's lists are
judged where written. Inside a const parameter the written type's site
takes precedence over the enclosing function argument's site. -/
def writtenType8Faults (sc : NameScope) (inv : Inventory) : List Staged :=
  let d := sc.d
  let semantic (rs : List Rejection) : List Staged := rs.map fun r => (Modules.Stage.semantic, r)
  let judge (position : Option String) (item : Point × TyW × Site) : List Staged :=
    let (pt, w, site) := item
    match formTy sc pt site w with
    | .ok t => semantic (type8Faults inv position site t)
    | .error _ => []
  let start := d.constHeaderPrefix.length
  let signatures := (Modules.indexed d.signatureTypeRoots).flatMap fun (i, site, p, isResult) =>
    let position := if isResult then some "result" else type8ParameterPosition p
    semantic (signatureType8Faults sc inv (start + i) site position p.ty)
  -- In writtenTypes the const parameters follow the value parameters
  -- and results. Replace just their interval in rawTokens with the
  -- reports from the indexed walk, preserving all other ordinals.
  let formals := d.header.generics.filter (·.kind == "const")
  let rawStart := if formals.isEmpty then 0 else
    ((d.header.params ++ d.header.results).flatMap fun p => L3.rawIn none d.site p.ty).length
  let constStart := d.constHeader.length + d.applicationRoots.length
  let checked : ConstType8 := (indexed formals).foldl (fun acc (i, g) =>
    constType8Faults sc inv (constStart + i) rawStart g.ty acc) {}
  let raw := L3.rawTokens d
  let atSite (pt : Point) (s : Site) (items : List TyW) : List (Point × TyW × Site) :=
    items.map fun w => (pt, w, s)
  let whole : List (Point × TyW × Site) :=
    d.writtenCalls.flatMap (fun (i, c) => atSite (some i) c.site (c.bare ++ c.targs)) ++
    (indexed d.stmts).flatMap (fun (i, s) =>
      match s.kind with
      | .letDestr _ bare _ _ _ _ => atSite (some i) s.site bare
      | _ => []) ++
    atSite none d.site ((d.bindsTo.map Prod.snd).getD []) ++
    d.entries.flatMap (fun e => atSite none e.site e.targs) ++
    d.initializerCalls.flatMap (fun c => atSite none c.site c.bare)
  let rawFaults (tokens : List (Point × Site × Modules.Path × Nat × Nat × TyW)) :=
    tokens.flatMap fun (pt, site, _, k, a, rest) =>
      (atSite pt site (((fnArgumentItems k a rest).map fun (_, items, _) => items).getD [])).flatMap
        (judge (some "type argument"))
  whole.flatMap (judge (some "type argument")) ++ rawFaults (raw.take rawStart) ++
    semantic (checked.raw.toList.flatMap List.reverse) ++ rawFaults (raw.drop (rawStart + checked.raw.size)) ++
    signatures ++ semantic checked.types.reverse ++
    (if d.constTy.isEmpty then [] else judge none (none, d.constTy, d.site))

/-- Check one type's own arguments in their written order, before elaboration
separates the type, const and function arguments. -/
def typeApplicationFault (sc : NameScope) (pt : Point) (site : Site)
    (q : Modules.Path) (items : List TyW) : Option Staged :=
  let use := typeNameUse q pt site
  match lookup sc use with
  | .error miss => (missRejection use miss).map fun r => (Modules.Stage.resolution, r)
  | .ok found => do
    let actual ← argumentKinds sc pt site items
    let (name, ks, runtime) := match namedTy found [] sc with
      | .named id .. =>
        -- The identity also fixes the header of a host type. An
        -- incomplete inventory may have only the written declaration.
        let ks := (L3.nominalHeader sc id).getD ((nominalParams sc q pt).map L3.kindOf)
        (id.text, ks, hasRuntimeCapacity id)
      | .run .. => (q.text, [L3.Kind.ty], false)
      | _ => (q.text, [], false)
    if actual == ks || (actual ++ [.const] == ks && runtime) then none
    else some (Modules.Stage.semantic, condRej "FN-2" 1 site
      [name, s!"{ks.map L3.Kind.text}", s!"{actual.map L3.Kind.text}"])

theorem typeApplicationStage (sc : NameScope) (pt : Point) (site : Site) (q : Modules.Path)
    (items : List TyW) (x : Staged) (h : typeApplicationFault sc pt site q items = some x) :
    x.1 = .resolution ∨ x.1 = .semantic := by
  simp only [typeApplicationFault] at h
  split at h
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact .inl rfl
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, h⟩ := h
    repeat' first
      | contradiction
      | exact .inr (congrArg Prod.fst (Option.some.inj h).symm)
      | dsimp only at h
      | split at h

def introductionFault (sc : NameScope) (site : Site) (r : DeclRef) (q : Modules.Path)
    (k : Nat) (rest : TyW) : Option Staged :=
  match (takeItems (rest.length + 1) k rest).bind fun (its, _) => introductionOf sc r its with
  | some _ => none
  | none => some (.semantic, condRej "FN-3" 3 site [q.text, "the application names no introduction in scope"])

-- spec FN-3 df847661210f258a
/-- Inspect every head in prefix order, including a type with no
arguments. A binding and a constructor have their own rules at the root.
Below them each nominal takes FN-2 and a forwarded group takes FN-3. -/
def applicationFaults (sc : NameScope) (d : DeclView) : List Staged :=
  let isTypeRoot := d.isTypeRoot
  (Modules.indexed d.constRoots).flatMap fun (root, pt, t, site) =>
    (List.range t.length).filterMap fun j =>
      match t.drop j with
      | .name q k :: rest =>
        -- The binding declares which interface it implements. Only
        -- its arguments can forward an introduction.
        if root == 0 && j == 0 && d.bindsTo.isSome then none else
        match groupTarget sc pt site q with
        | some (.iface r _) =>
          introductionFault sc (d.sitesAt root j site).argument r q k rest
        | some (.binding ..) =>
          if k == 0 then none else
            some (Modules.Stage.semantic, condRej "FN-3" 3 (d.sitesAt root j site).argument
              [q.text, "a binding name takes no arguments"])
        | none =>
          if j == 0 && !isTypeRoot root then none else
          (takeItems (rest.length + 1) k rest).bind fun (items, _) =>
            typeApplicationFault sc pt (d.sitesAt root j site).argument q items
      | _ => none

/-- FN-2 condition 2 at one written nominal whose kinds already agree
with the header condition 1 compares (`typeApplicationFault`): each type
argument admitted by its parameter's bound, judged in the writing
declaration's bounds by `boundFaults` (`judgedArgs`). -/
def typeApplicationBounds (cx : TCtx) (pt : Point) (site : Site)
    (q : Modules.Path) (items : List TyW) : List Rejection :=
  match lookup cx.sc (typeNameUse q pt site), judgedArgs cx.sc pt site items with
  | .ok found, some xs =>
    match namedTy found [] cx.sc with
    | .named id .. =>
      -- The identity's parameters, whose kinds are `nominalHeader`
      -- (`L3.nominalHeader_params`), or the written ones without it.
      let ps := (L3.nominalParamsOf cx.sc id).getD (nominalParams cx.sc q pt)
      let actual := xs.map XArg.kindOf
      if actual == ps.map L3.kindOf || (actual ++ [.const] == ps.map L3.kindOf && hasRuntimeCapacity id) then
        boundFaults cx site ps xs
      else []
    | _ => []
  | _, _ => []

/-- FN-2 condition 2 at one written interface application: each type argument
admitted by the bound of the interface's parameter. `bindingFaults` and
`applicationFaults` judge the kinds, and where they differ nothing is judged
here. -/
def interfaceApplicationBounds (cx : TCtx) (pt : Point) (site : Site)
    (q : Modules.Path) (items : List TyW) : List Rejection :=
  match judgedArgs cx.sc pt site items with
  | some xs =>
    let ps := nominalParams cx.sc q pt
    if xs.map XArg.kindOf == ps.map L3.kindOf then boundFaults cx site ps xs else []
  | none => []

/-- FN-2 condition 2 at each nominal head that `applicationFaults` reads for
condition 1 and at each interface application, the one a binding implements
included, at the same site. A binding reports the nominals its own
application writes, whether or not a use expands it. -/
def applicationBoundFaults (sc : NameScope) (inv : Inventory) (d : DeclView) : List Staged :=
  let cx : TCtx := { sc, inv, bounds := boundsOf sc sc.d }
  let isTypeRoot := d.isTypeRoot
  let reports := (Modules.indexed d.constRoots).flatMap fun (root, pt, t, site) =>
    (List.range t.length).flatMap fun j =>
      match t.drop j with
      | .name q k :: rest =>
        if j == 0 && !isTypeRoot root then [] else
        match groupTarget sc pt site q, takeItems (rest.length + 1) k rest with
        | none, some (items, _) =>
          -- A binding's own head names an interface; `bindingFaults` reports one that does not.
          if root == 0 && j == 0 && d.bindsTo.isSome then []
          else typeApplicationBounds cx pt (d.sitesAt root j site).argument q items
        | some (.iface ..), some (items, _) =>
          interfaceApplicationBounds cx pt (d.sitesAt root j site).argument q items
        | _, _ => []
      | _ => []
  reports.map fun r => (Modules.Stage.semantic, r)

/-- A constructor in a cvalue has the same receiving declaration as
a construction in a statement. Check the complete ordered argument
kinds before projecting to the types and constants used by CONST-2, and
the variant it writes with those of its enum (`variantFault`). -/
def initializerArgumentFaults (sc : NameScope) (inv : Inventory) : List Staged :=
  let cx := TCtx.of sc inv
  sc.d.initializerCalls.flatMap fun c =>
    let (found, st) := Id.run ((resolveCallee cx none c).run {})
    match found with
    | some (.construct id _) =>
      -- applicationFaults and constResolution report the written uses.
      (match argumentKinds sc none c.site c.bare with
      | none => []
      | some actual =>
        match L3.constructionHeader sc id with
        | some header =>
          match constructionFault c id header actual with
          | some r => [(Modules.Stage.semantic, r)]
          | none => []
        | none => []) ++ (variantFault inv c id).toList.map fun r => (Modules.Stage.semantic, r)
    | _ => st.staged

/-- Elaboration also encounters const names, with the entire enclosing
item as its site. Use the occurrence-level resolution reports once in
both the application premise and the module judgment. -/
def argumentReports (sc : NameScope) (inv : Inventory) (typed : List Staged) : List Staged :=
  let coarse := typed ++ groupFaults sc sc.d ++ (applicationFaults sc sc.d ++ applicationBoundFaults sc inv sc.d) ++
    sc.d.entries.flatMap (entryArgumentFaults sc inv) ++ bindingFaults sc sc.d ++ entryFaults sc sc.d ++
    rawArgsOf sc inv sc.d ++ initializerArgumentFaults sc inv ++ writtenType8Faults sc inv
  let names := constResolution sc
  (coarse.filter fun (stage, r) => !(stage == .resolution && r.rule == "CONST-1" &&
    names.any fun (_, precise) => precise.payload == r.payload)) ++ names

/-- The components of the resolution and semantic stages, before filtering.
Their boundaries let a transport proof account for each report once.
`constants` is CONST-2 of every const item, and `judged` CONST-2 without the
items that have no value to judge (`constUnjudged`). -/
structure ModuleChecks where
  perDecl : List Staged
  bindings : List Staged
  layout : List Staged
  constants : List Staged
  judged : List Staged
  recursion : List Staged

/-- The CONST-2 reports. A type that does not read because of what its own
module writes has a report in `perDecl`, or in `bindings` where it names a
member of a binding on a cycle. Without either, every const item is judged. -/
def ModuleChecks.const2 (c : ModuleChecks) : List Staged :=
  if c.perDecl.isEmpty && c.bindings.isEmpty then c.constants else c.judged

def ModuleChecks.staged (c : ModuleChecks) : List Staged :=
  c.perDecl ++ c.bindings ++ c.layout ++ c.const2 ++ c.recursion

/-- A module with no report has none of CONST-2 on every const item. -/
theorem ModuleChecks.constants_nil {c : ModuleChecks} (h : c.staged = []) : c.constants = [] := by
  simp only [ModuleChecks.staged, List.append_eq_nil_iff] at h
  obtain ⟨⟨⟨⟨per, bindings⟩, _⟩, consts⟩, _⟩ := h
  rw [ModuleChecks.const2, per, bindings] at consts
  exact consts

/-- CONST-2's report on a const program of the declarations `ds`, with the
sites `written` of the targets and arguments that write a const item. -/
def constReports (inv : Inventory) (ds : List (FileId × DeclView)) (written : List (String × Site))
    (cp : ConstProgram) : List Staged :=
  let constSite (name : String) : Site :=
    ((ds.find? fun (_, d) => d.kind == .constDecl && d.name == name).map (·.2.site)).getD default
  match judgeConst2 inv cp with
  | .reject rule st at_ payload repair =>
    -- the site its condition names: the IDENT's use, the const item, the
    -- `cvalue`'s item, or the target or argument that writes a const item
    let site : Site := match payload with
      | .lookup x _ _ _ =>
        ((ds.find? fun (_, d) => d.kind == .constDecl && d.cvalue.contains (.ident x)).map (·.2.site)).getD default
      | .constCondition (.typeNotAdmitted n _) => constSite n
      | .constCondition (.cycle n) => constSite n
      | .constCondition (.noValue _ _) =>
        ((firstFaultItem inv (evalConsts inv cp.visible cp.items) cp.items).map fun (c, _) => constSite c.name).getD default
      | .constCondition (.written _) => (written.head?.map (·.2)).getD default
      | _ => default
    [(st, { rule, site, payload := [at_, reprStr payload], repair := repair.map reprStr })]
  | _ => []

theorem constReports_nil {inv : Inventory} {ds : List (FileId × DeclView)}
    {written : List (String × Site)} {cp : ConstProgram} :
    constReports inv ds written cp = [] ↔ judgeConst2 inv cp = .accept := by
  unfold constReports
  dsimp only
  cases judgeConst2 inv cp <;> simp

-- spec CONST-1 e97b2787941f539c
/-- CONST-1's condition 5 on the const parameters a declaration writes: each
is declared with an integer type. A type that does not read is no integer
type; one whose reading already has a report keeps that report alone. -/
def constParamFaults (sc : NameScope) : List Staged :=
  (sc.d.header.generics.filter (·.kind == "const")).flatMap fun g =>
    let fault : List Staged := [(.semantic, condRej "CONST-1" 5 (g.site.getD sc.d.site)
      [g.name, argumentSpelling g.ty])]
    match elabTy sc none sc.d.site g.ty with
    | .ok t => if t.intRange?.isSome then [] else fault
    | .error none => fault
    | .error (some _) => []

/-- `inv` is the inventory of the nominal declarations `nominals`, which
also supply TYPE-2's starts and source fields; `order` ranks their records
as the bound unit does. -/
def moduleChecks (pr : Modules.Params) (l3 : L3Params) (p : Program) (m : ModId)
    (inv : Inventory) (nominals : List (ModId × FileId × DeclView)) (order : FileId → Nat) :
    ModuleChecks :=
  let ds := moduleDecls p m
  let scopes := ds.map fun (f, d) => (NameScope.of pr l3 p m f d, d)
  let typedAll := scopes.map fun (sc, d) => (sc, d, typeDeclState sc inv)
  -- One table answers every placement question of the module.
  let places := placeSummaries inv
  let perDecl := typedAll.flatMap fun (sc, d, st, cx) =>
    let consts := (d.constSlots sc).flatMap ConstSlot.faults
    let t9 := (placementReportsIn inv places (type9QuestionsIn sc cx places)).map
      fun r => (Modules.Stage.semantic, r)
    argumentReports sc inv st.staged ++ consts ++ t9 ++ constParamFaults sc
  let cycles := (layoutCycleFaults pr l3 p inv nominals order m).map fun r => (Modules.Stage.semantic, r)
  let written := typedAll.flatMap fun (_, _, st, _) => st.constWrites
  let cp := constProgramOf pr l3 p inv m written
  let unjudged := (scopes.filter fun (sc, d) => d.kind == .constDecl && constUnjudged sc inv).map (·.2.name)
  let fn6 := L3.WrittenGraph.faults (L3.WrittenGraph.build pr l3 p [m]) m
  ⟨perDecl, bindingCycles scopes, cycles, constReports inv ds written cp,
    constReports inv ds written (cp.withoutUnjudged inv unjudged), fn6⟩

/-- The original program's staged reports, with its own inventory. The
judgments read the module's input instead (`ModuleInput.checks`), and
`ModuleReportSources` carries a passing verdict of theirs to this list. -/
def moduleStaged (pr : Modules.Params) (l3 : L3Params) (p : Program) (m : ModId) : List Staged :=
  (moduleChecks pr l3 p m (Inventory.ofProgram pr l3 p) p.nominals p.unitOrdinal).staged

/-- A declaration without the view fields typing fills (`typedDecl`). -/
def Modules.DeclView.untyped (d : DeclView) : DeclView := { d with typing := [] }

def Modules.ItemView.untyped : Modules.ItemView → Modules.ItemView
  | .decl d => .decl d.untyped
  | it => it

/-- A record without what typing gives: its declarations' typed view fields
and the uses whose owner typing gives, the field selections, constructions
and destructurings; the paths it writes stay. -/
def Modules.RecordView.untyped (r : Modules.RecordView) : Modules.RecordView :=
  { r with items := r.items.map Modules.ItemView.untyped, uses := r.uses.filter fun u => u.kind.path?.isSome }

/-- A program as written, before typing fills its view: what chapter 6's
judgments read. -/
def Modules.Program.untyped (p : Program) : Program :=
  { p with records := p.records.map fun (f, r) => (f, r.untyped) }

namespace L3

def boundaryScope (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) :
    DeclRef → Option NameScope
  | .decl m n => inventoryScope pr l3 p m n (· == .func)
  | .prel _ => none

/-- A definition supplies the whole body. Otherwise the same callable
declaration used by the caller supplies the signature [MOD-8]. -/
def instanceScope (pr : Modules.Params) (l3 : L3Params) (p : Program) (r : DeclRef) : Option NameScope :=
  match Modules.definitionOf p r with
  | some (m, f, d) => some (NameScope.of pr l3 p m f d)
  | none => boundaryScope pr l3 p r

end L3

-- spec MSR-6 f3c77a8d2eaec084
-- spec CONST-1 afec5bc5d48c3685
/-- The conditions judged at a concrete instance of a function: each const
argument of its expanded signature or body that names a const generic, evaluated with the
instance's const arguments, under `const-reject` [CONST-1]; a const generic
is fixed at instantiation, so the instance reads a mathematical constant.
And TYPE-9 at the instance: a type argument takes every place its parameter
takes in the instantiated function's signature and typed body. -/
def chapter6InstanceCheck (pr : Modules.Params) (l3 : L3Params) (typed : Program) (i : Inst) : List Rejection :=
  -- As in chapter6Judgments (ExpansionLimit.lean), look up and type the written declaration.
  -- Derived calls belong to the walk that selected this instance.
  let p := typed.untyped
  match L3.instanceScope pr l3 p i.fn with
  | none => []
  | some sc =>
    let inv := Inventory.ofProgram pr l3 p
    match instanceArgs inv (typeBinders sc.d.header.generics).length i.tys, instanceFns inv i.fns with
    | some (σ, ρ), some φ =>
      let places := placeSummaries inv
      L3.constQuestions sc ρ ++
        placementReportsIn inv places (declarationQuestions (typeDecl sc inv).2 places (some (σ, ρ, φ)) [])
    | _, _ => []

/-! ## The view fields typing fills -/

/-- A prelude signature's written type as an operation's declared result
type: a generic binder of `gens` by its position, a primitive or a named type
by its spelling, and a decimal const argument by its value. -/
def declaredRef (gens : List String) (t : TyW) : TyRef :=
  t.filterMap fun
    | .prim kw => some (.head kw 0)
    | .name q k =>
      match q.single? with
      | some n =>
        if k == 0 && gens.contains n then (gens.findIdx? (· == n)).map TyTok.param else some (.head n k)
      | none => some (.head ((q.comps.getLast?).getD "") k)
    | .const ⟨.name n, none⟩ => (gens.findIdx? (· == n)).map TyTok.param
    | .const ⟨.num v, none⟩ => some (.const v)
    | _ => none

/-- A call's type arguments, type then const, as part L13 holds them. -/
def callRefs (nt : Nat) (xs : List XArg) : List TyRef :=
  (XArg.types xs).map (·.toTyRef nt) ++ (XArg.consts xs).map (CArg.toTyRef nt)

mutual
/-- The function arguments of a resolved list (`resolveFns`) as part L13's
view holds them. Build each binding member's subtree once per call at this
type parameter count, keeping every occurrence in its original position.
The origin is local to this projection and does not enter the call. -/
def fnArgsOf (nt : Nat) : List XArg → StateM (List (EntryId × FnArg)) (List FnArg)
  | [] => pure []
  | x :: xs => fnArgOnto nt (fun _ => fnArgsOf nt xs) x
termination_by structural xs => xs

/-- Project one argument before the remaining siblings so later uses
see the memo populated by this argument and its children. -/
def fnArgOnto (nt : Nat) (tail : Unit → StateM (List (EntryId × FnArg)) (List FnArg)) :
    XArg → StateM (List (EntryId × FnArg)) (List FnArg)
  | .formal k => do return .formal k :: (← tail ())
  | .entry r ys origin => do
    let memo ← get
    if let some arg := origin.bind (fun key => memo.lookup key) then
      return arg :: (← tail ())
    let children ← fnArgsOf nt ys
    let arg := FnArg.ref r (callRefs nt ys) children
    if let some key := origin then modify fun entries => (key, arg) :: entries
    return arg :: (← tail ())
  | _ => tail ()
termination_by structural x => x
end

/-- The callee a call resolves to. Resolution reads the scope of its context
alone, so no inventory, bound or local type is needed. -/
def calleeOf (sc : NameScope) (pt : Point) (c : CallW) : Option CalleeIs :=
  (Id.run ((resolveCallee { sc, inv := ⟨[]⟩, bounds := [] } pt c).run {})).1

/-- A resolved source or prelude call with all the arguments it supplies. -/
def functionView (sc : NameScope) (nt i : Nat) (c : CallW) : Option Callee := do
  let xs ← (resolveFns sc (some i) c.site c.targs).run' []
  return .func c.callee (callRefs nt xs) ((fnArgsOf nt xs).run' [])

-- spec FN-5 0bd8ed50fedcde08
/-- The callee a call names, as part L13's view holds it: a function path
with its type arguments, type arguments then const arguments, and its
function arguments, each resolved where the call writes it (`resolveFns`)
with its own at every depth; a function parameter by position; or a
construction record or other operation with its declared result type. -/
def calleeView (sc : NameScope) (nt : Nat) (i : Nat) (c : CallW) : Option Callee :=
  match calleeOf sc (some i) c with
  | some (.formal g) => ((fnBinders sc).findIdx? (· == g.name)).map Callee.formal
  | some (.member r iface name) =>
    match memberApp sc r c, (Modules.indexed iface.members).find? (·.2.name == name) with
    | .ok (gi, _), some (j, mem) =>
      ((fnBinders sc).findIdx? (· == s!"#{gi}.{j} {mem.name}")).map Callee.formal
    | _, _ => none
  | some (.source ..) => functionView sc nt i c
  | some (.prelude n) =>
    if sc.l3.exchange n then functionView sc nt i c
    else match sc.l3.opKind n with
      | none => functionView sc nt i c
      | some k =>
        let declared := match sc.l3.prelSig n with
          | some s => (s.results.head?.map fun x => declaredRef (genericBinders s.generics) x.ty).getD []
          | none => []
        some (.op k declared)
  | some (.op _) => some (.op .other [])
  | some (.construct ..) | none => none

/-- Whether a written argument is a type, not a const or function argument. -/
def isWrittenType (t : TyW) : Bool :=
  match t.head? with
  | some (.prim _) | some (.name _ _) | some .run => true
  | _ => false

/-- Every type one root of a declaration writes (`constRoots`), each at the
site of the token that heads it: type arguments and those of a function
argument at every depth. A part of a written type that no token inside it
writes, which an alias or a group's expansion supplies, is given at that
type's own site. One that does not read in full is given by its shape
(`formTy`). `typed` says whether the root's first token heads a type. -/
def writtenParts (sc : NameScope) (nt root : Nat) (typed : Bool) (item : ConstRoot) : List (TyRef × Site) :=
  let (pt, w, site) := item
  let typeAt (w : TyW) (j : Nat) : Option (Ty × TyW) :=
    match takeItems (w.length + 1) 1 (w.drop j) with
    | some ([t], _) => if isWrittenType t then (formTy sc pt site t).toOption.map (·, t) else none
    | _ => none
  (List.range w.length).flatMap fun j =>
    if j == 0 && !typed then [] else
    match typeAt w j with
    | none => []
    | some (ty, t) =>
      let refs (ty : Ty) : List TyRef := ty.withArgs.map (·.toTyRef nt)
      let inner := (List.range (t.length - 1)).flatMap fun k => (((typeAt t (k + 1)).map fun x => refs x.1).getD [])
      ((refs ty).filter fun x => x == ty.toTyRef nt || !inner.contains x).map (·, (sc.d.sitesAt root j site).argument)

/-- The result that a route without a binder names: the one whose type has the
variant. There is none where no type or more than one has it, which [REL-5]
refuses. -/
def routedResult (inv : Inventory) (variant : String) (results : List MT) : Option MT :=
  let has : MT → Bool
    | .owned t => (enumOf inv t).any fun e => e.2.variants.any fun (x : Variant) => x.name == variant
    | _ => false
  match results.filter has with
  | [t] => some t
  | _ => none

/-- The binding is the one at the clause, including at a block's end.
Only constants still need a lookup outside the captured scope. -/
def selectionRoot (cx : TCtx) (a : Modules.SelectionW) : Option MT :=
  let sc := cx.sc
  match a.base with
  | .parameter p => some (paramMT sc p)
  | .routed results v => routedResult cx.inv v (results.map (paramMT sc))
  | .localAt i scope => (cx.locals.lookup (a.name, some i, .block scope)).map (·.mt)
  | .invariantSelf =>
    some (.owned (.named (.ofRef sc.p.stdRoot (.decl sc.m sc.d.name))
      ((List.range (typeBinders sc.d.header.generics).length).map .param)
      ((List.range (constBinders sc.d.header.generics).length).map .param)
      ((List.range (fnBinders sc).length).map .param)))
  | .constant =>
    match lookup sc (placeBaseUse { base := a.name, site := a.site } none) with
    | .ok f => (foundTy cx f).map (·.mt)
    | .error _ => none

/-- What a name that is no field selects where a field can follow it: a part
of a window [WIN-2], the pages of a run or every segment's elements [REF-4].
A page is a run, so a subscript of the pages gives one. A measure has no
fields. -/
def selectionPart (inv : Inventory) (t : Ty) (x : String) : Option Ty :=
  if windowParts.contains x && isWindow inv t then
    if x == "next" || x == "last" then elementType inv t else (elementType inv t).map (.run false)
  else if x == "pages" && hasPages inv t then (elementType inv t).map fun e => .run true (.run false e)
  else if x == "all" && hasSegments inv t then (elementType inv t).map (.run false)
  else none

/-- Preserve every resolved prefix. A failed lookup gives no evidence
that a field is private. -/
def selectionFields (inv : Inventory) (std : Modules.DirId) (role : Modules.Role) :
    Option MT → List Modules.SelectionStep → List Modules.Use
  | some (.ref k), .deref :: rest =>
    selectionFields inv std role ((MT.ref k).referent?.map .owned) rest
  | some (.owned t), .index :: rest =>
    selectionFields inv std role (some (.owned (subscriptType inv false false t))) rest
  | some (.owned t), .range :: rest =>
    selectionFields inv std role ((rangeReference inv t).map .owned) rest
  | some (.owned t), .field v x site :: rest =>
    match fieldOf inv t x v with
    | some (ft, _, owner) =>
      { kind := .field (owner.toRef std) v x, role, site } ::
        selectionFields inv std role (some (fieldMode inv t x v ft)) rest
    | none => if v.isSome then [] else selectionFields inv std role ((selectionPart inv t x).map .owned) rest
  | _, _ => []

def selectionUses (cx : TCtx) (paths : List Modules.SelectionW) : List Modules.Use :=
  Modules.dedup (paths.flatMap fun a => selectionFields cx.inv cx.sc.p.stdRoot a.role (selectionRoot cx a) a.steps)

-- spec TYPE-5 60482e857a13aa07
/-- The view fields typing gives a declaration in this module, and the uses
whose owner typing gives: every type it writes, each type argument
included; for a function, whether or not its body has statements, the calls
its body writes, each callee with its written arguments, and the types of its
parameters, its results and every value its body evaluates, binds or releases
(`valueTypes`); and the field selections, constructions and destructurings its
body writes. -/
def typedDecl (pr : Modules.Params) (l3 : L3Params) (inv : Inventory) (p : Program) (m : ModId) (f : FileId)
    (d : DeclView) : Modules.DeclTyping :=
  let sc := NameScope.of pr l3 p m f d
  let nt := (typeBinders d.header.generics).length
  let isTypeRoot := d.isTypeRoot
  -- The binding's own head names an interface.
  let written := Modules.dedup ((Modules.indexed d.constRoots).flatMap fun (root, item) =>
    writtenParts sc nt root (isTypeRoot root && !(root == 0 && d.bindsTo.isSome)) item)
  if d.kind = .func then
    let typing := typeDeclState sc inv
    let calls := d.writtenCalls.filterMap fun (i, c) =>
      (calleeView sc nt i c).map fun ce => ({ callee := ce, site := c.site } : CallView)
    { calls, types := Modules.dedup ((valueTypes typing.2).map (·.toTyRef nt)), written,
      uses := typing.1.uses ++ selectionUses typing.2 d.selections }
  else { written, uses := selectionUses (TCtx.of sc inv) d.selections }

def Modules.Program.readers (p : Program) (f : FileId) : List ModId :=
  p.unitModules.filter fun m => (p.recordsOf m).contains f

/-- Every module reading the file types the original declaration in its
own scope. Files outside the unit keep their original records. -/
def fillDecl (pr : Modules.Params) (l3 : L3Params) (inv : Inventory) (p : Program)
    (f : FileId) (ms : List ModId) (d : DeclView) : DeclView :=
  { d with typing := ms.map fun m => (m, typedDecl pr l3 inv p m f d) }

def typedRecord (pr : Modules.Params) (l3 : L3Params) (inv : Inventory) (p : Program)
    (f : FileId) (r : Modules.RecordView) : Modules.RecordView :=
  let ms := p.readers f
  if ms.isEmpty then r else r.mapDecls (fillDecl pr l3 inv p f ms)

/-- A program with every module's typing-given view fields filled in. -/
def Modules.Program.typed (pr : Modules.Params) (l3 : L3Params) (p : Program) : Program :=
  let inv := Inventory.ofProgram pr l3 p
  { p with records := p.records.map fun (f, r) => (f, typedRecord pr l3 inv p f r) }

end Kernel
