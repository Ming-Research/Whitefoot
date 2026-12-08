import Whitefoot.Typing
import Whitefoot.Equality

/-!
# Generics and const arguments (part L3)

FN-3's interface and binding groups, FN-4's refinement of a supplied
function against its formal, FN-6's finite instantiation over the written
dependency graph, and CONST-1's const arguments: their names' types, their
mode words, and their exact evaluation under `const-reject`, where they are
written and, for one that names a const generic, at each instance.
-/

namespace Kernel

open Modules (genericBinders Program ModId FileId DeclView Site Rejection StmtW StmtKind Param FnSigW PlaceW AtomW ExprW CallW
  TyW WTok ConstW CTerm Target DeclRef Sig MemberView BindEntry STok Generic indexed)

/-! ## The calls a body writes -/

/-- Every call a statement writes, in written order: an expression's call
and a binder list's or an expression statement's. -/
def Modules.StmtW.calls (s : StmtW) : List CallW :=
  let ofExpr : ExprW → List CallW := fun
    | .call c => [c]
    | _ => []
  match s.kind with
  | .letE _ e | .letProp _ e | .give e | .assign _ e _ => ofExpr e
  | .letList _ c | .call c => [c]
  | .ret es => es.flatMap ofExpr
  | .ifS e _ _ | .matchS e _ => ofExpr e
  | _ => []

/-- The calls a declaration's body writes, each with the statement it is in. -/
def Modules.DeclView.writtenCalls (d : DeclView) : List (Nat × CallW) :=
  (indexed d.stmts).flatMap fun (i, s) => s.calls.map fun c => (i, c)

/-! ## CONST-1 -/

/-- The integer type of each parameter of a generic list that takes a const
argument, in order, `none` for one that takes a type or a function. -/
def constParamTys (sc : Scope) (gs : List Generic) : List (Option Ty) :=
  (gs.filter (·.kind != "interface")).map fun g =>
    if g.kind == "const" then some (elabTy! sc none g.ty) else none

-- spec CONST-1 4a66afa32ec8f36c
/-- The parameters a type name's arguments are written for, as the parameter
types of const parameters: a source nominal's generic list read in its own
scope, and a prelude or host form's const parameters, each a capacity of
type `u64`, after its type parameters. -/
def nominalParamTys (sc : Scope) (q : Modules.Path) (pt : Point) : List (Option Ty) :=
  match lookup sc (typeNameUse q pt default) with
  | .ok (.target (.decl r d) _) =>
    match declSource sc.p r with
    | some (m, f) => constParamTys (Scope.of sc.pr sc.l3 sc.p m f d) d.header.generics
    | none => []
  | .ok (.target (.prelude n _) _) =>
    match Prelude.decls.find? (·.1 == .prelude n) with
    | some (_, decl) => decl.tparams.map (fun _ => none) ++ (List.range decl.cparams).map fun _ => some Ty.u64
    | none => []
  | _ => []

/-- Each const argument a written type writes, with the type of the
parameter it is written for. -/
def constSlots (sc : Scope) (pt : Point) : Nat → Option Ty → TyW → List (ConstW × Option Ty) × TyW
  | 0, _, ts => ([], ts)
  | _ + 1, _, [] => ([], [])
  | fuel + 1, p, tok :: rest =>
    match tok with
    | .const c => ([(c, p)], rest)
    | .name q k =>
      let ps := nominalParamTys sc q pt
      (List.range k).foldl (fun (acc : List (ConstW × Option Ty) × TyW) j =>
        let r := constSlots sc pt fuel (ps.getD j none) acc.2
        (acc.1 ++ r.1, r.2)) ([], rest)
    | .run => constSlots sc pt fuel none rest
    | .fnArg _ k =>
      (List.range k).foldl (fun (acc : List (ConstW × Option Ty) × TyW) _ =>
        let r := constSlots sc pt fuel none acc.2
        (acc.1 ++ r.1, r.2)) ([], rest)
    | .prim _ => ([], rest)

/-- Every const argument a declaration writes, with its parameter's type, its
point and its site: in its header's and fields' types, in its body's written
types, and in its calls' written arguments, each for the callee's
parameter. -/
def Modules.DeclView.constArgs (sc : Scope) (d : DeclView) : List (ConstW × Option Ty × Point × Site) :=
  let ofTy (pt : Point) (site : Site) (t : TyW) : List (ConstW × Option Ty × Point × Site) :=
    (constSlots sc pt (t.length + 1) none t).1.map fun (c, p) => (c, p, pt, site)
  let header := (d.header.params ++ d.header.results).flatMap (fun x => ofTy none d.site x.ty) ++
    d.fields.flatMap (fun f => ofTy none f.site f.ty)
  let calls := d.writtenCalls.flatMap fun (i, c) =>
    let calleeTys : List (Option Ty) :=
      match lookup sc { path := c.callee, domain := .lexical, admits := [.function], role := "callee name",
                        point := some i, site := c.site } with
      | .ok (.target (.decl r cd) _) =>
        match declSource sc.p r with
        | some (m, f) => constParamTys (Scope.of sc.pr sc.l3 sc.p m f cd) cd.header.generics
        | none => []
      | .ok (.target (.prelude n _) _) => ((sc.l3.prelSig n).map fun s => constParamTys sc s.generics).getD []
      | _ => []
    (indexed c.targs).flatMap (fun (j, t) =>
      match t with
      | [.const k] => [(k, calleeTys.getD j none, some i, c.site)]
      | _ => ofTy (some i) c.site t) ++
    c.bare.flatMap (ofTy (some i) c.site)
  header ++ calls

/-- A const argument's term's type: a literal is a bare `u64`; a name the
written type of the const generic or named const it names. -/
def ctermTy (sc : Scope) (pt : Point) (site : Site) : CTerm → Option Ty
  | .num _ => some Ty.u64
  | .name s =>
    match lookup sc (constNameUse s pt site) with
    | .ok (.local l) =>
      (sc.d.header.generics.find? (·.name == l.name)).map fun g => elabTy! sc none g.ty
    | .ok (.target (.decl _ d) _) => some (elabTy! sc none d.constTy)
    | _ => none

/-- Whether a term names a const generic, whose value an instance fixes. -/
def ctermSymbolic (sc : Scope) (pt : Point) (site : Site) : CTerm → Bool
  | .num _ => false
  | .name s =>
    match lookup sc (constNameUse s pt site) with
    | .ok (.local _) => true
    | _ => false

/-- An integer type's range as bits and signedness. -/
def Ty.intRange? : Ty → Option (Nat × Bool)
  | .int b s => some (b, s)
  | _ => none

-- spec CONST-1 582884225570e6d2
-- spec CONST-1 ee9cb88fda8f6cf5
/-- A const argument's value under `const-reject`, exactly over `u64`: a term
or an operation whose value leaves that range, or whose divisor is zero, is
rejected, and so is a value outside the closed range of its parameter's
type. The policy creates no obligation and executes no check. -/
def evalConstArg (p : Option Ty) : CArg → Except String Nat
  | .lit n => if n < 2 ^ 64 then .ok n else .error s!"{n} leaves the range of u64"
  | .op o a b => do
    let x ← evalConstArg none a
    let y ← evalConstArg none b
    match CArg.evalOp o x y with
    | some v =>
      if decide (0 ≤ v) && decide (v < 2 ^ 64) then
        match p.bind Ty.intRange? with
        | some (bits, signed) => if inRange bits signed v then .ok v.toNat else .error s!"{v} leaves the range of P"
        | none => .ok v.toNat
      else .error s!"{v} leaves the range of u64"
    | none => .error "a zero divisor"
  | .param _ => .error "a symbolic argument"
  | .named s => .error s!"the named const {s}"

/-- The range check of a value against its parameter's type. -/
def inParamRange (p : Option Ty) (n : Nat) : Bool :=
  match p.bind Ty.intRange? with
  | some (bits, signed) => inRange bits signed n
  | none => true

-- spec CONST-1 440fdcd6e81af5d7
-- spec CONST-1 94aa0298f20adc55
-- spec CONST-1 c478af8d18eadde7
-- spec CONST-1 189a03f95758b836
-- spec CONST-1 2383bb9063a99517
-- spec CONST-1 37abda90e5fb4ac7
-- spec CONST-1 365b18fb79e0f8c7
-- spec CONST-1 642e304bb7b7a78d
/-- CONST-1 on a const argument written for a parameter of type P, as its
fence writes it: at most one operation over two terms, a decimal literal or
a name. An operator with a mode word is condition 2; a name declared with
another type than P condition 3; a value outside `u64`, a zero divisor or a
value outside P's range condition 4, judged where it is written when it
names no const generic, and otherwise at each instance. -/
def const1Faults (sc : Scope) (c : ConstW) (p : Option Ty) (pt : Point) (site : Site) : List Staged :=
  let terms := c.left :: (c.op.map (·.2.2)).toList
  let mode := (c.op.map (·.2.1)).getD ""
  if mode != "" then [(Modules.Stage.semantic, condRej "CONST-1" 2 site [(c.op.map (·.1)).getD "", mode])]
  else
    let typeFaults : List Staged := terms.filterMap fun t =>
      match t, p, ctermTy sc pt site t with
      | .name s, some pt', some tt => if tt == pt' then none else some (Modules.Stage.semantic, condRej "CONST-1" 3 site [s, tt.text, pt'.text])
      | _, _, _ => none
    if !typeFaults.isEmpty then typeFaults.take 1
    else if terms.any (ctermSymbolic sc pt site) then []
    else
      match elabConst sc pt site c with
      | .ok a =>
        match evalConstArg p a with
        | .ok n => if inParamRange p n then [] else [(Modules.Stage.semantic, condRej "CONST-1" 4 site [a.text, toString n])]
        | .error why => if a matches .named _ then [] else [(Modules.Stage.semantic, condRej "CONST-1" 4 site [a.text, why])]
      | .error _ => []

/-! ## FN-3: groups -/

/-- A bound's use: FN-3 states its lookup, which admits the built-in-bound
domain; a capability bound is a keyword, not a name. -/
def boundUse (b : String) (site : Site) : NameUse :=
  { path := ⟨.here, [b]⟩, domain := .builtinBound, admits := [.builtinBound], role := "bound", rule := "FN-3", cond := 1,
    point := none, site }

/-- A group use's: an interface or binding group. -/
def groupUse (q : Modules.Path) (pt : Point) (site : Site) : NameUse :=
  { path := q, domain := .nominal, admits := [.interface, .binding], role := "group use", rule := "FN-3", cond := 1,
    point := pt, site }

/-- A function argument's and a binding entry's function: an ordinary
function or a function parameter. -/
def fnArgUse (q : Modules.Path) (pt : Point) (site : Site) : NameUse :=
  { path := q, domain := .lexical, admits := [.function, .fnParam], role := "function argument", rule := "FN-3",
    cond := 1, point := pt, site }

/-- A use's failed lookup, emitted as its rule's rejection. -/
def lookupFault (sc : Scope) (u : NameUse) : List Staged :=
  match lookup sc u with
  | .ok _ => []
  | .error miss => ((missRejection u miss).map fun r => (Modules.Stage.resolution, r)).toList

/-- Whether a written group argument is a literal or a concrete type: a
digit string, or a name a primitive keyword names. -/
def concreteArg (s : String) : Bool :=
  (s.toList.all Char.isDigit && !s.isEmpty) || (primTy s).isSome

-- spec FN-3 4360ad197a9b1cdc
-- spec FN-3 8e547493ee26f91e
-- spec FN-3 fba093406e6fa67e
-- spec FN-3 94614dded8e7883c
-- spec FN-3 4a176a3ab99ea6e2
-- spec FN-3 9233952233555b14
-- spec FN-3 df847661210f258a
-- spec FN-3 2c235096284ce94c
-- spec FN-3 2d8f2340016cb7ff
-- spec FN-3 c5977790f6f7c7ad
-- spec FN-3 d1386dbbfa36515e
-- spec FN-3 145cfc482123b1b7
-- spec FN-3 58ee7fe88cf78683
/-- FN-3 on a declaration's generic list and on an interface's members: each
bound's and group use's lookup; a group introduction writes one fresh binder
for each of its interface's header parameters, none a literal or a concrete
type, and declares those binders and one function parameter per member,
whose identities are hygienic (`DeclView.localDecls`); an interface's members have
distinct names. -/
def groupFaults (sc : Scope) (d : DeclView) : List Staged :=
  let gens := d.header.generics.flatMap fun g =>
    let bound := match g.bound with
      | some b => if b == "copy" || b == "drop" then [] else lookupFault sc (boundUse b d.site)
      | none => []
    let group := match g.group with
      | some q =>
        let use := groupUse q none d.site
        let f := lookupFault sc use
        if !f.isEmpty then f
        else
          match groupInterface sc.pr sc.p sc.m sc.f g with
          | some i =>
            let n := (i.header.generics.filter (·.kind != "interface")).length
            if g.binders.length != n || g.binders.any concreteArg then
              [(Modules.Stage.semantic, condRej "FN-3" 3 d.site [q.text, s!"{g.binders}", s!"{n} header parameters"])]
            else []
          | none => []
      | none => []
    bound ++ group
  let members : List Staged := (indexed d.members).filterMap fun (k, mem) =>
    if (d.members.take k).any (·.name == mem.name) then some (Modules.Stage.semantic, condRej "FN-3" 2 mem.site [mem.name])
    else none
  gens ++ members

-- spec FN-3 cd77466572724049
-- spec FN-3 3974609e4cd6b4db
-- spec FN-3 c503cec1d105ce92
-- spec FN-3 17fd8264d93791ce
-- spec FN-3 39e8695b99254b5c
-- spec FN-3 a7aace44203e02df
-- spec FN-3 3953f7b50c0c9125
/-- FN-3 on a binding declaration: its written interface application names
an interface with as many arguments as its header parameters; for each
member in source order it writes one entry, in that order, with the
member's name and an explicitly selected function: an entry that is
unknown, repeated, extra or out of order is condition 4, at the entry, and a
member with no entry condition 5, at the binding. A zero-member interface
and its empty binding are admitted. -/
def bindingFaults (sc : Scope) (d : DeclView) : List Staged :=
  match d.bindsTo with
  | none => []
  | some (q, args) =>
    let use : NameUse := { path := q, domain := .nominal, admits := [.interface], role := "binding interface",
                           rule := "FN-3", cond := 1, point := none, site := d.site }
    match lookup sc use with
    | .error miss => ((missRejection use miss).map fun r => (Modules.Stage.resolution, r)).toList
    | .ok (.target (.decl _ i) _) =>
      let n := (i.header.generics.filter (·.kind != "interface")).length
      if args.length != n then [(Modules.Stage.semantic, condRej "FN-3" 3 d.site [q.text, s!"{args.length} arguments", s!"{n} header parameters"])]
      else
        let names := i.members.map (·.name)
        let entryFaults : List Staged := (indexed d.entries).filterMap fun (k, e) =>
          let fnFault := lookupFault sc (fnArgUse e.fn none e.site)
          if !fnFault.isEmpty then fnFault.head?
          else if !names.contains e.member then some (Modules.Stage.semantic, condRej "FN-3" 4 e.site [e.member, "unknown"])
          else if (d.entries.take k).any (·.member == e.member) then some (Modules.Stage.semantic, condRej "FN-3" 4 e.site [e.member, "repeated"])
          else if k ≥ names.length then some (Modules.Stage.semantic, condRej "FN-3" 4 e.site [e.member, "extra"])
          else if names.getD k "" != e.member then some (Modules.Stage.semantic, condRej "FN-3" 4 e.site [e.member, "out of order"])
          else none
        if !entryFaults.isEmpty then entryFaults
        else
          match names.find? fun x => !d.entries.any (·.member == x) with
          | some x => [(Modules.Stage.semantic, condRej "FN-3" 5 d.site [x])]
          | none => []
    | .ok _ => []

-- spec FN-3 db962f41908c4ba6
/-- The bindings a binding's expansion names: those its application's
arguments name. FN-3's condition 7 is a binding on a cycle of them. -/
def bindingDeps (sc : Scope) (d : DeclView) : List String :=
  ((d.bindsTo.map (·.2)).getD []).flatMap fun t =>
    t.filterMap fun
      | .name q 0 =>
        match lookup sc (groupUse q none d.site) with
        | .ok (.target (.decl _ b) _) => if b.kind == .binding then some b.name else none
        | _ => none
      | _ => none

/-- The bindings reached from a binding within `fuel` steps. -/
def bindingReach (deps : String → List String) : Nat → List String → List String
  | 0, seen => seen
  | fuel + 1, seen =>
    let next := seen.flatMap deps
    let new := next.filter (!seen.contains ·)
    if new.isEmpty then seen else bindingReach deps fuel (seen ++ new)

/-- Condition 7 over a module's bindings: each binding that reaches itself. -/
def bindingCycles (decls : List (Scope × DeclView)) : List Staged :=
  let deps (n : String) : List String :=
    ((decls.find? (·.2.name == n)).map fun (sc, d) => bindingDeps sc d).getD []
  decls.filterMap fun (_, d) =>
    if d.kind == .binding && (bindingReach deps (decls.length + 1) (deps d.name)).contains d.name then
      some (Modules.Stage.semantic, condRej "FN-3" 7 d.site [d.name])
    else none

-- spec FN-3 5b34dd31d0c3e0a8
/-- A raw function argument: it denotes a fully instantiated ordinary
function, every argument of its generic list supplied, or an in-scope
function parameter, and never an operation, a constructor or a partially
applied generic function; a failed lookup is condition 1. The exchange's
written type argument, `targs`, takes an exchange operand's place, judged at
the complete written argument [TYPE-9]. -/
def rawArgFaults (sc : Scope) (pt : Point) (site : Site) (q : Modules.Path) (k : Nat) (targs : TyW) :
    List Staged :=
  let use := fnArgUse q pt site
  match lookup sc use with
  | .error miss =>
    if q.single?.isSome && sc.l3.opNames.contains ((q.comps.getLast?).getD "") then
      [(Modules.Stage.semantic, condRej "FN-3" 6 site [q.text, "an operation"])]
    else ((missRejection use miss).map fun r => (Modules.Stage.resolution, r)).toList
  | .ok (.target (.decl _ d) _) =>
    let n := (d.header.generics.filter (·.kind != "interface")).length
    if n != k then [(Modules.Stage.semantic, condRej "FN-3" 6 site [q.text, s!"{k} of {n} arguments"])] else []
  | .ok (.target (.prelude n _) _) =>
    if sc.l3.exchange n then
      match elabTy sc pt site targs with
      | .ok u =>
        ((judgeType9 (Inventory.ofProgram sc.pr sc.l3 sc.p) [⟨.value u, .exchangeOperand, .targ⟩]).toRejection
          site).toList.map fun r => (Modules.Stage.semantic, r)
      | .error _ => []
    else []
  | .ok _ => []

/-! ## FN-4: refinement -/

/-- A signature's parameters and results as modes and types, read in a
scope with type and const arguments put for its parameters. -/
def sigMTs (sc : Scope) (ps rs : List Param) (σ : List Ty) (ρ : List CArg) : List MT × List MT :=
  (ps.map fun x => (paramMT sc x).subst σ ρ, rs.map fun x => (paramMT sc x).subst σ ρ)

/-- A row with each parameter it names spelled by its position, so that two
signatures whose parameters differ only in spelling have one row. -/
def rowByPosition (ps : List Param) (row : List STok) : List STok :=
  let at? (n : String) : Option STok := (ps.findIdx? (·.name == n)).map fun k => .binder s!"#{k}"
  row.map fun t =>
    match t with
    | .binder n => (at? n).getD t
    | .path q => ((q.single?).bind at?).getD t
    | _ => t

-- spec FN-4 b3ff7fd79ce4bafb
-- spec FN-4 994cf3bfe244bbc4
-- spec FN-4 b096ac7268de6e20
-- spec FN-4 997b2c9ef4dc30e8
-- spec FN-4 967533470823d0be
-- spec FN-4 9c20f2bcadc8d83c
-- spec FN-4 26bb17d38e573148
-- spec FN-4 90e03707dc816058
-- spec FN-4 d9e19a316e6de581
/-- FN-4: an actual against its instantiated formal. Parameter and result
counts, modes and exact types agree in order, binder spellings taking no
part (condition 1); the actual's declared row is a subset of the formal's
after normalization (condition 2); an actual that waits needs a formal that
waits (condition 3). -/
def refines (l3 : L3Params) (site : Site) (what : String)
    (formal actual : List MT × List MT) (formalRow actualRow : List STok) (formalWaits actualWaits : Bool) :
    Option Rejection :=
  let pairs (a b : List MT) : Option Nat :=
    if a.length != b.length then some (min a.length b.length)
    else ((indexed (a.zip b)).find? fun (_, x, y) => !x.agrees y).map (·.1)
  match pairs formal.1 actual.1 with
  | some k => some (condRej "FN-4" 1 site [what, s!"parameter {k}"])
  | none =>
    match pairs formal.2 actual.2 with
    | some k => some (condRej "FN-4" 1 site [what, s!"result {k}"])
    | none =>
      if !l3.rowSubset actualRow formalRow then some (condRej "FN-4" 2 site [what, "row"])
      else if actualWaits && !formalWaits then some (condRej "FN-4" 3 site [what, "waits"])
      else none

-- spec FN-4 3647217b8e342a30
-- spec FN-4 b2d5cf4c97f1b2bd
-- spec FN-4 95d13577b33fbdcd
/-- Each entry of a binding against its member's formal, the binding's
written application put for the interface's header parameters, the
selected function read at the entry's written arguments. The formal's
relations bind each actual (REL-6, part L7), which keeps its own
verification, and no law follows from a binding. -/
def entryFaults (sc : Scope) (d : DeclView) : List Staged :=
  match d.bindsTo with
  | none => []
  | some (q, args) =>
    match lookup sc { path := q, domain := .nominal, admits := [.interface], role := "binding interface",
                      point := none, site := d.site } with
    | .ok (.target (.decl ir i) _) =>
      match declSource sc.p ir with
      | none => []
      | some (im, ifile) =>
        let isc := Scope.of sc.pr sc.l3 sc.p im ifile i
        let σ := args.map (elabTy! sc none)
        d.entries.filterMap fun e =>
          match i.members.find? (·.name == e.member), lookup sc (fnArgUse e.fn none e.site) with
          | some mem, .ok (.target (.decl r fd) _) =>
            match declSource sc.p r with
            | some (fm, ff) =>
              let fsc := Scope.of sc.pr sc.l3 sc.p fm ff fd
              let τ := e.targs.map (elabTy! sc none)
              (refines sc.l3 e.site e.member (sigMTs isc mem.sig.params mem.sig.results σ [])
                (sigMTs fsc fd.header.params fd.header.results τ []) (rowByPosition mem.sig.params mem.sig.row)
                (rowByPosition fd.header.params fd.header.row) mem.sig.waits
                fd.header.waits).map fun r => (Modules.Stage.semantic, r)
            | none => none
          | _, _ => none
    | _ => []

/-- Each raw function argument a call writes against the callee's function
parameter at its position, the call's type arguments put for the callee's
type parameters. -/
def rawArgRefinement (sc : Scope) (i : Nat) (c : CallW) : List Staged :=
  match lookup sc { path := c.callee, domain := .lexical, admits := [.function], role := "callee name",
                    point := some i, site := c.site } with
  | .ok (.target (.decl r cd) _) =>
    match declSource sc.p r with
    | none => []
    | some (cm, cf) =>
      let csc := Scope.of sc.pr sc.l3 sc.p cm cf cd
      let gens := cd.header.generics.filter (·.kind != "interface")
      let σ := (c.targs.filter fun t => argKind t == "type").map (elabTy! sc (some i))
      (gens.zip c.targs).filterMap fun (g, t) =>
        match g.fnSig, t with
        | some fs, [.fnArg q _] =>
          match lookup sc (fnArgUse q (some i) c.site) with
          | .ok (.target (.decl r' fd) _) =>
            match declSource sc.p r' with
            | some (fm, ff) =>
              let fsc := Scope.of sc.pr sc.l3 sc.p fm ff fd
              (refines sc.l3 c.site q.text (sigMTs csc fs.params fs.results σ [])
                (sigMTs fsc fd.header.params fd.header.results [] []) (rowByPosition fs.params fs.row)
                (rowByPosition fd.header.params fd.header.row) fs.waits
                fd.header.waits).map fun r => (Modules.Stage.semantic, r)
            | none => none
          | _ => none
        | _, _ => none
  | _ => []

/-! ## FN-6: finite instantiation -/

/-- A node of the dependency graph: a source function or nominal template. -/
abbrev InstNode := DeclRef

/-- An argument an edge supplies, by its kind and position. -/
inductive EdgeArg where
  | ty (t : Ty)
  | c (a : CArg)
  | fn (q : Modules.Path) (isParam : Option Nat) (closedArgs : Bool)

/-- An edge: the template it reaches, its arguments, and the site of the call
or type that writes it. -/
structure Edge where
  dst : InstNode
  args : List EdgeArg
  site : Site

mutual
/-- The nominal edges a type writes: each source nominal it names at any
depth, with its arguments. -/
def tyEdges (site : Site) : Ty → List Edge
  | .named (.program m n) ts cs =>
    ({ dst := .decl m n, args := ts.map EdgeArg.ty ++ cs.map EdgeArg.c, site } : Edge) :: tyEdgesList site ts
  | .named _ ts _ => tyEdgesList site ts
  | .run _ e => tyEdges site e
  | _ => []

def tyEdgesList (site : Site) : List Ty → List Edge
  | [] => []
  | t :: ts => tyEdges site t ++ tyEdgesList site ts
end

-- spec FN-6 fa5e69e93f85fae1
/-- A template's edges: its calls of source functions with their written
type, const and function arguments; each function argument, itself an edge;
and the instantiated nominal uses of its signature and fields. -/
def edgesOf (sc : Scope) (d : DeclView) : List Edge :=
  let sigTys := (d.header.params ++ d.header.results).map (fun x => (elabTy! sc none x.ty, d.site)) ++
    d.fields.map fun f => (elabTy! sc none f.ty, f.site)
  let nominal := sigTys.flatMap fun (t, s) => tyEdges s t
  let fnParams := (d.header.generics.filter (·.kind == "fn")).map (·.name)
  let binders := genericBinders d.header.generics
  let names (q : Modules.Path) : Bool := q.single?.any binders.contains
  let term : Modules.CTerm → Bool := fun
    | .name x => binders.contains x
    | .num _ => false
  let mentions : WTok → Bool := fun
    | .name q _ | .fnArg q _ => names q
    | .const k => term k.left || k.op.any fun (_, _, r) => term r
    | _ => false
  let calls := d.writtenCalls.flatMap fun (i, c) =>
    match lookup sc { path := c.callee, domain := .lexical, admits := [.function], role := "callee name",
                      point := some i, site := c.site } with
    | .ok (.target (.decl r _) _) =>
      let args : List EdgeArg := c.targs.map fun t =>
        match t with
        | [.const k] =>
          match elabConst sc (some i) c.site k with
          | .ok a => .c a
          | .error _ => .c (.lit 0)
        | .fnArg q n :: rest =>
          let name := (q.comps.getLast?).getD ""
          .fn q (if q.single?.isSome then fnParams.findIdx? (· == name) else none) (n == 0 || !rest.any mentions)
        | _ => .ty (elabTy! sc (some i) t)
      let fnArgEdges := c.targs.filterMap fun t =>
        match t with
        | .fnArg q _ :: _ =>
          match lookup sc (fnArgUse q (some i) c.site) with
          | .ok (.target (.decl r' _) _) => some ({ dst := r', args := [], site := c.site } : Edge)
          | _ => none
        | _ => none
      ({ dst := r, args, site := c.site } : Edge) :: fnArgEdges
    | _ => []
  nominal ++ calls

/-- Whether a type argument is closed: no type parameter of the caller
occurs in it at any depth. -/
def Ty.closed (t : Ty) : Bool := t.paramsIn.isEmpty

def CArg.closed : CArg → Bool
  | .param _ => false
  | .op _ a b => a.closed && b.closed
  | _ => true

-- spec FN-6 d6536124b7de98df
-- spec FN-6 1a4b61b2ae3d5769
-- spec FN-6 1b046819f7be569b
-- spec FN-6 9bdce45ed481d0f1
/-- Whether an argument an edge on a cycle supplies at position `k` of its
kind is admitted: the caller's own parameter at position `k`, of the same
kind and forwarded unchanged, or a closed term, in which no type, const or
function parameter of the caller occurs. -/
def EdgeArg.admitted (k : Nat) : EdgeArg → Bool
  | .ty (.param j) => j == k
  | .ty t => t.closed
  | .c (.param j) => j == k
  | .c a => a.closed
  | .fn _ (some j) closedArgs => j == k && closedArgs
  | .fn _ none closedArgs => closedArgs

/-- An edge's arguments with their positions within their kinds. -/
def Edge.positioned (e : Edge) : List (Nat × EdgeArg) :=
  let step (acc : List (Nat × EdgeArg) × Nat × Nat × Nat) (a : EdgeArg) :=
    let (out, t, c, f) := acc
    match a with
    | .ty _ => (out ++ [(t, a)], t + 1, c, f)
    | .c _ => (out ++ [(c, a)], t, c + 1, f)
    | .fn .. => (out ++ [(f, a)], t, c, f + 1)
  (e.args.foldl step ([], 0, 0, 0)).1

def EdgeArg.text : EdgeArg → String
  | .ty t => t.text
  | .c a => a.text
  | .fn q _ _ => s!"fn {q.text}"

/-- The templates a template reaches through edges within `fuel` steps. -/
def reachNodes (edges : InstNode → List Edge) : Nat → List InstNode → List InstNode
  | 0, seen => seen
  | fuel + 1, seen =>
    let new := (seen.flatMap fun n => (edges n).map (·.dst)).filter (!seen.contains ·)
    if new.isEmpty then seen else reachNodes edges fuel (seen ++ new)

-- spec FN-6 2b19aadefcab17d0
-- spec FN-6 549124de5248f861
-- spec FN-6 0888c86fc6517fec
-- spec FN-6 52b576ad75051afe
-- spec FN-6 22b538a12d51fbbc
-- spec FN-6 9467d5c464795320
/-- FN-6 over a program's templates: within every recursive component, each
argument an edge supplies is admitted at its position, so no recursion
forms ever more instances; another is rejected at the call or the type that
supplies it, payload the cycle and the changed argument. -/
def fn6Faults (nodes : List (InstNode × List Edge)) : List Staged :=
  let edges (n : InstNode) : List Edge := ((nodes.lookup n)).getD []
  let fuel := nodes.length + 1
  nodes.flatMap fun (n, es) =>
    es.flatMap fun e =>
      if (reachNodes edges fuel [e.dst]).contains n then
        e.positioned.filterMap fun (k, a) =>
          if a.admitted k then none
          else some (Modules.Stage.semantic, plainRej "FN-6" e.site [n.text, e.dst.text, a.text])
      else []

end Kernel
