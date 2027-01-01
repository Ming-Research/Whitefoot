module

public import Whitefoot.BindingKeys
public import Whitefoot.ContractPlaces
public import Whitefoot.Typing
public import Whitefoot.Equality

/-!
# Generics and const arguments (part L3)

FN-3's interface and binding groups, FN-4's refinement of a supplied
function against its formal, and CONST-1's const arguments: their names' types, their
mode words, and their exact evaluation under `const-reject`, where they are
written and, for one that names a const generic, at each instance.
-/

@[expose] public section


namespace Kernel

open Modules (Program ModId FileId DeclView Site Rejection StmtW StmtKind Param FnSigW PlaceW AtomW ExprW CallW
  TyW WTok ConstW CTerm Target DeclRef Sig MemberView BindEntry STok Generic indexed)

/-! ## CONST-1 -/

-- spec CONST-1 5eff265dd4ac5ce8
/-- The parameters of a type or interface after FN-3 expansion.
Read a source declaration's generic list in its own scope, and a
prelude or host form's type parameters and then its const parameters, each
a capacity of type `u64`. -/
def nominalParams (sc : NameScope) (q : Modules.Path) (pt : Point) : List XParam :=
  let use := typeNameUse q pt default
  match lookup sc { use with admits := .interface :: use.admits } with
  | .ok (.target (.decl r d) _) =>
    match scopeOf sc r d with
    | some nsc => expandParams nsc d.header.generics
    | none => []
  | .ok (.target (.prelude n _) _) =>
    match Prelude.decls.find? (·.1 == .prelude n) with
    | some (_, decl) => decl.tparams.map (XParam.ty "") ++ (List.range decl.cparams).map fun _ => XParam.c "" Ty.u64
    | none => []
  | _ => []

/-- A function argument and a direct call use different name roles.
Both read the receiving header in the scope of the selected declaration. -/
def functionParams (sc : NameScope) (u : NameUse) : List XParam :=
  match lookup sc u with
  | .ok (.target (.decl r cd) _) => ((scopeOf sc r cd).map fun csc => expandParams csc cd.header.generics).getD []
  | .ok (.target (.prelude n _) _) =>
    ((sc.l3.prelSig n).map fun s => expandParams (preludeScope n s) s.generics).getD []
  | _ => []

/-- One entry for each expanded position. Follow a binding by the
position requested in its flat interface, without expanding a tree of
other bindings. -/
inductive ConstStep where
  | direct (tok : Nat) (c : ConstW)
  | binding (tok : Nat) (src : NameScope) (index : Nat)
  | other

/-- The expanded positions contributed by a single written item. -/
def constItemSteps (sc : NameScope) (pt : Point) (tok : Nat) (it : TyW) : List ConstStep :=
  match it with
  | [.const c] => [.direct tok c]
  | .name q k :: rest =>
    match groupTarget sc pt default q with
    | some (.binding r b) =>
      match scopeOf sc r b, b.bindsTo with
      | some src, some (target, _) =>
        let n := (nominalParams src target none).length
        (List.range n).map (ConstStep.binding tok src) ++ List.replicate b.entries.length .other
      | _, _ => []
    | some (.iface r _) =>
      match takeItems (rest.length + 1) k rest with
      | some (args, []) =>
        match introductionOf sc r args with
        | some (gi, g) =>
          (indexed args).map (fun (j, a) => match a with
            | [.const c] => ConstStep.direct (tok + 1 + j) c
            | _ => .other) ++
            List.replicate ((forwardedArgs sc gi g).length - args.length) .other
        | none => []
      | _ => []
    | none => [.other]
  | _ => [.other]

def constSteps (sc : NameScope) (pt : Point) (start : Nat) (items : List TyW) : List ConstStep :=
  let parts := items.foldl (fun (acc : Nat × List (List ConstStep)) it =>
    (acc.1 + it.length, constItemSteps sc pt acc.1 it :: acc.2)) (start, [])
  parts.2.reverse.flatten

/-- Follow one position, reading each binding scope at most once. `seen`
holds the keys of the scopes already read on this chain. A position can
lead back to a binding at another position, so without `seen` a cyclic
chain could still end, and only at a fuel larger than the program's key
count. With it a chain reads distinct keys, so its result is the same at
every fuel from `FullArguments.bound`. An accepted program repeats none:
FN-3 condition 7 rejects a cycle within a module, and the module graph is
acyclic across modules. -/
def bindingConstFrom : Nat → List L3.FullArguments.Key → NameScope → Nat →
    Option (NameScope × Nat × ConstW)
  | 0, _, _, _ => none
  | fuel + 1, seen, src, j =>
    if L3.FullArguments.key src ∈ seen then none else do
    let (_, args) ← src.d.bindsTo
    match (constSteps src none 1 args)[j]? with
    | some (.direct tok c) => return (src, tok, c)
    | some (.binding _ next k) => bindingConstFrom fuel (L3.FullArguments.key src :: seen) next k
    | _ => none

/-- Follow one position from a chain that has read no binding yet. -/
def bindingConst (fuel : Nat) (src : NameScope) (j : Nat) : Option (NameScope × Nat × ConstW) :=
  bindingConstFrom fuel [] src j

/-- The application and final header position identify one check. The
expression may have been written in another module. Keep its origin
apart from the use at which this receiver requires its range. -/
structure ConstSlot where
  root : Nat
  head : Nat
  position : Nat
  token : Nat
  sites : Modules.ArgumentSites
  source : NameScope
  origin : Nat × Nat
  point : Point
  value : ConstW
  receiver : Option Ty

def slotReceiver (ps : List XParam) (j : Nat) : Option Ty :=
  match ps[j]? with
  | some (XParam.c _ ty) => some ty
  | _ => none

/-- The check for a single expanded position, when it supplies a const. -/
def stepSlot (sc : NameScope) (pt : Point) (parent : Site)
    (root head : Nat) (ps : List XParam) (j : Nat) (step : ConstStep) : Option ConstSlot :=
  let slot (tok : Nat) (src : NameScope) (origin : Nat × Nat) (point : Point) (c : ConstW) : ConstSlot :=
    ⟨root, head, j, tok, sc.d.sitesAt root tok parent, src, origin, point, c, slotReceiver ps j⟩
  match step with
  | .direct tok c => some (slot tok sc (root, tok) pt c)
  | .binding tok src k =>
    (bindingConst (L3.FullArguments.bound sc.p) src k).map fun (owner, atTok, c) =>
      slot tok owner (0, atTok) none c
  | .other => none

def applicationSlots (sc : NameScope) (pt : Point) (parent : Site)
    (root head : Nat) (ps : List XParam) (items : List TyW) : List ConstSlot :=
  (indexed (constSteps sc pt (head + 1) items)).filterMap fun (j, step) =>
    stepSlot sc pt parent root head ps j step

/-- A nested group contributes positions to its parent. Its binders
are checked against that header. A binding declaration's own interface
application is a root and checks its arguments there too. -/
def slotsAt (sc : NameScope) (pt : Point) (site : Site) (root head : Nat)
    (tok : WTok) (rest : TyW) : List ConstSlot :=
  match tok with
  | .name q k | .fnArg q k 0 =>
    if k == 0 then [] else
    match takeItems (rest.length + 1) k rest with
    | none => []
    | some (items, _) =>
      match tok with
      | .fnArg .. => applicationSlots sc pt site root head (functionParams sc (fnArgUse q pt site)) items
      | _ =>
        if head != 0 && (groupTarget sc pt site q).isSome then []
        else applicationSlots sc pt site root head (nominalParams sc q pt) items
  | _ => []

def slotsIn (sc : NameScope) (pt : Point) (site : Site) (root : Nat) : Nat → TyW → List ConstSlot
  | _, [] => []
  | head, tok :: rest =>
    slotsAt sc pt site root head tok rest ++ slotsIn sc pt site root (head + 1) rest

def Modules.DeclView.constSlots (sc : NameScope) (d : DeclView) : List ConstSlot :=
  (indexed d.constRoots).flatMap fun (root, pt, w, s) => slotsIn sc pt s root 0 w

/-- Project the spelling, receiver and use for consumers inspecting the
written list. Evaluation uses constSlots to retain the writer's scope. -/
def Modules.DeclView.constArgs (sc : NameScope) (d : DeclView) : List (ConstW × Option Ty × Point × Site) :=
  (d.constSlots sc).map fun a => (a.value, a.receiver, a.point, a.sites.argument)

/-- A const argument's term's type: a literal is a bare `u64`; a name the
written type of the const generic or named const it names. A const generic has
an integer type, whose spelling always reads, so a const whose declared type
does not read has another type than any receiver. -/
def ctermTy (sc : NameScope) (pt : Point) (site : Site) : CTerm → Option Ty
  | .num _ => some Ty.u64
  | .name s =>
    match lookup sc (constNameUse s pt site) with
    | .ok (.local l) => constParamTy sc l.name
    | .ok (.target (.decl (.decl m n) _) .namedConst) =>
      (constantScope sc m n).map fun source => elabTy! source none source.d.constTy
    | _ => none

/-- Whether a term names a const generic, whose value an instance fixes. -/
def ctermSymbolic (sc : NameScope) (pt : Point) (site : Site) : CTerm → Bool
  | .num _ => false
  | .name s =>
    match lookup sc (constNameUse s pt site) with
    | .ok (.local _) => true
    | _ => false

/-- An integer type's range as bits and signedness. -/
def Ty.intRange? : Ty → Option (Nat × Bool)
  | .int b s => some (b, s)
  | _ => none

/-- Why `const-reject` refuses a const argument [CONST-1 condition 4]: a
value outside a type's range, with that type, or a zero divisor, which
gives no value. -/
inductive ConstFault where
  | outside (v : Int) (range : Ty)
  | zeroDivisor

-- spec CONST-1 a7c31c6ee487b275
/-- What a fault adds to its rejection's payload after the spelling: for a
value, the value and the range it leaves. -/
def ConstFault.payload : ConstFault → List String
  | .outside v t => [toString v, t.text]
  | .zeroDivisor => []

/-- A value of `u64`, or the fault of one outside its range. -/
def inU64 (v : Int) : Except ConstFault Nat :=
  if decide (0 ≤ v) && decide (v < 2 ^ 64) then .ok v.toNat else .error (.outside v Ty.u64)

/-- A const argument's mathematical value, exactly over the integers, each
named const it holds by name at `named`'s value: none where it is symbolic
or names a const with no value, and `const-reject`'s fault where a term or an
operation's value leaves `u64` or a divisor is zero. -/
def CArg.value (named : String → Option Int) : CArg → Option (Except ConstFault Nat)
  | .lit n => some (inU64 n)
  | .named s => (named s).map inU64
  | .param _ => none
  | .op o a b =>
    (CArg.value named a).bind fun x => (CArg.value named b).map fun y =>
      x.bind fun x => y.bind fun y =>
        match CArg.evalOp o x y with
        | some v => inU64 v
        | none => .error .zeroDivisor

-- spec CONST-1 7e5a63049e946fb2
-- spec CONST-1 ee9cb88fda8f6cf5
/-- A const argument's value under `const-reject`, exactly over `u64`, each
named const it holds by name read at `named`'s value: a term or an
operation whose value leaves that range, or whose divisor is zero, is
rejected, and so is a value outside the closed range of its parameter's type
P. None where the argument is symbolic or a named const has no value, which
CONST-2 refuses. The policy creates no obligation and executes no check. -/
def evalConstArg (p : Option Ty) (named : String → Option Int) (a : CArg) : Option (Except ConstFault Nat) :=
  (a.value named).map fun r => r.bind fun n =>
    match p with
    | some t =>
      match t.intRange? with
      | some (bits, signed) => if inRange bits signed n then .ok n else .error (.outside n t)
      | none => .ok n
    | none => .ok n

/-- CONST-1's condition 4 on the const argument `c`, elaborated as `a`: its
value under `const-reject`, each named const read at the value CONST-2
gives it; the payload is the written spelling and, for a value, the value
and the range it leaves. -/
def const4Fault (sc : NameScope) (pt : Point) (site : Site) (p : Option Ty) (c : ConstW) (a : CArg) :
    Option Rejection :=
  match evalConstArg p (constNameInt sc pt site) a with
  | some (.error f) => some (condRej "CONST-1" 4 site (c.spelling :: f.payload))
  | _ => none

/-- The value of a literal or of a named const. A const generic, whose
value an instance fixes, and a named const with no value have none. -/
def ctermInt (sc : NameScope) (pt : Point) (site : Site) : CTerm → Option Int
  | .num n => some n
  | .name s => constNameInt sc pt site s

/-- The fault of one written term, whose value lies outside `u64`. -/
def ctermFault (sc : NameScope) (pt : Point) (site : Site) (t : CTerm) : Option ConstFault :=
  (ctermInt sc pt site t).bind fun v =>
    match inU64 v with
    | .ok _ => none
    | .error f => some f

/-- CONST-1's condition 4 on the terms of a const argument: the first in
written order that has a fault. -/
def constTermFault (sc : NameScope) (pt : Point) (site : Site) (c : ConstW) : Option Rejection :=
  ((c.left :: (c.op.map (·.2.2)).toList).findSome? (ctermFault sc pt site)).map fun f =>
    condRej "CONST-1" 4 site (c.spelling :: f.payload)

/-- A literal or an operation over literals needs no name lookup.
An operation can still fail under `const-reject`. -/
def CArg.isValue : CArg → Bool
  | .lit _ => true
  | .op _ a b => a.isValue && b.isValue
  | _ => false

/-- Inspect the written expression before substitution. Its own names
belong to this source. A name left in a supplied argument belongs to the
caller and cannot be looked up again here [MOD-4]. -/
def CArg.inputsReady (ρ : List CArg) : CArg → Bool
  | .param k => ρ[k]?.any CArg.isValue
  | .op _ a b => a.inputsReady ρ && b.inputsReady ρ
  | _ => true

namespace L3

def localConstQuestions (sc : NameScope) (ρ : List CArg) : List Rejection :=
  (sc.d.constSlots sc).filterMap fun slot =>
    let c := slot.value
    let site := slot.sites.argument
    if (c.left :: (c.op.map (·.2.2)).toList).any (ctermSymbolic slot.source slot.point site) then
      (elabConst slot.source slot.point site c).toOption.bind fun a =>
        if a.inputsReady ρ then
          (const4Fault slot.source slot.point site slot.receiver c (a.subst ρ)).map fun bad =>
            { bad with site := slot.sites.instanceSite.getD site }
        else none
    else none

/-- FN-3 expands a group to its binders and member signatures. Keep the
interface's names and sites, and pass the values of just its const binders
in interface order. Each introduction has its own substitution. -/
def constQuestions (sc : NameScope) (ρ : List CArg) : List Rejection :=
  localConstQuestions sc ρ ++ sc.d.header.generics.flatMap fun g =>
    if g.kind != "interface" then [] else
    match groupScope sc g with
    | none => []
    | some (_, isc) =>
      let args := (constBinders [g]).map fun b => CArg.subst ρ (.param (constParamIndex sc.d b))
      localConstQuestions isc args

end L3

/-- A use's failed lookup, emitted as its rule's rejection. -/
def lookupFault (sc : NameScope) (u : NameUse) : List Staged :=
  match lookup sc u with
  | .ok _ => []
  | .error miss => ((missRejection u miss).map fun r => (Modules.Stage.resolution, r)).toList

/-- Both operands are uses, even when elaborating the first one fails. -/
def constUses (c : ConstW) (pt : Point) (sites : Modules.ArgumentSites) : List NameUse :=
  let one (t : CTerm) (s : Option Site) : List NameUse := match t with
    | .num _ => []
    | .name n => [constNameUse n pt (s.getD sites.argument)]
  one c.left sites.left ++ c.op.toList.flatMap fun (_, _, r) => one r sites.right

/-- Resolve names from the tokens themselves, before expansion. A bad
receiver, group or sibling cannot erase the use. -/
def constResolution (sc : NameScope) : List Staged :=
  (indexed sc.d.constRoots).flatMap fun (root, pt, w, s) =>
    (indexed w).flatMap fun (i, tok) =>
      match tok with
      | .const c => (constUses c pt (sc.d.sitesAt root i s)).flatMap (lookupFault sc)
      | _ => []

-- spec CONST-1 440fdcd6e81af5d7
-- spec CONST-1 94aa0298f20adc55
-- spec CONST-1 c478af8d18eadde7
-- spec CONST-1 189a03f95758b836
-- spec CONST-1 2383bb9063a99517
-- spec CONST-1 37abda90e5fb4ac7
-- spec CONST-1 7c8d5f8741831a6b
-- spec CONST-1 a7c31c6ee487b275
/-- CONST-1 on a const argument written for a parameter of type P, as its
fence writes it: at most one operation over two terms, a decimal literal or
a name. An operator with a mode word is condition 2; a name declared with
another type than P condition 3; a value outside `u64`, a named const's
below zero among them, a zero divisor or a value outside P's range condition
4. A literal or a named const outside `u64` is judged where it is written.
The rest is judged there when the argument names no const generic, and
otherwise at each instance. A named const that CONST-2 gives no value leaves the
argument with none, and CONST-2 refuses that const. -/
def constSemantics (sc : NameScope) (c : ConstW) (p : Option Ty) (pt : Point)
    (sites : Modules.ArgumentSites) : List Staged :=
  let site := sites.argument
  let terms := c.left :: (c.op.map (·.2.2)).toList
  let mode := (c.op.map (·.2.1)).getD ""
  if mode != "" then [(Modules.Stage.semantic, condRej "CONST-1" 2 (sites.operator.getD site) [(c.op.map (·.1)).getD "", mode])]
  else
    let typeFaults : List Staged := terms.filterMap fun t =>
      match t, p, ctermTy sc pt site t with
      | .name s, some pt', some tt => if tt == pt' then none else some (Modules.Stage.semantic, condRej "CONST-1" 3 site [s, tt.text, pt'.text])
      | _, _, _ => none
    if !typeFaults.isEmpty then typeFaults.take 1
    else if terms.any (ctermSymbolic sc pt site) then
      (constTermFault sc pt site c).toList.map fun r => (Modules.Stage.semantic, r)
    else
      match elabConst sc pt site c with
      | .ok a => (const4Fault sc pt site p c a).toList.map fun r => (Modules.Stage.semantic, r)
      | .error _ => []

def const1Faults (sc : NameScope) (c : ConstW) (p : Option Ty) (pt : Point) (site : Site) : List Staged :=
  let sites : Modules.ArgumentSites := { argument := site }
  (constUses c pt sites).flatMap (lookupFault sc) ++ constSemantics sc c p pt sites

def ConstSlot.faults (a : ConstSlot) : List Staged :=
  constSemantics a.source a.value a.receiver a.point a.sites

theorem ConstSlot.faultStage (a : ConstSlot) (x : Staged) (h : x ∈ a.faults) :
    x.1 = .semantic := by
  simp only [ConstSlot.faults, constSemantics] at h
  split at h
  · rw [List.mem_singleton.mp h]
  split at h
  · obtain ⟨t, _, ht⟩ := List.mem_filterMap.mp (List.mem_of_mem_take h)
    split at ht <;> try contradiction
    split at ht <;> try contradiction
    rw [← Option.some.inj ht]
  split at h
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
    rfl
  split at h
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
    rfl
  · contradiction

/-! ## FN-3: groups -/

/-- A bound's use: FN-3 states its lookup, which admits the built-in-bound
domain; a capability bound is a keyword, not a name. -/
def boundUse (b : String) (site : Site) : NameUse :=
  { path := ⟨.here, [b]⟩, domain := .builtinBound, admits := [.builtinBound], role := "bound", rule := "FN-3", cond := 1,
    point := none, site }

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
-- spec FN-3 d0b75c9aef31218e
-- spec FN-3 2178c70e628856fa
-- spec FN-3 5cb1d07f9afe2221
/-- FN-3 on a declaration's generic list and on an interface's members: each
bound's and group use's lookup; a group introduction names an interface, a
binding being condition 3, and writes one fresh binder for each of its
interface's header parameters, none a literal, a concrete type or a larger argument, and declares those binders and one function parameter per member,
whose identities are hygienic (`DeclView.localDecls`); an interface's members have
distinct names; and an interface's header holds no group introduction and no
function parameter. Condition 8 reports the offending parameter, using the
interface's site for a record without the parameter's span. -/
def groupFaults (sc : NameScope) (d : DeclView) : List Staged :=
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
            -- a type binder for each type parameter and a const binder for each const one
            let kinds := (i.header.generics.zip g.binders).any fun (h, b) => (h.kind == "") != Modules.isTypeId b
            if !g.others.isEmpty || g.binders.length != n || g.binders.any concreteArg || kinds then
              [(Modules.Stage.semantic, condRej "FN-3" 3 d.site [q.text, s!"{g.binders}", s!"{n} header parameters"])]
            else []
          | none =>
            [(Modules.Stage.semantic, condRej "FN-3" 3 d.site [q.text, "the introduction names no interface"])]
      | none => []
    bound ++ group
  let members : List Staged := (indexed d.members).filterMap fun (k, mem) =>
    if (d.members.take k).any (·.name == mem.name) then some (Modules.Stage.semantic, condRej "FN-3" 2 mem.site [mem.name])
    else none
  let header : List Staged :=
    if d.kind == .interface then
      d.header.generics.filterMap fun g =>
        if g.kind == "interface" || g.kind == "fn" then
          some (Modules.Stage.semantic, condRej "FN-3" 8 (g.site.getD d.site) [d.name, g.name])
        else none
    else []
  gens ++ members ++ header

def bindUse (q : Modules.Path) (s : Site) : NameUse :=
  { path := q, domain := .nominal, admits := [.interface], role := "binding interface",
    rule := "FN-3", cond := 1, point := none, site := s }

-- spec FN-3 cd77466572724049
-- spec FN-3 3974609e4cd6b4db
-- spec FN-3 c503cec1d105ce92
-- spec FN-3 17fd8264d93791ce
-- spec FN-3 39e8695b99254b5c
-- spec FN-3 a7aace44203e02df
-- spec FN-3 3953f7b50c0c9125
/-- FN-3 on a binding declaration. The expanded arguments match the
interface header in count and kind, even for an empty body. Argument
lookups are reported at their written occurrences. For each
member in source order it writes one entry, in that order, with the
member's name and an explicitly selected function: an entry that is
unknown, repeated, extra or out of order is condition 4, at the entry, and a
member with no entry condition 5, at the binding. A zero-member interface
and its empty binding are admitted. -/
def bindingFaults (sc : NameScope) (d : DeclView) : List Staged :=
  match d.bindsTo with
  | none => []
  | some (q, args) =>
    let site := (d.sitesAt 0 0 d.site).argument
    let use := bindUse q site
    match lookup sc use with
    | .error miss => ((missRejection use miss).map fun r => (Modules.Stage.resolution, r)).toList
    | .ok (.target (.decl r i) _) =>
      -- Use the interface just resolved. A type parameter of the same
      -- spelling is not a candidate for the binding's interface.
      let ps := ((scopeOf sc r i).map fun dst => expandParams dst i.header.generics).getD []
      match argumentKinds sc none site args with
      | none => []
      | some actual =>
        if !(ps.map L3.kindOf == actual) then
          [(Modules.Stage.semantic, condRej "FN-3" 3 site [q.text, s!"{ps.map XParam.kind}", s!"{actual.map L3.Kind.text}"])]
        else
          let names := i.members.map (·.name)
          let entryFaults : List Staged := (indexed d.entries).filterMap fun (k, e) =>
            if !names.contains e.member then some (Modules.Stage.semantic, condRej "FN-3" 4 e.site [e.member, "unknown"])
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

/-- The edge is established by the member name in the interface. Waiting
for the table to be published here could hide the very cycle that prevents
publication. Qualifying arguments are checked by the caller. -/
def bindingMemberDependency (sc : NameScope) (pt : Point) (site : Site)
    (q : Modules.Path) : Option DeclRef := do
  let some (.binding r b) := fnArgGroup sc q pt site | none
  let i ← declaredBindingInterface sc r b
  let _ ← i.members.findIdx? (·.name == q.comps.getLast?.getD "")
  return r

-- spec FN-3 db964441908c6f55
/-- The bindings a binding's expansion names: those its application's
arguments and its entries' arguments name, as `bindingArgsAt` reads both.
A forwarded member also depends on the binding that supplies it.
FN-3's condition 7 is a binding on a cycle of them. -/
def bindingDeps (sc : NameScope) (d : DeclView) : List DeclRef :=
  let named (site : Site) (t : TyW) : List DeclRef :=
    t.filterMap fun
      | .name q 0 =>
        match lookup sc (groupUse q none site) with
        | .ok (.target (.decl r b) _) => if b.kind == .binding then some r else none
        | _ => none
      | _ => none
  ((d.bindsTo.map (·.2)).getD []).flatMap (named d.site) ++
    d.entries.flatMap (fun e =>
      (if e.qualifier.isEmpty then (bindingMemberDependency sc none e.site e.fn).toList else []) ++
      (e.qualifier ++ e.targs).flatMap (named e.site)) ++
    (L3.rawTokens d).filterMap (fun (pt, site, q, _, a, _) =>
      if a == 0 then bindingMemberDependency sc pt site q else none)

/-- A cycle of `deps` steps through `start`, searched breadth first within
`fuel` rounds: the shortest path from one of `start`'s successors back to
`start`, the successor first and `start` last, the earliest in `deps`' order
among the shortest. `frontier` holds the current round's paths, each latest
node first, and `seen` the nodes they have entered. -/
def bindingCycle {α : Type} [BEq α] (deps : α → List α) (start : α) :
    Nat → List (List α) → List α → Option (List α)
  | 0, _, _ => none
  | fuel + 1, frontier, seen =>
    match frontier.find? (·.head? == some start) with
    | some path => some path.reverse
    | none =>
      let next := frontier.flatMap fun path =>
        ((path.head?.map deps).getD []).filterMap fun z => if seen.contains z then none else some (z :: path)
      let fresh := next.foldl (init := ([] : List (List α))) fun acc path =>
        if acc.any (·.head? == path.head?) then acc else acc ++ [path]
      if fresh.isEmpty then none else bindingCycle deps start fuel fresh (seen ++ fresh.filterMap (·.head?))

/-- Condition 7 over a module's bindings: each binding on a cycle, payload
the cycle from its successor back to it. A binding is its declaration, so a
binding of another module that shares a binding's spelling is another node.
A binding of another module reaches none of this module's: a module names
only its graph row's modules, and the graph is acyclic (MOD-10). So every
node of a cycle is one of `decls`, and the cycle is at most `decls.length`
long. -/
def bindingCycles (decls : List (NameScope × DeclView)) : List Staged :=
  let refOf (sc : NameScope) (d : DeclView) : DeclRef := .decl sc.m d.name
  let deps (r : DeclRef) : List DeclRef :=
    ((decls.find? fun (sc, d) => d.kind == .binding && refOf sc d == r).map fun (sc, d) => bindingDeps sc d).getD []
  decls.filterMap fun (sc, d) =>
    let succ := (deps (refOf sc d)).eraseDups
    if d.kind == .binding then
      (bindingCycle deps (refOf sc d) (decls.length + 1) (succ.map ([·])) succ).map fun cycle =>
        (Modules.Stage.semantic, condRej "FN-3" 7 d.site (cycle.map (·.name)))
    else none

-- spec FN-3 2ddc8c220df78ebc
/-- Check the written list after target lookup, before a group can expand
to zero arguments. -/
def extraFnArgs (sc : NameScope) (site : Site) (spelling : String) (target : FnArgTarget)
    (items : List TyW) : Option Rejection :=
  if !target.takesArguments sc && !items.isEmpty then
    some (condRej "FN-3" 9 site (spelling :: items.map argumentSpelling))
  else none

/-- Group lookup alone does not select a callable. An unavailable
binding table is judged at its declaration, a malformed qualifier at
the application, and a missing member at the entry or raw argument. -/
def fnArgNameFaults (sc : NameScope) (q : Modules.Path) (pt : Point) (site qualifierSite : Site)
    (qualifier : List TyW) (miss : Miss) : List Staged :=
  let use := fnArgNameUse q pt (if qualifier.isEmpty then site else qualifierSite)
  let missing := [(Modules.Stage.semantic, condRej "FN-3" 6 site
    [qualifiedCalleeSpelling q (qualifier.map argumentSpelling), "no such member"])]
  match fnArgGroup sc q pt site with
  | some (.iface r _) =>
    if (fnArgIntroduction sc r qualifier).isNone then
      [(.semantic, condRej "FN-3" 3 qualifierSite
        [qualifierSpelling q (qualifier.map argumentSpelling), "the application names no introduction in scope"])]
    else missing
  | some (.binding r b) =>
    if !qualifier.isEmpty then
      [(.semantic, condRej "FN-3" 3 qualifierSite
        [qualifierSpelling q (qualifier.map argumentSpelling), "a binding name takes no arguments"])]
    else if (declaredBindingInterface sc r b).any fun i =>
        (i.members.findIdx? (·.name == q.comps.getLast?.getD "")).isNone then missing
    else []
  | none =>
    match lookup sc use with
    | .error found => ((missRejection use found).map fun r => (Modules.Stage.resolution, r)).toList
    | .ok _ =>
      match miss with
      | .qualified => [(.semantic, condRej "FN-3" 6 site [q.text, "not a function argument"])]
      | _ => ((missRejection use miss).map fun r => (Modules.Stage.resolution, r)).toList

/-- The enclosing declaration supplies the bounds of forwarded arguments
for both a raw function argument and a binding entry [FN-2]. `inv` is the
inventory the module is judged with. -/
def actualBounds (sc : NameScope) (inv : Inventory) (target : FnArgTarget) (s : Site) (ps : List XParam) (xs : List XArg) :
    List Modules.Rejection :=
  let window := match target with
    | .prelude n =>
      (Prelude.function? n).bind fun f => f.windowFault (XArg.types xs) s
    | _ => none
  if let some r := window then [r] else
  if ps.any (fun p => match p with | .ty _ b => b != .none | _ => false) then
    boundFaults { sc, inv, bounds := boundsOf sc sc.d } s ps xs
  else []

/-- `actualBounds` at a written list's arguments (`judgedArgs`). -/
def writtenActualBounds (sc : NameScope) (inv : Inventory) (target : FnArgTarget) (pt : Point) (s : Site)
    (ps : List XParam) (items : List TyW) : List Modules.Rejection :=
  match judgedArgs sc pt s items with
  | some xs => actualBounds sc inv target s ps xs
  | none => []

/-- Resolve each selected function independently of the binding's
header and member table. Its instantiation is checked at the entry
even when the member signature never mentions its parameters. Written
argument lookups are judged at their own occurrences. -/
def entryArgumentFaults (sc : NameScope) (inv : Inventory) (e : Modules.BindEntry) : List Staged :=
  let use := fnArgUse e.fn none e.site
  match fnArgTarget sc e.fn none e.site e.qualifier with
  | .error miss => fnArgNameFaults sc e.fn none e.site (e.qualifierSite.getD e.site) e.qualifier miss
  | .ok target =>
    let spelling := qualifiedCalleeSpelling e.fn (e.qualifier.map argumentSpelling)
    if let some r := extraFnArgs sc e.site spelling target e.targs then
      [(.semantic, r)]
    else
      let ps := match target with
        | .prelude _ | .source .. => functionParams sc use
        | _ => []
      match argumentKinds sc none e.site e.targs with
      | none => []
      | some actual =>
        if ps.map L3.kindOf == actual then
          (writtenActualBounds sc inv target none e.site ps e.targs).map fun r => (Modules.Stage.semantic, r)
        else [(Modules.Stage.semantic, condRej "FN-2" 1 e.site
          [e.fn.text, s!"{ps.map XParam.kind}", s!"{actual.map L3.Kind.text}"])]

-- spec FN-3 5b34dd31d0c3e0a8
/-- A raw function argument selects a fully instantiated ordinary function,
an in-scope function parameter, or a binding member. A failed lookup keeps
condition 1. In a binding, lookup failures inside the argument list are
reported at their written occurrences. Chapter6 checks an exchange's type
argument at the exchange operand's place and reports the complete written
argument [TYPE-9]. -/
def rawArgFaults (sc : NameScope) (inv : Inventory) (pt : Point) (site : Site) (q : Modules.Path) (k a : Nat) (targs : TyW)
    (qualifierSite : Option Site := none) :
    List Staged :=
  let use := fnArgUse q pt site
  let (qualifier, items, _) := (fnArgumentItems k a targs).getD ([], [], [])
  let spelling := qualifiedCalleeSpelling q (qualifier.map argumentSpelling)
  let check (target : FnArgTarget) (ps : List XParam) : List Staged :=
    match argumentKinds sc pt site items with
    | none =>
      if sc.d.kind == .binding then []
      else (expandArgs sc pt site items).2.map fun r => (Modules.Stage.resolution, r)
    | some actual =>
      if actual.length != ps.length then
        [(Modules.Stage.semantic, condRej "FN-3" 6 site [q.text, s!"{actual.length} of {ps.length} arguments"])]
      else if !(ps.map L3.kindOf == actual) then
        [(Modules.Stage.semantic, condRej "FN-3" 6 site [q.text, s!"{ps.map XParam.kind}", s!"{actual.map L3.Kind.text}"])]
      else (writtenActualBounds sc inv target pt site ps items).map fun r => (Modules.Stage.semantic, r)
  match fnArgTarget sc q pt site qualifier with
  | .error miss =>
    if q.single?.isSome && sc.l3.namesOperation ((q.comps.getLast?).getD "") then
      [(Modules.Stage.semantic, condRej "FN-3" 6 site [q.text, "an operation"])]
    else fnArgNameFaults sc q pt site (qualifierSite.getD site) qualifier miss
  | .ok target =>
    if let some r := extraFnArgs sc site spelling target items then [(.semantic, r)]
    else match target with
    | .prelude _ | .source .. => check target (functionParams sc use)
    | .formal _ | .member .. => []

/-! ## FN-4: refinement -/

/-- A signature's parameters and results as modes and types, read in a
scope with type, const and function arguments put for its parameters. -/
def sigMTs (sc : NameScope) (ps rs : List Param) (σ : List Ty) (ρ : List CArg) (φ : List FnTy) : List MT × List MT :=
  (ps.map fun x => (paramMT sc x).subst σ ρ φ, rs.map fun x => (paramMT sc x).subst σ ρ φ)

/-- A row with each parameter it names spelled by its position, so that two
signatures whose parameters differ only in spelling have one row. -/
def rowByPosition (ps : List Param) (row : List STok) : List STok :=
  let at? (n : String) : Option STok := (ps.findIdx? (·.name == n)).map fun k => .binder s!"#{k}"
  row.map fun t =>
    match t with
    | .binder n => (at? n).getD t
    | .path q => ((q.single?).bind at?).getD t
    | .lit s =>
      -- EFF-1 index and range endpoints denote value parameters.
      -- Field and payload names retain their written spelling.
      if s.startsWith "[" && s.endsWith "]" then
        let endpoint := fun x => match ps.findIdx? (·.name == x) with
          | some k => s!"#{k}"
          | none => x
        let names := (String.ofList (s.toList.drop 1).dropLast).splitOn ".."
        .lit ("[" ++ String.intercalate ".." (names.map endpoint) ++ "]")
      else t

-- spec FN-4 b3ff7fd79ce4bafb
-- spec FN-4 994cf3bfe244bbc4
-- spec FN-4 b096ac7268de6e20
-- spec FN-4 997b2c9ef4dc30e8
-- spec FN-4 967533470823d0be
-- spec FN-4 9c20f2bcadc8d83c
-- spec FN-4 26bb17d38e573148
-- spec FN-4 2389ce372b6a0904
-- spec FN-4 90e04c07dc818407
-- spec FN-4 3642e6aac626b247
-- spec FN-4 9d2a607a8604ac94
-- spec FN-4 3c0698e071ec7bed
-- spec FN-4 ea022a642d0b1896
/-- FN-4: an actual against its instantiated formal. Parameter and result
counts, modes and exact types agree in order, binder spellings taking no
part (condition 1); the actual's declared row is a subset of the formal's
after normalization (condition 2); an actual that waits needs a formal that
waits (condition 3); a repeatable formal needs a repeatable actual
(condition 4); and each place the actual's requirements and
postconditions read lies at or below a path that the formal's row or contract
names at the parameter of the same position (condition 5), the formal's paths
being `named` and the actual's reads `reads`. -/
def refines (l3 : L3Params) (site : Site) (what : String)
    (formal actual : List MT × List MT) (formalRow actualRow : List STok) (formalWaits actualWaits : Bool)
    (formalRepeats actualRepeats : Bool)
    (named reads : List Modules.NamedPlace) : Option Rejection :=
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
      else if formalRepeats && !actualRepeats then some (condRej "FN-4" 4 site [what, "repeatable"])
      else match reads.find? fun r => !named.any (·.covers r) with
        | some r => some (condRej "FN-4" 5 site [what, r.text])
        | none => none

structure InstantiatedSignature where
  types : List MT × List MT
  row : List STok
  waits : Bool
  repeatable : Bool
  /-- The paths its row names. -/
  paths : List Modules.NamedPlace
  /-- The places its requirements and postconditions read [EFF-5]. -/
  reads : List Modules.NamedPlace

def instantiateSignature (sc : NameScope) (ps rs : List Param) (row : List STok)
    (waits repeatable : Bool) (clauses : List Modules.Clause) (ts : List Ty) (cs : List CArg) (fs : List FnTy) : InstantiatedSignature :=
  ⟨sigMTs sc ps rs ts cs fs, rowByPosition ps row, waits, repeatable, Modules.rowPlaces ps row,
    Modules.contractPlaces ps
      ((Modules.genericBinders sc.d.header.generics).map fun b =>
        (b, ((CArg.param (constParamIndex sc.d b)).subst cs).text)) (reprStr sc.f) clauses⟩

/-- A generated formal's types are written in its interface. Substitute
the introduction's binders, then the enclosing declaration's arguments. An
interface's header holds no function parameter (FN-3 condition 8). -/
def fnFormalSignature (sc : NameScope) (position : Nat) (args : List XArg) :
    Option InstantiatedSignature := do
  let ts := XArg.types args
  let cs := XArg.consts args
  let fs := XArg.fns args
  let slots := sc.d.header.generics.flatMap fun g =>
    if g.kind == "fn" then [(sc, g.fnSig, ts, cs, fs)]
    else match groupScope sc g with
    | some (_, isc) =>
      if g.kind != "interface" then [] else
      let σ := (g.binders.filter Modules.isTypeId).map fun b => (Ty.param (typeParamIndex sc.d b)).subst ts cs fs
      let ρ := (g.binders.filter (!Modules.isTypeId ·)).map fun b => (CArg.param (constParamIndex sc.d b)).subst cs
      isc.d.members.map fun m => (isc, some m.sig, σ, ρ, [])
    | none => []
  let (src, some sig, σ, ρ, φ) ← slots[position]? | none
  return instantiateSignature src sig.params sig.results sig.row sig.waits sig.repeatable sig.clauses σ ρ φ

/-- A forwarded actual keeps its function parameter's signature or the
selected declaration and the arguments read in the binding. A prelude
function is read in its own PRE-1 scope. -/
def actualSignature (sc : NameScope) : XArg → Option InstantiatedSignature
  | .formal k => fnFormalSignature sc k []
  | .entry (.decl m n) args _ => do
    let (f, d) ← (Modules.inventory sc.p m).find? fun (_, d) => d.name == n && d.kind == .func
    let src := NameScope.of sc.pr sc.l3 sc.p m f d
    return instantiateSignature src d.header.params d.header.results d.header.row d.header.waits d.header.repeatable d.header.clauses
      (XArg.types args) (XArg.consts args) (XArg.fns args)
  | .entry (.prel n) args _ => do
    let f ← Prelude.function? n
    let sig := f.header
    return instantiateSignature f.scope sig.params sig.results sig.row sig.waits sig.repeatable sig.clauses
      (XArg.types args) (XArg.consts args) (XArg.fns args)
  | _ => none

def refineActual (sc : NameScope) (site : Site) (name : String)
    (formal : InstantiatedSignature) (actual : XArg) : Option Rejection := do
  let actual ← actualSignature sc actual
  refines sc.l3 site name formal.types actual.types formal.row actual.row formal.waits actual.waits
    formal.repeatable actual.repeatable
    (formal.paths ++ formal.reads) actual.reads

-- spec FN-4 3647217b8e342a30
-- spec FN-4 cae8a4fcb6b967c4
-- spec FN-4 95d13577b33fbdcd
/-- Each entry of a binding against its member's formal, the binding's
written application put for the interface's header parameters. The formal's
relations bind each actual (REL-6, part L7), which keeps its own
verification, and no law follows from a binding. -/
def entryFaults (sc : NameScope) (d : DeclView) : List Staged :=
  match d.bindsTo with
  | none => []
  | some (q, args) =>
    match lookup sc (bindUse q d.site) with
    | .ok (.target (.decl ir i) _) =>
      match scopeOf sc ir i, (expandArgs sc none d.site args).1 with
      | some isc, some app =>
        d.entries.filterMap fun e => do
          let mem ← i.members.find? (·.name == e.member)
          let [actual] ← (resolveFns sc none e.site [entryItem e]).run' [] | none
          let sig := mem.sig
          let formal := instantiateSignature isc sig.params sig.results sig.row sig.waits sig.repeatable sig.clauses (XArg.types app)
            (XArg.consts app) (XArg.fns app)
          (refineActual sc e.site e.member formal actual).map fun r => (Modules.Stage.semantic, r)
      | _, _ => []
    | _ => []

/-- Refinement can reject only at the entry whose actual signature it
compared. This does not require the other entries to be readable. -/
theorem entryFaults_origin {sc : NameScope} {d : DeclView} {bad : Staged}
    (h : bad ∈ entryFaults sc d) :
    bad.2.rule = "FN-4" ∧ ∃ e ∈ d.entries, bad.2.site = e.site := by
  unfold entryFaults at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  obtain ⟨e, member, found⟩ := List.mem_filterMap.mp h
  obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_, _, result⟩ := Option.bind_eq_some_iff.mp rest
  split at result <;> try contradiction
  obtain ⟨r, reported, rfl⟩ := Option.map_eq_some_iff.mp result
  unfold refineActual at reported
  obtain ⟨_, _, fault⟩ := Option.bind_eq_some_iff.mp reported
  unfold refines at fault
  dsimp only at fault
  repeat' first | (cases fault <;> exact ⟨rfl, e, member, rfl⟩) | split at fault

def rawCount (w : TyW) : Nat :=
  (w.filter fun | .fnArg .. => true | _ => false).length

/-- A group can contribute several positions at one written site. A raw
function actual's children start after its head and qualifier. -/
def locatedArguments (d : DeclView) (parent : Site) (root : Option Nat)
    (token ordinal : Nat) (items : List TyW) : List (TyW × Site) :=
  let (_, _, reversed) := items.foldl (init := (token, ordinal, [])) fun (token, ordinal, sites) w =>
    let raw := (d.rawArgSites.lookup ordinal).getD parent
    let site := match root with
      | some r => (d.sitesAt r token raw).argument
      | none => raw
    (token + w.length, ordinal + rawCount w, (w, site) :: sites)
  reversed.reverse

def callArgumentSites (d : DeclView) (i : Nat) (c : CallW) : List (TyW × Site) :=
  let pt := some i
  let root := d.constRoots.findIdx? (· == appRoot pt c.site (fun n => WTok.fnArg c.callee n) c.targs)
  let before := (L3.rawItems d).takeWhile fun (p, _, site) => p != pt || site != c.site
  let prior := (before.map (fun (_, w, _) => rawCount w)).sum + (c.bare.map rawCount).sum
  locatedArguments d c.site root 1 prior c.targs

/-- One argument of an expanded application with its function resolved
where it is written. One that names no function stays as it is. -/
def resolvedArgument (depth : Nat) (sc : NameScope) (pt : Point) (memo : BindingMemo) : XArg × Site × TyW → XArg
  | (t, site, w) =>
    match (resolveFnsAt depth sc pt site (w.length + 1) [t]).run' memo with
    | some [x] => x
    | _ => t

/-- The function parameters the types of a mode and type name. -/
def MT.fnParams : MT → List Nat
  | .owned t => t.fnParams
  | .ref (.one t) => t.fnParams
  | .ref (.run _ t) => t.fnParams
  | .unread _ => []

/-- The signature of function parameter `k` at an application's arguments,
which its types can name [FN-4]. While an argument names no function, a
signature that names a function parameter has no instance to compare, and
FN-3 reports that argument. -/
def formalAt (csc : NameScope) (k : Nat) (args : List XArg) : Option InstantiatedSignature := do
  let own ← fnFormalSignature csc k []
  let unresolved := args.any fun | .raw .. => true | _ => false
  if unresolved && (own.types.1 ++ own.types.2).any (!·.fnParams.isEmpty) then none
  else fnFormalSignature csc k args

/-- Apply FN-4 to the actuals written in one complete generic application.
A separate invocation checks each nested function's own application. -/
def refineArguments (sc csc : NameScope) (pt : Point) (written : List (TyW × Site)) : List Staged :=
  if !written.any (fun (w, _) => match w with | .fnArg .. :: _ => true | _ => false) then [] else
  let depth := L3.FullArguments.bound sc.p + 1
  let read : StateM BindingMemo (Option (List (XArg × Site × TyW) × BindingMemo)) := do
    let items ← written.mapM fun (w, site) => do
      let expanded ← expandItemAt depth sc pt site w
      return expanded.toOption.map fun args => args.map fun x => (x, site, w)
    let memo ← get
    return (items.mapM id).map fun xs => (xs.flatten, memo)
  match read.run' [] with
  | some (expanded, memo) =>
    let ps := expandParams csc csc.d.header.generics
    let xs := expanded.map Prod.fst
    if !kindsAgree ps xs then []
    else
      let full := expanded.map (resolvedArgument depth sc pt memo)
      let functions := (ps.zip expanded).filterMap fun
        | (.fn .., actual) => some actual
        | _ => none
      (indexed functions).filterMap fun (k, t, site, w) => do
        let .fnArg q n a :: rest := w | none
        let (qualifier, _, _) ← fnArgumentItems n a rest
        let formal ← formalAt csc k full
        let read := resolveFnsAt depth sc pt site (w.length + 1) [t]
        let some [actual] := read.run' memo | none
        let spelling := qualifiedCalleeSpelling q (qualifier.map argumentSpelling)
        (refineActual sc site spelling formal actual).map fun r => (Modules.Stage.semantic, r)
  | none => []

/-- Function-kind arguments written in a direct ordinary call. -/
def rawArgRefinement (sc : NameScope) (i : Nat) (c : CallW) : List Staged :=
  match lookup sc { path := c.callee, domain := .lexical, admits := [.function], role := "callee name",
                    point := some i, site := c.site } with
  | .ok (.target (.decl r cd) _) =>
    match scopeOf sc r cd with
    | some csc => refineArguments sc csc (some i) (callArgumentSites sc.d i c)
    | none => []
  | _ => []

/-- A raw function actual with its own generic arguments is another
receiving application. Its children's raw spans follow the qualifier. -/
def nestedArgRefinement (sc : NameScope) (pt : Point) (ordinal : Nat) (site : Site)
    (q : Modules.Path) (k a : Nat) (rest : TyW) : List Staged :=
  if k == 0 then [] else
  match fnArgumentItems k a rest with
  | some (qualifier, items, _) =>
    match fnArgTarget sc q pt site qualifier with
    | .ok (.source r d) =>
      match scopeOf sc r d with
      | some csc =>
        let first := ordinal + 1 + rawCount qualifier.flatten
        refineArguments sc csc pt (locatedArguments sc.d site none 0 first items)
      | none => []
    | _ => []
  | _ => []

end Kernel
