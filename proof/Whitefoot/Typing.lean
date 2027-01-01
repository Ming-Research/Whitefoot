module

public import Whitefoot.Declarations
public import Whitefoot.Numeric
public import Whitefoot.OpJudgments
public import Whitefoot.OpTable
public import Whitefoot.Ops

/-!
# Typing and assignment (part L3)

TYPE-5's modes and types over a function's written body, TYPE-7's reads
through a reference, SET-1's assignment, and the conditions of other rules
that typing reads where a body writes them: TYPE-2's opaque constructions
and destructurings and its readonly places, TYPE-8's positions, TYPE-10's
window parts and page selector, FN-2's written instantiations, FN-5's
qualified member calls, and TYPE-6's lookups of labels, arm names and
construction type names. Each rejection carries its stage of DIAG-4.

Typing walks a body's statements in written order, each binder taking the
mode and type its initializer gives, so no binder's pair depends on a later
statement: the walk is the reconstruction TYPE-5 states.
-/

@[expose] public section


namespace Kernel

open Modules (genericBinders Program ModId FileId DeclView Site Rejection StmtW StmtKind ArmHead ArmW Param FnSigW PlaceW PStep
  AtomW ExprW CallW TyW WTok Target DeclRef FieldView Sig MemberView STok Generic indexed)

/-! ## Modes and types -/

-- spec TYPE-5 b8ea825c36fec222
-- spec TYPE-4 e8de327fa5b8af3f
/-- The mode and type an expression produces or a position fixes: an owned
value of a type, or a reference of a kind [TYPE-8]. Two agree exactly when
they are one mode and one type: nothing converts.

`unread` is what a declared type that does not read in full gives, with
whether the declaration writes a reference. The fault is reported where the
type is written. Nothing is known here to disagree with, so it agrees with
every pair and no use of it forms a report [DIAG-4]. A type that holds a
named const by its name is alike (`MT.reads`). -/
inductive MT where
  | owned (t : Ty)
  | ref (k : RefKind)
  | unread (isRef : Bool)

/-- Whether a const argument holds a named const by its name, as one does
that CONST-2 gives no value or a value below zero. -/
def CArg.holdsName : CArg → Bool
  | .named _ => true
  | .op _ a b => a.holdsName || b.holdsName
  | _ => false

mutual
/-- Whether a type holds a named const by its name, at any depth of its
type and function arguments. -/
def Ty.holdsName : Ty → Bool
  | .named _ ts cs fs => Ty.holdsNameList ts || cs.any CArg.holdsName || FnTy.holdsNameList fs
  | .run _ e => e.holdsName
  | _ => false

def Ty.holdsNameList : List Ty → Bool
  | [] => false
  | t :: ts => t.holdsName || Ty.holdsNameList ts

def FnTy.holdsName : FnTy → Bool
  | .param _ => false
  | .fn _ ts cs fs => Ty.holdsNameList ts || cs.any CArg.holdsName || FnTy.holdsNameList fs

def FnTy.holdsNameList : List FnTy → Bool
  | [] => false
  | f :: fs => f.holdsName || FnTy.holdsNameList fs
end

/-- Whether a mode and type reads in full. CONST-2 or CONST-1 has refused a
named const that a type holds by its name where it is written, and the name
does not say which const it is. -/
def MT.reads : MT → Bool
  | .owned t | .ref (.one t) | .ref (.run _ t) => !t.holdsName
  | .unread _ => false

def MT.agrees (a b : MT) : Bool :=
  !a.reads || !b.reads ||
    match a, b with
    | .owned a, .owned b => a.agrees b
    | .ref a, .ref b => a.agrees b
    | _, _ => false

def MT.subst (σ : List Ty) (ρ : List CArg) (φ : List FnTy) : MT → MT
  | .owned t => .owned (t.subst σ ρ φ)
  | .ref (.one t) => .ref (.one (t.subst σ ρ φ))
  | .ref (.run p e) => .ref (.run p (e.subst σ ρ φ))
  | .unread r => .unread r

def RefKind.text : RefKind → String
  | .one t => s!"&{t.text}"
  | .run false e => s!"&[{e.text}]"
  | .run true e => s!"&Run<{e.text}>"

def MT.text : MT → String
  | .owned t => t.text
  | .ref k => k.text
  | .unread _ => "a type that does not read"

def MT.isRef : MT → Bool
  | .ref _ => true
  | .unread r => r
  | .owned _ => false

/-- The owned type of a mode and type, if it is one. -/
def MT.ownedTy? : MT → Option Ty
  | .owned t => some t
  | .ref _ | .unread _ => none

/-- A rejection that cites a rule's condition. -/
def condRej (rule : String) (k : Nat) (site : Site) (payload : List String) : Rejection :=
  { rule, site, payload := s!"condition {k}" :: payload }

/-- A rejection of a rule whose conditions are not numbered. -/
def plainRej (rule : String) (site : Site) (payload : List String) : Rejection := { rule, site, payload }

/-- A rejection with the stage that judges it. -/
abbrev Staged := Modules.Stage × Rejection

/-- A place that an assignment's target writes, or that an argument names at a
reference parameter whose row writes it, at the point of its statement, with
the rejection that SET-1 gives the target. -/
structure PlaceWrite where
  pt : Point
  place : PlaceW
  set1 : Option Rejection := none

/-- Typing's state: the rejections found so far, and the field selections,
constructions and destructurings typed so far, each with the struct or enum
it selects from, as part L13's view holds them. -/
structure TState where
  staged : List Staged := []
  uses : List Modules.Use := []
  /-- The const items that an assignment's target, or an argument at a
  reference parameter whose row writes it, is rooted at, each with the
  site of that target or argument; CONST-2 refuses them. -/
  constWrites : List (String × Site) := []
  /-- The places written, judged once the walk has typed every local
  (`judgeWrites`). -/
  writes : List PlaceWrite := []

abbrev TM := StateM TState

def emit (st : Modules.Stage) (r : Rejection) : TM Unit := modify fun s => { s with staged := s.staged ++ [(st, r)] }

def emitAll (st : Modules.Stage) (rs : List Rejection) : TM Unit :=
  modify fun s => { s with staged := s.staged ++ rs.map (st, ·) }

/-- A verdict of `Judgments.lean` as a rejection at a site. -/
def Verdict.toRejection (site : Site) : Verdict → Option Rejection
  | .reject rule _ at_ payload repair =>
    some { rule, site, payload := [at_, reprStr payload], repair := repair.map reprStr }
  | _ => none

/-- Records a use whose owner typing gives. -/
def note (cx : NameScope) (owner : DeclId) (k : DeclRef → Modules.UseKind) (site : Site) : TM Unit :=
  modify fun s => { s with uses := s.uses ++ [{ kind := k (owner.toRef cx.p.stdRoot), site }] }

/-- A local's mode and type. -/
structure LocalTy where
  mt : MT

/-- What typing a declaration reads: its scope, the program's inventory, its
type parameters' bounds and each local's mode and type so far, by its
spelling, the point that declares it and the scope it is declared in, so
that two arms of one match may each bind a spelling. -/
structure TCtx where
  sc : NameScope
  inv : Inventory
  bounds : List Bound
  locals : List ((String × Point × ScopeKey) × LocalTy) := []

def TCtx.localTy (cx : TCtx) (l : LocalDecl) : Option LocalTy :=
  cx.locals.lookup (l.name, l.point, l.scope)

/-- A written type's elaboration in the context, its failed lookup emitted in
the resolution stage. -/
def TCtx.elab (cx : TCtx) (pt : Point) (site : Site) (t : TyW) : TM (Option Ty) := do
  match elabTy cx.sc pt site t with
  | .ok ty => pure (some ty)
  | .error (some r) =>
    emit .resolution r
    pure none
  | .error none => pure none

/-- The type TYPE-8 judges a written type by. A type that does not read in
full, because it nests a run or a function argument of it is at fault, is
judged by its shape [TYPE-8]. -/
def formTy (sc : NameScope) (pt : Point) (site : Site) (t : TyW) : Except (Option Rejection) Ty :=
  match elabTy sc pt site t with
  | .error none => shapeTy sc pt site t
  | read => read

/-- `formTy` in the context, its failed lookup emitted in the resolution
stage. -/
def TCtx.form (cx : TCtx) (pt : Point) (site : Site) (t : TyW) : TM (Option Ty) := do
  match formTy cx.sc pt site t with
  | .ok ty => pure (some ty)
  | .error (some r) =>
    emit .resolution r
    pure none
  | .error none => pure none

/-! ## Instantiations written in types [FN-2] -/

-- spec FN-2 6830569b03d6a008
-- spec FN-2 5a5edd6e82be8691
-- spec FN-2 f8dc190fe9540f52
-- spec PRE-1 12ac40598d6944af
/-- Whether a bound admits an argument, the enclosing declaration's type
parameters having the bounds `ctx`: no bound admits every argument; `drop`
one with drop; `copy` one with copy; `int` and `float` the integer or the
float types and the parameters so bounded; `eq` the equality types. A
forwarded type parameter is judged by its own bound. -/
def Bound.admits (inv : Inventory) (ctx : List Bound) (b : Bound) (t : Ty) : Bool :=
  match b, t with
  | .none, _ => true
  | .drop, _ => decideDrop inv ctx t
  | .copy, _ => decideCopy inv ctx t
  | .int, .param k => boundOf ctx k == .int
  | .int, _ => t.isInteger
  | .float, .param k => boundOf ctx k == .float
  | .float, _ => t.isFloat
  | .eq, _ => decideEq inv ctx t

/-- Only shapes with both a cell-content and an inline row can omit
the final capacity argument [TYPE-12]. -/
def hasRuntimeCapacity (id : DeclId) : Bool :=
  (namedRow id []).any (·.placement == .cellContent) &&
  (namedRow id [.lit 0]).any (·.storage.contains .inline)

-- spec FN-2 6a11fddbc068b93a
-- spec FN-2 ed2e6a6162ada269
-- spec FN-2 5309c5081bc7e52c
-- spec FN-2 739728ca4e7cb511
mutual
/-- FN-2's conditions 1 and 2 on every nominal an elaborated type holds: its
arguments agree with the declaration's parameters in count and kind, only a
runtime capacity being omitted [TYPE-12], and each type argument is admitted
by its parameter's bound. A module reports both at the written application
instead (`applicationFaults` and `applicationBoundFaults`), because an
elaborated type keeps no site for its nested arguments. -/
def instantiationFaults (inv : Inventory) (ctx : List Bound) (site : Site) : Ty → List Rejection
  | .named d ts cs fs =>
    let own := match inv.find? d with
      | some decl =>
        if decl.tparams.length != ts.length ||
            (cs.length != decl.cparams && !(cs.isEmpty && hasRuntimeCapacity d)) ||
            fs.length != decl.fparams then
          [condRej "FN-2" 1 site [d.text,
            s!"{decl.tparams.length} type, {decl.cparams} const and {decl.fparams} function parameters",
            s!"{ts.length} type, {cs.length} const and {fs.length} function arguments"]]
        else
          ((decl.tparams.zip ts).filterMap fun (b, t) =>
            if b.admits inv ctx t then none else some (condRej "FN-2" 2 site [d.text, reprStr b, t.text]))
      | none => []
    own ++ instantiationFaultsList inv ctx site ts
  | .run _ e => instantiationFaults inv ctx site e
  | _ => []

def instantiationFaultsList (inv : Inventory) (ctx : List Bound) (site : Site) : List Ty → List Rejection
  | [] => []
  | t :: ts => instantiationFaults inv ctx site t ++ instantiationFaultsList inv ctx site ts
end

/-! ## Places -/

-- spec TYPE-5 6a25bcd48f61acd8
-- spec MSR-6 4fd63e58e1c8acbe
-- spec MSR-6 c6721614027d197d
-- spec MSR-6 f933ab7c26040334
/-- The place base's use: TYPE-5 states its lookup, which admits a runtime
value binding, a named const or a const generic [MSR-6]. -/
def placeBaseUse (p : PlaceW) (pt : Point) : NameUse :=
  { path := ⟨.here, [p.base]⟩, domain := .lexical, admits := [.value, .namedConst, .constGeneric],
    role := "place base", rule := "TYPE-5", cond := 2, point := pt, site := p.site }

/-- The class of a place's root, for SET-1's payload. -/
inductive RootClass where
  | ownedValue
  | refParam
  | localRef
  | constItem
  | constGeneric
  | loopBinder
  deriving DecidableEq, Repr

def RootClass.text : RootClass → String
  | .ownedValue => "owned value binding"
  | .refParam => "reference parameter"
  | .localRef => "local reference variable"
  | .constItem => "const item"
  | .constGeneric => "const generic"
  | .loopBinder => "counted-loop binder"

/-- A typed place: its mode and type and its root's class. -/
structure PlaceTy where
  mt : MT
  root : RootClass

/-- The four window parts [WIN-2]. -/
def windowParts : List String := ["next", "last", "filled", "free"]

/-- A window type: one whose length is exact and below its capacity, as its
Measures cell gives [TYPE-12]. -/
def isWindow (inv : Inventory) (t : Ty) : Bool :=
  (measuresOf inv t).contains .lenExact

/-- The field a nominal type's declaration declares under a spelling, read at
the type's arguments, with whether it is readonly and the declaration's
identity. -/
def fieldOf (inv : Inventory) (t : Ty) (name : String) (variant : Option String := none) :
    Option (Ty × Bool × DeclId) :=
  match t with
  | .named d ts cs fas =>
    (inv.find? d).bind fun decl =>
      let fs : List Field := match variant with
        | none => decl.fields
        | some v => ((decl.variants.find? fun (x : Variant) => x.name == v).map fun (x : Variant) => x.fields).getD []
      (fs.find? fun (f : Field) => f.name == name).map fun (f : Field) => (f.ty.subst ts cs fas, f.readonly, d)
  | _ => none

/-- A field's mode and type at its nominal's arguments. -/
def Field.mode (f : Field) (ts : List Ty) (cs : List CArg) (fas : List FnTy) : MT :=
  if f.reads then .owned (f.ty.subst ts cs fas) else .unread false

/-- Whether the declared type of the field `fieldOf` finds reads in full. -/
def fieldReads (inv : Inventory) (t : Ty) (name : String) (variant : Option String := none) : Bool :=
  match t with
  | .named d _ _ _ =>
    ((inv.find? d).bind fun decl =>
      let fs : List Field := match variant with
        | none => decl.fields
        | some v => ((decl.variants.find? fun (x : Variant) => x.name == v).map fun (x : Variant) => x.fields).getD []
      fs.find? fun (f : Field) => f.name == name).all (·.reads)
  | _ => true

/-- The mode and type of a field `fieldOf` finds at the type `ft`. -/
def fieldMode (inv : Inventory) (t : Ty) (name : String) (variant : Option String) (ft : Ty) : MT :=
  if fieldReads inv t name variant then .owned ft else .unread false

/-- The mode and type a named constant's declared type gives a place. A named
constant has no binders, so its value is read at the empty substitution,
leaving its declaration available as written. -/
def constMode : Option Ty → MT
  | some t => .owned (t.subst [] [] [])
  | none => .unread false

-- spec TYPE-2 264fe9b2a76659a7
/-- Whether a readonly field of a declaration is ordinary where a module
writes: inside the module that declares a source struct, and nowhere for a
field the prelude or a host module declares [TYPE-2]. -/
def readonlyOrdinary (m : ModId) : DeclId → Bool
  | .program n _ => n == m
  | _ => false

/-- A place base's mode and type and its class, once its lookup finds it. A
local that no statement has typed gives none. -/
def foundTy (cx : TCtx) : Found → Option PlaceTy
  | .local l =>
    if l.cls == .constGeneric then
      some { mt := .owned ((constParamTy cx.sc l.name).getD Ty.u64), root := .constGeneric }
    else
      match cx.localTy l with
      | some lt =>
        some { mt := lt.mt,
               root := if l.sort == .loopBinder then .loopBinder
                 else if lt.mt.isRef then (if l.sort == .param then .refParam else .localRef)
                 else .ownedValue }
      | none => none
  | .target (.decl (.decl m n) _) .namedConst =>
    some { mt := constMode (namedConstTy cx.sc m n), root := .constItem }
  | .target _ _ => none

/-- The span of an atom. That of a borrow begins at its `&`, which stands
directly before the place [FORM-1]. -/
def Modules.AtomW.site : AtomW → Site
  | .lit _ _ s => s
  | .read p | .move p => p.site
  | .borrow p => { p.site with start := p.site.start - 1 }

def Modules.ExprW.site : ExprW → Site
  | .atom a => a.site
  | .infix _ _ _ s => s
  | .call c => c.site

def Modules.ExprW.isBorrow : ExprW → Bool
  | .atom (.borrow _) => true
  | _ => false

-- spec TYPE-7 11bfaf244ba9d2f6
-- spec TYPE-5 dc54966e6daff01b
/-- A reference where a position requires an owned value. A reference binding
whose referent the position admits is read without its referent step, TYPE-7's
condition 1; a borrow, and a binding of any other referent, is TYPE-5's
condition 4 with the `expected` text. Without that text the position's own
rule reports the second case. -/
def referenceFault (e : ExprW) (admits : Ty → Bool) (expected : Option String) : MT → Option Rejection
  | .ref k =>
    let admitted := !e.isBorrow && match k with
      | .one t => admits t
      | .run _ _ => false
    if admitted then some (condRej "TYPE-7" 1 e.site [k.text])
    else expected.map fun x => condRej "TYPE-5" 4 e.site [x, k.text]
  | _ => none

/-! ### The types a place's steps select -/

/-- The mode and type of an offset that has a type of `offsetTypes`. -/
def offsetMT : Ty → MT
  | .run p e => .ref (.run p e)
  | t => .owned t

/-- Whether an offset is a key-set place [OP-4]. -/
def MT.isKeySet : MT → Bool
  | .owned t => t == keySetTy
  | _ => false

/-- Whether an atom moves its place's value out. -/
def Modules.AtomW.isMove : AtomW → Bool
  | .move _ => true
  | _ => false

/-- How a whole place is used: whether it is written, and the use that a
subscript or the selector `all` ending it has. -/
structure PlaceUse where
  writing : Bool := false
  subscript : SubscriptUse := .other

/-- How the place a step selects is used: by the steps after it, or, where it
ends the place, as the whole place is. -/
def useBefore (rest : List PStep) (whole : SubscriptUse) : SubscriptUse :=
  match rest with
  | [] => whole
  | .index _ :: _ => .subscriptBase
  | .field "len" :: _ => .lengthBase
  | _ => .other

-- spec OP-4 8a25a4d6f250f9db
-- spec OP-4 21ab60044be41602
-- spec OP-4 445ae202521628bf
/-- OP-4's conditions on a subscript's types and position: a base whose cell
admits no subscript, a run selector or a key-set offset in a position
`positionFault` refuses, and an offset outside its cell's offset types. A
reference to a value the cell admits is TYPE-7's. The view gives a selector no
site of its own, so a failure there stands at the offset. A key-set offset is
the set's place, so a `move` of it, which hands the set over, is refused as an
offset of no admitted type. The bounds
obligation is `judgeOp4`'s. An offset with no type has its own report. -/
def subscriptFault (inv : Inventory) (page : Bool) (t : Ty) (use : SubscriptUse) (i : AtomW)
    (offset : Option MT) : Option Rejection :=
  let op4 (at_ : String) (f : SubscriptFailure) : Option Rejection :=
    (Verdict.reject "OP-4" .semantic at_ (.subscript f) (some .given)).toRejection i.site
  match offsetTypes inv t with
  | none => op4 "selector" (.noSubscript t)
  | some types =>
    match positionFault types (subscriptSelectsRun inv page t) (offset.any MT.isKeySet) use with
    | some (at_, f) => op4 at_ f
    | none =>
      offset.bind fun mt =>
        if (types.any fun u => (offsetMT u).agrees mt) && !(i.isMove && mt.isKeySet) then none
        else (referenceFault (.atom i) types.contains none mt).or (op4 "offset" (.offset types))

-- spec TYPE-5 dc54966e6daff01b
-- spec TYPE-5 3cf191879aa21a64
/-- A range step's endpoints, each of the owned type `u64`: a reference to one
is TYPE-7's, and any other pair TYPE-5's condition 4 at the endpoint. -/
def endpointFaults (bounds : List AtomW) (types : List (Option MT)) : List Rejection :=
  (bounds.zip types).filterMap fun (i, m) =>
    m.bind fun mt =>
      if (MT.owned Ty.u64).agrees mt then none
      else (referenceFault (.atom i) (· == Ty.u64) none mt).or (some (condRej "TYPE-5" 4 i.site [Ty.u64.text, mt.text]))

/-- Whether the page selector `pages` follows a place of the type [TYPE-10]. -/
def hasPages (inv : Inventory) (t : Ty) : Bool := (rowOf inv t).subscript.contains .page

/-- Whether the selector `all` follows a place of the type: segmented storage,
whose elements it selects in segment order [REF-4]. -/
def hasSegments (inv : Inventory) (t : Ty) : Bool := (rowOf inv t).subscript.contains .segmentOffset

/-- Whether the steps end in the page selector, whose place alone of the
places a field step selects is a run. -/
def endsInPages (steps : List PStep) (t : Ty) : Bool :=
  match steps.getLast?, t with
  | some (.field "pages"), .run _ _ => true
  | _, _ => false

-- spec TYPE-2 b8996b0a79ecfaca
-- spec TYPE-10 dc0d947c10de51f9
-- spec TYPE-10 4ff617b6c942ff9d
-- spec TYPE-7 dbf18c629b907387
-- spec TYPE-5 ccb8b40ece9344d6
-- spec TYPE-5 2c71a70ca7bfa4f8
-- spec TYPE-7 22ff83114e9bd4e0
-- spec TYPE-7 6eef5b3f8cad21b5
-- spec TYPE-7 2d0b482214729387
-- spec TYPE-10 4a57d95b5c3627ba
-- spec TYPE-10 e707696b7b1dde42
-- spec TYPE-10 15670a9b1fb204d2
-- spec REF-4 5d122c11425c4d49
-- spec OP-4 5b21c106f7e6d3ce
/-- A place's mode and type, its steps applied from its base outward: a field
suffix selects a field its base's type declares or a measure its Measures
cell names, its place of the field's declared type after substitution; the
referent step after a reference to one referent denotes a place of the
referent's type, and after a reference to a run the run, admitted only as
the base of an element subscript, a range step or its length measure. A
window part is a name rules read, never a place a program forms, and the
page selector `pages` is admitted as the base of its length measure or of a
page subscript. The selector `all` of segmented storage selects the run of
every element where it ends a borrow's complete place [REF-4]; it is no field,
so elsewhere it is a name the type does not have. `how` says how the whole
place is used: an assignment's target is written, and there a step through a readonly field not ordinary
there, or through a measure, is TYPE-2's condition 3; the use of a subscript
that ends the place is OP-4's. A step from a place whose declared type does not read
selects a place with no type either, and so does an offset atom with no
type. `offsets` holds each step's offset atoms' modes and types
(`placeOffsets`).
A range step over a base with no range kind selects no place of a type
either, and is refused where the reference forms [REF-4]. A successful range
step leaves the run type in the walk, so another range step uses that type
and its reference origin. -/
def walkTy (cx : TCtx) (pt : Point) (p : PlaceW) (how : PlaceUse) (offsets : List (List (Option MT))) :
    TM (Option PlaceTy) := do
  let use := placeBaseUse p pt
  match lookup cx.sc use with
  | .error miss =>
    match missRejection use miss with
    | some r => emit .resolution r
    | none => pure ()
    pure none
  | .ok found =>
    match foundTy cx found with
    | none => pure none
    | some s0 =>
      let mut cur := s0
      let mut ok := true
      let mut k := 0
      for x in p.steps.zip offsets do
        if ok then
          let rest := p.steps.drop (k + 1)
          match x.1, cur.mt with
          | .referent, .ref (.one t) => cur := { cur with mt := .owned t }
          | .referent, .ref (.run pg e) => cur := { cur with mt := .owned (.run pg e) }
          | .referent, .owned t =>
            emit .semantic (condRej "TYPE-7" 3 p.site [t.text, "no reference"])
            ok := false
          | .field _, .ref k' =>
            emit .semantic (condRej "TYPE-7" 1 p.site [k'.text])
            ok := false
          | .field name, .owned t =>
            if windowParts.contains name && isWindow cx.inv t then
              emit .semantic (plainRej "TYPE-10" p.site [name, if how.writing then "write" else "read"])
              ok := false
            else if name == "pages" && hasPages cx.inv t then
              match rest.head? with
              | some (.field "len") | some (.index _) => cur := { cur with mt := .owned (.run true (((elementType cx.inv t).getD .unit))) }
              | _ =>
                emit .semantic (plainRej "TYPE-10" p.site [name, "a use other than its length or a page subscript"])
                ok := false
            else if name == "all" && hasSegments cx.inv t && rest.isEmpty && how.subscript == .borrowPlace then
              cur := { cur with mt := .owned (.run false ((elementType cx.inv t).getD .unit)) }
            else
              match fieldOf cx.inv t name with
              | some (ft, ro, owner) =>
                note cx.sc owner (fun r => .field r none name) p.site
                if how.writing && ro && !readonlyOrdinary cx.sc.m owner then
                  emit .semantic (condRej "TYPE-2" 3 p.site [owner.text, name])
                  ok := false
                else cur := { cur with mt := fieldMode cx.inv t name none ft }
              | none =>
                match t with
                | .run _ _ =>
                  if name == "len" then
                    if how.writing then
                      emit .semantic (condRej "TYPE-2" 3 p.site [t.text, name])
                      ok := false
                    else cur := { cur with mt := .owned Ty.u64 }
                  else
                    emit .semantic (condRej "TYPE-7" 2 p.site [t.text, name])
                    ok := false
                | _ =>
                  if (measuresOf cx.inv t).any (·.name == name) || name == "len" && rest.isEmpty && (measuresOf cx.inv t).any (·.name == "pages.len") then
                    if how.writing then
                      emit .semantic (condRej "TYPE-2" 3 p.site [t.text, name])
                      ok := false
                    else cur := { cur with mt := .owned Ty.u64 }
                  else
                    emit .semantic (condRej "TYPE-5" 3 p.site [t.text, name])
                    ok := false
          | .payload v f, .owned t =>
            match fieldOf cx.inv t f (some v) with
            | some (ft, _, owner) =>
              note cx.sc owner (fun r => .field r (some v) f) p.site
              cur := { cur with mt := fieldMode cx.inv t f (some v) ft }
            | none =>
              emit .semantic (condRej "TYPE-5" 3 p.site [t.text, s!"{v}.{f}"])
              ok := false
          | .index i, .owned t =>
            let page := endsInPages (p.steps.take k) t
            let offset := x.2.headD none
            match subscriptFault cx.inv page t (useBefore rest how.subscript) i offset with
            | some r =>
              emit .semantic r
              ok := false
            | none =>
              cur := { cur with mt := .owned (subscriptType cx.inv page (offset.any MT.isKeySet) t) }
          | .range lo hi, .owned t =>
            match endpointFaults [lo, hi] x.2 with
            | [] =>
              match rangeReference cx.inv t with
              | some r => cur := { cur with mt := .owned r }
              | none => ok := false
            | faults =>
              emitAll .semantic faults
              ok := false
          | _, .ref k' =>
            emit .semantic (condRej "TYPE-7" 1 p.site [k'.text])
            ok := false
          | _, .unread _ => cur := { cur with mt := .unread false }
        k := k + 1
      pure (if ok && offsets.all (·.all (·.isSome)) then some cur else none)

/-! ## Atoms and expressions -/

/-- Whether a place of a run type is a run selector, whose borrow forms a run
reference [REF-4]: a range, a segment or a page, the last two by an index, or
every element of segmented storage. -/
def Modules.PlaceW.selectsRun (p : PlaceW) : Bool :=
  match p.steps.getLast? with
  | some (.range _ _) | some (.index _) | some (.field "all") => true
  | _ => false

/-- The mode and type of an atom that reads or moves its place, whose steps'
offsets have the types `offsets`: the place's. A run referent has no value of
its own, which is TYPE-7's condition 2. -/
def placeReadTy (cx : TCtx) (pt : Point) (p : PlaceW) (offsets : List (List (Option MT))) : TM (Option MT) := do
  match ← walkTy cx pt p {} offsets with
  | some { mt := .owned (.run pg e), .. } =>
    emit .semantic (condRej "TYPE-7" 2 p.site [(Ty.run pg e).text])
    pure none
  | some pl => pure (some pl.mt)
  | none => pure none

/-- The mode and type of the borrow `&p`, a reference to its place, and a run
reference where the place is a run selector. A borrow of a complete run is
TYPE-7's condition 2. -/
def borrowTy (cx : TCtx) (pt : Point) (p : PlaceW) (offsets : List (List (Option MT))) : TM (Option MT) := do
  -- MSR-1: a borrow whose complete place selects a measure no field
  -- declares. The page count is the measure `pages.len` of the place the
  -- page selector follows [TYPE-10].
  let measured : Option (List PStep × String) :=
    match p.steps.reverse with
    | .field "len" :: .field "pages" :: before => some (before.reverse, "pages.len")
    | .field name :: before => some (before.reverse, name)
    | _ => none
  if let some (steps, name) := measured then
    let base : PlaceW := { p with steps := steps }
    let use := useBefore (p.steps.drop steps.length) .other
    match (Id.run ((walkTy cx pt base { subscript := use } (offsets.take steps.length)).run {})).1 with
    | some { mt := .owned t, .. } =>
      if let some r := (judgeMsr1Borrow cx.inv t name).toRejection p.site then emit .semantic r
    | _ => pure ()
  match ← walkTy cx pt p { subscript := .borrowPlace } offsets with
  | some { mt := .owned (.run pg e), .. } =>
    if p.selectsRun then pure (some (.ref (.run pg e)))
    else
      emit .semantic (condRej "TYPE-7" 2 p.site [(Ty.run pg e).text, "a borrow of the complete run"])
      pure none
  | some { mt := .owned t, .. } => pure (some (.ref (.one t)))
  | some { mt := .ref k, .. } => pure (some (.ref k))
  | some { mt := .unread _, .. } => pure (some (.unread true))
  | none => pure none

/-- The type of a literal written as an offset, its suffix's: a primitive type
or a type parameter of the declaration `d` [FORM-5]. No position of an offset
takes any other, which stands here as `unit`; `checkOffsetLiterals` reports a
suffix that no literal takes. -/
def literalOffset (d : DeclView) : TyW → Ty
  | [.prim suffix] => (primTy suffix).getD .unit
  | [.name q 0] =>
    match q.comps with
    | [x] => if (typeBinders d.header.generics).contains x then .param (typeParamIndex d x) else .unit
    | _ => .unit
  | _ => .unit

mutual
-- spec TYPE-5 6a25bcd48f61acd8
/-- The mode and type of an atom written as an offset or a range bound, a
place with steps and offsets of its own included. Its place's base is looked
up where it is written, and each failure stands at the atom that has it
[TYPE-5]. -/
def offsetTy (cx : TCtx) (pt : Point) : AtomW → TM (Option MT)
  | .lit _ suffix _ => pure (some (.owned (literalOffset cx.sc.d suffix)))
  | .read p => do
    let offsets ← placeOffsets cx pt p
    placeReadTy cx pt p offsets
  | .move p => do
    let offsets ← placeOffsets cx pt p
    placeReadTy cx pt p offsets
  | .borrow p => do
    let offsets ← placeOffsets cx pt p
    borrowTy cx pt p offsets

/-- The modes and types of the offset atoms of each step of a place, in
written order. They are judged whatever the place's own base or an earlier
step gives. -/
def placeOffsets (cx : TCtx) (pt : Point) : PlaceW → TM (List (List (Option MT)))
  | ⟨_, steps, _⟩ => stepsOffsets cx pt steps

def stepsOffsets (cx : TCtx) (pt : Point) : List PStep → TM (List (List (Option MT)))
  | [] => pure []
  | st :: rest => do
    let first ← stepOffsets cx pt st
    let more ← stepsOffsets cx pt rest
    pure (first :: more)

/-- A subscript's offset, or a range step's lower and then its upper bound. -/
def stepOffsets (cx : TCtx) (pt : Point) : PStep → TM (List (Option MT))
  | .index i => do
    let offset ← offsetTy cx pt i
    pure [offset]
  | .range lo hi => do
    let lower ← offsetTy cx pt lo
    let upper ← offsetTy cx pt hi
    pure [lower, upper]
  | .field _ => pure []
  | .payload _ _ => pure []
  | .referent => pure []
end

/-- A place's mode and type (`walkTy`), after its offset atoms'. -/
def placeTy (cx : TCtx) (pt : Point) (p : PlaceW) (how : PlaceUse) : TM (Option PlaceTy) := do
  let offsets ← placeOffsets cx pt p
  walkTy cx pt p how offsets

-- spec FN-2 7a64fd0d3c0c2b6e
-- spec FN-2 36bde1be445b54b8
-- spec TYPE-7 7f0aec389e5ed509
/-- An atom's mode and type: a literal carries its suffix, a generic numeric
literal's being a type parameter, which must carry the integer or the float
bound [FN-2]; a read or a move takes its place's (`placeReadTy`); a borrow forms a
reference to its place (`borrowTy`). A run referent used other than as the
base of an element subscript, a range step or its length measure, a borrow of
the complete run included, is TYPE-7's condition 2. -/
def atomTy (cx : TCtx) (pt : Point) : AtomW → TM (Option MT)
  | .lit text suffix site => do
    if suffix.isEmpty then pure (some (.owned .unit))
    else
      let t ← cx.elab pt site suffix
      match t with
      | some (.param k) =>
        if boundOf cx.bounds k == .int || boundOf cx.bounds k == .float then pure (some (.owned (.param k)))
        else
          emit .semantic (condRej "FN-2" 3 site [text, reprStr (boundOf cx.bounds k)])
          pure none
      | some ty => pure (some (.owned ty))
      | none => pure none
  | .read p => offsetTy cx pt (.read p)
  | .move p => offsetTy cx pt (.move p)
  | .borrow p => offsetTy cx pt (.borrow p)

-- spec TYPE-5 3cf191879aa21a64
/-- An expression in a position that fixes a mode and type: a mismatch is
TYPE-5's condition 4, payload the expected and the actual pair, except a
reference where a value is required, which `referenceFault` judges. -/
def expect (e : ExprW) (expected actual : MT) : TM Unit := do
  -- A substituted parameter can itself supply a closed expression.
  -- Evaluate such arguments on both sides before comparing [CONST-1].
  let expected := expected.subst [] [] []
  let actual := actual.subst [] [] []
  if expected.agrees actual then pure ()
  else
    let fault := match expected with
      | .owned t => referenceFault e t.agrees (some expected.text) actual
      | _ => none
    emit .semantic (fault.getD (condRej "TYPE-5" 4 e.site [expected.text, actual.text]))

/-! ## Calls and constructions -/

/-- What a call's callee names. -/
inductive CalleeIs where
  /-- A source function of a module, its record and declaration. -/
  | source (m : ModId) (f : FileId) (d : DeclView)
  /-- A prelude function, by name. -/
  | prelude (name : String)
  /-- A generic list's function parameter of the enclosing declaration. -/
  | formal (g : Generic)
  /-- An operation family [OP-7]. -/
  | op (name : String)
  /-- A struct or a prelude variant's construction, or an enum variant's. -/
  | construct (id : DeclId) (variant : Option String)
  /-- A qualified member call of an interface. -/
  | member (r : DeclRef) (iface : DeclView) (name : String)

/-- Whether a spelling is a type name: its first character is uppercase. -/
def isTypeSpelling (s : String) : Bool :=
  match s.toList.head? with
  | some c => c.isUpper
  | none => false

/-- A member selects the nominal domain. A bare name must denote
a constructor, including the variant named by a record alias. -/
def typeCalleeUse (q : Modules.Path) (pt : Point) (member : Option String) (site : Site) : NameUse :=
  { path := q, point := pt, site, role := "construction type name",
    domain := if member.isSome then .nominal else .constructor,
    admits := if member.isSome then [.nominalType, .interface] else [.structCtor, .enumVariant] }

def typeCallee (sc : NameScope) (pt : Point) (q : Modules.Path) (member : Option String) (s : Site) :
    Except Miss (Option CalleeIs) :=
  match lookup sc (typeCalleeUse q pt member s) with
  | .error miss => .error miss
  | .ok x => .ok (match member, x with
    | some v, .target (.decl r d) _ =>
      if d.kind == .interface then some (.member r d v)
      else some (.construct (DeclId.ofRef sc.p.stdRoot r) (some v))
    | some v, .target (.prelude n _) _ => some (.construct (.prelude n) (some v))
    | none, .target (.decl r _) _ => some (.construct (DeclId.ofRef sc.p.stdRoot r) none)
    | none, .target (.variant r _ v) .enumVariant =>
      some (.construct (DeclId.ofRef sc.p.stdRoot r) (some v))
    | none, .target (.prelude n _) .enumVariant =>
      match Prelude.variantOwner n with
      | some (e, _) => some (.construct e (some n))
      | none => none
    | none, .target (.prelude n _) _ => some (.construct (.prelude n) none)
    | _, _ => none)

/-- A call or function argument can write an OPNAME as well as an IDENT.
Only the dotless identifiers are reserved names [TYPE-6]. Resolve a dotted
spelling against the operation table itself [OP-7]. -/
def L3Params.namesOperation (l3 : L3Params) (name : String) : Bool :=
  l3.opNames.contains name || (name.contains '.' && (OpFamily.ofSpelling? name).isSome)

-- spec TYPE-5 051cdbd47013c85e
-- spec FN-5 3f4f3fbd4e578e43
/-- What a call's callee names: a callee whose name is a type's resolves in
the constructor domain to a struct or a variant, which makes the
call a construction; one with a member resolves in the nominal-type domain
to an enum, whose variant it constructs, or to an interface, whose member it
calls; any other in the lexical domain's callables to a function, a
function parameter or an operation family. A failed callee lookup is
OP-7's; a failed construction type name TYPE-6's. -/
def resolveCallee (cx : TCtx) (pt : Point) (c : CallW) : TM (Option CalleeIs) := do
  let name := (c.callee.comps.getLast?).getD ""
  if c.member.isSome || isTypeSpelling name then
    match typeCallee cx.sc pt c.callee c.member c.site with
    | .ok found => pure found
    | .error miss =>
      match missRejection (typeCalleeUse c.callee pt c.member c.site) miss with
      | some r => emit .resolution r
      | none => pure ()
      pure none
  else
    let use : NameUse := { path := c.callee, domain := .lexical, admits := [.function, .fnParam],
                           role := "callee name", rule := "OP-7", point := pt, site := c.site }
    match lookup cx.sc use with
    | .ok (.local l) =>
      match cx.sc.d.header.generics.find? (·.name == l.name) with
      | some g => pure (some (.formal g))
      | none => pure none
    | .ok (.target (.decl r d) _) =>
      match declSource cx.sc.p r d with
      | some (m, f) => pure (some (.source m f d))
      | none => pure none
    | .ok (.target (.prelude n _) _) => pure (some (.prelude n))
    | .ok _ => pure none
    | .error miss =>
      if c.callee.single?.isSome && cx.sc.l3.namesOperation name then pure (some (.op name))
      else
        match missRejection use miss with
        | some r => emit .resolution { r with payload := ["no family"] ++ r.payload }
        | none => pure ()
        pure none

/-- A callee's signature read at the call: its parameters' and results'
modes and types with the written type and const arguments put for its
parameters. -/
structure CallSig where
  params : List (String × MT)
  results : List MT
  row : List STok := []

/-- A written parameter's mode and type in a scope. -/
def paramMT (sc : NameScope) (x : Param) : MT :=
  match declaredTy sc x.ty with
  | some t => if x.kind == "&" then .ref (RefKind.ofReferent t) else .owned t
  | none => .unread (x.kind == "&")

/-- The type, const and function arguments a written list gives after FN-3's expansion,
elaborated in the caller. Chapter 6 reports each failed lookup at its
written use, so the list's own site carries no second report. -/
def writtenCallArgs (cx : TCtx) (pt : Point) (site : Site) (ts : List TyW) :
    Option (List Ty × List CArg × List FnTy) := do
  let args ← (expandArgs cx.sc pt site ts).1
  let fs ← writtenFns cx.sc pt site ts
  return (XArg.types args, XArg.consts args, fs)

-- spec FN-2 6a11fddbc068b93a
-- spec FN-2 ed2e6a6162ada269
-- spec FN-2 5309c5081bc7e52c
/-- FN-2's condition 2 at a written instantiation, both lists expanded by
FN-3: each type argument admitted by its parameter's bound, a forwarded type
parameter by its own bound. Condition 1, the lists' kinds, is judged first
by `kindsAgree`. -/
def boundFaults (cx : TCtx) (site : Site) (ps : List XParam) (xs : List XArg) : List Rejection :=
  (ps.zip xs).filterMap fun
    | (.ty n b, .ty t) => if b.admits cx.inv cx.bounds t then none else some (condRej "FN-2" 2 site [n, reprStr b, t.text])
    | _ => none

/-- FN-2's condition 2 at a written instantiation's list (`judgedArgs`). -/
def writtenBoundFaults (cx : TCtx) (pt : Point) (site : Site) (ps : List XParam) (items : List TyW) :
    List Rejection :=
  match judgedArgs cx.sc pt site items with
  | some xs => boundFaults cx site ps xs
  | none => []

/-- Whether a written instantiation's arguments agree with its callee's
parameters in count and kind, both expanded by FN-3 [FN-2 condition 1]. -/
def kindsAgree (ps : List XParam) (xs : List XArg) : Bool :=
  ps.map L3.kindOf == xs.map XArg.kindOf

/-- The kinds of a written list's positions where they differ from the
header's [FN-2 condition 1]. -/
def kindMismatch (sc : NameScope) (pt : Point) (site : Site) (items : List TyW) (header : List L3.Kind) :
    Option (List L3.Kind) :=
  match argumentKinds sc pt site items with
  | some actual => if header == actual then none else some actual
  | none => none

-- spec TYPE-5 edc8cc64fa5212e7
/-- A source callee's signature at a call: its boundary as its declaration
writes it, read in the callee's own scope, at the call's written type, const
and function arguments. -/
def sourceSig (cx : TCtx) (m : ModId) (f : FileId) (d : DeclView) (σ : List Ty) (ρ : List CArg) (φ : List FnTy) : CallSig :=
  let sc := NameScope.of cx.sc.pr cx.sc.l3 cx.sc.p m f d
  { params := d.header.params.map fun x => (x.name, (paramMT sc x).subst σ ρ φ),
    results := d.header.results.map fun x => (paramMT sc x).subst σ ρ φ,
    row := d.header.row }

/-- Whether a row writes a parameter: it names the parameter after `writes`.
A row's tokens are its effect words and, for each place it names, the
place's base as a binder followed by each field suffix as `.f`. -/
def rowWrites (row : List STok) (name : String) : Bool :=
  (row.foldl (fun (acc : Bool × Bool) t =>
    match t with
    | .lit "writes" => (acc.1, true)
    | .lit w => if w.startsWith "." then acc else (acc.1, false)
    | .binder n => (acc.1 || (acc.2 && n == name), acc.2)
    | .path q => (acc.1 || (acc.2 && q.single? == some name), acc.2)) (false, false)).1

/-- The arguments of a call or a construction, each against its parameter's
or field's mode and type, by position, and each that names a place through
a readonly field not ordinary here, or a measure, at a reference parameter
whose row writes it [TYPE-2]. A place named there is recorded, whether the
argument borrows it or is a reference binding, since only the whole walk says
what a binding names (`judgeWrites`). -/
def checkArgs (cx : TCtx) (pt : Point) (formals : List (String × MT)) (row : List STok)
    (args : List (String × AtomW)) : TM Unit := do
  for (fp, (_, a)) in formals.zip args do
    match ← atomTy cx pt a with
    | some actual => expect (.atom a) fp.2 actual
    | none => pure ()
    match a, fp.2 with
    | .borrow pl, .ref _ | .borrow pl, .unread true =>
      if rowWrites row fp.1 then
        match ← placeTy cx pt pl { writing := true, subscript := .borrowPlace } with
        | some t =>
          if t.root == .constItem then modify fun s => { s with constWrites := s.constWrites ++ [(pl.base, pl.site)] }
          modify fun s => { s with writes := s.writes ++ [{ pt, place := pl }] }
        | none => pure ()
    | .read pl, .ref _ | .move pl, .ref _ | .read pl, .unread true | .move pl, .unread true =>
      if rowWrites row fp.1 && pl.steps.isEmpty then
        modify fun s => { s with writes := s.writes ++ [{ pt, place := pl }] }
    | _, _ => pure ()

/-- When instantiation fails there are no expected operand types. Each
operand still has its own lookups and field accesses [TYPE-5, MOD-5]. -/
def checkOperands (cx : TCtx) (pt : Point) (args : List (String × AtomW)) : TM Unit := do
  for (_, a) in args do
    let _ ← atomTy cx pt a
    pure ()

-- spec TYPE-5 8e75fe8815086086
/-- TYPE-5 compares the sequence in written order, before the type separates
the three kinds. -/
def constructionFault (c : CallW) (id : DeclId) (header : L3.ConstructionHeader)
    (actual : List L3.Kind) : Option Rejection :=
  if !c.targs.isEmpty || (header.requiresList && c.bare.isEmpty) then
    some (condRej "TYPE-5" 6 c.site [id.text, s!"{c.bare.length} arguments after the name",
      s!"{c.targs.length} after `::`"])
  else if header.kinds == actual then none
  else some (condRej "TYPE-5" 6 c.site [id.text, s!"{header.kinds.map L3.Kind.text}", s!"{actual.map L3.Kind.text}"])

-- spec TYPE-5 90687d583f2945d5
/-- TYPE-5's condition 8: a construction that writes a variant after a type
name constructs a variant that a source enum of that name declares. A
standard library module's enum is a source enum; the prelude's variants are
written alone. -/
def variantFault (inv : Inventory) (c : CallW) (id : DeclId) : Option Rejection :=
  c.member.bind fun v =>
    let declared := match id with
      | .prelude _ => false
      | _ => (inv.find? id).any fun (d : Decl) => d.kind == DeclKind.enum && d.variants.any (·.name == v)
    if declared then none else some (condRej "TYPE-5" 8 c.site [c.callee.text, v])

-- spec TYPE-2 3f5120d2fb252669
-- spec TYPE-2 e15c5691ad1d11be
-- spec TYPE-2 97f0046ec72df990
/-- A construction: its nominal's arguments written directly after the
nominal's name, matching its expanded parameters in count and kind, a
prelude variant written alone; an opaque struct is never
constructed by a program, a value of it being formed only by what the build
supplies; and each field value of its field's declared type. Where no field
gives an operand's type, an undeclared variant included (`variantFault`),
each operand has its own lookups alone. Every operand is visited once. -/
def constructedTy (cx : TCtx) (pt : Point) (c : CallW) (id : DeclId) (variant : Option String) :
    TM (Option MT) := do
  match cx.inv.find? id with
  | none =>
    checkOperands cx pt c.args
    pure none
  | some decl =>
    if decl.isOpaque then
      emit .semantic (condRej "TYPE-2" 1 c.site [id.text])
      checkOperands cx pt c.args
      -- Opacity prevents a value. The written list can still disagree
      -- with the constructor header at this same node.
      let fault := do
        let actual ← argumentKinds cx.sc pt c.site c.bare
        let header ← L3.constructionHeader cx.sc id
        constructionFault c id header actual
      if let some r := fault then emit .semantic r
      pure none
    else
      note cx.sc id (fun r => .construct r variant (c.args.map (·.1))) c.site
      let some header := L3.constructionHeader cx.sc id | do
        checkOperands cx pt c.args
        return none
      if let some r := (argumentKinds cx.sc pt c.site c.bare).bind (constructionFault c id header) then
        emit .semantic r
        checkOperands cx pt c.args
        return none
      -- Chapter 6 resolves each argument at its own site. A second
      -- report here would point at the whole construction.
      let some args := (expandArgs cx.sc pt c.site c.bare).1 | do
        checkOperands cx pt c.args
        return none
      let ts := XArg.types args
      let cs := XArg.consts args
      let some fas := writtenFns cx.sc pt c.site c.bare | do
        checkOperands cx pt c.args
        return none
      let t : Ty := .named id ts cs fas
      let fields : List Field := match variant with
        | some v => ((decl.variants.find? fun (x : Variant) => x.name == v).map fun (x : Variant) => x.fields).getD []
        | none => decl.fields
      let formals := fields.map fun (f : Field) => (f.name, f.mode ts cs fas)
      (if (variantFault cx.inv c id).isSome then checkOperands cx pt c.args
        else checkArgs cx pt formals [] c.args : TM Unit)
      pure (some (.owned t))

/-- A construction whose written variant, if it writes one, its source enum
declares. -/
def constructionTy (cx : TCtx) (pt : Point) (c : CallW) (id : DeclId) (variant : Option String) :
    TM (Option MT) := do
  let result ← constructedTy cx pt c id variant
  if let some r := variantFault cx.inv c id then emit .semantic r
  pure result

/-- An added list has an application root whose head spans the callee,
including the qualifier of a member call. Without a root use the
recorded callee span, or the call if the record has no finer site. -/
def boundCalleeSite (d : DeclView) (pt : Point) (c : CallW) : Site :=
  let fallback := c.calleeSite.getD c.site
  if c.targs.isEmpty then fallback else
  let root := appRoot pt c.site (fun n => WTok.fnArg c.callee n) c.targs
  match d.constRoots.findIdx? (· == root) with
  | some i => (d.sitesAt i 0 fallback).argument
  | none => fallback

-- spec FN-5 8af3764c35dca219
-- spec FN-5 cd4041c4f037b3fb
-- spec FN-5 2d0723295fe1b9f1
-- spec FN-5 68ec44a8e217f12c
-- spec FN-5 c7844103180df8b4
/-- The introduction a qualified member call of the interface `r` names, with
its position in the generic list: with no written application, the one
in-scope introduction of that interface; with one, the introduction whose
binders it writes in order, selected from the written applications before
substitution. Two in scope and none written is FN-5's condition 2; a
written application that names no in-scope introduction, or a member call
with none in scope, names no introduction [FN-3 condition 3]. -/
def memberApp (sc : NameScope) (r : DeclRef) (c : CallW) (pt : Point := none) :
    Except Rejection (Nat × Generic) :=
  let apps := introductions sc r
  match c.bare with
  | [] =>
    match apps with
    | [x] => .ok x
    | [] => .error (condRej "FN-3" 3 c.site [c.callee.text, "no introduction of the interface is in scope"])
    | _ => .error (condRej "FN-5" 2 (boundCalleeSite sc.d pt c)
        [c.callee.text, s!"{apps.length} applications in scope"])
  | bare =>
    match introductionOf sc r bare with
    | some x => .ok x
    | none => .error (condRej "FN-3" 3 c.site [c.callee.text, "the written application names no introduction in scope"])

/-- A qualified member call names the member of its spelling of the
introduction `memberApp` selects; it names its arguments by the formal's
parameter names. Its signature is the member's, read in its interface, the
introduction's type binders put for the interface's type parameters and its
const binders for its const parameters. The header holds no function
parameter (FN-3 condition 8). -/
def memberCall (cx : TCtx) (pt : Point) (c : CallW) (r : DeclRef) (iface : DeclView) (name : String) :
    TM (Option CallSig) := do
  match iface.members.find? (·.name == name) with
  | none =>
    emit .semantic (condRej "FN-5" 1 (boundCalleeSite cx.sc.d pt c) [c.callee.text, name])
    pure none
  | some mem =>
    match memberApp cx.sc r c pt, scopeOf cx.sc r iface with
    | .error rej, _ =>
      emit .semantic rej
      pure none
    | .ok (_, g), some isc =>
      let σ := (g.binders.filter Modules.isTypeId).map fun b => Ty.param (typeParamIndex cx.sc.d b)
      let ρ := (g.binders.filter (!Modules.isTypeId ·)).map fun b => CArg.param (constParamIndex cx.sc.d b)
      let mt (x : Param) : MT := (paramMT isc x).subst σ ρ []
      pure (some { params := mem.sig.params.map fun x => (x.name, mt x), results := mem.sig.results.map mt,
                   row := mem.sig.row })
    | .ok _, none => pure none

-- spec FN-5 f6fb19fe8fe0ed00
/-- A function parameter's signature, read in the enclosing declaration. -/
def formalSig (cx : TCtx) (g : Generic) : CallSig :=
  match g.fnSig with
  | some s =>
    { params := s.params.map fun x => (x.name, paramMT cx.sc x), results := s.results.map (paramMT cx.sc),
      row := s.row }
  | none => { params := [], results := [] }

def qualifierSpelling (q : Modules.Path) (qualifier : List String) : String :=
  let group : Modules.Path := { q with comps := q.comps.dropLast }
  if qualifier.isEmpty then group.text else s!"{group.text}<{", ".intercalate qualifier}>"

def qualifiedCalleeSpelling (q : Modules.Path) (qualifier : List String) : String :=
  if qualifier.isEmpty then q.text
  else s!"{qualifierSpelling q qualifier}::{q.comps.getLast?.getD ""}"

/-- Render the original argument before expansion. In the reverse walk
the stack holds the already rendered children in source order. -/
def argumentSpelling (w : TyW) : String :=
  let applyArgs (name sep : String) (k : Nat) (xs : List String) :=
    if k == 0 then name :: xs
    else (name ++ sep ++ "<" ++ ", ".intercalate (xs.take k) ++ ">") :: xs.drop k
  let parts := w.foldr (fun tok (xs : List String) => match tok with
    | .prim t => t :: xs
    | .const c => c.spelling :: xs
    | .name q k => applyArgs q.text "" k xs
    | .fnArg q k a => applyArgs ("fn " ++ qualifiedCalleeSpelling q (xs.take a)) "::" k (xs.drop a)
    | .run => ("[" ++ xs.headD "" ++ "]") :: xs.drop 1) []
  " ".intercalate parts

-- spec FN-2 d97a852ef6dff29d
def extraCallArgs (d : DeclView) (pt : Point) (c : CallW) (generics : List Generic) :
    Option Rejection :=
  if generics.isEmpty && !c.targs.isEmpty then
    some (condRej "FN-2" 4 (boundCalleeSite d pt c) (c.callee.text :: c.targs.map argumentSpelling))
  else none

-- spec FN-5 c7163aa78721213c
/-- Keep the member's qualifier and the written arguments before expansion. -/
def boundArgumentFault (d : DeclView) (pt : Point) (c : CallW) : Rejection :=
  let qualifier := if c.bare.isEmpty then "" else "<" ++ ", ".intercalate (c.bare.map argumentSpelling) ++ ">"
  let name := c.callee.text ++ qualifier ++ ((c.member.map ("::" ++ ·)).getD "")
  condRej "FN-5" 3 (boundCalleeSite d pt c) (name :: c.targs.map argumentSpelling)

/-- Whether an operation's written list holds types alone, as many as its
family's written arity [OP-7]. -/
def operationKinds (name : String) (ks : List L3.Kind) : Bool :=
  ks.all (· == .ty) &&
    match OpFamily.ofSpelling? name with
    | some (.op op) => ks.length == op.arity.2
    | some (.win _) => ks.isEmpty
    | none => true

/-- The written types an operation's row is read at: a list only after
complete expansion and agreement with the family's written arity. -/
def operationTypes (name : String) (xs : List XArg) : Option (List Ty) :=
  if operationKinds name (xs.map XArg.kindOf) then some (XArg.types xs) else none

namespace Prelude

/-- Read PRE-1 in its own generic scope, independent of the caller's
aliases and type parameters. -/
def Function.scope (f : Function) : NameScope := preludeScope f.name f.header

def implicitHeader (name : String) : Bool :=
  name == "swap" || WinOp.all.any (·.spelling == name)

/-- The compiler-owned arguments of a direct call, in signature order.
The two windows of a split are separated by the source index. -/
def operandTypes (name : String) (ts : List Ty) : Option (List Ty) := do
  let w ← ts.head?
  if name == "swap" || name == "free_empty" then return [w]
  if name == "append" || name == "split_off" then return [w, ← ts.getLast?]
  if name == "grow" || name == "grow_paged" then return [← winElem (← boxContent w)]
  return [w, ← winElem w]

/-- The type an operand supplies to an inferred argument. An operand whose
type does not read supplies none, so `inferredArgs` stops before it asks. -/
def actualType : MT → Ty
  | .owned t | .ref (.one t) => t
  | .ref (.run p t) => .run p t
  | .unread _ => .unit

/-- Selecting a window operation as a function supplies the ordinary
generic list. It must give the same shape and element arguments the
operation would infer from those parameter types at a direct call. A list
that holds a named const by its name is compared no further (`MT.reads`). -/
def Function.windowFault (f : Function) (types : List Ty) (site : Site) :
    Option Rejection := do
  let row ← windowRows.find? (·.op.spelling == f.name)
  let ts := f.header.params.map fun p => actualType ((paramMT f.scope p).subst types [] [])
  let w ← ts.head?
  let verdict := if row.consumes then judgeOp14 w else judgeOp10 row w
  if let some r := verdict.toRejection site then return r
  if !Ty.holdsNameList types && ((row.admits ts).isNone || operandTypes f.name ts != some types) then
    return plainRej "OP-10" site (f.name :: types.map Ty.text)
  none

/-- The generic arguments the operands of a direct call supply. A written
list there still checks each operand's own lookups [TYPE-5, MOD-5]. Operand
types that disagree form no report where one holds a named const by its
name (`MT.reads`). -/
def inferredArgs (cx : TCtx) (pt : Point) (c : CallW) (name : String) :
    TM (Option (List XArg)) := do
  if !c.targs.isEmpty then
    emit .semantic {
      rule := "OP-10", site := c.site,
      payload := name :: (c.targs.map argumentSpelling ++ ["no written arguments"]),
      repair := some "remove the written generic arguments" }
    checkOperands cx pt c.args
    return none
  let mut ts := []
  let mut typed := true
  for (_, a) in c.args do
    match ← atomTy cx pt a with
    | some (.unread _) | none => typed := false
    | some m => ts := ts ++ [actualType m]
  if !typed then return none
  let some w := ts.head? | return none
  -- functionQuestions in Chapter6 orders the exchange's placement with
  -- the declaration's other TYPE-9 questions.
  if name != "swap" then
    let some row := windowRows.find? (·.op.spelling == name) | return none
    let verdict := if row.consumes then judgeOp14 w else judgeOp10 row w
    if let some r := verdict.toRejection c.site then
      emit .semantic r
      return none
    if (row.admits ts).isNone then
      if Ty.holdsNameList ts then return none
      emit .semantic (plainRej "OP-10" c.site (name :: ts.map Ty.text))
      return none
  return (operandTypes name ts).map fun xs => xs.map XArg.ty

/-- The written generic arguments of a call whose operands supply none. A
list that does not read still checks each operand's own lookups
[TYPE-5, MOD-5]. -/
def writtenArgs (cx : TCtx) (pt : Point) (c : CallW) (name : String) (ps : List XParam) :
    TM (Option (List XArg × List FnTy)) := do
  if let some actual := kindMismatch cx.sc pt c.site c.targs (ps.map L3.kindOf) then
    emit .semantic (condRej "FN-2" 1 c.site [name, s!"{ps.map XParam.kind}", s!"{actual.map L3.Kind.text}"])
    checkOperands cx pt c.args
    return none
  for r in writtenBoundFaults cx pt c.site ps c.targs do emit .semantic r
  let some xs := (expandArgs cx.sc pt c.site c.targs).1 | do
    checkOperands cx pt c.args
    return none
  let some φ := writtenFns cx.sc pt c.site c.targs | do
    checkOperands cx pt c.args
    return none
  return some (xs, φ)

/-- The generic arguments of a prelude call at the header `ps`, supplied by
its operands or written, with the function arguments among them. -/
def callArgs (cx : TCtx) (pt : Point) (c : CallW) (name : String) (ps : List XParam) :
    TM (Option (List XArg × List FnTy)) := do
  if implicitHeader name then
    let some xs ← inferredArgs cx pt c name | return none
    if !kindsAgree ps xs then
      emit .semantic (condRej "FN-2" 1 c.site
        [name, s!"{ps.map XParam.kind}", s!"{(xs.map XArg.kindOf).map L3.Kind.text}"])
      checkOperands cx pt c.args
      return none
    for r in boundFaults cx c.site ps xs do emit .semantic r
    return some (xs, [])
  else
    writtenArgs cx pt c name ps

end Prelude

/-- An operation call's operand types, in written order. OP-7 selects the
row all written operands meet, each an owned value of its operand cell;
no row reached through an operation's own spelling has a reference
operand. One operand that fails to type, or that types as a reference,
leaves the call no list. -/
def operandTypes (cx : TCtx) (pt : Point) (c : CallW) : Option (List Ty) :=
  c.args.mapM fun x => (Id.run ((atomTy cx pt x.2).run {})).1.bind MT.ownedTy?

-- spec FN-2 6a11fddbc068b93a
-- spec FN-5 3a7475cca875f430
-- spec TYPE-5 60482e857a13aa07
/-- A call's results: a construction's one value; a source function's
results at its written arguments, which agree with its generic list in
count and kind [FN-2] and which its bounds admit; a function parameter's
or a prelude function's results; an operation's row result (OP-7, part
L5). Each argument is judged against its parameter. -/
def callTy (cx : TCtx) (pt : Point) (c : CallW) : TM (Option (List MT) × Bool) := do
  match ← resolveCallee cx pt c with
  | none =>
    -- Each operand's place base is resolved whatever the callee [TYPE-5].
    checkOperands cx pt c.args
    pure (none, false)
  | some (.construct id v) =>
    let r ← constructionTy cx pt c id v
    pure (r.map ([·]), true)
  | some (.op name) =>
    -- Each operand has its own lookups and field accesses [TYPE-5].
    checkOperands cx pt c.args
    -- Chapter 6 reports failed lookups at their individual argument
    -- sites. Only a complete expansion can reach the operation row.
    if (argumentKinds cx.sc pt c.site c.targs).any (!operationKinds name ·) then
      emit .semantic (plainRej "OP-7" c.site ["node", reprStr (Payload.resolution name .writtenArg)])
      return (none, false)
    let some targs := (expandArgs cx.sc pt c.site c.targs).1.bind (operationTypes name) | return (none, false)
    -- The row is asked only of every written operand's type [OP-7].
    let some tys := operandTypes cx pt c | return (none, false)
    pure (((opRowType cx.inv cx.bounds name targs tys).map fun t => [MT.owned t]), false)
  | some (.member r iface name) =>
    match ← memberCall cx pt c r iface name with
    | some s =>
      if !c.targs.isEmpty then emit .semantic (boundArgumentFault cx.sc.d pt c)
      checkArgs cx pt s.params s.row c.args
      pure (some s.results, false)
    | none =>
      checkOperands cx pt c.args
      pure (none, false)
  | some (.formal g) =>
    if !c.targs.isEmpty then emit .semantic (boundArgumentFault cx.sc.d pt c)
    let s := formalSig cx g
    checkArgs cx pt s.params s.row c.args
    pure (some s.results, false)
  | some (.prelude n) =>
    match Prelude.function? n with
    | some f =>
      let sig := f.header
      if let some r := extraCallArgs cx.sc.d pt c sig.generics then
        emit .semantic r
        return (none, false)
      let psc := preludeScope n sig
      let ps := expandParams psc sig.generics
      let some (xs, φ) ← Prelude.callArgs cx pt c n ps | return (none, false)
      let (σ, ρ) := (XArg.types xs, XArg.consts xs)
      let s : CallSig := { params := sig.params.map fun x => (x.name, (paramMT psc x).subst σ ρ φ),
                           results := sig.results.map fun x => (paramMT psc x).subst σ ρ φ, row := sig.row }
      checkArgs cx pt s.params s.row c.args
      pure (some s.results, false)
    | none =>
      checkOperands cx pt c.args
      pure (none, false)
  | some (.source m f d) =>
    if let some r := extraCallArgs cx.sc.d pt c d.header.generics then
      emit .semantic r
      return (none, false)
    let ps := expandParams (NameScope.of cx.sc.pr cx.sc.l3 cx.sc.p m f d) d.header.generics
    if let some actual := kindMismatch cx.sc pt c.site c.targs (ps.map L3.kindOf) then
      emit .semantic (condRej "FN-2" 1 c.site [d.name, s!"{ps.map XParam.kind}", s!"{actual.map L3.Kind.text}"])
      checkOperands cx pt c.args
      return (none, false)
    for r in writtenBoundFaults cx pt c.site ps c.targs do emit .semantic r
    let some xs := (expandArgs cx.sc pt c.site c.targs).1 | do
      checkOperands cx pt c.args
      return (none, false)
    let some φ := writtenFns cx.sc pt c.site c.targs | do
      checkOperands cx pt c.args
      return (none, false)
    let s := sourceSig cx m f d (XArg.types xs) (XArg.consts xs) φ
    checkArgs cx pt s.params s.row c.args
    pure (some s.results, false)

-- spec TYPE-5 a86895157a5df936
-- spec OP-16 07938127e5a434cc
/-- An expression's mode and type. An `==` or a `!=` whose operands' type is
not an equality type has no row [OP-16], OP-7's refusal at the operator with
OP-16's repair (`eqVerdict`); every other operation takes its row's result
(OP-7, part L5). -/
def exprTy (cx : TCtx) (pt : Point) : ExprW → TM (Option MT)
  | .atom a => atomTy cx pt a
  | .infix op l r site => do
    let a ← atomTy cx pt l
    let b ← atomTy cx pt r
    match a, b with
    | some (.owned x), some (.owned y) =>
      match (if op == "==" || op == "!=" then (eqVerdict cx.inv cx.bounds x).toRejection site else none) with
      | some rej =>
        emit .semantic rej
        pure none
      | none => pure ((opRowType cx.inv cx.bounds op [] [x, y]).map MT.owned)
    | _, _ => pure none
  | .call c => do
    let (rs, _) ← callTy cx pt c
    match rs with
    | some [m] => pure (some m)
    | _ => pure none

/-! ## Statements -/

-- spec TYPE-5 60482e857a13aa07
-- spec TYPE-5 e4b2cbb5e82c8450
-- spec TYPE-5 e98ecb116682cdd8
-- spec TYPE-5 a86895157a5df936
-- spec TYPE-5 0cfc778e86c30c27
/-- The binders of a binder list take their call's results, binder `i` the
pair of result `i`; a binder list whose count differs from the call's
result count, or whose callee declares one result, is condition 5, and a
construction where the list requires a call condition 7. -/
def binderListTy (cx : TCtx) (pt : Point) (xs : List String) (c : CallW) : TM (List MT) := do
  let (rs, isConstruction) ← callTy cx pt c
  if isConstruction then
    emit .semantic (condRej "TYPE-5" 7 c.site [c.callee.text])
    pure []
  else
    match rs with
    | some ms =>
      if ms.length != xs.length || ms.length == 1 then
        emit .semantic (condRej "TYPE-5" 5 c.site [toString xs.length, toString ms.length])
        pure []
      else pure ms
    | none => pure []

/-- A local as typing's context names it: its spelling, the point that
declares it and the scope it is declared in. -/
abbrev LocalKey := String × Point × ScopeKey

/-- The handle is borrowed, and its binding refers to the enclosed state.
The handle judgment itself belongs to SHARE-2. -/
def atomicState : Option MT → Option Ty
  | some (.ref (.one (.named (.prelude n) [t] [] []))) =>
    if n == "Shared" || n == "SharedRead" then some t else none
  | _ => none

theorem atomicState_source {m : Option MT} {t : Ty} (h : atomicState m = some t) :
    ∃ n, m = some (.ref (.one (.named (.prelude n) [t] [] []))) := by
  unfold atomicState at h
  split at h
  · split at h
    · cases h
      exact ⟨_, rfl⟩
    · cases h
  · cases h

/-- All initializers are checked in the incoming context. Only the guard
and body see the new references. -/
def atomicTy (cx : TCtx) (i : Nat) (scope : List Nat) :
    List Modules.HandleW → TM (List (LocalKey × LocalTy))
  | [] => pure []
  | h :: hs => do
    let m ← exprTy cx (some i) (.atom (.borrow h.source))
    let rest ← atomicTy cx i scope hs
    match atomicState m with
    | some t => pure (((h.name, some i, .block scope), { mt := .ref (.one t) }) :: rest)
    | none => pure rest

/-- Why no write is admitted through a reference binding: its referent is not
writable-rooted [SET-1], or the path it names passes through a readonly field
that is not ordinary here, or a measure [TYPE-2], with the payload that names
the field. -/
inductive Barrier where
  | readOnly
  | through (payload : List String)
  deriving DecidableEq, Repr

/-- What an expression that may form a reference gives a binding: barriers of
its own, and every one that the local `like` has. -/
structure Given where
  barriers : List Barrier := []
  like : Option LocalKey := none

/-- What a reference to the place `p` takes from its base. A place that no
reference is `borrowed` from stands for its base alone; a borrowed one can
also be rooted at a loop's binder, a const generic or a const item, which no
write reaches. -/
def rootGiven (sc : NameScope) (pt : Point) (p : PlaceW) (borrowed : Bool) : Given :=
  match lookup sc (placeBaseUse p pt) with
  | .ok (.local l) =>
    if borrowed && (l.sort == .loopBinder || l.cls == .constGeneric) then { barriers := [.readOnly] }
    else { like := some (l.name, l.point, l.scope) }
  | _ => if borrowed then { barriers := [.readOnly] } else {}

/-- The barrier the steps of a place cross themselves: the rejection its
typing gives when it is written. -/
def crossed (cx : TCtx) (pt : Point) (p : PlaceW) : List Barrier :=
  ((Id.run ((placeTy cx pt p { writing := true }).run {})).2.staged.filter (·.2.rule == "TYPE-2")).map (.through ·.2.payload)

/-- Whether an expression reads a place through a reference. -/
def Modules.ExprW.throughReference : ExprW → Bool
  | .atom (.read p) | .atom (.move p) => p.steps.any fun
    | .referent => true
    | _ => false
  | _ => false

/-- What an expression gives, or, for a match's scrutinee (`selected`), what
the match gives its binders, which a selection through a reference binds to
places below the scrutinee's [OWN-13]. No reference is stored, so a place
with a step gives a value. -/
def exprGiven (cx : TCtx) (pt : Point) (selected : Bool) (e : ExprW) : Given :=
  match e with
  | .atom (.borrow p) =>
    let root := rootGiven cx.sc pt p true
    { root with barriers := root.barriers ++ crossed cx pt p }
  | .atom (.read p) | .atom (.move p) =>
    let root := rootGiven cx.sc pt p false
    if selected then { root with barriers := if e.throughReference then crossed cx pt p else [] }
    else if p.steps.isEmpty then root else {}
  | _ => {}

/-- The value initializer that a delivery in the block `scope` delivers to,
the innermost whose block holds it, and its binder. -/
def receiverOf (stmts : List StmtW) (scope : List Nat) : Option (Nat × StmtW × LocalKey) :=
  ((indexed stmts).filterMap fun (i, s) =>
    match s.kind with
    | .letValue x inner =>
      if (s.scope ++ [inner]).isPrefixOf scope then some (i, s, x, some i, ScopeKey.block s.scope) else none
    | _ => none).getLast?

/-- The bindings a statement names a reference by, and what it gives them. An
assignment to a complete binding rebinds it [REF-1]; that of a value changes
nothing here, since no value has a barrier. -/
def rebinds (cx : TCtx) (i : Nat) (s : StmtW) : List LocalKey × Given :=
  match s.kind with
  | .letE x e => ([(x, some i, .block s.scope)], exprGiven cx (some i) false e)
  | .assign target e _ =>
    if target.steps.isEmpty then
      ((rootGiven cx.sc (some i) target false).like.toList, exprGiven cx (some i) false e)
    else ([], {})
  | .give e => (((receiverOf cx.sc.d.stmts s.scope).map fun r => r.2.2).toList, exprGiven cx (some i) false e)
  | .matchS e arms =>
    let binders : List LocalKey := arms.flatMap fun a =>
      match a.head with
      | .variant _ binds _ => binds.map fun b => (b.2, some i, .block (s.scope ++ [a.inner]))
      | _ => []
    (binders, exprGiven cx (some i) true e)
  | _ => ([], {})

/-- The statement that runs when the one at `i`, in the block `scope`,
completes: the next one of its block, or, at the block's end, the loop the
block repeats for or the one after the statement that opens it. `fuel` bounds
the blocks left, each a step out. -/
def nextAfter (stmts : List StmtW) : Nat → List Nat → Nat → Option Nat
  | 0, _, _ => none
  | fuel + 1, scope, i =>
    match (indexed stmts).find? fun (j, s) => decide (i < j) && s.scope == scope with
    | some (j, _) => some j
    | none =>
      let opens (inner : Nat) (s : StmtW) : Bool := s.scope ++ [inner] == scope
      (indexed stmts).findSome? fun (k, s) =>
        match s.kind with
        | .loop _ b | .forLoop _ _ _ _ b => if opens b s then some k else none
        | .atomicS _ b | .letValue _ b => if opens b s then nextAfter stmts fuel s.scope k else none
        | .ifS _ a b => if opens a s || opens b s then nextAfter stmts fuel s.scope k else none
        | .matchS _ arms => if arms.any fun a => opens a.inner s then nextAfter stmts fuel s.scope k else none
        | _ => none

/-- The statements that may run directly after the one at `i` [GRAM-13]. -/
def successors (stmts : List StmtW) (i : Nat) (s : StmtW) : List Nat :=
  let past (k : Nat) (s : StmtW) : List Nat := (nextAfter stmts (s.scope.length + 1) s.scope k).toList
  let first (b : Nat) : List Nat :=
    (((indexed stmts).find? fun (_, t) => t.scope == s.scope ++ [b]).map (·.1)).toList
  let enter (b : Nat) : List Nat := if (first b).isEmpty then past i s else first b
  let target (label : Option String) : Option (Nat × StmtW) :=
    ((indexed stmts).filter fun (_, t) =>
      match t.kind with
      | .loop l b | .forLoop l _ _ _ b =>
        (label.isNone || l == label) && (t.scope ++ [b]).isPrefixOf s.scope
      | _ => false).getLast?
  match s.kind with
  | .ret _ => []
  | .give _ => (((receiverOf stmts s.scope).map fun r => past r.1 r.2.1)).getD []
  | .brk label => ((target label).map fun t => past t.1 t.2).getD []
  | .cont label => ((target label).map (·.1)).toList
  | .loop _ b => first b
  | .forLoop _ _ _ _ b => first b ++ past i s
  | .ifS _ a b => enter a ++ enter b
  | .matchS _ arms => arms.flatMap fun a => enter a.inner
  | .atomicS _ b | .letValue _ b => enter b
  | _ => past i s

/-- The barriers of the reference bindings before each statement, `none` for
one that no path has reached. -/
abbrev BarriersAt := List (Option (List (LocalKey × Barrier)))

/-- One pass over the statements in written order: each reached one passes its
own result to its successors, where the paths join by union [REF-1]. -/
def passBarriers (flow : List (Nat × List LocalKey × Given × List Nat)) (before : BarriersAt) : BarriersAt :=
  flow.foldl (fun st (i, keys, given, next) =>
      match st[i]?.join with
      | none => st
      | some known =>
        let taken := (known.filter fun x => given.like == some x.1).map (·.2)
        let gives := (given.barriers ++ taken).eraseDups
        let after := (known.filter fun x => !keys.contains x.1) ++ keys.flatMap fun key => gives.map (key, ·)
        next.foldl (fun st j =>
          let old := st[j]?.join.getD []
          st.set j (some (old ++ after.filter (!old.contains ·)))) st)
    before

/-- Passes until one adds nothing. -/
def settleBarriers (flow : List (Nat × List LocalKey × Given × List Nat)) : Nat → BarriersAt → BarriersAt
  | 0, st => st
  | fuel + 1, st =>
    let size (st : BarriersAt) : Nat := (st.map fun x => (x.map (·.length + 1)).getD 0).sum
    let next := passBarriers flow st
    if size next == size st then st else settleBarriers flow fuel next

/-- The barriers a body starts with: the reference parameters that the row
does not write are read-only [SET-1]. -/
def headerBarriers (d : DeclView) : List (LocalKey × Barrier) :=
  (d.header.params.filter fun x => x.kind == "&" && !rowWrites d.header.row x.name).map
    fun x => ((x.name, none, .header), .readOnly)

/-- The barriers of the reference bindings before each statement: a binding
has each barrier that some path to the statement last gave it. A check holds
for each path [REF-1], so one such path is enough, and a rebinding on every
path ends it. Each pass before the last adds a binding's barrier or a first
path to some statement, and a statement forms at most one barrier of its own
and the read-only one, which bounds them. The types of the places come from
the locals in `cx`. -/
def bodyBarriers (cx : TCtx) : BarriersAt :=
  let d := cx.sc.d
  let flow := (indexed d.stmts).map fun x =>
    (x.1, (rebinds cx x.1 x.2).1, (rebinds cx x.1 x.2).2, successors d.stmts x.1 x.2)
  let first : BarriersAt := (indexed d.stmts).map fun x =>
    if x.1 == 0 then some (headerBarriers d) else none
  settleBarriers flow (d.stmts.length * ((d.localDecls.length + 1) * (d.stmts.length + 2) + 1) + 1) first

/-- The barriers at a point. A statement that no path reaches reads those the
body starts with. -/
def BarriersAt.read (settled : BarriersAt) (d : DeclView) : Point → List (LocalKey × Barrier)
  | none => headerBarriers d
  | some i => settled[i]?.join.getD (headerBarriers d)

/-- A typed target's root is writable-rooted [SET-1]: an owned value binding,
or the referent of a reference that is not read-only there. A read-only
barrier rests on lookups alone, so the locals typed so far decide it. -/
def writableRooted (cx : TCtx) (pt : Point) (target : PlaceW) (pl : PlaceTy) : Bool :=
  match pl.root with
  | .ownedValue => true
  | .refParam | .localRef =>
    (rootGiven cx.sc pt target false).like.all fun key => !((bodyBarriers cx).read cx.sc.d pt).contains (key, .readOnly)
  | _ => false

-- spec SET-1 08deb6c17b274fdb
-- spec SET-1 cb27943faf30b9cb
-- spec SET-1 a0fa9a8579a95166
-- spec SET-1 51af3b3df223661a
-- spec SET-1 a7d12962c3571aa4
-- spec SET-1 619958d65c84fbbf
-- spec SET-1 0058d802c0903cfb
/-- SET-1's conditions on a typed target: a target rooted at a counted
loop's binder; a target that is not writable-rooted; a writable-rooted
target whose root is dead and that is not the complete owned binding,
which the store reinitializes. A place rooted at a const item is CONST-2's,
which forms the rejection, so this rule forms none. -/
def setConditions (cx : TCtx) (pt : Point) (target : PlaceW) (pl : PlaceTy) (rootLive : Bool) :
    Option Rejection :=
  let writable := ["owned value binding", "referent of a reference parameter whose row writes it",
    "referent of a local reference variable whose path is writable-rooted"]
  if pl.root == .loopBinder then some (condRej "SET-1" 1 target.site ([pl.root.text] ++ writable))
  else if pl.root == .constItem then none
  else if !writableRooted cx pt target pl then some (condRej "SET-1" 2 target.site ([pl.root.text] ++ writable))
  else if !rootLive && !target.steps.isEmpty then some (condRej "SET-1" 3 target.site ([pl.root.text] ++ writable))
  else none

-- spec SET-1 4d875ef6cc6e2aaa
-- spec SET-1 91f5383886c6b5d1
-- spec SET-1 566cee68f5fc1b9b
-- spec SET-1 0bec714c78e8381b
-- spec SET-1 d5d10a360727253f
-- spec TYPE-7 1f6165af393f29dd
-- spec TYPE-7 eaab53a37b765b60
/-- An assignment: its right side is judged first, then its target, resolved
by its base's lookup and declaring nothing, then the target's writability.
An assignment to a reference variable rebinds it when its right side forms
a reference and is TYPE-7's condition 4 otherwise; any other target takes
a right side of the owned mode of its selected type, a mismatch reported at
the right side. SET-1's rejection is recorded with the write, since TYPE-2
can reject the target instead (`judgeWrites`). A reference variable
whose declared type does not read has no pair to state in a report. -/
def assignTy (cx : TCtx) (pt : Point) (target : PlaceW) (e : ExprW) (rootLive : Bool) : TM Unit := do
  let rhs ← exprTy cx pt e
  match ← placeTy cx pt target { writing := true } with
  | none => pure ()
  | some pl =>
    if pl.root == .constItem then
      modify fun s => { s with constWrites := s.constWrites ++ [(target.base, target.site)] }
    match pl.mt, target.steps with
    | .ref _, [] =>
      match rhs with
      | some (.ref _) => pure ()
      | _ => emit .semantic (condRej "TYPE-7" 4 target.site [pl.mt.text])
    | .unread true, [] => pure ()
    | mt, _ =>
      let set1 := setConditions cx pt target pl rootLive
      modify fun s => { s with writes := s.writes ++ [{ pt, place := target, set1 }] }
      match set1, rhs with
      | none, some actual => expect e mt actual
      | _, _ => pure ()

/-- The stage of each of TYPE-6's conditions [DIAG-4]. -/
def type6Stage (k : Nat) : Modules.Stage :=
  if k ≤ 5 then .inventory else if k ≤ 9 then .resolution else .semantic

-- spec TYPE-6 3cc51980e08a4301
-- spec TYPE-6 be706cf5fea26384
-- spec TYPE-6 da27538c2f0afa5a
/-- A break or a continue: a labeled one resolves by its label's lookup, past
inner loops; an unlabeled one to the nearest enclosing loop, and outside
every loop it is condition 9. -/
def jumpTy (cx : TCtx) (i : Nat) (label : Option String) (site : Site) : TM Unit := do
  match label with
  | some l =>
    let use : NameUse := { path := ⟨.here, [l]⟩, domain := .label, admits := [.label], role := "label",
                           point := some i, site }
    match lookup cx.sc use with
    | .ok _ => pure ()
    | .error miss =>
      match missRejection use miss with
      | some r => emit .resolution r
      | none => pure ()
  | none =>
    if (enclosingStmtLoop cx.sc.d.stmts i).isNone then emit .resolution (type6Rej 9 site [])

/-- Resolve an arm's variant against the scrutinee. Typing and the
projection of a binding's argument site must skip the same arms. -/
def armVariant? (d : DeclId) (decl : Decl) (name : String) : Option String := do
  let parts := name.splitOn "::"
  let vname := parts.getLastD name
  let owner := parts.dropLast.getLastD ""
  let expected := match d with
    | .program _ n | .prelude n => n
    | .host p => (p.splitOn "::").getLastD p
  guard (owner == "" || owner == expected)
  guard (decl.variants.any (·.name == vname))
  return vname

/-- An integer arm's name is a const's, by its lookup [TYPE-6]. -/
def armNameTy (cx : TCtx) (i : Nat) (site : Site) (s : String) : TM Unit := do
  let use : NameUse := { path := ⟨.here, [s]⟩, domain := .lexical, admits := [.namedConst, .constGeneric],
                         role := "integer arm header name", point := some i, site }
  match lookup cx.sc use with
  | .ok _ => pure ()
  | .error miss =>
    match missRejection use miss with
    | some r => emit .resolution r
    | none => pure ()

/-- The enum a type names, with its declaration. -/
def enumOf (inv : Inventory) : Ty → Option (DeclId × Decl)
  | .named d _ _ _ =>
    (inv.find? d).bind fun (decl : Decl) => if decl.kind == DeclKind.enum then some (d, decl) else none
  | _ => none

/-- The type a match selects by, and whether it selects through a reference:
a place with a referent step, or a borrow of an enum [OWN-13]. A reference
binding written alone selects nothing [TYPE-7]. -/
def selection (inv : Inventory) (e : ExprW) : MT → Option (Ty × Bool)
  | .owned t => some (t, e.throughReference)
  | .ref (.one t) => if e.isBorrow && (enumOf inv t).isSome then some (t, true) else none
  | _ => none

/-- An arm's binder takes its payload field's mode and type, and through a
reference a reference to that field [OWN-13]. -/
def armMode (through : Bool) : MT → MT
  | .owned t => if through then .ref (.one t) else .owned t
  | .unread _ => .unread through
  | m => m

-- spec TYPE-6 062f021334b206ec
-- spec TYPE-6 09b5f729e36b16dd
-- spec TYPE-5 3cf191879aa21a64
/-- A match: its scrutinee an enum or an integer type; a variant arm's name
resolves among its scrutinee's enum's variants, and an arm whose variant
names another enum is condition 10 of TYPE-6; an arm's field binders take
the variant's payload fields' types, as references to them where the match
selects through a reference; an integer arm's name is a const's, whose lookup
is TYPE-6's. A scrutinee that selects by no type, one whose declared type does
not read included, names no enum, so its arms' variants and binders have
none. -/
def matchTy (cx : TCtx) (i : Nat) (scope : List Nat) (e : ExprW) (arms : List ArmW) :
    TM (List ((String × Point × ScopeKey) × LocalTy)) := do
  let st ← exprTy cx (some i) e
  let mut out : List ((String × Point × ScopeKey) × LocalTy) := []
  match st.bind (selection cx.inv e) with
  | some (t, through) =>
    let enumDecl := enumOf cx.inv t
    if enumDecl.isNone && !isIntegerTy cx.bounds t then
      emit .semantic (condRej "TYPE-5" 4 e.site ["an enum or an integer type", t.text])
    for a in arms do
      match a.head with
      | .variant name binds rest =>
        match enumDecl with
        | some (d, decl) =>
          match armVariant? d decl name with
          | none => emit .semantic (type6Rej 10 a.site [name, d.text])
          | some vname =>
            note cx.sc d (fun r => .destructure r (some vname) (binds.map Prod.fst) rest) a.site
            for (fld, b) in binds do
              match fieldOf cx.inv t fld (some vname) with
              | some (ft, _, _) =>
                out := out ++ [((b, some i, .block (scope ++ [a.inner])),
                  ({ mt := armMode through (fieldMode cx.inv t fld (some vname) ft) } : LocalTy))]
              | none => emit .semantic (condRej "TYPE-5" 3 a.site [t.text, fld])
        | none => pure ()
      | .name s => armNameTy cx i a.site s
      | _ => pure ()
  | none =>
    for a in arms do
      match a.head with
      | .name s => armNameTy cx i a.site s
      | _ => pure ()
  pure out

/-- A destructuring takes its type and const arguments from the place.
The constructor name fixes only the nominal identity [TYPE-5, OWN-13]. -/
def destructureOperand (id : DeclId) (site : Site) (actual : MT) : TM (Option Ty) := do
  match actual with
  | .owned (.named d ts cs fas) =>
    if d = id then return some (.named d ts cs fas)
  | .ref (.one (.named d _ _ _)) =>
    if d = id then
      emit .semantic (condRej "TYPE-7" 1 site [actual.text])
      return none
  | .owned (.run pg e) =>
    emit .semantic (condRej "TYPE-7" 2 site [(Ty.run pg e).text])
    return none
  | .unread _ => return none
  | _ => pure ()
  emit .semantic (condRej "TYPE-5" 4 site [id.text, actual.text])
  return none

-- spec TYPE-2 ebb5caa725a2283f
/-- The named struct must be transparent. Each binder gets the declared
field type at the operand's arguments, with owned mode. -/
def destrTy (cx : TCtx) (i : Nat) (scope : List Nat) (site : Site) (q : Modules.Path)
    (binds : List (String × String)) (rest : Bool) (src : PlaceW) :
    TM (List ((String × Point × ScopeKey) × LocalTy)) := do
  let operand ← placeTy cx (some i) src {}
  let use : NameUse := { path := q, domain := .constructor, admits := [.structCtor], role := "destructuring type name",
                         point := some i, site }
  match lookup cx.sc use with
  | .error miss =>
    match missRejection use miss with
    | some r => emit .resolution r
    | none => pure ()
    pure []
  | .ok (.target t _) =>
    let id := match t with
      | .decl r _ => DeclId.ofRef cx.sc.p.stdRoot r
      | .prelude n _ => .prelude n
      | _ => .prelude ""
    match cx.inv.find? id with
    | some decl =>
      if decl.isOpaque then
        emit .semantic (condRej "TYPE-2" 2 site [id.text])
        pure []
      else
        note cx.sc id (fun r => .destructure r none (binds.map (·.1)) rest) site
        let some pl := operand | return []
        let some ty ← destructureOperand id src.site pl.mt | return []
        pure (binds.filterMap fun (fld, b) =>
          (fieldOf cx.inv ty fld).map fun (ft, _, _) =>
            ((b, some i, .block scope), ({ mt := fieldMode cx.inv ty fld none ft } : LocalTy)))
    | none => pure []
  | .ok _ => pure []

/-! ## References in positions of no fixed type -/

/-- An expression's mode and type, apart from its reports. -/
def exprMT (cx : TCtx) (pt : Point) (e : ExprW) : Option MT := (Id.run ((exprTy cx pt e).run {})).1

/-- The type a value of an operand has, or of its referent. -/
def MT.referent? : MT → Option Ty
  | .owned t | .ref (.one t) => some t
  | .ref (.run p t) => some (.run p t)
  | .unread _ => none

/-- The reference operands of a row's list, each with its mode and type. The
first position admits a type that some row takes there, and a later one a
type that some row takes there beside the first operand's [OP-7]. Every other
position may take any type of the table's cells or of the list, so another
operand's own mismatch changes no answer. An operand with no type leaves the
list unjudged. -/
def rowOperandFaults (inv : Inventory) (bounds : List Bound) (op : String) (targs : List Ty)
    (xs : List (AtomW × Option MT)) : List Rejection :=
  match xs.mapM fun x => x.2.bind MT.referent? with
  | none => []
  | some ts =>
    let types : List Ty := ts ++ NumTy.all.map NumTy.ty ++ [Ty.bool]
    let takes (i : Nat) (u : Ty) : Bool :=
      ((indexed ts).foldr (fun (j, t) rest =>
          (if j == i then [u] else if j == 0 then [t] else types).flatMap fun x => rest.map (x :: ·)) [[]]).any
        fun us => (opRowType inv bounds op targs us).isSome
    (indexed xs).flatMap fun (i, a, m) =>
      match m with
      | some (.ref k) =>
        let expected := if i == 0 then s!"an operand of {op}"
          else ((types.find? (takes i)).getD (ts.headD .unit)).text
        (referenceFault (.atom a) (takes i) (some expected) (.ref k)).toList
      | _ => []

/-- The reference operands an expression writes to an operation's row. -/
def operandFaults (cx : TCtx) (pt : Point) : ExprW → List Rejection
  | .atom _ => []
  | .infix op l r _ =>
    rowOperandFaults cx.inv cx.bounds op [] [(l, exprMT cx pt (.atom l)), (r, exprMT cx pt (.atom r))]
  | .call c =>
    match (Id.run ((resolveCallee cx pt c).run {})).1 with
    | some (.op name) =>
      match (expandArgs cx.sc pt c.site c.targs).1.bind (operationTypes name) with
      | some targs =>
        rowOperandFaults cx.inv cx.bounds name targs (c.args.map fun x => (x.2, exprMT cx pt (.atom x.2)))
      | none => []
    | _ => []

/-- A reference scrutinee that selects nothing. -/
def scrutineeFault (inv : Inventory) (bounds : List Bound) (e : ExprW) (m : MT) : Option Rejection :=
  if (selection inv e m).isSome then none
  else referenceFault e (fun t => (enumOf inv t).isSome || isIntegerTy bounds t) (some "an enum or an integer type") m

/-- Whether a type is the enum whose value a forwarding construct takes. -/
def isResult : Ty → Bool
  | .named (.prelude "Result") _ _ _ => true
  | _ => false

/-- The mode and type of a condition, a branch's [OP-5] or an `atomic`
statement's guard [SHARE-2]: an owned `Bool`. A `Bool` read without its
referent step is TYPE-7's alone, and every other mismatch is OP-5's. -/
def conditionFault (e : ExprW) (m : MT) : Option Rejection :=
  if (MT.owned Ty.bool).agrees m then none
  else (referenceFault e (· == Ty.bool) none m).or (some (plainRej "OP-5" e.site [m.text]))

/-- The faults of a statement's own expressions: the mode and type of a
condition, and a reference where a value is required, which is a match's
scrutinee and, where ERR-3 and FN-1 own any other mismatch, a forwarded
operand and a returned expression. -/
def statementFaults (cx : TCtx) (pt : Point) (s : StmtW) : List Rejection :=
  match s.kind with
  | .guardS e | .ifS e _ _ => ((exprMT cx pt e).bind (conditionFault e)).toList
  | .letProp _ e => ((exprMT cx pt e).bind (referenceFault e isResult none)).toList
  | .matchS e _ => ((exprMT cx pt e).bind (scrutineeFault cx.inv cx.bounds e)).toList
  | .ret es =>
    (es.zip cx.sc.d.header.results).flatMap fun x =>
      let returned (u : Ty) : Bool :=
        match elabTy cx.sc none cx.sc.d.site x.2.ty with
        | .ok t => (t.subst [] [] []).agrees (u.subst [] [] [])
        | .error _ => false
      ((exprMT cx pt x.1).bind (referenceFault x.1 returned none)).toList
  | _ => []

/-- Judges each literal a statement writes in an offset, at any depth, as a
literal anywhere else (`atomTy`): its suffix resolves as a type name, and a
type parameter has the integer or the float bound [TYPE-5, FN-2]. The place it
is in takes its type from `literalOffset`. -/
def checkOffsetLiterals (cx : TCtx) (pt : Point) (s : StmtW) : TM Unit := do
  for a in s.offsetLiterals do
    discard <| atomTy cx pt a

/-- Reports each condition that is no owned `Bool`, each reference a statement
writes where a value is required and no expected type is compared (`expect`),
and each literal in an offset that
its suffix refuses (`checkOffsetLiterals`). -/
def checkReferences (cx : TCtx) (pt : Point) (s : StmtW) : TM Unit := do
  for r in statementFaults cx pt s ++ s.exprs.flatMap (operandFaults cx pt) do
    emit .semantic r
  checkOffsetLiterals cx pt s

/-- A step of an assignment's evaluation [SET-1]: its right side; the target's
base or the `k`-th step of its target, from its base outward, a subscript's
or a range step's base before its offset atoms; and the store. -/
inductive AssignStep where
  | rhs
  | base
  | offset (k : Nat)
  | referent (k : Nat)
  | store
  deriving DecidableEq, Repr

-- spec SET-1 b55346bba20a5f5d
-- spec SET-1 466af58b8031b2ad
-- spec SET-1 2b8f3f9199495f19
/-- An assignment's evaluation at run time, in order: its right side once,
then each target component once from its base outward, a field step
evaluating nothing, then the one store, which writes the value once into the
target. The checked program keeps exactly these steps. -/
def assignSteps (target : PlaceW) : List AssignStep :=
  [.rhs, .base] ++
    (indexed target.steps).flatMap (fun (k, st) =>
      match st with
      | .index _ | .range _ _ => [AssignStep.offset k]
      | .referent => [AssignStep.referent k]
      | _ => []) ++
    [.store]

-- spec TYPE-5 60482e857a13aa07
-- spec TYPE-5 e4b2cbb5e82c8450
/-- A body's typing, statement by statement in written order: each binder
takes its initializer's mode and type and nothing later, a forwarding
initializer the owned success payload, a value initializer the pair of its
first delivery, each `give` typed at its own statement with its block's
locals, a delivery's agreement with the others being GIVE-2's, a binder list
its call's results, a destructuring its
fields' types, a counted loop's binder and endpoints the owned `u64`, and a
binder whose initializer forms a reference that reference's kind. The walk
gives each local's pair and every rejection in its stage. An assignment
evaluates its right side, then its target, then stores once (`assignSteps`). -/
def bodyTy (cx0 : TCtx) : TM TCtx := do
  let mut cx := cx0
  -- the value initializers met so far: each one's block, binder, point and scope
  let mut pending : List (List Nat × String × Point × List Nat) := []
  for (i, s) in indexed cx0.sc.d.stmts do
    let pt : Point := some i
    checkReferences cx pt s
    match s.kind with
    | .letE x e =>
      let m ← exprTy cx pt e
      match m with
      | some mt => cx := { cx with locals := cx.locals ++ [((x, pt, .block s.scope), { mt })] }
      | none => pure ()
    | .letProp x e =>
      match ← exprTy cx pt e with
      | some (.owned (.named _ (t :: _) _ _)) =>
        cx := { cx with locals := cx.locals ++ [((x, pt, .block s.scope), { mt := .owned t })] }
      | _ => pure ()
    | .letValue x inner => pending := pending ++ [(s.scope ++ [inner], x, pt, s.scope)]
    | .letList xs c =>
      let ms ← binderListTy cx pt xs c
      cx := { cx with locals := cx.locals ++ (xs.zip ms).map fun (x, mt) => ((x, pt, .block s.scope), { mt }) }
    | .letDestr q _ binds rest src _ =>
      let ls ← destrTy cx i s.scope s.site q binds rest src
      cx := { cx with locals := cx.locals ++ ls }
    | .assign target e rootLive => assignTy cx pt target e rootLive
    | .call c =>
      let (_, isConstruction) ← callTy cx pt c
      if isConstruction then emit .semantic (condRej "TYPE-5" 7 c.site [c.callee.text])
    | .ret es => for e in es do discard <| exprTy cx pt e
    | .give e =>
      let m ← exprTy cx pt e
      -- the value initializer it delivers to: the innermost whose block holds it
      match (pending.filter fun (b, _, _, _) => b.isPrefixOf s.scope).getLast? with
      | some (_, x, xpt, xsc) =>
        if (cx.locals.lookup (x, xpt, .block xsc)).isNone then
          match m with
          | some mt => cx := { cx with locals := cx.locals ++ [((x, xpt, .block xsc), { mt })] }
          | none => pure ()
      | none => pure ()
    | .loop _ _ => pure ()
    | .forLoop _ x lo hi _ =>
      for a in [lo, hi] do
        match ← atomTy cx pt a with
        | some m => expect (.atom a) (.owned Ty.u64) m
        | none => pure ()
      cx := { cx with locals := cx.locals ++ [((x, pt, .loopHeader i), { mt := .owned Ty.u64 })] }
    | .brk l | .cont l => jumpTy cx i l s.site
    | .atomicS hs inner =>
      let ls ← atomicTy cx i (s.scope ++ [inner]) hs
      cx := { cx with locals := cx.locals ++ ls }
    | .guardS e | .ifS e _ _ => discard <| exprTy cx pt e
    | .matchS e arms =>
      let ls ← matchTy cx i s.scope e arms
      cx := { cx with locals := cx.locals ++ ls }
  pure cx

/-- The reference binding that a written place is reached through. -/
def writtenThrough (cx : TCtx) (w : PlaceWrite) : Option LocalKey :=
  (rootGiven cx.sc w.pt w.place false).like.filter fun key => (cx.locals.lookup key).any (·.mt.isRef)

-- spec TYPE-2 b8996b0a79ecfaca
-- spec TYPE-2 295ad915c2692abb
/-- TYPE-2's condition 3 on a written place that a reference binding reaches,
where some path to the point last bound it to a path through a readonly field
that is not ordinary here, or through a measure [REF-1]. -/
def barrierFault (cx : TCtx) (settled : BarriersAt) (w : PlaceWrite) : Option Rejection :=
  (writtenThrough cx w).bind fun key =>
    (settled.read cx.sc.d w.pt).findSome? fun
      | (k, .through payload) => if k == key then some (plainRej "TYPE-2" w.place.site payload) else none
      | _ => none

/-- The rejections of the places a body writes, once every local has its type,
since a loop can bring a later binding back to an earlier write. Where TYPE-2
rejects a target, SET-1 forms no rejection. -/
def writeFaults (cx : TCtx) (writes : List PlaceWrite) : List Rejection :=
  let settled := if writes.any fun w => (writtenThrough cx w).isSome then bodyBarriers cx else []
  writes.filterMap fun w => (barrierFault cx settled w).or w.set1

def judgeWrites (cx : TCtx) : TM Unit :=
  modify fun s => { s with staged := s.staged ++ (writeFaults cx s.writes).map (.semantic, ·) }

/-- The locals of a declaration's header: each parameter's mode and type. -/
def headerTy (sc : NameScope) : List ((String × Point × ScopeKey) × LocalTy) :=
  sc.d.header.params.map fun x => ((x.name, none, .header), { mt := paramMT sc x })

/-- The forms whose Placement cell is `none` that a type writes as type
arguments, at any depth: a nominal's arguments and a run's element. -/
def argumentForms (inv : Inventory) : Ty → List Ty
  | .named _ ts _ _ => noPlaceFormsList inv ts
  | .run _ e => noPlaceForms inv e
  | _ => []

-- spec TYPE-8 7a5b27870c590870
-- spec TYPE-8 616a256b916854d6
/-- A form with no placement at a position that requires one. -/
def type8Fault (inv : Inventory) (position : String) (site : Site) (t : Ty) : Option Rejection :=
  if (rowOf inv t).placement == .noPlace then some (plainRej "TYPE-8" site [t.text, position]) else none

/-- TYPE-8 reports each form whose Placement cell is `none` at its own
written position. An absent position exempts the outer form alone. -/
def type8Faults (inv : Inventory) (position : Option String) (site : Site) (t : Ty) : List Rejection :=
  (position.bind fun pos => type8Fault inv pos site t).toList ++
    (argumentForms inv t).map fun u => plainRej "TYPE-8" site [u.text, "type argument"]

/-- Only a reference parameter's outer form is exempt from TYPE-8. -/
def type8ParameterPosition (p : Param) : Option String :=
  if p.kind == "&" then none else some "value parameter"

/-- A type with every function argument left out. -/
def L3.strip : Ty → Ty
  | .named d ts cs _ => .named d (ts.map L3.strip) cs []
  | .run b t => .run b (L3.strip t)
  | t => t

/-- The ordinals of a written type's tokens below its head, without those
of a function argument and its own arguments. -/
def argumentTokens (w : TyW) : List Nat :=
  visit 1 1 w.tail
where
  visit (tok stop : Nat) : TyW → List Nat
    | [] => []
    | head :: rest =>
      if tok < stop then visit (tok + 1) stop rest else
      match head with
      | .fnArg _ k a =>
        let tail := ((takeItems (rest.length + 1) (a + k) rest).map (·.2.length)).getD 0
        visit (tok + 1) (tok + 1 + rest.length - tail) rest
      | _ => tok :: visit (tok + 1) stop rest

/-- The shape of the type each of those tokens heads, with its ordinal. -/
def argumentShapes (sc : NameScope) (parent : Site) (w : TyW) : List (Ty × Nat) :=
  (argumentTokens w).filterMap fun tok =>
    match shapeArgs sc none parent false 1 (w.drop tok) with
    | .ok ([.ty t], _) => some (t, tok)
    | _ => none

/-- Each form in order with the first token not yet taken that writes it. A
form an expansion supplies has no token. -/
def placeForms : List (Ty × Nat) → List Ty → List (Ty × Option Nat)
  | _, [] => []
  | shapes, t :: rest =>
    let i := shapes.findIdx (·.1 == L3.strip t)
    (t, (shapes[i]?).map (·.2)) :: placeForms (shapes.eraseIdx i) rest

/-- `type8Faults` for a type that is the root `root` of the declaration's
written types: each form is reported at the complete type that writes it,
and at the enclosing site `parent` where an expansion supplies it. -/
def headerType8Faults (sc : NameScope) (inv : Inventory) (position : Option String) (root : Nat)
    (parent : Site) (w : TyW) (t : Ty) : List Rejection :=
  let site (tok : Nat) : Site := (sc.d.sitesAt root tok parent).argument
  let forms := argumentForms inv t
  (position.bind fun pos => type8Fault inv pos (site 0) t).toList ++
    (if forms.isEmpty then [] else placeForms (argumentShapes sc parent w) forms).map fun (u, tok) =>
      plainRej "TYPE-8" ((tok.map site).getD parent) [u.text, "type argument"]

/-- A const formal's type is written at the declaration. A nested
signature type uses the site of its function formal or member. -/
def headerTypeRoots (d : Modules.DeclView) : List (Modules.Site × Modules.TyW) :=
  (d.header.generics.filter (·.kind == "const")).map (fun g => (d.site, g.ty)) ++
    d.signatureTypeRoots.map fun root => (root.1, root.2.1.ty)

/-- Elaborate header and field types, emitting lookup failures [TYPE-5].
TYPE-8 checks parameters, results and fields here and nested signatures
in `writtenType8Faults`. FN-2 is judged where each nominal is written,
since a type a binding supplies carries no site of its own. -/
def headerFaults (cx : TCtx) : TM Unit := do
  let d := cx.sc.d
  let site := d.site
  for x in indexed d.header.params do
    match ← cx.form none site x.2.ty with
    | some t =>
      for r in headerType8Faults cx.sc cx.inv (type8ParameterPosition x.2)
          (d.bindsTo.toList.length + x.1) site x.2.ty t do
        emit .semantic r
    | none => pure ()
  for x in indexed d.header.results do
    match ← cx.form none site x.2.ty with
    | some t =>
      for r in headerType8Faults cx.sc cx.inv (some "result")
          (d.bindsTo.toList.length + d.header.params.length + x.1) site x.2.ty t do
        emit .semantic r
    | none => pure ()
  for f in indexed d.fields do
    match ← cx.form none f.2.site f.2.ty with
    | some t =>
      for r in headerType8Faults cx.sc cx.inv (some (if f.2.payload then "payload field" else "field"))
          (d.constHeaderPrefix.length + d.signatureTypeRoots.length + f.1) f.2.site f.2.ty t do
        emit .semantic r
    | none => pure ()
  for root in headerTypeRoots d do
    let _ ← cx.form none root.1 root.2
    pure ()

/-- A declaration's typing context. -/
def TCtx.of (sc : NameScope) (inv : Inventory) : TCtx :=
  { sc, inv, bounds := boundsOf sc sc.d, locals := headerTy sc }

/-- A declaration's typing: its header, its body, and then what the body
writes. -/
def declTy (cx : TCtx) : TM TCtx := do
  headerFaults cx
  let last ← bodyTy cx
  judgeWrites last
  pure last

-- spec FN-2 07534810e7f6d4a9
/-- Typing's state at the end of a declaration: every rejection it gives,
with its stage, and every use whose owner it gives; and the context its
body's walk ends in. -/
def typeDeclState (sc : NameScope) (inv : Inventory) : TState × TCtx :=
  let (cx, st) := Id.run ((declTy (TCtx.of sc inv)).run {})
  (st, cx)

/-- Every rejection typing gives in a declaration, with its stage, and the
context its body's walk ends in. -/
def typeDecl (sc : NameScope) (inv : Inventory) : List Staged × TCtx :=
  let (st, cx) := typeDeclState sc inv
  (st.staged, cx)

end Kernel
