module

public import Whitefoot.ReadBodies.Types
public import Whitefoot.ReadProgram.Inactive
public import Whitefoot.ReadProgram.Instances
public import Whitefoot.ReadProgram.Names
public import Whitefoot.ReadTrees
public import Whitefoot.Rows

/-!
# The source the rows run (FN-2, FN-6, GRAM-1)

The rows and the chapters that read a body look a function, a type and a
constant up by one name, and a type at a place of the tree by the tree alone.
So the source holds a function for each instance (`unitInstances`), whose
types are the instance's own, with the names of `ReadRecords/InstanceNames.lean`
and `Names.lean`, and no two of its tokens share an offset.

A declaration is rewritten to tokens, and the grammar derives its tree from
them again. So the tree has the grammar's shape whatever was written, and one
that does not derive is reported and left out. Chapter 6 resolves every name
that is rewritten, in the record that writes it, an alias there included. No
declaration of an accepted program has the spelling of a constant that is
visible where it is declared [TYPE-6], except a name a clause binds for
itself, which the walk carries.

A `move` of a place whose type at the instance has copy is written as a read
of the place, which is the copy it denotes there [FN-2]. So no later reader
asks whether a `move` of an instance consumes.

What stays as written: the names of bindings, parameters, fields, variants and
labels; the prelude's functions and types, and the operations; and in a type's
own declaration, its generic list and the names of the groups it uses, which no
row and no judgment of a state reads.
-/

@[expose] public section


namespace Kernel.ReadProgram

open Modules (DeclRef Inst Site FileId ModId DeclView CallW CallStep)
open ReadRecords (Unread child? leaf? pathOf nodeSpan)

/-! ## Tokens -/

/-- A word to write: its shape and its text. -/
abbrev Word := Shape × String

/-- A word of the grammar with the shape the lexer gives it. -/
def word (s : String) : Word :=
  match formSegment 0 (bytesOf s) with
  | .ok [t] => (t.shape, s)
  | _ => (.punct, s)

/-- What a rewritten node gives: its tokens, and what could not be written. -/
structure Out where
  toks : List Tok := []
  unread : List Unread := []
  deriving Inhabited

instance : Append Out := ⟨fun a b => { toks := a.toks ++ b.toks, unread := a.unread ++ b.unread }⟩

def Out.join (os : List Out) : Out := { toks := os.flatMap (·.toks), unread := os.flatMap (·.unread) }

/-- Words in place of some tokens, each with the span of the whole. -/
def inPlace (ts : List Tok) (ws : List Word) : Out :=
  let start := (ts.head?.map (·.start)).getD 0
  let stop := (ts.getLast?.map (·.stop)).getD 0
  { toks := ws.map fun w => { shape := w.1, text := w.2, start, stop } }

/-! ## Closed types -/

mutual
/-- A function argument of a closed type as the instance it names. -/
def instOf : FnTy → Option Inst
  | .param _ => none
  | .fn r ts cs fs => (instsOf fs).map fun fs =>
      ⟨r, ts.map (Ty.toTyRef 0) ++ cs.map (CArg.toTyRef 0), fs⟩

def instsOf : List FnTy → Option (List Inst)
  | [] => some []
  | f :: fs => (instOf f).bind fun i => (instsOf fs).map (i :: ·)
end

/-- A closed const argument. -/
def constWords : CArg → Option (List Word)
  | .lit n => some [(.num, toString n)]
  | _ => none

/-- An argument list in its angle brackets, or nothing for an empty one. -/
def angled : List (List Word) → List Word
  | [] => []
  | a :: rest => word "<" :: a ++ rest.flatMap (word "," :: ·) ++ [word ">"]

/-- A function argument by the name of its instance. -/
def fnWords (name : Inst → String) (f : FnTy) : Option (List Word) :=
  (instOf f).map fun i => [word "fn", (.lower, name i)]

mutual
/-- A closed type, a nominal's arguments in the order in which `Ty` holds
them. That order is one for all uses, and may differ from the declaration's
between kinds. -/
def typeWords (name : Inst → String) : Ty → Option (List Word)
  | .param _ | .run false _ => none
  | .run true e => (typeWords name e).map fun e => word "Run" :: angled [e]
  | .named d ts cs fs =>
    (typesWords name ts).bind fun ts => (cs.mapM constWords).bind fun cs =>
      (fs.mapM (fnWords name)).map fun fs => (.upper, nominalName d) :: angled (ts ++ cs ++ fs)
  | t => some [word t.text]

def typesWords (name : Inst → String) : List Ty → Option (List (List Word))
  | [] => some []
  | t :: ts => (typeWords name t).bind fun t => (typesWords name ts).map (t :: ·)
end

/-! ## The walk -/

/-- What the walk of one declaration reads: its scope, the names of the
instances, and the instance it is of with its actuals and the calls chapter 6
typed in it, for a function. -/
structure Setting where
  scope : NameScope
  name : Inst → String
  /-- The callee of a call, by the instance's typed calls and otherwise by its
  resolution, as a clause's. -/
  called : CallW → Option Inst := fun _ => none
  inst : Option (Inst × List Ty × List CArg × List FnTy) := none
  /-- The spans of the places whose `move` denotes a copy at the instance
  [FN-2]. -/
  copied : List Site := []

/-- Whether one of a node's children is a place whose `move` denotes a copy. -/
def Setting.copies (e : Setting) (kids : List Tree) : Bool :=
  !e.copied.isEmpty && kids.any fun k => k.prod == "place" && e.copied.contains (nodeSpan e.scope.f k)

/-- A node's children without the word `move` where it denotes a copy. -/
def Setting.withoutMove (e : Setting) (kids : List Tree) : List Tree :=
  if e.copies kids then kids.filter fun
    | .leaf t => t.text != "move"
    | .node .. => true
  else kids

/-- An argument of a list at an instance. -/
def argumentWords (e : Setting) (σ : List Ty) (ρ : List CArg) (φ : List FnTy) (a : L3.Argument) : Option (List Word) :=
  match L3.typeParts [a], L3.constants [a], L3.fnParts [a] with
  | [t], _, _ => typeWords e.name (t.subst σ ρ φ)
  | _, [c], _ => constWords (c.subst ρ)
  | _, _, [f] => fnWords e.name (f.subst σ ρ φ)
  | _, _, _ => none

/-- The file a declaration is in, with no role. -/
def Setting.at (e : Setting) : ReadRecords.Where := { file := e.scope.f }

def Setting.report (e : Setting) (form : ReadRecords.Form) (n : Tree) : Out :=
  { toks := n.tokens, unread := [{ site := nodeSpan e.scope.f n, form }] }

/-- An optional `targs` at an instance, after a group's expansion [FN-3]. -/
def closedArguments (e : Setting) (list : Tree) : Option (List Word) :=
  e.inst.bind fun (_, σ, ρ, φ) =>
    (L3.FullArguments.read e.scope none (nodeSpan e.scope.f list)
      ((ReadRecords.readTargs e.at (some list)).1.map ReadRecords.spelledToks)).bind fun xs =>
      (xs.mapM (argumentWords e σ ρ φ)).map angled

/-- A `type` at an instance. -/
def closedType (e : Setting) (n : Tree) : Option (List Word) :=
  e.inst.bind fun (_, σ, ρ, φ) =>
    match elabTy e.scope none (nodeSpan e.scope.f n) (ReadRecords.spelledToks (ReadRecords.readType e.at n).1) with
    | .ok t => typeWords e.name (t.subst σ ρ φ)
    | .error _ => none

/-- The name of the type a path names, where it names a declared one. A type
parameter, a prelude type and a group's name have none. -/
def nominalAt (e : Setting) (names : List Tok) : Option String :=
  match lookup e.scope (typeNameUse (pathOf names) none (ReadRecords.spanOf e.scope.f names)) with
  | .ok (.target (.decl r _) _) => some (nominalName (DeclId.ofRef e.scope.p.stdRoot r))
  | _ => none

/-- A type's written name, in place of its path's tokens. -/
def typeNameOut (e : Setting) (ts : List Tok) : Out :=
  match nominalAt e (ReadRecords.pathNames ts) with
  | some x => inPlace ts [(.upper, x)]
  | none => { toks := ts }

/-- The constant a name of a value position names. -/
def constantAt (e : Setting) (t : Tok) : Option ConstId :=
  match lookup e.scope (constNameUse t.text none (ReadRecords.tokSpan e.scope.f t)) with
  | .ok (.local l) => e.inst.map fun i => .parameter i.1 l.name
  | .ok (.target (.decl r _) _) => some (.named r)
  | _ => none

/-- The type and the value of a constant, where it is an integer: a const
parameter's are its actual's. -/
def constantInt (e : Setting) (t : Tok) : Option (Ty × Int) :=
  let site := ReadRecords.tokSpan e.scope.f t
  match lookup e.scope (constNameUse t.text none site) with
  | .ok (.local l) => e.inst.bind fun (_, _, ρ, _) =>
      match constParamTy e.scope l.name, ρ[constParamIndex e.scope.d l.name]? with
      | some ty, some (.lit n) => some (ty, n)
      | _, _ => none
  | .ok (.target (.decl (.decl m n) d) _) =>
      (namedConstTy e.scope m n).bind fun ty => (namedConstInt e.scope (.decl m n) d).map (ty, ·)
  | _ => none

/-- Where the walk stands: the names of the clauses around it, and whether it
is in a clause, which is erased. -/
structure Around where
  bound : List String := []
  clause : Bool := false

/-- The productions whose names a relation reads. -/
def clauseProductions : List String :=
  ["contract_block", "type_invariant", "header_invariant", "invariant_stmt", "apart_clause", "effects"]

/-- A constant's name where it stands. The rows read a place at a binding, so
one they would read a constant at is reported. -/
def constantOut (e : Setting) (a : Around) (read : Bool) (t : Tok) : Out :=
  if a.bound.contains t.text then { toks := [t] } else
    match constantAt e t with
    | some c =>
      let out := inPlace [t] [(.lower, constantName c)]
      if read && !a.clause then { out with unread := [{ site := ReadRecords.tokSpan e.scope.f t, form := .constantPlace }] }
      else out
    | none => { toks := [t] }

/-- The name an atom reads whole. -/
def wholeRead? : List Tree → Option Tok
  | [.node "place" [.node "pbase" [.leaf t]]] => some t
  | _ => none

/-- A name in a `const`, which stands inside a type: its value. A type's own
parameter keeps its name. -/
def valueOut (e : Setting) (t : Tok) : Out :=
  match constNameInt e.scope none (ReadRecords.tokSpan e.scope.f t) t.text with
  | some z => if z ≥ 0 then inPlace [t] [(.num, toString z.toNat)] else { toks := [t] }
  | none => { toks := [t] }

/-- A token that stands for itself. The suffix of a generic literal names a
type parameter, and the literal is that of the actual [FORM-5]: `0_T` and
`1_T` are `0.0` and `1.0` of a float type. -/
def leafOut (e : Setting) (t : Tok) : Out :=
  match e.inst, ReadRecords.literalParts t with
  | some (_, σ, _, _), (body, [.name ⟨.here, [x]⟩ 0]) =>
    match σ[typeParamIndex e.scope.d x]? with
    | some (.float b) => inPlace [t] [(t.shape, s!"{body}.0_f{b}")]
    | some (.int b s) => inPlace [t] [(t.shape, s!"{body}_{(Ty.int b s).text}")]
    | _ => e.report .unreadType (.leaf t)
  | _, _ => { toks := [t] }

/-- The callee of a construction: its type's name and arguments, and a source
enum's variant after them, also where an alias writes the variant alone. A
prelude variant is written alone, before the arguments [TYPE-6]. -/
def constructionOut (e : Setting) (callee : Tree) (id : DeclId) (variant : Option String) : Out :=
  let list := ((ReadRecords.partsOf callee).pack).bind (child? · "targs")
  match list, list.bind (closedArguments e) with
  | some l, none => e.report .unreadType l
  | _, args => inPlace callee.tokens <| match id, variant with
    | .prelude _, some v => (.upper, v) :: args.getD []
    | _, _ => (.upper, nominalName id) :: args.getD [] ++ (variant.toList.flatMap fun v => [word "::", (.upper, v)])

/-- The kids of a call after its callee and the arguments it writes after
`::`. -/
def afterArguments : List Tree → List Tree
  | .leaf t :: list :: rest => if t.text == "::" && list.prod == "targs" then rest else .leaf t :: list :: rest
  | ks => ks

/-- A node of a declaration with its names resolved. An integer constant that a
body reads whole is its literal: the read copies the value [CONST-2], and no
row knows a constant's storage. A factor of a relation keeps the name, which
the table of constants holds. -/
def rewrite (e : Setting) : Nat → Around → Tree → Out
  | _, _, .leaf t => leafOut e t
  | 0, _, n => e.report .unbuiltDeclaration n
  | fuel + 1, outer, .node p kids =>
    let n := Tree.node p kids
    let a := if clauseProductions.contains p then { outer with clause := true } else outer
    let go := rewrite e fuel a
    -- the tokens of its own that satisfy `x` as `f` writes them
    let own (x : Terminal) (f : Tok → Out) : Out := Out.join (kids.map fun
      | .leaf t => if satisfies t x then f t else leafOut e t
      | k => go k)
    if p == "type" then
      if e.inst.isSome then
        match closedType e n with
        | some ws => inPlace n.tokens ws
        | none => e.report .unreadType n
      else own .typeid fun t => typeNameOut e [t]
    else if p == "targs" && e.inst.isSome then
      match closedArguments e n with
      | some ws => inPlace n.tokens ws
      | none => e.report .unreadType n
    else if p == "type_path" then typeNameOut e (ReadRecords.leaves n)
    else if p == "let_stmt" then
      Out.join ((e.withoutMove kids).map fun
        | .leaf t => if satisfies t .typeid then typeNameOut e [t] else leafOut e t
        | k => go k)
    else if p == "atom" && !a.clause && e.copies kids then Out.join ((e.withoutMove kids).map go)
    else if p == "const" then own .ident (valueOut e)
    else if p == "atom" && !a.clause && (wholeRead? kids).isSome then
      match (wholeRead? kids).filter fun t => !a.bound.contains t.text with
      | some t =>
        match constantInt e t with
        | some (ty, z) => inPlace [t] [word s!"{z}_{ty.text}"]
        | none => Out.join (kids.map go)
      | none => { toks := n.tokens }
    else if p == "pbase" || p == "arm" || p == "epsuffix" || p == "erange" then
      -- a field's name follows a `.`, and an index is in brackets
      if p == "epsuffix" && ReadRecords.writes n "." then { toks := n.tokens }
      else own .ident (constantOut e a (p == "pbase"))
    else if p == "range_clause" || p == "ensures_clause" then
      let inner := { a with bound := a.bound ++ ReadRecords.clauseBinders n }
      Out.join (kids.map (rewrite e fuel inner))
    else if p == "call" then
      let marker := kids.takeWhile (·.prod != "callee")
      match (ReadRecords.readCall e.at n).1, child? n "callee" with
      | some c, some callee =>
        let rest := (kids.drop marker.length).drop 1
        let start : Out := { toks := marker.flatMap Tree.tokens }
        match calleeOf e.scope none c with
        | some (.source ..) | some (.formal _) | some (.member ..) =>
          match e.called c with
          | some j => start ++ inPlace callee.tokens [(.lower, e.name j)] ++ Out.join ((afterArguments rest).map go)
          | none => e.report .unresolvedCallee n
        | some (.construct id v) => start ++ constructionOut e callee id v ++ Out.join (rest.map go)
        | some (.prelude _) | some (.op _) => Out.join (kids.map go)
        | none => e.report .unresolvedCallee n
      | _, _ => e.report .unresolvedCallee n
    else Out.join (kids.map go)

/-! ## The declarations -/

/-- One declaration of the source: the instance it is and its name, for a
function; the file and the span it is written at; its production and its
tokens there. -/
structure Piece where
  inst : Option Inst := none
  name : String := ""
  site : Site
  production : String
  out : Out

/-- The node a declaration's record was read from. -/
def declarationNode (trees : List (FileId × Tree)) (f : FileId) (d : DeclView) : Option Tree :=
  (trees.lookup f).bind fun t => (t.kids.flatMap Tree.kids).find? fun n => n.prod != "" && nodeSpan f n == d.site

/-- A declaration's tokens under a name, without its generic list where it is
an instance's. -/
def named (e : Setting) (n : Tree) (x : Terminal) (w : Word) : Out :=
  let upTo := n.kids.takeWhile fun
    | .leaf t => !satisfies t x
    | .node .. => true
  match n.kids.drop upTo.length with
  | own :: rest =>
    let rest := if e.inst.isSome then rest.filter (·.prod != "generics") else rest
    { toks := upTo.flatMap Tree.tokens } ++ inPlace own.tokens [w] ++
      Out.join (rest.map (rewrite e (ReadRecords.steps n) {}))
  | [] => e.report .unbuiltDeclaration n

/-- What the source is built from: the program as chapter 6 reads it and as it
types it, its inventory, the trees of its records and the instances. -/
structure Parts where
  given : Given
  raw : Modules.Program
  typed : Modules.Program
  inv : Inventory
  trees : List (FileId × Tree)
  instances : List Inst

def partsOf (g : Given) (src : SourceProgram) : Parts :=
  let raw := ReadRecords.readProgram src
  let typed := raw.typed g.modules g.types
  { given := g, raw, typed, inv := Inventory.ofProgram g.modules g.types raw, trees := ReadRecords.treesOf src .source,
    instances := instancesOf g typed }

/-- The name of an instance: `main` for the one the execution starts at. A
program that has no entry starts nothing, and no function of it is `main`. -/
def Parts.name (b : Parts) (i : Inst) : String :=
  match entryOf b.given b.typed with
  | some r => ReadRecords.unitName ⟨r, [], []⟩ i
  | none => ReadRecords.instanceName i

/-- The struct and enum declarations of the bound unit. -/
def nominalUnits (b : Parts) : List Piece :=
  match Modules.boundUnit b.raw with
  | .ok u => u.modules.flatMap fun m => (moduleDecls b.raw m).filterMap fun (f, d) =>
      if d.kind == .struct || d.kind == .enum then
        let e : Setting := { scope := .of b.given.modules b.given.types b.raw m f d, name := b.name }
        some <| match declarationNode b.trees f d with
          | some n => { site := d.site, production := n.prod,
                        out := named e n .typeid (.upper, nominalName (DeclId.ofRef b.raw.stdRoot (.decl m d.name))) }
          | none => { site := d.site, production := "",
                      out := { unread := [{ site := d.site, form := .unbuiltDeclaration }] } }
      else none
  | _ => []

/-- The types and measures of the program, which the types of a body ask for. -/
def Parts.typeInput (b : Parts) : ChapterInput where
  inv := b.inv
  symbolicLayout _ := (1, 1)
  order := {}
  consts _ := none
  rowPaths _ _ := []
  rowWrites _ := []
  rowOp _ := none
  constructed _ _ := none
  rowRefs _ := []
  component _ := []
  Carried := Empty
  carries _ := []
  carriedClause := Empty.elim
  accessible _ _ := true
  partDepth := 0

/-- Whether a function of the source is an instance of a generic one. -/
def concreteInstance (i : Inst) : Bool := !(i.tys.isEmpty && i.fns.isEmpty)

/-- The spans of the places that the body of the declaration `n`, in record
`f`, moves and whose type at the instance `i` has copy [FN-2]. The written body
of a function that is not generic moves no such place [OWN-16]. -/
def copiedMoves (b : Parts) (i : Inst) (f : FileId) (n : Tree) : List Site :=
  if !concreteInstance i then [] else
  let fn := readFn n
  match ReadBodies.BodyTypes.ofRecords b.given.modules b.given.types b.raw b.typeInput i fn.body with
  | none => []
  | some bt =>
    (fnPositions fn).flatMap fun pos => (stmtAt fn.body pos).toList.flatMap fun s =>
      (ownNodes true ((s.tokens.length + 1) * 128) s).flatMap fun k =>
        if hasLeaf k.kids "move" then
          k.kids.filterMap fun p =>
            if p.prod == "place" && ((bt.place pos p (p.kids.length - 1)).any fun t => b.typeInput.cells.copy t.1) then
              some (nodeSpan f p)
            else none
        else []

/-- The declaration `d` of module `m` in record `f` at an instance of it, without
the clauses that are inactive there [REL-3]. -/
def pieceOf (b : Parts) (i : Inst) (m : ModId) (f : FileId) (d : DeclView) : Piece :=
  let scope := NameScope.of b.given.modules b.given.types b.raw m f d
  let nt := (typeBinders d.header.generics).length
  let calls := Modules.callsOf b.given.modules b.typed i
  let called (c : CallW) : Option Inst :=
    (calls.findSome? fun
      | .inst j s => if s == c.site then some j else none
      | .op .. => none).orElse fun _ =>
    -- a clause's call is in no typed body
    ((calleeView scope nt 0 c).bind fun v => Modules.stepOf b.given.modules b.typed m f i { callee := v, site := c.site }).bind fun
      | .inst j _ => some j
      | .op .. => none
  match declarationNode b.trees f d, instanceArgs b.inv nt i.tys, instanceFns b.inv i.fns with
  | some n, some (σ, ρ), some φ =>
    { inst := some i, name := b.name i, site := d.site, production := n.prod,
      out := named { scope, name := b.name, called, inst := some (i, σ, ρ, φ), copied := copiedMoves b i f n }
        (dropClauses ((inactiveClauses scope b.inv σ ρ φ n).map (·.start)) n) .ident (.lower, b.name i) }
  | _, _, _ => { inst := some i, name := b.name i, site := d.site, production := "",
                 out := { unread := [{ site := d.site, form := .unbuiltDeclaration }] } }

/-- The names of the range clauses that an instance's source leaves out. -/
def Parts.inactiveNames (b : Parts) (i : Inst) : List String :=
  match Modules.definitionOf b.raw i.fn with
  | none => []
  | some (m, f, d) =>
    match declarationNode b.trees f d, instanceArgs b.inv (typeBinders d.header.generics).length i.tys,
        instanceFns b.inv i.fns with
    | some n, some (σ, ρ), some φ =>
      (inactiveClauses (.of b.given.modules b.given.types b.raw m f d) b.inv σ ρ φ n).filterMap (·.name)
    | _, _, _ => []

/-- The function of an instance, or nothing for one without a source body. -/
def functionUnit (b : Parts) (i : Inst) : Option Piece :=
  (Modules.definitionOf b.raw i.fn).map fun (m, f, d) => pieceOf b i m f d

/-- Every declaration, in the order in which their offsets lie. -/
def unitsOf (b : Parts) : List Piece := nominalUnits b ++ b.instances.filterMap (functionUnit b)

/-- How the source numbers its offsets, so that no two of its tokens share one:
the instances of a function are written at the same bytes, and so are the words
of a type that stands for one name. A declaration's offsets are `stride` apart
from the next one's, past the end of every record, and each offset is `grain`
wide, past the number of tokens of any declaration. -/
structure Spread where
  stride : Nat
  grain : Nat

/-- The `i`-th token of the `k`-th declaration at its offsets in the source. -/
def Spread.tok (s : Spread) (k i : Nat) (t : Tok) : Tok :=
  { t with start := (k * s.stride + t.start) * s.grain + i, stop := (k * s.stride + t.stop) * s.grain + i }

/-- The place of a declaration among them, and the span in its record, that a
span of the source is of. -/
def Spread.back (s : Spread) (start stop : Nat) : Nat × Nat × Nat :=
  let (a, b) := (start / s.grain, stop / s.grain)
  (a / s.stride, a % s.stride, b - a / s.stride * s.stride)

def spreadOf (src : SourceProgram) (us : List Piece) : Spread where
  stride := src.records.foldl (fun n r => max n r.2.2.length) 0 + 1
  grain := us.foldl (fun n u => max n u.out.toks.length) 0 + 1

/-- A declaration's tree at its offsets in the source, or none where its tokens
do not derive, are not in the order of their spans, hold a name no reader
gives, or declare another function than the one it is of. -/
def Piece.tree (s : Spread) (k : Nat) (u : Piece) : Option Tree :=
  match (production? u.production).isSome,
      derive u.production ((Modules.indexed u.out.toks).map fun (i, t) => s.tok k i t) with
  | true, .ok d =>
    if d.tokens.all Tok.readable && d.paramsShaped && ascending 0 d.tokens && u.inst.isSome == (u.production == "fn_decl") &&
        (u.inst.isNone || (readFn d).name == u.name) then some d else none
  | _, _ => none

/-- The source of some declarations. -/
def assemble (ds : List Tree) : Source := readSource (.node "program" (ds.map fun d => .node "item" [d]))

/-- The trees of the declarations, each with its unit. -/
def builtUnits (s : Spread) (us : List Piece) : List (Piece × Option Tree) :=
  (Modules.indexed us).map fun (k, u) => (u, u.tree s k)

/-- The source the rows run, with one function for each instance that has a
source body. -/
def sourceOf (g : Given) (src : SourceProgram) : Source :=
  let us := unitsOf (partsOf g src)
  assemble ((builtUnits (spreadOf src us) us).filterMap (·.2))

/-- What the source leaves out: the walk of the calls where it is not whole,
each name and type that does not resolve, and each declaration that is not
built. -/
def unreadSource (g : Given) (src : SourceProgram) : List Unread :=
  let b := partsOf g src
  unreadWalk g b.typed ++ (builtUnits (spreadOf src (unitsOf b)) (unitsOf b)).flatMap fun (u, t) =>
    u.out.unread ++ if t.isNone && u.out.unread.isEmpty then [{ site := u.site, form := .unbuiltDeclaration }] else []

/-! ## The way back -/

/-- Where a span of the source is written: the instance whose function it is
in, none in a type's declaration, and the span in its record. -/
def originOf (g : Given) (src : SourceProgram) (start stop : Nat) : Option (Option Inst × Site) :=
  let us := unitsOf (partsOf g src)
  let (k, from_, to) := (spreadOf src us).back start stop
  (us[k]?).map fun u => (u.inst, ⟨u.site.file, from_, to⟩)

/-- Whether a function of the source is an instance of a generic one, by its
name. A judgment that chapter 6, 7 or 10 makes of the written body alone is not made
of it again [OWN-16, OP-5, PRF-1]. -/
def concreteOf (g : Given) (src : SourceProgram) (name : String) : Bool :=
  let b := partsOf g src
  b.instances.any fun i => b.name i == name && concreteInstance i

end Kernel.ReadProgram
