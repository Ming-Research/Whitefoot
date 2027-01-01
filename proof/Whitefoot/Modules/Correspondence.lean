module

public import Whitefoot.Modules.Resolution

/-!
# Declaration and definition correspondence (part L13)

An interface function declaration and its one definition repeat one
signature and contract, compared after resolving every alias to its
identity and renaming generic and contract-local binders consistently
[MOD-15].
-/

@[expose] public section


namespace Kernel.Modules

/-- A token of a signature after normalization: a path by the identity it
names, a generic or contract-local binder by its position, a parameter or
result name as written, or another token as written. -/
inductive NTok where
  | ident (s : String)
  | bound (k : Nat)
  | name (s : String)
  | lit (s : String)
  deriving Repr, BEq, DecidableEq

structure NParam where
  name : String
  kind : String
  ty : List NTok
  deriving Repr, BEq, DecidableEq

inductive NClause where
  | requires (e : List NTok)
  | ensures (e : List NTok)
  | define (k : Nat) (e : List NTok)
  deriving Repr, BEq, DecidableEq

/-- A function parameter's signature normalized by its parts: its
parameters' and results' names, kinds and types, its effect row, whether it
waits, and its contract clauses in written order. -/
structure NFnSig where
  params : List NParam
  results : List NParam
  row : List NTok
  waits : Bool
  repeatable : Bool
  clauses : List NClause
  deriving Repr, BEq, DecidableEq

/-- A generic parameter normalized: its kind, the tokens of its bound, its
type and its group, and a function parameter's signature by its parts. -/
structure NGeneric where
  kind : String
  bounds : List NTok
  sig : Option NFnSig
  deriving Repr, BEq, DecidableEq

/-- A normalized signature and contract, `doc` left out. -/
structure NSig where
  params : List NParam
  results : List NParam
  generics : List NGeneric
  row : List NTok
  waits : Bool
  repeatable : Bool
  clauses : List NClause
  deriving Repr, BEq, DecidableEq

/-- Each element starts with '+', and '.' ends the list. The element
reader consumes its own data, including any occurrences of those marks. -/
def frame {α : Type} (write : α → List Char → List Char) : List α → List Char → List Char
  | [], tail => '.' :: tail
  | x :: xs, tail => '+' :: write x (frame write xs tail)

def component (s : String) : List Char → List Char := frame List.cons s.toList

/-- The package and module each occupy a complete frame. The declaration
name takes the remainder. The leading colon separates program keys from
the fixed types and from unqualified identifiers. -/
def declarationKey (m : ModId) (name : String) : String :=
  ":" ++ String.ofList (frame component m.pkg (frame component m.path name.toList))

def DeclRef.text : DeclRef → String
  | .decl n name => declarationKey n name
  | .prel name => s!"prelude::{name}"

def DeclRef.name : DeclRef → String
  | .decl _ n => n
  | .prel n => n

def Target.text : Target → String
  | .module n => s!"{n.pkg}:{n.text}"
  | .decl r _ => r.text
  | .variant r _ v => r.text ++ "::" ++ v
  | .prelude name _ => "prelude::" ++ name

/-- The identity a path of a signature names, written in record `f`: its
target in the first domain it resolves in. A member or a variant names no
declaration of its own, so its identity is that of the interface, binding or
enum before it, an alias of it resolved, with its own name. The comparison
reads what each header writes, so a binding's member is not the function the
binding selects. A path or a prefix that resolves to nothing, which another
rule rejects, is kept as written. -/
def identity (pr : Params) (p : Program) (m : ModId) (f : FileId) (q : Path) : String :=
  match [Domain.typeName, .callable, .value].findSome? (fun dom => resolvePath pr p m f dom q) with
  | some t => t.text
  | none =>
    match q.memberQualifier? with
    | some g =>
      ((resolvePath pr p m f .typeName g).map Target.text).getD g.text ++ "::" ++ q.comps.getLast?.getD ""
    | none => q.text

/-- The names a normalization renames or keeps. -/
structure Names where
  gens : List String
  named : List String
  locals : List String

def ntok (res : Path → String) (ns : Names) : STok → NTok
  | .path q => .ident (res q)
  | .lit t => .lit t
  | .binder b =>
    if ns.gens.contains b then .bound (indexOf b ns.gens)
    else if ns.locals.contains b then .bound (ns.gens.length + indexOf b ns.locals)
    else .name b

def Clause.toks : Clause → List STok
  | .requires e => e
  | .ensures e => e
  | .define _ e => e

/-- A range clause's name among a clause's binders. It is an invariant
name, a domain apart from the lexical names [TYPE-6, REL-3], and no name
starts with `%`, so it is no other binder of its spelling. -/
def rangeName (n : String) : String := "%" ++ n

/-- A clause's tokens with each name that is no value marked by what it is,
`prev` being the token before them. In a relation the name after `forall`
is a range clause's, and a name is a callable where it follows `fn` or
where `(` or `::` follows it [GRAM-3, GRAM-5, REL-1]. -/
def markNames (prev : Option STok) : List STok → List STok
  | [] => []
  | .binder b :: rest =>
    let applied := rest.head? == some (.lit "(") || rest.head? == some (.lit "::")
    let marked :=
      if prev == some (.lit "forall") then rangeName b
      else if prev == some (.lit "fn") || applied then functionBinder b
      else b
    .binder marked :: markNames (some (.binder b)) rest
  | t :: rest => t :: markNames (some t) rest

def Clause.marked : Clause → Clause
  | .requires e => .requires (markNames none e)
  | .ensures e => .ensures (markNames none e)
  | .define n e => .define n (markNames none e)

def binderNames (ts : List STok) : List String :=
  ts.filterMap fun
    | .binder b => some b
    | _ => none

/-! ## Definitions of one atom -/

/-- The tokens after the `)` that closes a parenthesis opened before them. -/
def afterClose : Nat → List STok → Option (List STok)
  | _, [] => none
  | depth, t :: rest =>
    if t == .lit ")" then
      match depth with
      | 0 => some rest
      | depth + 1 => afterClose depth rest
    else afterClose (if t == .lit "(" then depth + 1 else depth) rest

/-- Whether tokens are place suffixes alone: field and payload steps,
referent steps and subscripts [GRAM-5]. `depth` counts the brackets still
open, and `field` says that a `.` written as its own token waits for its
name. -/
def suffixes (depth : Nat) (field : Bool) : List STok → Bool
  | [] => depth == 0 && !field
  | t :: rest =>
    if field then suffixes depth false rest
    else if t == .lit "[" then suffixes (depth + 1) false rest
    else
      match depth with
      | depth + 1 => suffixes (if t == .lit "]" then depth else depth + 1) false rest
      | 0 =>
        match t with
        | .lit "^" => suffixes 0 false rest
        | .lit "." => suffixes 0 true rest
        | .lit s => s.startsWith "." && s != ".." && suffixes 0 false rest
        | _ => false

/-- Whether an expression is one atom: one token, a generic literal, whose
suffix is a token of its own, or a place, which is one atom with its suffixes
[GRAM-5]. -/
def oneAtom : List STok → Bool
  | [_] => true
  | [.lit s, .binder _] | [.lit s, .path _] => s.endsWith "_"
  | .lit "entry" :: .lit "(" :: rest => ((afterClose 0 rest).map (suffixes 0 false)).getD false
  | .binder _ :: rest | .path _ :: rest => suffixes 0 false rest
  | _ => false

/-- Tokens with each use of a definition in `atoms` replaced by its atom. -/
def expandAtoms (atoms : List (String × List STok)) (ts : List STok) : List STok :=
  ts.flatMap fun
    | .binder b => (atoms.lookup b).getD [.binder b]
    | t => [t]

/-- A contract's clauses with every definition whose expression is one atom
erased and each later use of it, in a definition too, replaced by that atom.
`atoms` holds the definitions erased before these clauses. A compound
definition stays. -/
def eraseAtoms (atoms : List (String × List STok)) : List Clause → List Clause
  | [] => []
  | .requires e :: cs => .requires (expandAtoms atoms e) :: eraseAtoms atoms cs
  | .ensures e :: cs => .ensures (expandAtoms atoms e) :: eraseAtoms atoms cs
  | .define n e :: cs =>
    let e := expandAtoms atoms e
    if oneAtom e then eraseAtoms ((n, e) :: atoms) cs else .define n e :: eraseAtoms atoms cs

/-- The names of one contract's clauses `cs`, their one-atom definitions
erased, beside the generic binders `gens` and the parameter and result names
`named` it may use: its remaining definitions, in written order. -/
def contractNames (gens named : List String) (cs : List Clause) : Names :=
  let compound : List String := cs.filterMap fun
    | .define n _ => some n
    | _ => none
  { gens, named, locals := dedup compound }

/-- The names of one clause with the tokens `ts`: its contract's, and the
other binders it writes, in order of first use. A range clause's variables
and a route's binders are visible in their clause alone [REL-3], so one
spelling in two clauses is two binders. A range clause's name and a callable
that is no function parameter are none of these, so each is compared as
written. -/
def Names.inClause (ns : Names) (ts : List STok) : Names :=
  let own := (binderNames ts).filter fun b =>
    !b.startsWith "#" && !b.startsWith "%" && !ns.gens.contains b && !ns.named.contains b && !ns.locals.contains b
  { ns with locals := ns.locals ++ dedup own }

/-- A contract clause normalized under its contract's names `ns`: a
definition is kept at its position as the contract-local binder it
defines. -/
def nclause (res : Path → String) (ns : Names) : Clause → NClause
  | .requires e => .requires (e.map (ntok res (ns.inClause e)))
  | .ensures e => .ensures (e.map (ntok res (ns.inClause e)))
  | .define n e => .define (ns.gens.length + indexOf n ns.locals) (e.map (ntok res (ns.inClause e)))

/-- A contract's clauses normalized beside the generic binders `gens` and
the parameter and result names `named`: its names marked by what they are,
its one-atom definitions erased, and each clause under the names left. -/
def nclauses (res : Path → String) (gens named : List String) (cs : List Clause) : List NClause :=
  let cs := eraseAtoms [] (cs.map Clause.marked)
  cs.map (nclause res (contractNames gens named cs))

/-- A generic parameter's normalized tokens beside its kind and its
signature: its bound as written, a const parameter's type, and a group
introduction's interface and binders. A written type is read with the
binders `gens` and through `tyN`, as is every other token. -/
def Generic.ntoks (gens : List String) (tyN : List STok → List NTok) (g : Generic) : List NTok :=
  tyN (g.bound.toList.map STok.lit) ++ tyN (g.ty.toks gens) ++
    tyN (g.group.toList.map STok.path ++ g.binders.map STok.binder)

/-- A function parameter's signature normalized by its parts. Its
parameters' and results' types are read with the binders `gens` and
through `tyN`. Its effect row renames those binders and keeps every other
name as written. Its contract is normalized as a signature's own: under its
own names, beside `gens` and its own parameters and results, clause by
clause. -/
def Generic.nsig (res : Path → String) (gens : List String) (tyN : List STok → List NTok)
    (g : Generic) : Option NFnSig :=
  g.fnSig.map fun s =>
    let param (x : Param) : NParam := { name := x.name, kind := x.kind, ty := tyN (x.ty.toks gens) }
    { params := s.params.map param, results := s.results.map param,
      row := s.row.map (ntok res { gens, named := [], locals := [] }), waits := s.waits, repeatable := s.repeatable,
      clauses := nclauses res gens ((s.params ++ s.results).map (·.name)) s.clauses }

-- spec MOD-15 220eabc357183582
-- spec MOD-15 734ef86dbed17499
-- spec MOD-15 f381c8977bafbc95
/-- A signature normalized for comparison: every path by its identity,
generic binders by their order, compound contract definitions by their
written order in the contract and every other contract-local binder by its
first use in its clause, while parameter, result and range clause names stay
as written; `doc` is not compared, a definition whose expression is one atom,
a place with its suffixes included, is erased sharing, each use of it the
atom, and a compound definition stays at its position.

A name is renamed by the generic binder it names: a type name by a type
binder, a value by a const binder, and a callable by a function parameter.
A type binder is a TYPEID and a const binder an IDENT [TYPE-6, FN-3], and
`gens` holds a function parameter as its `functionBinder`, which no name
spells, so each name meets binders of its own sort alone. Two const binders
of one spelling compete, so the first binder of a spelling in `gens` is the
one a name names. A callable is a function argument in a written type, and
in a clause what `markNames` finds; an effect row names values alone
[EFF-1]. So a value in a clause or a row, a function parameter's own
included, never meets a function parameter of its spelling. A contract
definition is visible only in its contract, so neither a written type nor
the effect row names one. A function parameter's signature is
compared by its parts, as the signature's own are, so no token of a
parameter's or a result's type can pass to its neighbour or to the row. Its
contract is compared as the signature's own is, clause by clause in written
order, with its own one-atom definitions erased and its own contract-local
binders renamed; the signature's contract is not visible in its generic
header. -/
def normalize (res : Path → String) (s : Sig) : NSig :=
  let gens := s.generics.flatMap fun g =>
    if g.kind == "interface" then g.binders else if g.kind == "fn" then [functionBinder g.name] else [g.name]
  let tys (ts : List STok) : List NTok := ts.map (ntok res { gens, named := [], locals := [] })
  { params := s.params.map (fun x => { name := x.name, kind := x.kind, ty := tys (x.ty.toks gens) }),
    results := s.results.map (fun x => { name := x.name, kind := "", ty := tys (x.ty.toks gens) }),
    generics := s.generics.map (fun g =>
      { kind := g.kind, bounds := g.ntoks gens tys, sig := g.nsig res gens tys }),
    row := tys s.row,
    waits := s.waits,
    repeatable := s.repeatable,
    clauses := nclauses res gens ((s.params ++ s.results).map (·.name)) s.clauses }

/-- A definition corresponds to its interface declaration when their
normalized signatures are equal. -/
def Corresponds (a b : NSig) : Prop := a = b

/-- The first position at which two lists differ, named. -/
def firstDiff {α : Type} [DecidableEq α] (what : String) (a b : List α) : Option String :=
  match (List.range (min a.length b.length)).find? (fun i => decide (a[i]? ≠ b[i]?)) with
  | some i => some s!"{what} {i + 1}"
  | none => if a.length == b.length then none else some s!"the number of {what}s"

-- spec MOD-15 220eabc357183582
/-- The first difference of two normalized signatures for MOD-15.
The callable boundary places `waits` or `repeatable` after the effect row and
before the contract clauses [FN-1, WAIT-1, REP-1]. -/
def firstDifference (a b : NSig) : Option String :=
  firstDiff "parameter" a.params b.params <|> firstDiff "result" a.results b.results <|>
    firstDiff "generic" a.generics b.generics <|>
    (if a.row == b.row then none else some "the effect row") <|>
    (if a.waits == b.waits then none else some "waits") <|>
    (if a.repeatable == b.repeatable then none else some "repeatable") <|>
    firstDiff "contract clause" a.clauses b.clauses

-- spec MOD-15 bca768c1af74c0ae
-- spec MOD-15 793148d057752a18
/-- Every definition of an interface function declaration that does not
repeat its declaration, with its first difference, and every definition
after its first. -/
def mod15 (pr : Params) (p : Program) (m : ModId) : List Rejection :=
  if p.isBundleModule m then []
  else
    let fi := m.interfaceFile
    let defs := (p.implRecords m).flatMap fun f =>
      ((p.view f).decls.filter fun d => d.kind == .func && d.body).map (f, ·)
    ((p.view fi).decls.filter (·.kind == .func)).flatMap fun dcl =>
      match defs.filter (·.2.name == dcl.name) with
      | [] => []
      | first :: more =>
        let a := normalize (identity pr p m fi) dcl.header
        let b := normalize (identity pr p m first.1) first.2.header
        (if decide (a = b) then [] else [rej "MOD-15" first.2.site [(firstDifference a b).getD "the signatures differ"]]) ++
          more.map fun x => rej "MOD-15" x.2.site ["a second definition"]

end Kernel.Modules
