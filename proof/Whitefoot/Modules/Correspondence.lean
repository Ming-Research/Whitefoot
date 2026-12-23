import Whitefoot.Modules.Resolution

/-!
# Declaration and definition correspondence (part L13)

An interface function declaration and its one definition repeat one
signature and contract, compared after resolving every alias to its
identity and renaming generic and contract-local binders consistently
[MOD-15].
-/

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
  atoms : List (String × STok)

def ntok0 (res : Path → String) (ns : Names) : STok → NTok
  | .path q => .ident (res q)
  | .lit t => .lit t
  | .binder b =>
    if ns.gens.contains b then .bound (indexOf b ns.gens)
    else if ns.locals.contains b then .bound (ns.gens.length + indexOf b ns.locals)
    else .name b

/-- A token, a use of a definition whose expression is one atom replaced by
that atom. -/
def ntok (res : Path → String) (ns : Names) (t : STok) : NTok :=
  match t with
  | .binder b => ntok0 res ns ((ns.atoms.lookup b).getD (.binder b))
  | _ => ntok0 res ns t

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

/-- The names of one contract's clauses `cs`, beside the generic binders
`gens` and the parameter and result names `named` it may use: its
definitions whose expression is one atom, each with the atom that earlier
ones leave of it, and its compound definitions, in written order. -/
def contractNames (gens named : List String) (cs : List Clause) : Names :=
  let atoms : List (String × STok) := cs.foldl (init := []) fun (earlier : List (String × STok)) c =>
    match c with
    | .define n [.binder b] => earlier ++ [(n, (earlier.lookup b).getD (.binder b))]
    | .define n [t] => earlier ++ [(n, t)]
    | _ => earlier
  let compound : List String := cs.filterMap fun
    | .define n (_ :: _ :: _) => some n
    | _ => none
  { gens, named, locals := dedup compound, atoms }

/-- The names of one clause with the tokens `ts`: its contract's, and the
other binders it writes, in order of first use. A range clause's variables
and a route's binders are visible in their clause alone [REL-3], so one
spelling in two clauses is two binders. A range clause's name is in the
signature's scope [REL-3], but no clause of the contract refers to it, so
its number within its clause is enough. A callable that is no function
parameter is none of these. -/
def Names.inClause (ns : Names) (ts : List STok) : Names :=
  let own := (binderNames ts).filter fun b =>
    !b.startsWith "#" && !ns.gens.contains b && !ns.named.contains b && !ns.locals.contains b &&
      !(ns.atoms.any (·.1 == b))
  { ns with locals := ns.locals ++ dedup own }

/-- A contract clause normalized under its contract's names `ns`: a
definition whose expression is one atom is erased, and a compound
definition is kept at its position as the contract-local binder it
defines. -/
def nclause (res : Path → String) (ns : Names) : Clause → Option NClause
  | .requires e => some (.requires (e.map (ntok res (ns.inClause e))))
  | .ensures e => some (.ensures (e.map (ntok res (ns.inClause e))))
  | .define n e =>
    if ns.atoms.any (·.1 == n) then none
    else some (.define (ns.gens.length + indexOf n ns.locals) (e.map (ntok res (ns.inClause e))))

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
    let clauses := s.clauses.map Clause.marked
    let ns := contractNames gens ((s.params ++ s.results).map (·.name)) clauses
    { params := s.params.map param, results := s.results.map param,
      row := s.row.map (ntok res { gens, named := [], locals := [], atoms := [] }), waits := s.waits,
      clauses := clauses.filterMap (nclause res ns) }

-- spec MOD-15 220eabc357183582
-- spec MOD-15 f381c8977bafbc95
/-- A signature normalized for comparison: every path by its identity,
generic binders by their order, compound contract definitions by their
written order in the contract and every other contract-local binder by its
first use in its clause, while parameter and result names stay as written; `doc` is not compared, a definition whose expression is
one atom is erased sharing, each use of it the atom, and a compound
definition stays at its position.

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
definition is visible only in its contract, so a written type takes no
atom. A function parameter's signature is
compared by its parts, as the signature's own are, so no token of a
parameter's or a result's type can pass to its neighbour or to the row. Its
contract is compared as the signature's own is, clause by clause in written
order, with its own one-atom definitions erased and its own contract-local
binders renamed; the signature's contract is not visible in its generic
header. -/
def normalize (res : Path → String) (s : Sig) : NSig :=
  let gens := s.generics.flatMap fun g =>
    if g.kind == "interface" then g.binders else if g.kind == "fn" then [functionBinder g.name] else [g.name]
  let clauses := s.clauses.map Clause.marked
  let ns := contractNames gens ((s.params ++ s.results).map (·.name)) clauses
  let tys (ts : List STok) : List NTok := ts.map (ntok res ns)
  let tysT (ts : List STok) : List NTok := ts.map (ntok res { ns with atoms := [] })
  { params := s.params.map (fun x => { name := x.name, kind := x.kind, ty := tysT (x.ty.toks gens) }),
    results := s.results.map (fun x => { name := x.name, kind := "", ty := tysT (x.ty.toks gens) }),
    generics := s.generics.map (fun g =>
      { kind := g.kind, bounds := g.ntoks gens tysT, sig := g.nsig res gens tysT }),
    row := tys s.row,
    waits := s.waits,
    clauses := clauses.filterMap (nclause res ns) }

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
The callable boundary places `waits` after the effect row and before
the contract clauses [FN-1, WAIT-1]. -/
def firstDifference (a b : NSig) : Option String :=
  firstDiff "parameter" a.params b.params <|> firstDiff "result" a.results b.results <|>
    firstDiff "generic" a.generics b.generics <|>
    (if a.row == b.row then none else some "the effect row") <|>
    (if a.waits == b.waits then none else some "waits") <|>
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
