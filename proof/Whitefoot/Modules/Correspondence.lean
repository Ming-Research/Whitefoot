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

structure NGeneric where
  kind : String
  bounds : List NTok
  deriving Repr, BEq, DecidableEq

inductive NClause where
  | requires (e : List NTok)
  | ensures (e : List NTok)
  | define (k : Nat) (e : List NTok)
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
target in the first domain it resolves in, or the path as written when it
resolves to nothing, which another rule rejects. -/
def identity (pr : Params) (p : Program) (m : ModId) (f : FileId) (q : Path) : String :=
  match [Domain.typeName, .callable, .value].findSome? (fun dom => resolvePath pr p m f dom q) with
  | some t => t.text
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

/-- A function signature's tokens as MOD-15 compares them: each parameter's
name, kind and type, each result's, the effect row, whether it waits, and
its contract clauses. -/
def FnSigW.toks (gens : List String) (s : FnSigW) : List STok :=
  let param (x : Param) : List STok := .lit x.name :: .lit x.kind :: x.ty.toks gens
  s.params.flatMap param ++ [.lit "->"] ++ s.results.flatMap param ++ s.row ++
    (if s.waits then [.lit "waits"] else []) ++ s.clauses.flatMap Clause.toks

/-- A generic parameter's tokens beside its kind: its bound as written, a
const parameter's type, a function parameter's signature, or a group
introduction's interface and binders. -/
def Generic.toks (gens : List String) (g : Generic) : List STok :=
  g.bound.toList.map STok.lit ++ g.ty.toks gens ++ (g.fnSig.map (·.toks gens)).getD [] ++
    g.group.toList.map STok.path ++ g.binders.map STok.binder

/-- A generic parameter's normalized tokens, in `Generic.toks`'s order. Its
written types, a function parameter's parameter and result types included,
are read with the binders `gensT` and through `tyN`; a function parameter's
effect row and contract clauses through `other`; every other token through
`tyN`. -/
def Generic.ntoks (gensT : List String) (tyN other : List STok → List NTok) (g : Generic) : List NTok :=
  let param (x : Param) : List NTok := tyN [.lit x.name, .lit x.kind] ++ tyN (x.ty.toks gensT)
  let sig : List NTok :=
    match g.fnSig with
    | some s =>
      s.params.flatMap param ++ tyN [.lit "->"] ++ s.results.flatMap param ++ other s.row ++
        tyN (if s.waits then [.lit "waits"] else []) ++ other (s.clauses.flatMap Clause.toks)
    | none => []
  tyN (g.bound.toList.map STok.lit) ++ tyN (g.ty.toks gensT) ++ sig ++
    tyN (g.group.toList.map STok.path ++ g.binders.map STok.binder)

def binderNames (ts : List STok) : List String :=
  ts.filterMap fun
    | .binder b => some b
    | _ => none

-- spec MOD-15 220eabc357183582
-- spec MOD-15 f381c8977bafbc95
/-- A signature normalized for comparison: every path by its identity,
generic binders by their order and contract-local binders, compound
definitions included, by their first use, while parameter and result names
stay as written; `doc` is not compared, a definition whose expression is
one atom is erased sharing, each use of it the atom, and a compound
definition stays at its position.

In a written type a name is renamed by the generic binder it names: a type
name a type binder, a const argument's name a const binder. A function
parameter is a callable that neither names, so its name is masked in
`typeGens` at its position; two const binders of one spelling compete and a
type binder is a TYPEID [TYPE-6, FN-3], so the first binder of a spelling in
`typeGens` is the one a name names. A contract definition is visible only in
its contract, so a written type takes no atom. An effect row and a contract
clause, a function parameter's own included, may name every generic binder,
a function parameter included, and are renamed over all of them. -/
def normalize (res : Path → String) (s : Sig) : NSig :=
  let gens := genericBinders s.generics
  let typeGens := s.generics.flatMap fun g =>
    if g.kind == "interface" then g.binders else if g.kind == "fn" then [""] else [g.name]
  let named := (s.params ++ s.results).map (·.name)
  let atoms : List (String × STok) := s.clauses.filterMap fun
    | .define n [t] => some (n, t)
    | _ => none
  let compound : List String := s.clauses.filterMap fun
    | .define n (_ :: _ :: _) => some n
    | _ => none
  let candidates := compound ++ s.clauses.flatMap (fun c => binderNames c.toks)
  let locals := dedup (candidates.filter fun b =>
    !gens.contains b && !named.contains b && !(atoms.any (·.1 == b)))
  let ns : Names := { gens, named, locals, atoms }
  let tys (ts : List STok) : List NTok := ts.map (ntok res ns)
  let tysT (ts : List STok) : List NTok := ts.map (ntok res { ns with gens := typeGens, atoms := [] })
  let tysS (ts : List STok) : List NTok := ts.map (ntok res { ns with atoms := [] })
  let clause (c : Clause) : Option NClause :=
    match c with
    | .requires e => some (.requires (tys e))
    | .ensures e => some (.ensures (tys e))
    | .define n e =>
      if atoms.any (·.1 == n) then none else some (.define (gens.length + indexOf n locals) (tys e))
  { params := s.params.map (fun x => { name := x.name, kind := x.kind, ty := tysT (x.ty.toks typeGens) }),
    results := s.results.map (fun x => { name := x.name, kind := "", ty := tysT (x.ty.toks typeGens) }),
    generics := s.generics.map (fun g => { kind := g.kind, bounds := g.ntoks typeGens tysT tysS }),
    row := tys s.row,
    waits := s.waits,
    clauses := s.clauses.filterMap clause }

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
