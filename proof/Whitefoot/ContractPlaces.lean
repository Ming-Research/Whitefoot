module

public import Whitefoot.Modules.Correspondence

/-!
# The places a written signature names

FN-4's condition 4 compares the places the contract of a supplied function
reads with the paths its formal names. Part L3 judges it where it judges the
other three conditions, on signatures as the record holds them, so this file
reads both kinds of place from written tokens [GRAM-5, EFF-1, REL-1]. Part
L6's `footprint` gives the same places of a clause part L7 has read, and
`Fixtures/ContractPlaces.lean` compares the two.
-/

@[expose] public section


namespace Kernel.Modules

/-- One place a signature names below a reference parameter: the parameter's
position, and the steps below its referent as written. A field, payload,
measure or window part is one step, a subscript is one step that holds its
tokens and brackets, and a referent step is none [EFF-1]. A step spells each
parameter by its position, each generic binder by the argument it stands for
and each path with the file that writes it, so equal steps of two signatures
select one place. -/
structure NamedPlace where
  param : Nat
  steps : List (List STok)
  deriving Repr, BEq, DecidableEq

/-- Whether the path `a` is at or above the place `b`. -/
def NamedPlace.covers (a b : NamedPlace) : Bool :=
  a.param == b.param && a.steps.isPrefixOf b.steps

def STok.word : STok → String
  | .lit s => s
  | .binder b => b
  | .path q => q.text

def NamedPlace.text (p : NamedPlace) : String :=
  s!"parameter {p.param}" ++ String.join (p.steps.flatten.map STok.word)

/-- Whether tokens are arithmetic over literals, named constants, const
generics and whole by-value parameters alone [EFF-5]. `refs` are the
reference parameters, whose reads are none of these, and `prev` is the token
before. -/
def closedArithmetic (refs : List String) (prev : Option STok) : List STok → Bool
  | [] => true
  | t :: rest =>
    (match t with
      | .lit "(" => (match prev with
        | some (.path _) | some (.binder _) => false
        | _ => true)
      | .lit s => ["+", "-", "*", ")", ".."].contains s || (s.toList.head?.map Char.isDigit).getD false
      | .binder b => !refs.contains b
      | .path _ => true) && closedArithmetic refs (some t) rest

/-- EFF-5's keeping of a subscript of a contract read, as `keepOrWiden` of
part L6: it names no clause-bound variable and no result, `fixed` holding the
parameters and generic binders, and it lies in a requirement or is closed
arithmetic. -/
def keptSubscript (fixed refs : List String) (requirement : Bool) (ts : List STok) : Bool :=
  (ts.all fun
    | .binder b => fixed.contains b
    | _ => true) && (requirement || closedArithmetic refs none ts)

/-- The steps written after a place's root. `depth` counts the brackets open
and `group` holds the subscript being read, last token first; `entry` says
that the root stands in an `entry(` still open, and `field` that a `.`
written as its own token waits for its name. The path ends at a subscript
`kept` refuses, standing for the whole run there. -/
def placeSteps (kept : List STok → Bool) : Nat → List STok → Bool → Bool → List STok → List (List STok)
  | _, _, _, _, [] => []
  | 0, _, entry, true, t :: rest => [.lit ("." ++ t.word)] :: placeSteps kept 0 [] entry false rest
  | 0, _, entry, false, t :: rest =>
    (match t with
    | .lit s =>
      if s == "^" then placeSteps kept 0 [] entry false rest
      else if s == "." then placeSteps kept 0 [] entry true rest
      else if s == "[" then placeSteps kept 1 [] entry false rest
      else if s == ")" && entry then placeSteps kept 0 [] false false rest
      else if s.startsWith "." && s != ".." then [.lit s] :: placeSteps kept 0 [] entry false rest
      else []
    | _ => [])
  | depth + 1, group, entry, _, t :: rest =>
    if t == .lit "]" then
      if depth == 0 then
        if kept group.reverse then (.lit "[" :: group.reverse ++ [.lit "]"]) :: placeSteps kept 0 [] entry false rest else []
      else placeSteps kept depth (t :: group) entry false rest
    else placeSteps kept (if t == .lit "[" then depth + 2 else depth + 1) (t :: group) entry false rest

/-- The path of a measure of a `Paged` parameter's referent names the
descriptor word that supports it, a page count's being the length [EFF-1,
OP-15]. A page count further below a parameter needs the types of the fields
above it, which the written signature does not hold, so it stays a path of
its own: the condition then refuses more than the specification and admits nothing
the specification refuses. -/
def measureWord (p : Param) : List (List STok) → List (List STok)
  | [.lit ".pages"] :: [.lit ".len"] :: rest =>
    if p.ty.head? == some (.name ⟨.here, ["Paged"]⟩ 1) then [.lit ".len"] :: rest
    else [.lit ".pages"] :: [.lit ".len"] :: rest
  | steps => steps

/-- The places tokens name at the reference parameters among `ps`, those
inside subscripts among them. `before` and `prev` are the two tokens before.
A name after a `.` is a field's, and one that `(` or `::` follows is a
callable's. -/
def placesIn (ps : List Param) (kept : List STok → Bool) (before prev : Option STok) :
    List STok → List NamedPlace
  | [] => []
  | t :: rest =>
    (match t with
      | .binder x =>
        if prev == some (.lit ".") || rest.head? == some (.lit "(") || rest.head? == some (.lit "::") then []
        else (match (indexed ps).find? fun (_, p) => p.name == x && p.kind == "&" with
          | some (k, p) =>
            let entry := prev == some (.lit "(") && before == some (.lit "entry")
            [⟨k, measureWord p (placeSteps kept 0 [] entry false rest)⟩]
          | none => [])
      | _ => []) ++ placesIn ps kept prev (some t) rest

/-- Each parameter named in tokens spelled by its position, each generic
binder by its argument in `gens`, and each path under the key `file` of the
file that writes it, in which alone its spelling names one constant. -/
def byPosition (ps : List Param) (gens : List (String × String)) (file : String) (ts : List STok) : List STok :=
  ts.map fun
    | .binder n => (match ps.findIdx? (·.name == n) with
      | some k => .binder s!"#{k}"
      | none => ((gens.lookup n).map fun a => STok.lit ("argument " ++ a)).getD (.binder n))
    | .path q => .lit (file ++ " " ++ q.text)
    | .lit s => .lit s

def NamedPlace.positioned (ps : List Param) (gens : List (String × String)) (file : String) (p : NamedPlace) :
    NamedPlace :=
  { p with steps := p.steps.map (byPosition ps gens file) }

/-- The paths a declared row names [EFF-1]. -/
def rowPlaces (ps : List Param) (row : List STok) : List NamedPlace :=
  (placesIn ps (fun _ => true) none none row).map (·.positioned ps [] "")

/-- A contract's requirements and postconditions, each with whether it is a
requirement, and with the definitions before it put for their names [REL-1]. -/
def expandedClauses (defs : List (String × List STok)) : List Clause → List (Bool × List STok)
  | [] => []
  | .define n e :: cs => expandedClauses ((n, expandAtoms defs e) :: defs) cs
  | .requires e :: cs => (true, expandAtoms defs e) :: expandedClauses defs cs
  | .ensures e :: cs => (false, expandAtoms defs e) :: expandedClauses defs cs

/-- Whether a place is the length of a parameter of either range-reference kind,
which the reference's formation captured [REF-4], so that a clause on it reads
no place [EFF-5]. -/
def NamedPlace.isCapturedLength (ps : List Param) (p : NamedPlace) : Bool :=
  p.steps == [[.lit ".len"]] &&
    match ps[p.param]? with
    | some q => q.ty.head? == some .run || q.ty.head? == some (.name ⟨.here, ["Run"]⟩ 1)
    | none => false

/-- The places a contract reads through the reference parameters among `ps`
[EFF-5], `gens` being the generic binders its clauses may name, each with its
argument's spelling, and `file` a key of the file that writes them. The type
invariants the parameters carry are left out. An actual's parameter types are
its formal's, so what the actual reads through its invariants the formal reads
too; a clause the actual writes on such a place is refused where the specification
lets the formal's invariant name it. -/
def contractPlaces (ps : List Param) (gens : List (String × String)) (file : String) (cs : List Clause) : List NamedPlace :=
  let refs := (ps.filter (·.kind == "&")).map (·.name)
  (expandedClauses [] cs).flatMap fun (requirement, e) =>
    ((placesIn ps (keptSubscript (gens.map (·.1) ++ ps.map (·.name)) refs requirement) none none e).filter
      fun p => !p.isCapturedLength ps).map (·.positioned ps gens file)

end Kernel.Modules
