module

public import Whitefoot.StateJoin
public import Whitefoot.Derivation
public import Whitefoot.DerivationProof.QuickFM

/-!
# DER-1's theory step over relations (parts L8 and L9)

The state asks the theory step two questions about relations of part L7:
whether a set is contradictory (`StateSetting.theoryContra`) and the least
bound it gives a form (`StateSetting.theorySup`). This file writes the
relations as part L9's literals and answers both with `Der.theory`, so that
no other procedure decides them.

A relation is taken apart where it states or denies its members
(`Rel.parts`), as `Rel.boundsWhere` does. A comparison is an affine literal
over the terms that are no sum, difference, product or literal, each an atom
by its place in a list of terms; a variant atom and a domain atom are domain
atoms with no component, so one stated and denied is a contradiction. The
relations come with no types. `==` of two values that are no integers states
an equality of two atoms that are both 0, which holds; `!=` of them would not,
so a disequality enters only where one of its sides is known to be an integer:
it is a literal, or an ordered comparison or a comparison with a literal
among the relations names it.

The least bound is found by halving between two ends of which the lower is
not contradictory and the upper is. A larger constant keeps a contradiction
(`StateProof`'s `theory_shift`), so what halving finds is the least.
-/

@[expose] public section


namespace Kernel.ObligationProblem

/-- The place of the first element of a list that `same` relates to `x`. -/
def findAt {α : Type} (same : α → α → Bool) : List α → α → Option Nat
  | [], _ => none
  | y :: ys, x => if same y x then some 0 else (findAt same ys x).map (· + 1)

/-- The members a relation states where the flag is true, or denies where it
is false, each with whether it is stated: a conjunction states its members, a
disjunction denies them, and a negation changes the one for the other. Any
other relation is its own one member. -/
def _root_.Kernel.Rel.parts : Bool → Rel → List (Bool × Rel)
  | true, .truth2 .band a b => a.parts true ++ b.parts true
  | false, .truth2 .bor a b => a.parts false ++ b.parts false
  | holds, .truth1 .bnot a => a.parts (!holds)
  | holds, r => [(holds, r)]

/-- The comparison a member states, where it is one. -/
def comparison : Bool × Rel → Option (Cmp × Term × Term)
  | (true, .cmp op a b) => some (op, a, b)
  | (false, .cmp op a b) => some (op.opposite, a, b)
  | _ => none

/-- Whether two relations are written as one atom: a domain atom or a
positive variant atom. -/
def sameAtom : Rel → Rel → Bool
  | .defined q a b, .defined q' a' b' => q == q' && a.beq a' && b.beq b'
  | .bare t, .bare t' => t.beq t'
  | .isV t false v, .isV t' false v' => t.beq t' && v == v'
  | _, _ => false

/-- The atom a member is and whether the member states it, where it is a
domain atom or a variant atom. -/
def atomPart : Bool × Rel → Option (Rel × Bool)
  | (holds, .defined q a b) => some (.defined q a b, holds)
  | (holds, .bare t) => some (.bare t, holds)
  | (holds, .isV t neg v) => some (.isV t false v, holds != neg)
  | _ => none

/-- Whether a comparison is one only of integers. -/
def ordered : Cmp → Bool
  | .eq | .ne => false
  | _ => true

section Tables

variable (σ : RelSetting)

/-- The terms a comparison names as atoms. -/
def comparedTerms (c : Cmp × Term × Term) : List Term :=
  match Term.lin σ c.2.1, Term.lin σ c.2.2 with
  | some x, some y => (x.terms ++ y.terms).map (·.1)
  | _, _ => []

/-- The terms a true comparison shows to be integers: each it names, where it
is an ordered comparison or one of its sides is a constant. -/
def integerTerms (c : Cmp × Term × Term) : List Term :=
  match Term.lin σ c.2.1, Term.lin σ c.2.2 with
  | some x, some y =>
    if ordered c.1 || x.terms.isEmpty || y.terms.isEmpty then (x.terms ++ y.terms).map (·.1) else []
  | _, _ => []

/-- What gives the terms and atoms of a set of relations their numbers, with
the terms its true comparisons show to be integers. -/
structure Table where
  terms : List Term
  ints : List Term
  atoms : List Rel

/-- The table of a set's members. -/
def tableOf (ps : List (Bool × Rel)) : Table :=
  { terms := (ps.filterMap comparison).flatMap (comparedTerms σ) |>.foldr
      (fun t ts => if ts.any (·.beq t) then ts else t :: ts) [],
    ints := (ps.filterMap comparison).flatMap (integerTerms σ),
    atoms := ps.filterMap fun p => (atomPart p).map (·.1) }

/-- The affine expression of a form's terms added to `acc`, each term the atom
its place in `ts` numbers. -/
def affineOf (ts : List Term) : List (Term × Int) → Der.Affine → Option Der.Affine
  | [], acc => some acc
  | p :: ps, acc =>
    match findAt Term.beq ts p.1 with
    | some k => affineOf ts ps (acc + Der.Affine.term k p.2)
    | none => none

/-- Whether a form is known to be an integer: it is a constant, or it names a
term known to be one. -/
def knownInt (ints : List Term) (l : Lin) : Bool :=
  l.terms.isEmpty || l.terms.any fun p => ints.any (·.beq p.1)

/-- The literal of a comparison of two affine expressions. -/
def cmpLit : Cmp → Der.Affine → Der.Affine → Der.Lit
  | .lt, a, b => .le (a - b + 1)
  | .le, a, b => .le (a - b)
  | .gt, a, b => .le (b - a + 1)
  | .ge, a, b => .le (b - a)
  | .eq, a, b => .eq (a - b)
  | .ne, a, b => .ne (a - b)

/-- The literal of a comparison under a table, a disequality only where a side
of it is known to be an integer. -/
def comparisonLit (T : Table) (c : Cmp × Term × Term) : Option Der.Lit :=
  match Term.lin σ c.2.1, Term.lin σ c.2.2 with
  | some x, some y =>
    if c.1 == .ne && !(knownInt T.ints x || knownInt T.ints y) then none
    else
      match affineOf T.terms x.terms (Der.Affine.ofConst x.k), affineOf T.terms y.terms (Der.Affine.ofConst y.k) with
      | some a, some b => some (cmpLit c.1 a b)
      | _, _ => none
  | _, _ => none

/-- The literal of a member under a table. -/
def partLit (T : Table) (p : Bool × Rel) : Option Der.Lit :=
  match comparison p with
  | some c => comparisonLit σ T c
  | none =>
    match atomPart p with
    | some (r, b) => (findAt sameAtom T.atoms r).map fun k => .dom k [] b
    | none => none

/-- The members a set of relations states. -/
def membersOf (fs : List Rel) : List (Bool × Rel) := fs.flatMap (Rel.parts true)

/-- The literals of a set of relations. -/
def relLits (fs : List Rel) : List Der.Lit :=
  (membersOf fs).filterMap (partLit σ (tableOf σ (membersOf fs)))

/-- DER-1's theory step over relations. -/
def contra (fs : List Rel) : Bool := Der.theoryCanon [] (relLits σ fs)

/-! ## The least bound of a form -/

/-- The least `c` in `(a, b]` for which `test` holds, `test` being false at
`a`, true at `b` and true above each value it is true at; none where the
halvings run out. -/
def search (test : Int → Bool) : Nat → Int → Int → Option Int
  | 0, _, _ => none
  | n + 1, a, b =>
    if b - a ≤ 1 then some b
    else
      let m := (a + b) / 2
      if test m then search test n a m else search test n m b

/-- The terms a term adds, subtracts and multiplies, the literals left out. -/
def leaves : Term → List Term
  | .lit .. => []
  | .add a b | .sub a b | .mul a b => leaves a ++ leaves b
  | t => [t]

/-- The end, above where the flag is true and below where it is false, that
the bounds of one term give it, or one no machine integer passes. -/
def termEnd (ls : List Lin) (up : Bool) (t : Term) : Int :=
  let ends := ls.filterMap fun l =>
    match l.terms with
    | [(u, c)] =>
      if u.beq t && (if up then decide (c > 0) else decide (c < 0)) then
        some (if up then (-l.k) / c else -((-l.k) / (-c)))
      else none
    | _ => none
  match ends with
  | [] => if up then 2 ^ 130 else -(2 ^ 130)
  | e :: es => es.foldl (if up then min else max) e

/-- A form's end over the ends of its terms. -/
def formEnd (ls : List Lin) (up : Bool) (l : Lin) : Int :=
  l.terms.foldl (fun s p => s + p.2 * termEnd ls (up == decide (p.2 > 0)) p.1) l.k

/-- Check both ends before searching the interval for the first contradiction. -/
def supWith (finish : List Rel → Term → Int → Int → Option Int) (fs : List Rel) (F : Term) : Option Int :=
  match Term.lin σ F with
  | none => none
  | some l =>
    let T := tableOf σ (membersOf fs)
    if (leaves F).all fun t => T.ints.any (·.beq t) then
      let ls := fs.flatMap (Rel.asBounds σ)
      let test := fun c => contra σ (atLeastNext F c :: fs)
      let a := formEnd ls false l - 1
      let b := formEnd ls true l
      if !test a && test b && decide (a < b) then finish fs F a b else none
    else none

/-- The least integer above which the theory step finds a form contradictory
with a set of relations; none where the set is contradictory at every value,
where no value the ends allow is contradictory, or where the relations do not
show each term of the form to be an integer. -/
def sup : List Rel → Term → Option Int :=
  supWith σ fun fs F => search (fun c => contra σ (atLeastNext F c :: fs)) 1024

end Tables

end Kernel.ObligationProblem
