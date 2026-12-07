import Whitefoot.Problem

/-!
# The theory step of the one derivation (DER-1 step 3)

Whether a set of literals is contradictory: its equalities solved over the
integers and written one to one over free integer parameters, two reads of
one version along one path whose subscripts agree at every solution made one
value, and five contradiction tests, the last by Fourier-Motzkin elimination
of the inequalities tightened over the integers.

Every order the step could choose is a parameter (`TheoryChoice`): which
equality is solved next, which atom an equality is solved for, and which
atom is eliminated next. DER-1 says no such choice changes the outcome; the
model does not fix one, and the statement `DerTheoryChoiceFree` says it.
-/

namespace Kernel.Der

/-! ## Lists -/

/-- The element at `i`, and the list without it, which is shorter. -/
def takeAt {α : Type} : (l : List α) → Nat → Option (α × {r : List α // r.length < l.length})
  | [], _ => none
  | a :: rest, 0 => some (a, ⟨rest, by show rest.length < rest.length + 1; omega⟩)
  | a :: rest, i + 1 =>
    match takeAt rest i with
    | none => none
    | some (x, ⟨r, h⟩) => some (x, ⟨a :: r, by show r.length + 1 < rest.length + 1; omega⟩)

/-- The `k`-th element `p` holds of, and the list without it, which is
shorter. -/
def takeNthWhere {α : Type} (p : α → Bool) : Nat → (l : List α) → Option (α × {r : List α // r.length < l.length})
  | _, [] => none
  | k, a :: rest =>
    if p a && k == 0 then some (a, ⟨rest, by show rest.length < rest.length + 1; omega⟩)
    else
      match takeNthWhere p (if p a then k - 1 else k) rest with
      | none => none
      | some (x, ⟨r, h⟩) => some (x, ⟨a :: r, by show r.length + 1 < rest.length + 1; omega⟩)

/-- The list with each repeated element after its first left out. -/
def dedup {α : Type} [DecidableEq α] (l : List α) : List α :=
  l.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

/-- The distinct elements of a list of naturals, sorted. -/
def distinctSorted (l : List Nat) : List Nat :=
  let sorted := (l.toArray.qsort (fun a b => decide (a < b))).toList
  sorted.foldl (fun acc x => match acc with
    | y :: _ => if x == y then acc else x :: acc
    | [] => [x]) [] |>.reverse

/-- `a`, with the proof that `f` puts it below `b`, or none. A recursion
that goes on only with such an `a` decreases `f`. -/
def below {α : Type} (f : α → Nat) (a b : α) : Option {x : α // f x < f b} :=
  if h : f a < f b then some ⟨a, h⟩ else none

/-! ## The choices of the theory step -/

/-- The orders the theory step may take: which of the equalities left is
solved next, which of the atoms an equality may be solved for it is solved
for, and which of the atoms left Fourier-Motzkin eliminates next. Each gives
an index, taken modulo the length of the list it is given. -/
structure TheoryChoice where
  eqPick : List Affine → Nat
  pivot : List Atom → Nat
  elim : List Atom → Nat

/-- The first of each list. -/
def TheoryChoice.first : TheoryChoice := ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩

/-- The last of each list. -/
def TheoryChoice.last : TheoryChoice :=
  ⟨fun l => l.length - 1, fun l => l.length - 1, fun l => l.length - 1⟩

/-! ## Integer solutions of the equalities -/

/-- The integer solutions of the equalities solved so far, written over free
integer parameters: each solved atom's value as an affine expression over
the atoms not solved and the parameters introduced, and the next parameter. -/
structure Sol where
  sub : List (Atom × Affine)
  next : Atom

def Sol.lookup (s : Sol) (a : Atom) : Affine :=
  match s.sub.find? (fun t => t.1 == a) with
  | some t => t.2
  | none => Affine.var a

/-- An expression written over the parameters. -/
def Sol.apply (s : Sol) (e : Affine) : Affine := e.bind s.lookup

/-- The solution with `x` written as `r`, in every expression already solved
as well. -/
def Sol.assign (s : Sol) (x : Atom) (r : Affine) : Sol :=
  { s with sub := (x, r) :: s.sub.map (fun t => (t.1, t.2.substAtom x r)) }

/-- The parameters the solution writes the atoms `as` over. -/
def Sol.params (s : Sol) (as : List Atom) : List Atom :=
  dedup (as.foldl (fun acc a => acc ++ (s.apply (Affine.var a)).atoms) [])

/-- The expression divided by `g`, which divides each of its numbers. -/
def Affine.divExact (p : Affine) (g : Int) : Affine :=
  ⟨Int.ediv p.const g, p.coeffs.map (fun t => (t.1, Int.ediv t.2 g))⟩

-- spec DER-1 55ec96b00ee54fdb
/-- Solves one equality `e == 0`, written over the parameters, over the
integers: none when it has no integer solution. With its coefficients
divided by their greatest common divisor, which must divide its constant, an
atom whose coefficient is 1 or -1 is solved for; otherwise the atom `x` with
the least coefficient `c` is written as `t - Σ (c_j / c)·x_j` over a new
parameter `t`, an integer change of variables that is one to one, and the
equality, now `c·t + Σ (c_j mod c)·x_j + const == 0`, is solved again. Every
coefficient but `c` is then below `c` in absolute value, so the sum of their
absolute values falls; the last branch, where it would not, is never taken. -/
def reduceEq (ch : TheoryChoice) (sol : Sol) (e : Affine) : Option Sol :=
  if e.coeffs.isEmpty then
    if e.const == 0 then some sol else none
  else
    let g : Int := (e.gcdCoeffs : Int)
    if Int.emod e.const g != 0 then none
    else
      let e1 := e.divExact g
      let m := e1.minAbs
      let cands := (e1.coeffs.filter (fun t => t.2.natAbs == m)).map (·.1)
      let x := cands.getD (ch.pivot cands % cands.length) 0
      let c := e1.coeff x
      if m == 1 then
        some (sol.assign x (Affine.scale (-c) (e1 - Affine.term x c)))
      else
        let t := sol.next
        let rhs : Affine := (e1.coeffs.filter (fun u => u.1 != x)).foldl
          (fun acc u => acc - Affine.term u.1 (Int.ediv u.2 c)) (Affine.var t)
        let sol' : Sol := { sol.assign x rhs with next := t + 1 }
        match below Affine.sumAbs (e1.substAtom x rhs) e with
        | some ⟨e', _⟩ => reduceEq ch sol' e'
        | none => none
termination_by e.sumAbs

/-- Solves equalities one at a time, in the order `ch` picks. -/
def solveAll (ch : TheoryChoice) (sol : Sol) (eqs : List Affine) : Option Sol :=
  if eqs.length = 0 then some sol
  else
    match takeAt eqs (ch.eqPick eqs % eqs.length) with
    | none => some sol
    | some (e, ⟨rest, h⟩) =>
      match reduceEq ch sol (sol.apply e) with
      | none => none
      | some sol' => solveAll ch sol' rest
termination_by eqs.length

/-- A number above every atom of the lists. -/
def freshAbove (as : List Atom) : Atom := as.foldl (fun m a => Nat.max m (a + 1)) 0

/-- The atoms of a list of expressions. -/
def atomsOfAll (es : List Affine) : List Atom := es.flatMap Affine.atoms

/-- The integer solutions of a list of equalities `e == 0`, over parameters
numbered above their atoms; none when they have none. -/
def solveEqs (ch : TheoryChoice) (eqs : List Affine) : Option Sol :=
  solveAll ch ⟨[], freshAbove (atomsOfAll eqs)⟩ eqs

/-! ## Reads of one version along one path -/

def Step.shapeEq : Step → Step → Bool
  | .sel a, .sel b => a == b
  | .sub _, .sub _ => true
  | _, _ => false

/-- Two reads of one version whose paths select the same labels at the same
positions and differ at most in their subscripts. -/
def sameShape (r s : Read) : Bool :=
  r.ver == s.ver && r.path.length == s.path.length &&
    (r.path.zip s.path).all (fun p => Step.shapeEq p.1 p.2)

/-- The differences of two reads' subscripts, position by position. -/
def subDiffs (r s : Read) : List Affine :=
  (r.path.zip s.path).filterMap (fun p => match p with
    | (.sub a, .sub b) => some (a - b)
    | _ => none)

/-- The pairs of distinct reads of one version and shape. -/
def readPairs : List Read → List (Read × Read)
  | [] => []
  | r :: rest =>
    ((rest.filter (fun s => sameShape r s && r.atom != s.atom)).map (fun s => (r, s))) ++
      readPairs rest

/-- Whether two reads' subscripts agree at every solution. -/
def agreeAll (sol : Sol) (p : Read × Read) : Bool :=
  (subDiffs p.1 p.2).all (fun d => sol.apply d == 0)

/-- Whether two reads are already one value at every solution. -/
def merged (sol : Sol) (p : Read × Read) : Bool :=
  sol.apply (Affine.var p.1.atom - Affine.var p.2.atom) == 0

-- spec DER-1 55ec96b00ee54fdb
/-- Makes each pair of reads whose subscripts agree at every solution one
value, an equality solved with the others, until no pair is left whose
subscripts agree and whose values are not one. -/
def congrReads (ch : TheoryChoice) (sol : Sol) (pairs : List (Read × Read)) : Option Sol :=
  match takeNthWhere (fun p => agreeAll sol p && !merged sol p) 0 pairs with
  | none => some sol
  | some (p, ⟨rest, h⟩) =>
    match reduceEq ch sol (sol.apply (Affine.var p.1.atom - Affine.var p.2.atom)) with
    | none => none
    | some sol' => congrReads ch sol' rest
termination_by pairs.length

/-- The atoms of a list of literals and reads. -/
def litAtoms (ls : List Lit) : List Atom := ls.flatMap Lit.atoms

def readAtoms (rs : List Read) : List Atom := rs.flatMap Read.atoms

/-- The integer solutions of the literals' equalities and of the reads made
one value; none when there is no integer solution. -/
def solve (ch : TheoryChoice) (reads : List Read) (ls : List Lit) : Option Sol :=
  let eqs := ls.filterMap (fun l => match l with
    | .eq e => some e
    | _ => none)
  let base := freshAbove (litAtoms ls ++ readAtoms reads)
  match solveAll ch ⟨[], base⟩ eqs with
  | none => none
  | some sol => congrReads ch sol (readPairs reads)

/-! ## Fourier-Motzkin elimination -/

-- spec DER-1 55ec96b00ee54fdb
/-- An inequality `e <= 0` tightened over the integers: its coefficients
divided by their greatest common divisor `g` and its bound rounded down,
`Σ (c/g)·x <= ⌊-const/g⌋`. -/
def tighten (e : Affine) : Affine :=
  if e.coeffs.isEmpty then e
  else
    let g : Int := (e.gcdCoeffs : Int)
    ⟨- Int.ediv (- e.const) g, e.coeffs.map (fun t => (t.1, Int.ediv t.2 g))⟩

/-- The rows `e <= 0` with `x` eliminated: each pair of a row with a positive
and a row with a negative coefficient of `x` combined by positive integer
multiples so that `x` cancels. What it derives is not tightened again. -/
def elimRows (x : Atom) (rows : List Affine) : List Affine :=
  let pos := rows.filter (fun r => decide (r.coeff x > 0))
  let negs := rows.filter (fun r => decide (r.coeff x < 0))
  let rest := rows.filter (fun r => r.coeff x == 0)
  dedup (rest ++ pos.foldl (fun acc p =>
    acc ++ negs.map (fun n => tighten (Affine.scale (-(n.coeff x)) p + Affine.scale (p.coeff x) n))) [])

-- spec DER-1 55ec96b00ee54fdb
/-- Whether the rows `e <= 0` have no rational solution: each atom of `vars`
eliminated in the order `ch` picks, until a row says `c <= 0` with `c > 0`
or no atom is left. -/
def fmElim (ch : TheoryChoice) (vars : List Atom) (rows : List Affine) : Bool :=
  if rows.any (fun r => r.coeffs.isEmpty && decide (r.const > 0)) then true
  else if vars.length = 0 then false
  else
    match takeAt vars (ch.elim vars % vars.length) with
    | none => false
    | some (x, ⟨rest, h⟩) => fmElim ch rest (elimRows x rows)
termination_by vars.length

/-- Whether the rows `e <= 0` have no rational solution. -/
def fm (ch : TheoryChoice) (rows : List Affine) : Bool :=
  fmElim ch (dedup (atomsOfAll rows)) rows

/-! ## The theory step -/

/-- Whether a domain atom and the atom with the same components, one by one
one value at every solution, and the other polarity are both literals. -/
def domClash (sol : Sol) (ls : List Lit) : Bool :=
  ls.any (fun l => match l with
    | .dom p c true => ls.any (fun l' => match l' with
      | .dom p' c' false =>
        p == p' && c.length == c'.length &&
          (c.zip c').all (fun ab => sol.apply (Affine.var ab.1) == sol.apply (Affine.var ab.2))
      | _ => false)
    | _ => false)

-- spec DER-1 55ec96b00ee54fdb
/-- DER-1 step 3: whether the literals are contradictory, given the reads
of the problem. They are when the equalities and the reads made one value
have no integer solution, the two sides of a disequality agree at every
solution, an excluded expression is fixed by every solution to a member of
its set, a domain atom occurs in both polarities, or the inequalities have
no rational solution once each is written over the parameters and
tightened. A combination is no literal of this step: its ways are cases of
step 4. -/
def theory (ch : TheoryChoice) (reads : List Read) (ls : List Lit) : Bool :=
  match solve ch reads ls with
  | none => true
  | some sol =>
    domClash sol ls ||
    ls.any (fun l => match l with
      | .ne e => sol.apply e == 0
      | .excl e s => (sol.apply e).isConst && s.contains (sol.apply e).const
      | _ => false) ||
    fm ch (ls.filterMap (fun l => match l with
      | .le e => some (tighten (sol.apply e))
      | _ => none))

/-- The theory step with the first of each choice. -/
def theoryCanon (reads : List Read) (ls : List Lit) : Bool := theory TheoryChoice.first reads ls

end Kernel.Der
