module

public import Std.Data.HashSet
public import Whitefoot.Problem

/-!
# The theory step of the one derivation (DER-1 step 3)

Whether a set of literals is contradictory: its equalities solved over the
integers and written one to one over free integer parameters, two reads of
one version along one path whose subscripts agree at every solution made one
value (and, by an unchanged atom [MSR-3], two reads below its two sides along
one rest of the path), and seven contradiction tests, the last by
Fourier-Motzkin elimination of the inequalities tightened over the integers
and made strict where their end values are excluded.

Every order the step could choose is a parameter (`TheoryChoice`): which
equality, or which pair of reads ready to be made one value, is solved next,
which atom an equality is solved for, and which atom is eliminated next.
DER-1 says no such choice changes the outcome; the model does not fix one,
and the statement `DerTheoryChoiceFree` says it.
-/

@[expose] public section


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

/-- `dedup` with the elements met kept in a hash set, for compiled code: the
list form compares each element with every one kept and copies the list to
extend it. -/
def dedupHashed {α : Type} [DecidableEq α] [Hashable α] (l : List α) : List α :=
  (l.foldl (fun (s : Std.HashSet α × Array α) x =>
    if s.1.contains x then s else (s.1.insert x, s.2.push x)) (∅, #[])).2.toList

theorem dedupHashed_eq {α : Type} [DecidableEq α] [Hashable α] (l : List α) : dedupHashed l = dedup l := by
  have step : ∀ (l : List α) (s : Std.HashSet α × Array α), (∀ y, s.1.contains y = s.2.toList.contains y) →
      (l.foldl (fun (s : Std.HashSet α × Array α) x =>
        if s.1.contains x then s else (s.1.insert x, s.2.push x)) s).2.toList =
      l.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) s.2.toList := by
    intro l
    induction l with
    | nil => intro s _; rfl
    | cons x l ih =>
      intro s same
      simp only [List.foldl_cons, same x]
      split
      · exact ih s same
      · have next := ih (s.1.insert x, s.2.push x) (fun y => by
          simp only [Std.HashSet.contains_insert, Array.toList_push, List.contains_append, same y]
          rw [Bool.or_comm, List.contains_cons, List.contains_nil, Bool.or_false, BEq.comm])
        simpa only [Array.toList_push] using next
  exact step l (∅, #[]) (fun y => by simp)

/-- Insertion of a number into a sorted list without repeats. -/
def insertSorted (n : Nat) : List Nat → List Nat
  | [] => [n]
  | m :: rest => if n < m then n :: m :: rest else if n == m then m :: rest else m :: insertSorted n rest

/-- The distinct elements of a list of naturals, sorted. -/
def distinctSorted (l : List Nat) : List Nat := l.foldl (fun acc n => insertSorted n acc) []

/-- `a`, with the proof that `f` puts it below `b`, or none. A recursion
that goes on only with such an `a` decreases `f`. -/
def below {α : Type} (f : α → Nat) (a b : α) : Option {x : α // f x < f b} :=
  if h : f a < f b then some ⟨a, h⟩ else none

/-! ## The choices of the theory step -/

/-- The orders the theory step may take: which equality is solved next,
among the equalities left and the equalities of the read pairs ready to be
made one value, each written over the parameters; which of the atoms an
equality may be solved for it is solved for; and which of the atoms left
Fourier-Motzkin eliminates next. Each gives an index, taken modulo the
length of the list it is given. -/
structure TheoryChoice where
  solveNext : List Affine → Nat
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

/-- The valuation `v` of the atoms `atoms` is one the solution gives: it is
what the solution writes them as, at some vector of the parameters. -/
def Sol.gives (s : Sol) (atoms : List Atom) (v : Atom → Int) : Prop :=
  ∃ t : Atom → Int, ∀ a ∈ atoms, v a = (s.apply (Affine.var a)).eval t

/-- The parameters the solution writes the atoms `as` over. -/
def Sol.params (s : Sol) (as : List Atom) : List Atom :=
  dedup (as.foldl (fun acc a => acc ++ (s.apply (Affine.var a)).atoms) [])

/-- The expression divided by `g`, which divides each of its numbers. -/
def Affine.divExact (p : Affine) (g : Int) : Affine :=
  ⟨Int.ediv p.const g, p.coeffs.map (fun t => (t.1, Int.ediv t.2 g))⟩

-- spec DER-1 083c747820effb84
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

/-- A number above every atom of the lists. -/
def freshAbove (as : List Atom) : Atom := as.foldl (fun m a => Nat.max m (a + 1)) 0

/-- The atoms of a list of expressions. -/
def atomsOfAll (es : List Affine) : List Atom := es.flatMap Affine.atoms

/-! ## Reads made one value -/

def Step.shapeEq : Step → Step → Bool
  | .sel a, .sel b => a == b
  | .sub _, .sub _ => true
  | _, _ => false

/-- Two paths that select the same labels at the same positions and differ
at most in their subscripts. -/
def stepsShape (p q : List Step) : Bool :=
  p.length == q.length && (p.zip q).all (fun x => Step.shapeEq x.1 x.2)

/-- The differences of two paths' subscripts, position by position. -/
def stepDiffs (p q : List Step) : List Affine :=
  (p.zip q).filterMap (fun x => match x with
    | (.sub a, .sub b) => some (a - b)
    | _ => none)

/-- Two reads of one version whose paths differ at most in their
subscripts. -/
def sameShape (r s : Read) : Bool := r.ver == s.ver && stepsShape r.path s.path

/-- The differences of two reads' subscripts, position by position. -/
def subDiffs (r s : Read) : List Affine := stepDiffs r.path s.path

/-- The pairs of distinct reads of one version and shape. -/
def readPairs : List Read → List (Read × Read)
  | [] => []
  | r :: rest =>
    ((rest.filter (fun s => sameShape r s && r.atom != s.atom)).map (fun s => (r, s))) ++
      readPairs rest

/-- Two reads that are one value wherever each difference of `diffs` is
zero. -/
structure Link where
  a : Atom
  b : Atom
  diffs : List Affine

/-- The equality a link makes. -/
def Link.eq (l : Link) : Affine := Affine.var l.a - Affine.var l.b

/-- Where a read lies below the read of `v` along `p`: the rest of its path,
and the differences of its subscripts from `p`'s. -/
def underRead (v : Nat) (p : List Step) (r : Read) : Option (List Step × List Affine) :=
  if r.ver == v && stepsShape (r.path.take p.length) p then
    some (r.path.drop p.length, stepDiffs (r.path.take p.length) p)
  else none

-- spec DER-1 83e95701dff776aa
/-- The links an unchanged atom makes [MSR-3]: the read of `v` along `p` and
the read of `v'` along `p'` are equal as whole values, so a read below the
one and a read below the other along the same rest of the path are one
value. -/
def sameLinks (ls : List Lit) (reads : List Read) : List Link :=
  ls.flatMap (fun l => match l with
    | .same v p v' p' true => reads.flatMap (fun r => match underRead v p r with
      | none => []
      | some (q, d) => reads.filterMap (fun s => match underRead v' p' s with
        | some (q', d') =>
          if r.atom != s.atom && stepsShape q q' then some (Link.mk r.atom s.atom (d ++ d' ++ stepDiffs q q'))
          else none
        | none => none))
    | _ => [])

/-- The links of the problem: two reads of one version along one path, and
reads below the two sides of an unchanged atom. -/
def links (ls : List Lit) (reads : List Read) : List Link :=
  (readPairs reads).map (fun pr => Link.mk pr.1.atom pr.2.atom (subDiffs pr.1 pr.2)) ++ sameLinks ls reads

/-- A link whose differences are zero at every solution and whose reads are
not one value yet. -/
def Link.ready (sol : Sol) (l : Link) : Bool :=
  l.diffs.all (fun d => sol.apply d == 0) && !(sol.apply l.eq == 0)

-- spec DER-1 083c747820effb84
/-- Solves the equalities and makes the reads of each ready link one value,
an equality solved with the others, one at a time in the order `ch` picks
among the equalities left and the links ready, until none is left; none when
the equalities have no integer solution. A link that is not ready stays, as
solving more may make it ready. -/
def solveWork (ch : TheoryChoice) (sol : Sol) (eqs : List Affine) (ls : List Link) : Option Sol :=
  let cands := eqs ++ (ls.filter (Link.ready sol)).map Link.eq
  if cands.length = 0 then some sol
  else
    let i := ch.solveNext (cands.map sol.apply) % cands.length
    if i < eqs.length then
      match takeAt eqs i with
      | none => some sol
      | some (e, ⟨rest, _h⟩) =>
        match reduceEq ch sol (sol.apply e) with
        | none => none
        | some sol' => solveWork ch sol' rest ls
    else
      match takeNthWhere (Link.ready sol) (i - eqs.length) ls with
      | none => some sol
      | some (l, ⟨rest, _h⟩) =>
        match reduceEq ch sol (sol.apply l.eq) with
        | none => none
        | some sol' => solveWork ch sol' eqs rest
termination_by eqs.length + ls.length

/-- The integer solutions of a list of equalities `e == 0`, over parameters
numbered above their atoms; none when they have none. -/
def solveEqs (ch : TheoryChoice) (eqs : List Affine) : Option Sol :=
  solveWork ch ⟨[], freshAbove (atomsOfAll eqs)⟩ eqs []

/-- The atoms of a list of literals and reads. -/
def litAtoms (ls : List Lit) : List Atom := ls.flatMap Lit.atoms

def readAtoms (rs : List Read) : List Atom := rs.flatMap Read.atoms

/-- The integer solutions of the literals' equalities, with the reads of
each link made one value; none when there is no integer solution. -/
def solve (ch : TheoryChoice) (reads : List Read) (ls : List Lit) : Option Sol :=
  let eqs := ls.filterMap (fun l => match l with
    | .eq e => some e
    | _ => none)
  solveWork ch ⟨[], freshAbove (litAtoms ls ++ readAtoms reads)⟩ eqs (links ls reads)

/-! ## Fourier-Motzkin elimination -/

-- spec DER-1 083c747820effb84
/-- An inequality `e <= 0` tightened over the integers: its coefficients
divided by their greatest common divisor `g` and its bound rounded down,
`Σ (c/g)·x <= ⌊-const/g⌋`. -/
def tighten (e : Affine) : Affine :=
  if e.coeffs.isEmpty then e
  else
    let g : Int := (e.gcdCoeffs : Int)
    ⟨- Int.ediv (- e.const) g, e.coeffs.map (fun t => (t.1, Int.ediv t.2 g))⟩

/-- The expression with `k` added to its constant. -/
def Affine.up (p : Affine) (k : Int) : Affine := ⟨p.const + k, p.coeffs⟩

/-- Whether `q` is a nonzero multiple of `r`, which names an atom. Where the
coefficients of `r` have no common divisor, as those of a tightened bound
have none, this is so exactly where the greatest common divisor of the
coefficients of `q` divides its constant and `q` divided by it is `r` or
`-r`. -/
def Affine.multipleOf (r q : Affine) : Bool :=
  match r.coeffs with
  | [] => false
  | (x, c) :: _ =>
    let m := Int.ediv (q.coeff x) c
    m != 0 && q == Affine.scale m r

/-- The expressions the literals say are not zero, written over the
parameters: a disequality's, and an excluded expression less each member of
its set. -/
def apartFrom (sol : Sol) (ls : List Lit) : List Affine :=
  ls.flatMap (fun l => match l with
    | .ne e => [sol.apply e]
    | .excl e s => s.map (fun m => sol.apply e - Affine.ofConst m)
    | _ => [])

-- spec DER-1 083c747820effb84
/-- A tightened bound `r <= 0` made strict, as `r + 1 <= 0`, for as long as
one of `ns`, none of which is zero, is a multiple of `r`. One that made it
strict once is no multiple of a later bound, so each is taken at most
once. -/
def strictEnd (ns : List Affine) (r : Affine) : Affine :=
  match takeNthWhere (Affine.multipleOf r) 0 ns with
  | none => r
  | some (_, ⟨rest, _h⟩) => strictEnd rest (r.up 1)
termination_by ns.length

-- spec DER-1 083c747820effb84
/-- The row of a bound `e <= 0`: written over the parameters, tightened, and
made strict where the value it ends at is excluded. -/
def strictRow (sol : Sol) (ls : List Lit) (e : Affine) : Affine :=
  strictEnd (apartFrom sol ls) (tighten (sol.apply e))

/-- The rows `e <= 0` with `x` eliminated: each pair of a row with a positive
and a row with a negative coefficient of `x` combined by positive integer
multiples so that `x` cancels. What it derives is neither tightened nor made strict
again. -/
def elimRows (x : Atom) (rows : List Affine) : List Affine :=
  let pos := rows.filter (fun r => decide (r.coeff x > 0))
  let negs := rows.filter (fun r => decide (r.coeff x < 0))
  let rest := rows.filter (fun r => r.coeff x == 0)
  dedup (rest ++ pos.foldl (fun acc p =>
    acc ++ negs.map (fun n => Affine.scale (-(n.coeff x)) p + Affine.scale (p.coeff x) n)) [])

deriving instance Hashable for Affine

/-- `elimRows` for compiled code: the pairs appended once and the repeats
found by hash. -/
def elimRowsHashed (x : Atom) (rows : List Affine) : List Affine :=
  let pos := rows.filter (fun r => decide (r.coeff x > 0))
  let negs := rows.filter (fun r => decide (r.coeff x < 0))
  let rest := rows.filter (fun r => r.coeff x == 0)
  dedupHashed (rest ++ pos.flatMap (fun p =>
    negs.map (fun n => Affine.scale (-(n.coeff x)) p + Affine.scale (p.coeff x) n)))

@[csimp] theorem elimRows_eq_hashed : @elimRows = @elimRowsHashed := by
  funext x rows
  simp only [elimRows, elimRowsHashed, dedupHashed_eq, List.flatMap_eq_foldl]

-- spec DER-1 083c747820effb84
/-- Whether the rows `e <= 0` have no rational solution: each atom of `vars`
eliminated in the order `ch` picks, until a row says `c <= 0` with `c > 0`
or no atom is left. -/
def fmElim (ch : TheoryChoice) (vars : List Atom) (rows : List Affine) : Bool :=
  if rows.any (fun r => r.coeffs.isEmpty && decide (r.const > 0)) then true
  else if vars.length = 0 then false
  else
    match takeAt vars (ch.elim vars % vars.length) with
    | none => false
    | some (x, ⟨rest, _h⟩) => fmElim ch rest (elimRows x rows)
termination_by vars.length

/-- Whether the rows `e <= 0` have no rational solution. -/
def fm (ch : TheoryChoice) (rows : List Affine) : Bool :=
  fmElim ch (dedup (atomsOfAll rows)) rows

/-! ## The theory step -/

/-- Whether a domain atom and the atom with the same components, one by one
equal at every solution, and the other polarity are both literals. -/
def domClash (sol : Sol) (ls : List Lit) : Bool :=
  ls.any (fun l => match l with
    | .dom p c true => ls.any (fun l' => match l' with
      | .dom p' c' false =>
        p == p' && c.length == c'.length && (c.zip c').all (fun ab => sol.apply (ab.1 - ab.2) == 0)
      | _ => false)
    | _ => false)

/-- Whether two lists hold the same numbers. -/
def sameSet (s s' : List Int) : Bool :=
  s.all (fun m => s'.contains m) && s'.all (fun m => s.contains m)

-- spec DER-1 083c747820effb84
/-- Whether an exclusion and the negation of an exclusion with the same set,
whose expressions agree at every solution, are both literals. -/
def exclClash (sol : Sol) (ls : List Lit) : Bool :=
  ls.any (fun l => match l with
    | .excl e s => ls.any (fun l' => match l' with
      | .inSet e' s' => sameSet s s' && sol.apply (e - e') == 0
      | _ => false)
    | _ => false)

/-- Whether the read of `v` along `p` and the read of `w` along `q` are one
read at every solution. -/
def sameRead (sol : Sol) (v : Nat) (p : List Step) (w : Nat) (q : List Step) : Bool :=
  v == w && stepsShape p q && (stepDiffs p q).all (fun d => sol.apply d == 0)

-- spec DER-1 83e95701dff776aa
/-- Whether an unchanged atom is negated where its two reads are one read,
or where the atom over the same two reads, in either order, is a literal. -/
def sameClash (sol : Sol) (ls : List Lit) : Bool :=
  ls.any (fun l => match l with
    | .same v p v' p' false =>
      sameRead sol v p v' p' || ls.any (fun l' => match l' with
        | .same w q w' q' true =>
          (sameRead sol v p w q && sameRead sol v' p' w' q') ||
            (sameRead sol v p w' q' && sameRead sol v' p' w q)
        | _ => false)
    | _ => false)

-- spec DER-1 083c747820effb84
/-- DER-1 step 3: whether the literals are contradictory, given the reads
of the problem. They are when the equalities and the reads made one value
have no integer solution, the two sides of a disequality agree at every
solution, an excluded expression is fixed by every solution to a member of
its set, the expression of an exclusion's negation to a number outside it, an
exclusion and the negation of one with the same set are over one expression, a
domain atom occurs in both polarities, an unchanged atom is negated over two
reads it holds of, or the inequalities have no rational solution once each is
written over the parameters, tightened, and made strict where its end value
is excluded. A truth row is no literal of this step: step 2 names it. -/
def theory (ch : TheoryChoice) (reads : List Read) (ls : List Lit) : Bool :=
  match solve ch reads ls with
  | none => true
  | some sol =>
    exclClash sol ls || domClash sol ls || sameClash sol ls ||
    ls.any (fun l => match l with
      | .ne e => sol.apply e == 0
      | .excl e s => (sol.apply e).isConst && s.contains (sol.apply e).const
      | .inSet e s => (sol.apply e).isConst && !s.contains (sol.apply e).const
      | _ => false) ||
    fm ch (ls.filterMap (fun l => match l with
      | .le e => some (strictRow sol ls e)
      | _ => none))

/-- The theory step with the first of each choice. -/
def theoryCanon (reads : List Read) (ls : List Lit) : Bool := theory TheoryChoice.first reads ls

end Kernel.Der
