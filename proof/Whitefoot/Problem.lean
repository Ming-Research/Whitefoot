module

/-!
# The problem of the one derivation (DER-1)

Part L9 of the model: the problem an obligation gives the one derivation,
the literals it is written in, and what it means for values to make it true.
The relation language is part L7, the state part L8 and the operation table
part L5; this file defines only the layer the derivation reads, relations
already written as integer comparisons over atoms, and imports none of them:
turning L7's relations into these literals needs L8's state and L5's table
(`research/investigations/spec-redesign/LEAN-L9.md`, "What the other parts
hand to this one"). A problem here is data: its facts with their
conditions, the ranges of its values' types, its range facts, the reads it
names, the definitions of the versions those reads are of (STATE-3), its
joins (STATE-4), and its goal.

The types live in the namespace `Kernel.Der`, apart from the names other
parts give their own relation and state types.
-/

@[expose] public section


namespace Kernel.Der

/-- A symbolic value of the problem: a value of the state, a read, a bound
variable's fresh value, or a parameter the theory introduces. -/
abbrev Atom := Nat

/-- An affine integer expression `const + Σ c·a`, its terms sorted by atom
and none with a zero coefficient, so that two expressions are equal exactly
when they denote one function of the atoms. -/
structure Affine where
  const : Int
  coeffs : List (Atom × Int)
  deriving DecidableEq

namespace Affine

/-- Adds `c·a` to a sorted list of terms, keeping it sorted and without a
zero coefficient. -/
def addTerm : List (Atom × Int) → Atom → Int → List (Atom × Int)
  | [], a, c => if c == 0 then [] else [(a, c)]
  | (b, d) :: rest, a, c =>
    if a < b then (if c == 0 then (b, d) :: rest else (a, c) :: (b, d) :: rest)
    else if a == b then (if d + c == 0 then rest else (b, d + c) :: rest)
    else (b, d) :: addTerm rest a c

def ofConst (c : Int) : Affine := ⟨c, []⟩

def var (a : Atom) : Affine := ⟨0, [(a, 1)]⟩

/-- `c·a`. -/
def term (a : Atom) (c : Int) : Affine := ⟨0, addTerm [] a c⟩

def add (p q : Affine) : Affine :=
  ⟨p.const + q.const, q.coeffs.foldl (fun acc t => addTerm acc t.1 t.2) p.coeffs⟩

def scale (k : Int) (p : Affine) : Affine :=
  if k == 0 then ofConst 0 else ⟨k * p.const, p.coeffs.map (fun t => (t.1, k * t.2))⟩

def sub (p q : Affine) : Affine := add p (scale (-1) q)

instance : Add Affine := ⟨add⟩
instance : Sub Affine := ⟨sub⟩
instance (n : Nat) : OfNat Affine n := ⟨ofConst n⟩

/-- The coefficient of `a`, zero where `a` does not occur. -/
def coeff (p : Affine) (a : Atom) : Int :=
  match p.coeffs.find? (fun t => t.1 == a) with
  | some t => t.2
  | none => 0

def atoms (p : Affine) : List Atom := p.coeffs.map (·.1)

def isConst (p : Affine) : Bool := p.coeffs.isEmpty

/-- The value of the expression where each atom has the value `v` gives. -/
def eval (v : Atom → Int) (p : Affine) : Int :=
  p.coeffs.foldl (fun s t => s + t.2 * v t.1) p.const

/-- The expression with each atom `a` replaced by `f a`. -/
def bind (f : Atom → Affine) (p : Affine) : Affine :=
  p.coeffs.foldl (fun acc t => add acc (scale t.2 (f t.1))) (ofConst p.const)

/-- The expression with the atom `x` replaced by `r`. -/
def substAtom (p : Affine) (x : Atom) (r : Affine) : Affine :=
  p.bind (fun a => if a == x then r else var a)

/-- The sum of the absolute values of the coefficients. -/
def sumAbs (p : Affine) : Nat := p.coeffs.foldl (fun s t => s + t.2.natAbs) 0

/-- The greatest common divisor of the coefficients, zero for a constant. -/
def gcdCoeffs (p : Affine) : Nat := p.coeffs.foldl (fun g t => Nat.gcd g t.2.natAbs) 0

/-- The least absolute value of a coefficient, zero for a constant. -/
def minAbs (p : Affine) : Nat :=
  match p.coeffs with
  | [] => 0
  | t :: rest => rest.foldl (fun m u => Nat.min m u.2.natAbs) t.2.natAbs

/-- The value at `x / d` scaled by `d`: `Σ c·x + const·d`. A rational point
with common denominator `d > 0` makes `p <= 0` true exactly when this is at
most zero. -/
def evalScaled (x : Atom → Int) (d : Int) (p : Affine) : Int :=
  p.coeffs.foldl (fun s t => s + t.2 * x t.1) (p.const * d)

/-- The form the structure's doc comment describes: terms sorted strictly by
atom, none with a zero coefficient. `ofConst`, `var`, `bind` and
`substAtom` give it, `add` and `sub` give it when their left operand has it,
and `scale` keeps it (`DerivationProof/Affine.lean`); the theory step hands
Fourier-Motzkin elimination only such rows. -/
def Normal (p : Affine) : Prop :=
  p.coeffs.Pairwise (fun a b => a.1 < b.1) ∧ ∀ t ∈ p.coeffs, t.2 ≠ 0

instance (p : Affine) : Decidable p.Normal := by
  unfold Normal
  exact inferInstance

end Affine

/-- A step of a read's path: a field, payload or measure selection, by the
label it selects, or a subscript by an affine value. -/
inductive Step where
  | sel (label : Nat)
  | sub (e : Affine)
  deriving DecidableEq

/-- The step with its subscript mapped by `f`. -/
def Step.mapSub (f : Affine → Affine) : Step → Step
  | .sel l => .sel l
  | .sub e => .sub (f e)

/-- The atoms of a path. -/
def pathAtoms (path : List Step) : List Atom :=
  path.foldl (fun acc s => match s with
    | .sub e => acc ++ e.atoms
    | .sel _ => acc) []

/-- A read: the read of the version `ver` along `path`, whose value is the
atom `atom` [STATE-3]. -/
structure Read where
  atom : Atom
  ver : Nat
  path : List Step
  deriving DecidableEq

/-- A literal. `le e` is `e <= 0`, `eq e` is `e == 0` and `ne e` is `e != 0`;
`excl e s` is an exclusion, `e` equal to no member of the sorted set `s`, and
`inSet e s` its negation, `e` equal to one of them; `dom pred comps pos` is a
domain atom [REL-1] with its predicate, its components' values and its
polarity; `same v p v' p' pos` is an unchanged atom [MSR-3], the read of `v`
along `p` and the read of `v'` along `p'` equal as whole values; and the four
truth rows combine literals. -/
inductive Lit where
  | le (e : Affine)
  | eq (e : Affine)
  | ne (e : Affine)
  | excl (e : Affine) (set : List Int)
  | inSet (e : Affine) (set : List Int)
  | dom (pred : Nat) (comps : List Affine) (pos : Bool)
  | same (ver : Nat) (path : List Step) (ver' : Nat) (path' : List Step) (pos : Bool)
  | band (a b : Lit)
  | bor (a b : Lit)
  | bxor (a b : Lit)
  | bnot (a : Lit)
  deriving DecidableEq

namespace Lit

/-- `0 <= 0`, which always holds. -/
def top : Lit := .le 0

/-- `1 <= 0`, which never holds. -/
def bot : Lit := .le 1

/-- The negation of a literal, pushed to its atoms over the integers: the
negation of `e <= 0` is `1 - e <= 0`. It is its own inverse. -/
def neg : Lit → Lit
  | .le e => .le (1 - e)
  | .eq e => .ne e
  | .ne e => .eq e
  | .excl e s => .inSet e s
  | .inSet e s => .excl e s
  | .dom p c b => .dom p c (!b)
  | .same v p v' p' b => .same v p v' p' (!b)
  | .band a b => .bor (neg a) (neg b)
  | .bor a b => .band (neg a) (neg b)
  | .bxor a b => .bxor (neg a) b
  | .bnot a => a

/-- Whether the literal is a combination: a truth row, or the membership
that negates an exclusion, which [REL-1] writes as a combination of
equalities. -/
def isComb : Lit → Bool
  | .band .. | .bor .. | .bxor .. | .bnot .. | .inSet .. => true
  | _ => false

/-- A combination's ways to hold, each the literals one way adds; a literal
that is no combination holds in the one way of itself. -/
def ways : Lit → List (List Lit)
  | .band a b => [[a, b]]
  | .bor a b => [[a], [b]]
  | .bxor a b => [[a, neg b], [neg a, b]]
  | .bnot a => [[neg a]]
  | .inSet e s => s.map (fun c => [.eq (e - Affine.ofConst c)])
  | l => [[l]]

/-- Every literal a way of this literal, or of a way's literals in turn, can
add, at the polarity `pol`. -/
def clos (pol : Bool) : Lit → List Lit
  | .band a b => (if pol then .band a b else .bor (neg a) (neg b)) :: (clos pol a ++ clos pol b)
  | .bor a b => (if pol then .bor a b else .band (neg a) (neg b)) :: (clos pol a ++ clos pol b)
  | .bxor a b =>
    (if pol then .bxor a b else .bxor (neg a) b) ::
      (clos true a ++ clos false a ++ clos true b ++ clos false b)
  | .bnot a => (if pol then .bnot a else a) :: clos (!pol) a
  | .excl e s =>
    if pol then [.excl e s] else .inSet e s :: s.map (fun c => .eq (e - Affine.ofConst c))
  | .inSet e s =>
    if pol then .inSet e s :: s.map (fun c => .eq (e - Affine.ofConst c)) else [.excl e s]
  | l => [if pol then l else neg l]

/-- The atoms a literal names. -/
def atoms : Lit → List Atom
  | .le e | .eq e | .ne e | .excl e _ | .inSet e _ => e.atoms
  | .dom _ c _ => c.flatMap Affine.atoms
  | .same _ p _ p' _ => pathAtoms p ++ pathAtoms p'
  | .band a b | .bor a b | .bxor a b => atoms a ++ atoms b
  | .bnot a => atoms a

/-- The literal with each expression, component and subscript mapped by
`f`. -/
def map (f : Affine → Affine) : Lit → Lit
  | .le e => .le (f e)
  | .eq e => .eq (f e)
  | .ne e => .ne (f e)
  | .excl e s => .excl (f e) s
  | .inSet e s => .inSet (f e) s
  | .dom p c b => .dom p (c.map f) b
  | .same v p v' p' b => .same v (p.map (Step.mapSub f)) v' (p'.map (Step.mapSub f)) b
  | .band a b => .band (map f a) (map f b)
  | .bor a b => .bor (map f a) (map f b)
  | .bxor a b => .bxor (map f a) (map f b)
  | .bnot a => .bnot (map f a)

end Lit

/-- The conjunction of a list of literals: `true` when empty. -/
def bandAll : List Lit → Lit
  | [] => Lit.top
  | [l] => l
  | l :: rest => .band l (bandAll rest)

/-- The disjunction of a list of literals: `false` when empty. -/
def borAll : List Lit → Lit
  | [] => Lit.bot
  | [l] => l
  | l :: rest => .bor l (borAll rest)

/-- The six comparisons of a relation. -/
inductive Cmp where
  | lt | le | gt | ge | eq | ne

-- spec DER-1 507ca9ce0085d0d5
/-- A comparison written over the integers as DER-1 writes it: a bound
`e <= 0`, an equality `e == 0` or a disequality `e != 0`. -/
def ofCmp : Cmp → Affine → Affine → Lit
  | .lt, a, b => .le (a - b + 1)
  | .le, a, b => .le (a - b)
  | .gt, a, b => .le (b - a + 1)
  | .ge, a, b => .le (b - a)
  | .eq, a, b => .eq (a - b)
  | .ne, a, b => .ne (a - b)

-- spec DER-1 083c747820effb84
/-- A variant atom: the tag of a value, an integer read whose range is a type
fact [STATE-2], compared with the variant's number `k`; `e is not V` where
`pos` is false. -/
def variantLit (tag : Atom) (k : Nat) (pos : Bool) : Lit :=
  if pos then .eq (Affine.var tag - Affine.ofConst k) else .ne (Affine.var tag - Affine.ofConst k)

/-- That the truth value of tag `a` holds `True`, whose number is 0, or
`False`, whose number is 1. -/
def truthLit (a : Atom) (b : Bool) : Lit :=
  .eq (Affine.var a - Affine.ofConst (if b then 0 else 1))

/-- A value equality: the conjunction of its parts' comparisons, which
[REL-1] gives (the normalization from part L7's `Rel.cmp` forms them); its
negation is `Lit.neg` of it. -/
def valueEq (parts : List Lit) : Lit := bandAll parts

/-- What an equality compares of a type, a list of parts: an integer, a
struct's field by its label, a variant's payload under the tag that the label
`tag` reads and the variant's number `k`, or an array by its length, `none`
where the instance does not fix it. An enum is its tag, an integer, and then
each variant's payload. -/
inductive EqShape where
  | empty
  | int
  | field (label : Nat) (part rest : EqShape)
  | payload (tag k : Nat) (part rest : EqShape)
  | array (length : Option Nat) (element : EqShape)

namespace EqShape

/-- The most parts of an array that an equality lists. -/
def arrayPartsMost : Nat := 512

-- spec REL-1 fbcce7530691a0bc
/-- How many parts a type has, its integer parts and variant tags, those of
every variant's payload included; `none` where the instance does not fix the
number. An array whose elements have no parts has none, whatever its length. -/
def count : EqShape → Option Nat
  | .empty => some 0
  | .int => some 1
  | .field _ part rest | .payload _ _ part rest =>
    match part.count, rest.count with
    | some m, some n => some (m + n)
    | _, _ => none
  | .array length element =>
    match element.count with
    | some 0 => some 0
    | some n => length.map (n * ·)
    | none => none

/-- Whether an array is one part, compared whole. -/
def whole (length : Option Nat) (element : EqShape) : Bool :=
  match (EqShape.array length element).count with
  | some n => arrayPartsMost < n
  | none => true

/-- How many parts an equality compares, an array compared whole being one. -/
def listed : EqShape → Nat
  | .empty => 0
  | .int => 1
  | .field _ part rest | .payload _ _ part rest => part.listed + rest.listed
  | .array length element =>
    if whole length element then 1 else (length.getD 0) * element.listed

-- spec DER-2 4f141ed97f649734
/-- Whether an equality of two values of the type puts each problem that names
it over the atoms' ceiling, whichever values its parts hold. -/
def overCeiling (s : EqShape) : Bool := 4096 < s.listed

-- spec REL-1 fbcce7530691a0bc
/-- The equality of two arrays compared whole, one domain atom of the
predicate `pred` over the two values in one order: it holds where they are one
value, and the theory step gives nothing else of it. -/
def wholeLit (pred : Nat) (a b : Atom) : Lit :=
  if a == b then Lit.top
  else if a < b then .dom pred [Affine.var a, Affine.var b] true
  else .dom pred [Affine.var b, Affine.var a] true

/-- The comparisons of the parts of two values, `l` and `r` giving the atom of
each value's read along a path; `valueEq` of them is the equality. A part
through a payload is compared where the left value holds its variant, the tags
being compared beside it. -/
def parts (pred : Nat) (l r : List Step → Atom) : EqShape → List Step → List Lit
  | .empty, _ => []
  | .int, p => [.eq (Affine.var (l p) - Affine.var (r p))]
  | .field label part rest, p => part.parts pred l r (p ++ [.sel label]) ++ rest.parts pred l r p
  | .payload tag k part rest, p =>
    (part.parts pred l r p).map (fun q => .bor (variantLit (l (p ++ [.sel tag])) k false) q) ++
      rest.parts pred l r p
  | .array length element, p =>
    if whole length element then [wholeLit pred (l p) (r p)]
    else (List.range (length.getD 0)).flatMap fun i =>
      element.parts pred l r (p ++ [.sub (Affine.ofConst (i : Int))])

/-- The paths at which `parts` compares the two values. The tag that guards a
payload is among them, since an enum lists it before its payloads. -/
def paths : EqShape → List Step → List (List Step)
  | .empty, _ => []
  | .int, p => [p]
  | .field label part rest, p => part.paths (p ++ [.sel label]) ++ rest.paths p
  | .payload _ _ part rest, p => part.paths p ++ rest.paths p
  | .array length element, p =>
    if whole length element then [p]
    else (List.range (length.getD 0)).flatMap fun i => element.paths (p ++ [.sub (Affine.ofConst (i : Int))])

end EqShape

/-- What a write puts at its place [STATE-3]: an integer value, an aggregate
value that is the read of another version along a path, or a value of its
own (a call's write, or a consumption, which leaves no value). -/
inductive WVal where
  | atom (a : Atom)
  | read (ver : Nat) (path : List Step)
  | own
  deriving DecidableEq

/-- What a path selects, its subscripts' values left out: a label for each
label's step, and none for each subscript's. -/
abbrev Shape := List (Option Nat)

/-- Whether a path selects some path `p` from one of its steps on. -/
def startsWithin (p : Shape) : Shape → Bool
  | [] => p.isPrefixOf []
  | s :: q => p.isPrefixOf (s :: q) || startsWithin p q

/-- That a path's step at the position `position`, counted from the root, is a
subscript in `lo..hi`, or from `lo` up. -/
structure SubscriptRange where
  position : Nat
  lo : Affine
  hi : Option Affine := none
  deriving DecidableEq

/-- What a path's subscript at the position satisfies where it lies in the
range; nothing where the path has no subscript there. -/
def SubscriptRange.lits (b : SubscriptRange) (path : List Step) : List Lit :=
  match path[b.position]? with
  | some (.sub e) => .le (b.lo - e) :: (b.hi.map fun h => Lit.le (e - h + 1)).toList
  | _ => []

/-- Places below a version's root that may change: those at or below `path`
from the root, or, with `above`, from any value at or below that path. A
subscript stands for any offset, so a place is a shape [STATE-5], but one that
`ranges` bounds, as a write through a range reference changes the elements of
its range alone [STATE-3]. -/
structure ChangedShape where
  above : Option Shape := none
  path : Shape
  ranges : List SubscriptRange := []
  deriving DecidableEq

/-- Whether a path of the shape `q` leads to or below such a place. -/
def ChangedShape.covers (c : ChangedShape) (q : Shape) : Bool :=
  match c.above with
  | none => c.path.isPrefixOf q
  | some r => r.isPrefixOf q && startsWithin c.path (q.drop r.length)

/-- What a path that leads to or below such a place satisfies: its subscripts
lie in the place's ranges. -/
def ChangedShape.reach (c : ChangedShape) (path : List Step) : List Lit := c.ranges.flatMap (·.lits path)

/-- One value a step puts at each of its changed places: along a path that
leads to or below one, the content of `ver` along `path` and what follows the
path's first `depth` steps. -/
structure PutValue where
  ver : Nat
  path : List Step
  depth : Nat
  deriving DecidableEq

/-- How a version is defined [STATE-3, STATE-4, STATE-5]: written from `old`
at `place`; joined by the join `join` from the version each of its cases
passes (`none` for a case that bypasses it); or kept from `old` but at the
places `changed`, as a loop header's version is and one a write or a call
through a range leaves. Of those places it says nothing, or, with `put`, that
each holds what it held or the value put. -/
inductive VerDef where
  | write (old : Nat) (place : List Step) (val : WVal)
  | joined (join : Nat) (vers : List (Option Nat))
  | kept (old : Nat) (changed : List ChangedShape) (put : Option PutValue := none)

/-- A join [STATE-4]. Its selector `sel` equals the number of the case the
execution took: case `i` holds the conditions `cases[i]`, a taken input's or a
bypass's. `values` gives each joined value with the value each case passes
(`none` for a bypass), and `names` the values its inputs' facts name. A fact's
condition over the branches taken is a list of selector equalities. A
selector is no value: a well-formed problem names it only in conditions. -/
structure Join where
  id : Nat
  sel : Atom
  cases : List (List Lit)
  values : List (Atom × List (Option Affine)) := []
  names : List Atom := []

/-- A bound variable of a range fact, by its placeholder atom, with its
half-open range `lo..hi`, or `lo..` for a family's `j >= 0`. -/
structure BVar where
  atom : Atom
  lo : Affine
  hi : Option Affine

/-- A range fact, an invariant carried to a part, a result fact's family or
`when G:` clause [DER-1 step 1], or a range clause owed as the goal. Its
bound variables and its reads are placeholder atoms: `reads` gives each read
of the fact with a path over the bound variables. Each conclusion comes with
the definedness of the reads it depends on [REL-4], a payload read's
including that its value holds the payload's variant. A read's subscripts
may name the bound variables and the fact's earlier reads, as in
`inv[perm[k]]`. A family names the value it is a fact about in `family` and
has one bound variable. `cond` is what the joins the fact is under must have
taken, a list of selector equalities that name no placeholder; an owed clause
has none. -/
structure Schema where
  vars : List BVar
  guards : List Lit := []
  concls : List (Lit × List Lit)
  reads : List Read := []
  family : Option Atom := none
  cond : List Lit := []

-- spec DER-1 83e95701dff776aa
/-- A truth value that is the result of a comparison row, a domain query row
or a truth row [OP-17], by its tag, with the relation the value states
[STATE-2]. -/
structure TruthDef where
  tag : Atom
  stated : Lit

/-- An obligation: a relation, or a range clause. -/
inductive Goal where
  | rel (l : Lit)
  | clause (s : Schema)

/-- A problem of the one derivation, before steps 1 and 2: the facts of the
state at the obligation's point, each with its condition, a list of selector
equalities over the branches taken; the bounds its joins record (STATE-4,
computed there over their forms alone, each a form `F <= c`, so a bound
holds no combination, disequality or exclusion to split); the range of each
value's type; its range facts; the reads it names; the definitions of the
versions they are of; its computed truth values; its joins; the obligation;
the first atom it does not use; for each domain predicate by its number,
the truth value its row gives at integers [OP-17], where that is known; and the
versions that are no content of a root but an operation table row. What a row
gives is written as the read of that version along its operands' values, so its
results at operands written alike are one value [STATE-3]. It is no read: it
selects no instance, and step 4 tries no case of two rows' operands. -/
structure Problem where
  facts : List (List Lit × Lit)
  -- spec DER-2 930eac6552869c6c
  bounds : List Lit := []
  ranges : List (Atom × Int × Int) := []
  schemas : List Schema := []
  reads : List Read := []
  vers : List (Nat × VerDef) := []
  truths : List TruthDef := []
  joins : List Join := []
  goal : Goal
  next : Atom
  domains : List (List Int → Option Bool) := []
  rows : List Nat := []

/-- The reads among `reads`, the results of rows left out. -/
def Problem.storage (p : Problem) (reads : List Read) : List Read :=
  reads.filter fun r => !p.rows.contains r.ver

/-! ## What a problem means -/

/-- A step of a concrete path. -/
inductive PathVal where
  | sel (label : Nat)
  | sub (i : Int)
  deriving DecidableEq

/-- Values for a problem's atoms: each atom's integer value, each domain
predicate's truth at its components' values, and the content each version
holds along each concrete path. -/
structure Interp where
  val : Atom → Int
  dom : Nat → List Int → Bool
  mem : Nat → List PathVal → Int

def Step.val (v : Atom → Int) : Step → PathVal
  | .sel l => .sel l
  | .sub e => .sub (e.eval v)

def Step.shape : Step → Option Nat
  | .sel l => some l
  | .sub _ => none

def PathVal.shape : PathVal → Option Nat
  | .sel l => some l
  | .sub _ => none

/-- Whether a concrete path's subscript at the position lies in the range,
true where the path has no subscript there. -/
def SubscriptRange.within (v : Atom → Int) (b : SubscriptRange) (q : List PathVal) : Bool :=
  match q[b.position]? with
  | some (.sub i) => decide (b.lo.eval v ≤ i) && b.hi.all fun h => decide (i < h.eval v)
  | _ => true

/-- Whether a concrete path leads to or below such a place. -/
def ChangedShape.touches (v : Atom → Int) (c : ChangedShape) (q : List PathVal) : Bool :=
  c.covers (q.map PathVal.shape) && c.ranges.all (·.within v q)

/-- The truth of a literal. -/
def Lit.holds (I : Interp) : Lit → Prop
  | .le e => e.eval I.val ≤ 0
  | .eq e => e.eval I.val = 0
  | .ne e => e.eval I.val ≠ 0
  | .excl e s => e.eval I.val ∉ s
  | .inSet e s => e.eval I.val ∈ s
  | .dom p c b => I.dom p (c.map (Affine.eval I.val)) = b
  | .same v p v' p' b =>
    ((∀ q, I.mem v (p.map (Step.val I.val) ++ q) = I.mem v' (p'.map (Step.val I.val) ++ q)) ↔ b = true)
  | .band a b => Lit.holds I a ∧ Lit.holds I b
  | .bor a b => Lit.holds I a ∨ Lit.holds I b
  | .bxor a b => (Lit.holds I a ↔ ¬ Lit.holds I b)
  | .bnot a => ¬ Lit.holds I a

/-- Each read's value is the content of its version along its path, so two
reads of one version along one concrete path are one value [STATE-3]. -/
def ReadsCoherent (I : Interp) (reads : List Read) : Prop :=
  ∀ r ∈ reads, I.val r.atom = I.mem r.ver (r.path.map (Step.val I.val))

/-- The value of a bound variable in a tuple, or else the atom's value. -/
def Schema.varVal (s : Schema) (I : Interp) (xs : List Int) (a : Atom) : Int :=
  match (s.vars.zip xs).find? (fun p => p.1.atom == a) with
  | some p => p.2
  | none => I.val a

/-- The values of the fact's reads at a tuple, in order: each the content
of its version along its path, its subscripts taking the bound variables at
the tuple and the fact's earlier reads at their values. -/
def Schema.readVals (s : Schema) (I : Interp) (xs : List Int) : List (Atom × Int) :=
  s.reads.foldl (fun acc r =>
    let val : Atom → Int := fun a => match acc.find? (fun p => p.1 == a) with
      | some p => p.2
      | none => s.varVal I xs a
    acc ++ [(r.atom, I.mem r.ver (r.path.map (Step.val val)))]) []

/-- The interpretation at a tuple of the bound variables: each bound
variable takes its value in the tuple and each of the fact's reads its value
there. -/
def Schema.atTuple (s : Schema) (I : Interp) (xs : List Int) : Interp :=
  { I with val := fun a =>
      match (s.readVals I xs).find? (fun p => p.1 == a) with
      | some p => p.2
      | none => s.varVal I xs a }

/-- REL-1's meaning of a range clause at one tuple: within the ranges and
where the guards hold, each conclusion holds wherever the reads it depends
on are defined. -/
def Schema.holdsAt (s : Schema) (I : Interp) (xs : List Int) : Prop :=
  (∀ v ∈ s.vars, v.lo.eval (s.atTuple I xs).val ≤ (s.atTuple I xs).val v.atom ∧
      ∀ h, v.hi = some h → (s.atTuple I xs).val v.atom < h.eval (s.atTuple I xs).val) →
    (∀ g ∈ s.guards, Lit.holds (s.atTuple I xs) g) →
    ∀ c ∈ s.concls, (∀ d ∈ c.2, Lit.holds (s.atTuple I xs) d) → Lit.holds (s.atTuple I xs) c.1

/-- A range fact holds where its condition does: at every tuple. -/
def Schema.holds (s : Schema) (I : Interp) : Prop :=
  (∀ c ∈ s.cond, Lit.holds I c) → ∀ xs : List Int, xs.length = s.vars.length → s.holdsAt I xs

def Goal.holds (I : Interp) : Goal → Prop
  | .rel l => Lit.holds I l
  | .clause s => s.holds I

/-- Whether one concrete path is a prefix of another. -/
def isPrefix : List PathVal → List PathVal → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => a == b && isPrefix as bs

/-- Whether two concrete paths lead into one place at which a step puts its
value: they are one path, or share the steps to the place. -/
def Together (put : Option PutValue) (q r : List PathVal) : Prop :=
  r = q ∨ ∃ w, put = some w ∧ r.take w.depth = q.take w.depth

/-- What a version's definition says of its content [STATE-3, STATE-4,
STATE-5]: along a path disjoint from the written place, the old version's
content; at the place, the written value; below it, the written aggregate's
content; a joined version's content is that of the version the taken case
passes; and a kept version's is the old version's, but along a path that leads
to or below a changed place, where it is the value put there, if one is said.
A place holds the one or the other whole, so all paths into it agree on
which. -/
def VerDef.holds (I : Interp) (v : Nat) (joins : List Join) : VerDef → Prop
  | .write old place w =>
    ∀ q : List PathVal,
      (isPrefix (place.map (Step.val I.val)) q = false →
          isPrefix q (place.map (Step.val I.val)) = false → I.mem v q = I.mem old q) ∧
      (∀ a, w = .atom a → q = place.map (Step.val I.val) → I.mem v q = I.val a) ∧
      (∀ ver path rest, w = .read ver path → q = place.map (Step.val I.val) ++ rest →
          I.mem v q = I.mem ver (path.map (Step.val I.val) ++ rest))
  | .joined j vers =>
    ∀ jn ∈ joins, jn.id = j → ∀ (i : Nat) (v' : Nat), I.val jn.sel = (i : Int) →
      vers[i]? = some (some v') → ∀ q, I.mem v q = I.mem v' q
  | .kept old changed put =>
    ∀ q : List PathVal, (∀ r, Together put q r → I.mem v r = I.mem old r) ∨
      ∃ c ∈ changed, c.touches I.val q = true ∧ ∀ w, put = some w → ∀ r, Together put q r →
        I.mem v r = I.mem w.ver (w.path.map (Step.val I.val) ++ r.drop w.depth)

/-- A join took one of its cases: its selector is that case's number, that
case's conditions hold, and each joined value is the one that case passes. -/
def Join.holds (I : Interp) (j : Join) : Prop :=
  ∃ i : Nat, i < j.cases.length ∧ I.val j.sel = (i : Int) ∧
    (∀ l ∈ j.cases.getD i [], Lit.holds I l) ∧
    ∀ val ∈ j.values, ∀ x, val.2[i]? = some (some x) → I.val val.1 = x.eval I.val

/-- A computed truth value holds the variant `True` where the relation it
states holds, and `False` where it does not. -/
def TruthDef.holds (I : Interp) (t : TruthDef) : Prop :=
  (Lit.holds I t.stated ∧ I.val t.tag = 0) ∨ (¬ Lit.holds I t.stated ∧ I.val t.tag = 1)

/-- `I` makes the problem's state true: every fact whose condition holds,
every join bound, every type range and every range fact whose condition
holds; reads are the
contents of their versions, versions and computed truth values are as their
definitions say, each join took one of its cases [STATE-1], and a domain
predicate has the truth values the problem knows of it. -/
structure Model (p : Problem) (I : Interp) : Prop where
  facts : ∀ f ∈ p.facts, (∀ c ∈ f.1, Lit.holds I c) → Lit.holds I f.2
  bounds : ∀ l ∈ p.bounds, Lit.holds I l
  ranges : ∀ r ∈ p.ranges, r.2.1 ≤ I.val r.1 ∧ I.val r.1 ≤ r.2.2
  schemas : ∀ s ∈ p.schemas, s.holds I
  reads : ReadsCoherent I p.reads
  vers : ∀ d ∈ p.vers, VerDef.holds I d.1 p.joins d.2
  truths : ∀ t ∈ p.truths, t.holds I
  joins : ∀ j ∈ p.joins, j.holds I
  domains : ∀ k d zs b, p.domains[k]? = some d → d zs = some b → I.dom k zs = b

def Read.atoms (r : Read) : List Atom := r.atom :: pathAtoms r.path

/-- The atoms a range fact names as values, its condition apart. -/
def Schema.atoms (s : Schema) : List Atom :=
  s.vars.foldl (fun acc v => acc ++ v.atom :: v.lo.atoms ++ (v.hi.map Affine.atoms).getD []) [] ++
    s.guards.foldl (fun acc l => acc ++ l.atoms) [] ++
    s.concls.foldl (fun acc c => acc ++ c.1.atoms ++ c.2.foldl (fun a l => a ++ l.atoms) []) [] ++
    s.reads.foldl (fun acc r => acc ++ r.atoms) [] ++ (s.family.map (fun a => [a])).getD []

/-- The atoms a version's definition names: its written place's subscripts
and the value written there, or the bounds of its changed places' ranges and
the path of the value put there. -/
def VerDef.atoms : VerDef → List Atom
  | .write _ place w =>
    pathAtoms place ++
      (match w with
      | .atom a => [a]
      | .read _ path => pathAtoms path
      | .own => [])
  | .joined _ _ => []
  | .kept _ changed put => (changed.flatMap fun c =>
    c.ranges.flatMap fun b => b.lo.atoms ++ (b.hi.map Affine.atoms).getD []) ++
      (put.map fun w => pathAtoms w.path).getD []

/-- The atoms the problem names as values: everything it names but the
conditions of its facts, of its range facts and of its joins' cases, its range
facts' placeholders included. -/
def Problem.valueAtoms (p : Problem) : List Atom :=
  p.truths.foldl (fun acc t => acc ++ t.tag :: t.stated.atoms) [] ++
    p.facts.foldl (fun acc f => acc ++ f.2.atoms) [] ++
    p.bounds.foldl (fun acc l => acc ++ l.atoms) [] ++ p.ranges.map (·.1) ++
    p.schemas.foldl (fun acc s => acc ++ s.atoms) [] ++
    p.reads.foldl (fun acc r => acc ++ r.atoms) [] ++
    p.vers.foldl (fun acc d => acc ++ d.2.atoms) [] ++
    p.joins.foldl (fun acc j => acc ++ j.names ++
      j.values.foldl (fun a v => a ++ v.1 :: v.2.foldl (fun b x => b ++ (x.map Affine.atoms).getD []) []) []) [] ++
    (match p.goal with
      | .rel l => l.atoms
      | .clause s => s.atoms)

/-- The range facts of a problem with the goal's clause, if it is one. -/
def Problem.allSchemas (p : Problem) : List Schema :=
  p.schemas ++ (match p.goal with
    | .clause s => [s]
    | .rel _ => [])

/-- Every atom the problem names: its values, its joins' selectors, and the
atoms of the conditions of its facts, of its joins' cases and of its range
facts. -/
def Problem.atoms (p : Problem) : List Atom :=
  p.valueAtoms ++
    p.facts.foldl (fun acc f => acc ++ f.1.foldl (fun a l => a ++ l.atoms) []) [] ++
    p.joins.foldl (fun acc j => acc ++ j.sel ::
      j.cases.foldl (fun a c => a ++ c.foldl (fun b l => b ++ l.atoms) []) []) [] ++
    p.allSchemas.foldl (fun acc s => acc ++ s.cond.foldl (fun a l => a ++ l.atoms) []) []

/-- Whether the literal names the selector `s` of a join of `n` cases only
as a selector equality `s == k`, `k` one of the join's cases, or not at
all. -/
def Lit.selectsOnly (s : Atom) (n : Nat) : Lit → Bool
  | .eq e =>
    !(e.atoms.contains s) ||
      (e.coeffs == [(s, 1)] && 0 ≤ -e.const && -e.const < n) ||
      (e.coeffs == [(s, -1)] && 0 ≤ e.const && e.const < n)
  | l => !(l.atoms.contains s)

/-- The problem's atoms are all below `next`, so the atoms the derivation
introduces are fresh; a range fact's placeholders, the goal clause's
included, are distinct, since its meaning gives a placeholder the first read
that has it and its instance the last, and are named by nothing outside it;
and a join's selector, which is no value but the form of a condition over the
branches taken (reading (b)), is named only in the conditions of facts, of
range facts and of other joins' cases, each time as a selector equality that selects one of its
join's cases. -/
def Problem.WellFormed (p : Problem) : Prop :=
  (∀ a ∈ p.atoms, a < p.next) ∧
  (∀ s ∈ p.allSchemas, (s.vars.map (·.atom) ++ s.reads.map (·.atom)).Nodup) ∧
  (∀ s ∈ p.schemas, ∀ a ∈ s.vars.map (·.atom) ++ s.reads.map (·.atom),
    a ∉ p.facts.foldl (fun acc f => acc ++ f.2.atoms) [] ∧ a ∉ p.reads.foldl (fun acc r => acc ++ r.atoms) []) ∧
  ∀ j ∈ p.joins, j.sel ∉ p.valueAtoms ∧
    (∀ f ∈ p.facts, ∀ l ∈ f.1, l.selectsOnly j.sel j.cases.length = true) ∧
    (∀ s ∈ p.allSchemas, ∀ l ∈ s.cond, l.selectsOnly j.sel j.cases.length = true) ∧
    (∀ j' ∈ p.joins, ∀ c ∈ j'.cases, ∀ l ∈ c,
      (if j'.id == j.id then !(l.atoms.contains j.sel) else l.selectsOnly j.sel j.cases.length) = true)

instance (p : Problem) : Decidable p.WellFormed := by
  unfold Problem.WellFormed
  exact inferInstance

/-- `Problem.WellFormed` over lists given for the atoms of the values, of the
facts and of the reads. -/
def Problem.WellFormedOver (p : Problem) (values factAtoms readAtoms : List Atom) : Prop :=
  (∀ a ∈ p.atoms, a < p.next) ∧
  (∀ s ∈ p.allSchemas, (s.vars.map (·.atom) ++ s.reads.map (·.atom)).Nodup) ∧
  (∀ s ∈ p.schemas, ∀ a ∈ s.vars.map (·.atom) ++ s.reads.map (·.atom), a ∉ factAtoms ∧ a ∉ readAtoms) ∧
  ∀ j ∈ p.joins, j.sel ∉ values ∧
    (∀ f ∈ p.facts, ∀ l ∈ f.1, l.selectsOnly j.sel j.cases.length = true) ∧
    (∀ s ∈ p.allSchemas, ∀ l ∈ s.cond, l.selectsOnly j.sel j.cases.length = true) ∧
    (∀ j' ∈ p.joins, ∀ c ∈ j'.cases, ∀ l ∈ c,
      (if j'.id == j.id then !(l.atoms.contains j.sel) else l.selectsOnly j.sel j.cases.length) = true)

instance instDecidableWellFormedOver (p : Problem) (values factAtoms readAtoms : List Atom) :
    Decidable (p.WellFormedOver values factAtoms readAtoms) := by
  unfold Problem.WellFormedOver
  exact inferInstance

theorem Problem.wellFormedOver_iff (p : Problem) :
    p.WellFormedOver p.valueAtoms (p.facts.foldl (fun acc f => acc ++ f.2.atoms) [])
      (p.reads.foldl (fun acc r => acc ++ r.atoms) []) ↔ p.WellFormed := by
  unfold Problem.WellFormedOver Problem.WellFormed
  exact Iff.rfl

/-- The decision for compiled code, which makes each of these lists once and
not again for each join and range fact. -/
def Problem.decideWellFormed (p : Problem) : Decidable p.WellFormed :=
  decidable_of_decidable_of_iff p.wellFormedOver_iff

@[csimp] theorem instDecidableWellFormed_eq_once :
    @instDecidableWellFormed = @Problem.decideWellFormed := by
  funext p
  exact Subsingleton.elim _ _

end Kernel.Der
