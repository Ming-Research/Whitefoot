module

public import Whitefoot.Completion

/-!
# The truth values of a problem's combinations (DER-1 step 2)

A relation enters a problem as literals. A conjunction is its members; every
disjunction, every conjunction nested in one, and every exclusive or is a
truth value of the problem, one for all its occurrences and those of its
negation, opened by cases, and what states it reads the variant it holds.

The model names the combinations in one pass over the problem that steps 1
and 2 completed (`St.name`), so what those steps read of a relation is the
relation as written: which values its literals compare and which atoms it
names do not rest on when its combinations are named.
-/

@[expose] public section


namespace Kernel.Der

/-- A combination a truth value of the problem stands for: the disjunction of
some literals, a conjunction being the negation of the disjunction of its
members' negations; the exclusive or of two truth values; or a comparison or
domain atom that is a side of one. -/
inductive Comb where
  | any (ms : List Lit)
  | odd (a b : Atom)
  | alone (l : Lit)

/-- Whether two combinations are one, a disjunction whatever the order of its
members. -/
def Comb.same : Comb → Comb → Bool
  | .any ms, .any ns => ms.all (fun m => ns.contains m) && ns.all (fun m => ms.contains m)
  | .odd a b, .odd c d => a == c && b == d
  | .alone l, .alone m => l == m
  | _, _ => false

/-- The truth values of the problem's combinations as naming gives them: the
next atom, each combination with its value, their definitions, and the
parities of the exclusive ors. -/
structure Names where
  next : Atom
  keys : List (Comb × Atom)
  defs : List Def
  lits : List Lit

/-- The value already given to the combination `k`. -/
def Names.known (n : Names) (k : Comb) : Option (Comb × Atom) := n.keys.find? (fun q => q.1.same k)

/-- Whether the integers of `a` are 0 and 1, `T` being the tags whose type's
range is that. -/
def Names.isTruth (T : List Atom) (n : Names) (a : Atom) : Bool :=
  T.contains a || n.keys.any (fun k => k.2 == a)

/-- The truth value the equality `e == 0` compares with one of its variants,
and whether that is `True`. -/
def testedIn (truth : Atom → Bool) (e : Affine) : Option (Atom × Bool) :=
  match e.coeffs with
  | [(a, c)] =>
    if truth a && (c == 1 || c == -1) then
      if e.const == 0 then some (a, true)
      else if e.const == -c then some (a, false)
      else none
    else none
  | _ => none

/-- The two truth values the equality `e == 0` compares with each other, and
whether it says that they hold the same variant. -/
def pairedIn (truth : Atom → Bool) (e : Affine) : Option (Atom × Atom × Bool) :=
  match e.coeffs with
  | [(a, c), (b, d)] =>
    if truth a && truth b && (c == 1 || c == -1) then
      if e.const == 0 && d == -c then some (a, b, true)
      else if e.const == -c && d == c then some (a, b, false)
      else none
    else none
  | _ => none

-- spec DER-1 1b96a8b09a6215c2
/-- That two truth values hold the same variant, their numbers being equal, or
that they do not, the numbers summing to 1. -/
def alike (a b : Atom) (same : Bool) : Lit :=
  if same then .eq (Affine.var a - Affine.var b) else .eq (Affine.var a + Affine.var b - 1)

-- spec DER-1 1b96a8b09a6215c2
/-- A literal, or where it says that a truth value is not one variant, that
it is the other, and where it says that two are not alike or not different,
the other of these. -/
def asTruth (truth : Atom → Bool) : Lit → Lit
  | .ne e => match testedIn truth e with
    | some (a, b) => truthLit a (!b)
    | none => match pairedIn truth e with
      | some (a, b, same) => alike a b (!same)
      | none => .ne e
  | l => l

/-- The negation of a literal that is no truth row. -/
def Names.flip (T : List Atom) (n : Names) (l : Lit) : Lit := asTruth (n.isTruth T) l.neg

/-- The ways a member of a disjunction holds: a disequality's are `<` and
`>`. -/
def sides : Lit → List (List Lit)
  | .ne e => [[.le (e + 1)], [.le (1 - e)]]
  | l => [[l]]

-- spec DER-1 1b96a8b09a6215c2
/-- The truth value of the disjunction of `ms`, opened by two definitions:
that it holds `True`, or `False` and each member's negation holds; and that
it holds `False`, or one of the members holds. -/
def Names.any (T : List Atom) (n : Names) (ms : List Lit) : Atom × Names :=
  match n.known (.any ms) with
  | some k => (k.2, n)
  | none => (n.next, { n with
      next := n.next + 1
      keys := n.keys ++ [(.any ms, n.next)]
      defs := n.defs ++
        [⟨n.next, [[truthLit n.next true], truthLit n.next false :: ms.map (n.flip T)]⟩,
          ⟨n.next, [truthLit n.next false] :: ms.flatMap sides⟩] })

-- spec DER-1 1b96a8b09a6215c2
/-- That an even number of the three truth values hold `True`, so an odd
number `False`, whose number is 1: they sum to `2 m + 1`. -/
def parity (t a b m : Atom) : Lit :=
  .eq (Affine.var t + Affine.var a + Affine.var b - Affine.term m 2 - 1)

/-- The four cases of the exclusive or `t` of `a` and `b`. -/
def oddCases (t a b : Atom) : List (List Lit) :=
  [(true, false), (false, true), (true, true), (false, false)].map
    (fun q => [truthLit t (q.1 != q.2), truthLit a q.1, truthLit b q.2])

-- spec DER-1 1b96a8b09a6215c2
/-- The truth value that is `True` where exactly one of the truth values `a`
and `b` is, opened by the four pairs of their variants, with its parity. -/
def Names.odd (n : Names) (a b : Atom) : Atom × Names :=
  match n.known (.odd a b) with
  | some k => (k.2, n)
  | none => (n.next, {
      next := n.next + 2
      keys := n.keys ++ [(.odd a b, n.next)]
      defs := n.defs ++ [⟨n.next, oddCases n.next a b⟩]
      lits := n.lits ++ [parity n.next a b (n.next + 1)] })

/-- The truth value a literal is about, and which variant the literal says it
holds: the one it compares with a variant, or the exclusive or of the two it
compares with each other. -/
def Names.value (T : List Atom) (n : Names) : Lit → Option ((Atom × Bool) × Names)
  | .eq e => match testedIn (n.isTruth T) e with
    | some ab => some (ab, n)
    | none => match pairedIn (n.isTruth T) e with
      | some (a, b, same) => some (((n.odd a b).1, !same), (n.odd a b).2)
      | none => none
  | _ => none

-- spec DER-1 1b96a8b09a6215c2
/-- The truth value a side of an exclusive or is, and which variant the side
says it holds: a literal about a truth value is that value, and any other a
value of its own, opened as a comparison row's result is, one for it and its
negation. -/
def Names.side (T : List Atom) (n : Names) (l : Lit) : (Atom × Bool) × Names :=
  match n.value T l with
  | some r => r
  | none =>
    match n.known (.alone l) with
    | some k => ((k.2, true), n)
    | none =>
      match n.known (.alone (n.flip T l)) with
      | some k => ((k.2, false), n)
      | none => ((n.next, true), { n with
          next := n.next + 1
          keys := n.keys ++ [(.alone l, n.next)]
          defs := n.defs ++ [⟨n.next, [[truthLit n.next true, l], [truthLit n.next false, n.flip T l]]⟩] })

/-- The one literal every member of a list is. -/
def oneOf {α : Type} [BEq α] : List α → Option α
  | [] => none
  | l :: rest => if rest.all (· == l) then some l else none

/-- The one literal of a row of members, a disjunction where `dis` and a
conjunction where not: the member itself where all are one, and what the
truth value of the combination holds where they are several. -/
def Names.single (T : List Atom) (n : Names) (dis : Bool) (ms : List Lit) : Lit × Names :=
  match oneOf ms with
  | some l => (l, n)
  | none =>
    if dis then (truthLit (n.any T ms).1 true, (n.any T ms).2)
    else (truthLit (n.any T (ms.map (n.flip T))).1 false, (n.any T (ms.map (n.flip T))).2)

/-- The members of a row nested in a row of the kind `dis`: its own where it
is of that kind, and the one literal it is where not. -/
def Names.absorb (T : List Atom) (dis : Bool) (r : (Bool × List Lit) × Names) : List Lit × Names :=
  if r.1.1 = dis then (r.1.2, r.2)
  else ([(r.2.single T r.1.1 r.1.2).1], (r.2.single T r.1.1 r.1.2).2)

/-- The row of the kind `dis` whose members are two nested rows'. -/
def Names.both (T : List Atom) (dis : Bool) (f g : Names → (Bool × List Lit) × Names) (n : Names) :
    (Bool × List Lit) × Names :=
  let a := Names.absorb T dis (f n)
  let b := Names.absorb T dis (g a.2)
  ((dis, a.1 ++ b.1), b.2)

/-- The truth value the side of an exclusive or is, from its row. -/
def Names.sideOf (T : List Atom) (r : (Bool × List Lit) × Names) : (Atom × Bool) × Names :=
  (r.2.single T r.1.1 r.1.2).2.side T (r.2.single T r.1.1 r.1.2).1

-- spec DER-1 1b96a8b09a6215c2
/-- A relation, or its negation where not `pol`, as a row of literals: a
disjunction's members where the first is true, and otherwise a conjunction's,
the members of a nested row of the same kind in its place and any other
nested row a truth value. -/
def Names.row (T : List Atom) : Lit → Bool → Names → (Bool × List Lit) × Names
  | .band a b, pol, n => Names.both T (!pol) (Names.row T a pol) (Names.row T b pol) n
  | .bor a b, pol, n => Names.both T pol (Names.row T a pol) (Names.row T b pol) n
  | .bxor a b, pol, n =>
    let x := Names.sideOf T (Names.row T a true n)
    let y := Names.sideOf T (Names.row T b true x.2)
    let t := y.2.odd x.1.1 y.1.1
    ((false, [truthLit t.1 (pol == (x.1.2 == y.1.2))]), t.2)
  | .bnot a, pol, n => Names.row T a (!pol) n
  | l, pol, n => ((false, [asTruth (fun a => T.contains a) (if pol then l else l.neg)]), n)

/-- The literals the relations `ls` hold with, one conjunction. -/
def Names.conj (T : List Atom) : List Lit → Names → List Lit × Names
  | [], n => ([], n)
  | l :: ls, n =>
    let a := Names.absorb T false (Names.row T l true n)
    let b := Names.conj T ls a.2
    (a.1 ++ b.1, b.2)

def Names.cases (T : List Atom) : List (List Lit) → Names → List (List Lit) × Names
  | [], n => ([], n)
  | c :: cs, n =>
    let a := Names.conj T c n
    let b := Names.cases T cs a.2
    (a.1 :: b.1, b.2)

/-- Each implication as one for each literal of its conclusion. Its condition
is selector equalities, which hold no combination. -/
def Names.impls (T : List Atom) : List Impl → Names → List Impl × Names
  | [], n => ([], n)
  | i :: is, n =>
    let a := Names.conj T i.prem n
    let c := Names.conj T [i.concl] a.2
    let b := Names.impls T is c.2
    (c.1.map (fun l => ⟨a.1, l, i.cond⟩) ++ b.1, b.2)

-- spec DER-1 83e95701dff776aa
/-- The cases of a definition of `t`, or where they say that `t` holds `True`
with `l` and `False` with `m`, its negation, and `l` is about a truth value,
the one case that `t` and that value are alike or different: so is a computed
negation, exclusive or or equality of two truth values opened. -/
def Names.link (T : List Atom) (t : Atom) (cs : List (List Lit)) (n : Names) (l m : Lit) :
    List (List Lit) × Names :=
  if cs = [[truthLit t true, l], [truthLit t false, m]] ∧ (m = n.flip T l ∨ l = n.flip T m) then
    match n.value T l with
    | some r => ([[alike t r.1.1 r.1.2]], r.2)
    | none => (cs, n)
  else (cs, n)

/-- The second literal of the case at `i`. -/
def secondOf (cs : List (List Lit)) (i : Nat) : Lit := (cs.getD i []).getD 1 Lit.top

def Names.defns (T : List Atom) : List Def → Names → List Def × Names
  | [], n => ([], n)
  | d :: ds, n =>
    let a := Names.cases T d.cases n
    let c := Names.link T d.atom a.1 a.2 (secondOf a.1 0) (secondOf a.1 1)
    let b := Names.defns T ds c.2
    (⟨d.atom, c.1⟩ :: b.1, b.2)

def Names.choices (T : List Atom) : List Choice → Names → List Choice × Names
  | [], n => ([], n)
  | c :: cs, n =>
    let a := Names.cases T c.cases n
    let b := Names.choices T cs a.2
    ({ c with cases := a.1 } :: b.1, b.2)

/-- The atoms whose type's range is 0 and 1. -/
def truthTags (ranges : List (Atom × Int × Int)) : List Atom :=
  ranges.filterMap (fun r => if r.2.1 = 0 ∧ r.2.2 = 1 then some r.1 else none)

/-- The problem with every combination its relations nest a truth value of
its own, one for all of its occurrences: no literal of the result is a truth
row. The join bounds and type ranges hold none. -/
def St.name (T : List Atom) (st : St) : St :=
  let a := Names.conj T st.lits ⟨st.next, [], [], []⟩
  let b := Names.impls T st.facts a.2
  let c := Names.impls T st.insts b.2
  let d := Names.defns T st.defs c.2
  let e := Names.choices T st.choices d.2
  { st with
    next := e.2.next, lits := a.1 ++ e.2.lits, facts := b.1, insts := c.1,
    defs := d.1 ++ e.2.defs, choices := e.1 }

end Kernel.Der
