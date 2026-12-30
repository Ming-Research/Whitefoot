import Whitefoot.Naming

/-!
# The one derivation (DER-1, DER-2, DER-3)

The derivation of an obligation: its problem, completed by steps 1 and 2
(`Completion.lean`) with its combinations named (`Naming.lean`), decided by
step 4 over the theory step of `Theory.lean`, with DER-2's two ceilings on
the problem's size and DER-3's basis, the theory step alone on the state's
facts.

Every order the derivation could choose is a parameter (`Strategy`): the
theory step's orders, and which premise, conclusion, definition, join choice
or trial a set of literals is settled by next. No order is fixed in the
model; DER-1 says no order changes the outcome, and `DerChoiceFree` states
it.
-/

namespace Kernel.Der

/-- The problem completed, and its size. -/
structure Elab where
  st : St
  atomCount : Nat
  mostInstances : Nat

-- spec DER-2 0064a22f8fb4f7f0
-- spec DER-2 2fbcece2b9dd10c5
/-- The ceiling a problem of this size exceeds: the atoms' where both are. -/
def ceilingOf (atoms mostInstances : Nat) : Option Ceiling :=
  if atoms > 4096 then some .atoms
  else if mostInstances > 256 then some .instances
  else none

def Elab.ceiling (e : Elab) : Option Ceiling := ceilingOf e.atomCount e.mostInstances

-- spec DER-2 0064a22f8fb4f7f0
/-- The problem steps 1 and 2 complete, its combinations named, with its
size. -/
def elaborate (p : Problem) (u : Use) : Elab :=
  let st := (complete p u).1.name (truthTags p.ranges)
  ⟨st, st.atomCount, (complete p u).2⟩

/-! ## Step 4: the decision -/

/-- The orders the derivation may take: the theory step's, and which premise,
conclusion, definition, join choice or trial is looked at first at a set of
literals (an index into the list of them, modulo its length), so any that
adds a literal may be the one that does. -/
structure Strategy where
  theory : TheoryChoice
  pick : List Lit → Nat

/-- What a decision reads of the completed problem. -/
structure Ctx where
  strat : Strategy
  reads : List Read
  bounds : List Lit
  facts : List Impl
  insts : List Impl
  /-- the cases of each definition -/
  defs : List (List (List Lit))
  choices : List Choice
  /-- the pairs of reads that are items, fixed at the problem's root
  (`openPairs`) -/
  pairs : List (Read × Read)
  /-- every literal a set can gain (`Elab.gains`) -/
  gains : List Lit

/-- Whether the theory step finds the literals contradictory, with the join
bounds and type ranges. -/
def Ctx.clash (c : Ctx) (ls : List Lit) : Bool := theory c.strat.theory c.reads (c.bounds ++ ls)

-- spec DER-1 ee3c03778f722d9b
-- spec DER-1 4800d00c7e9bd21e
/-- Whether the theory step finds a case contradictory with the literals. -/
def Ctx.contra (c : Ctx) (ls cs : List Lit) : Bool := c.clash (ls ++ cs)

-- spec DER-1 218cff9cbf4bdeb4
/-- The cases of a premise's negation. -/
def failing : Lit → List (List Lit)
  | .eq e => [[.le (e + 1)], [.le (1 - e)]]
  | .excl e s => s.map (fun m => [.eq (e - Affine.ofConst m)])
  | l => [[l.neg]]

-- spec DER-1 059addf238542815
/-- A premise is entailed when the literals with each case of its negation
are contradictory. -/
def Ctx.entails (c : Ctx) (ls : List Lit) (l : Lit) : Bool := (failing l).all (c.contra ls)

/-- Whether two expressions agree at every solution up to sign. -/
def sameUpToSign (sol : Sol) (e d : Affine) : Bool :=
  sol.apply e == sol.apply d || sol.apply e == sol.apply (0 - d)

/-- A position's subscripts, differing by `d`, are held apart when `d` is
constant over the solutions, or agrees up to sign with the difference of the
two sides of a disequality or of a strict comparison among the literals,
`e - 1` for a bound `e <= 0`. -/
def heldApart (sol : Sol) (ls : List Lit) (d : Affine) : Bool :=
  (sol.apply d).isConst || ls.any (fun l => match l with
    | .ne e => sameUpToSign sol e d
    | .le e => sameUpToSign sol (e - 1) d
    | _ => false)

/-- The subscript differences of a pair of reads that do not agree at every
solution. -/
def pairDiffs (sol : Sol) (r r' : Read) : List Affine :=
  (subDiffs r r').filter (fun d => !(sol.apply d == 0))

/-- Whether the literals leave two reads open: their subscripts do not agree
at every solution and are held apart at no position where they differ. -/
def pairOpen (sol : Sol) (ls : List Lit) (r r' : Read) : Bool :=
  !(pairDiffs sol r r').isEmpty && !((pairDiffs sol r r').any (heldApart sol ls))

-- spec DER-1 e61b74e342780da8
/-- The pairs of reads of one version along one path that the problem's own
literals `ls` leave open; none where their equalities have no solution. -/
def openPairs (ch : TheoryChoice) (reads : List Read) (bounds ls : List Lit) : List (Read × Read) :=
  match solve ch reads (bounds ++ ls) with
  | none => []
  | some sol => (readPairs reads).filter (fun pr => pairOpen sol ls pr.1 pr.2)

-- spec DER-1 e61b74e342780da8
/-- The cases of two reads: equal subscripts, or subscripts unequal at one
position. The case of a position where they agree is contradictory. -/
def pairCases (pr : Read × Read) : List (List Lit) :=
  (subDiffs pr.1 pr.2).map Lit.eq :: (subDiffs pr.1 pr.2).map (fun d => [Lit.ne d])

-- spec DER-1 61c014ce04db61e5
/-- The nonempty integer gaps of an exclusion of the sorted set `s`: below
its least member, between two adjacent members that are not consecutive,
and above its greatest; the one unrestricted gap of an empty set. -/
def gaps (e : Affine) (s : List Int) : List (List Lit) :=
  match s with
  | [] => [[]]
  | s0 :: _ =>
    let sn := s.getLast?.getD s0
    [[Lit.le (e - Affine.ofConst s0 + 1)]] ++
      (s.zip (s.drop 1)).filterMap (fun ab =>
        if ab.2 - ab.1 ≥ 2 then
          some [Lit.le (Affine.ofConst ab.1 - e + 1), Lit.le (e - Affine.ofConst ab.2 + 1)]
        else none) ++
      [[Lit.le (Affine.ofConst sn - e + 1)]]

-- spec DER-1 23e23278c80c8ec2
-- spec DER-1 43e0233d50779dc3
/-- The cases of a literal that is an item: an exclusion's nonempty gaps, the
members its negation leaves, and a disequality's `<` and `>`. -/
def litCases : Lit → Option (List (List Lit))
  | .excl e s => some (gaps e s)
  | .inSet e s => some (s.map (fun m => [.eq (e - Affine.ofConst m)]))
  | .ne e => some (sides (.ne e))
  | _ => none

-- spec DER-1 218cff9cbf4bdeb4
/-- The cases of an instance's conclusion: all its premises with it, or one
of its premises failing. -/
def implCases (i : Impl) : List (List Lit) := (i.prem ++ [i.concl]) :: i.prem.flatMap failing

/-- The instances that take part at a set of literals: those whose condition
the theory step finds entailed, the condition neither added nor assumed. -/
def Ctx.live (c : Ctx) (ls : List Lit) : List Impl :=
  c.insts.filter (fun i => i.cond.all (c.entails ls))

-- spec DER-1 103adcc247408b0e
-- spec DER-1 e83caf469887af3b
/-- The items of a set of literals, each by its cases: the conclusions of the
instances that take part, the definitions, the pairs of reads open at the
root, and the literals that are items. A join's choice is none, and a fact
under a join's condition is a literal once that condition is entailed. -/
def Ctx.items (c : Ctx) (ls : List Lit) : List (List (List Lit)) :=
  (c.live ls).map implCases ++ c.defs ++ c.pairs.map pairCases ++ ls.filterMap litCases

-- spec DER-1 02fce0e6073e1eed
/-- The atoms that make a join's choice near: those named by a literal of the
set, which is no join bound and no type range; by a premise or conclusion of
an instance that takes part; by a definition; and the reads and subscripts of the pairs open at the root. An
atom is near only as itself: one the solutions make one value with a near
atom is not near through it. -/
def Ctx.nearAtoms (c : Ctx) (ls : List Lit) : List Atom :=
  litAtoms ls ++ ((c.live ls).flatMap (fun i => litAtoms i.prem ++ i.concl.atoms) ++ c.defs.flatMap casesAtoms ++
    c.pairs.flatMap (fun pr => pr.1.atoms ++ pr.2.atoms))

-- spec DER-1 02fce0e6073e1eed
/-- A choice is near when a value it defines, or a value its inputs' facts
or conditions name, is a near atom. Its selector makes it near only through
those. -/
def Ctx.near (c : Ctx) (ls : List Lit) (ch : Choice) : Bool :=
  (ch.atom :: ch.names).any (fun a => (c.nearAtoms ls).contains a)

/-- What may add a literal to a set: a premise of an instance that takes part,
a fact under a join's condition, the conclusion of an instance that takes part
and whose premises are all among the literals, the cases of a definition or of a near join's choice, or the
trials of an item's cases. -/
inductive Source where
  | prem (q : Lit)
  | fact (i : Impl)
  | concl (l : Lit)
  | cases (cs : List (List Lit))
  | trial (cs : List (List Lit))

-- spec DER-1 4be01e2125bcf15a
/-- What may add a literal to the set `ls`, trials among them where
`trying`. -/
def Ctx.sources (c : Ctx) (trying : Bool) (ls : List Lit) : List Source :=
  (c.live ls).flatMap (fun i => i.prem.map .prem) ++
  ((c.live ls).filter (fun i => i.prem.all (fun q => ls.contains q))).map (fun i => .concl i.concl) ++
  c.facts.map .fact ++ c.defs.map .cases ++
  (c.choices.filter (c.near ls)).map (fun ch => .cases ch.cases) ++
  (if trying then (c.items ls).map .trial else [])

-- spec DER-1 059addf238542815
-- spec DER-1 4800d00c7e9bd21e
-- spec DER-1 987582820fe2eb61
/-- The cases a source leaves: a premise and its negation, unless it is
found contradictory or entailed; a fact's conclusion where its condition is
entailed, and nothing known beside it where not; a conclusion; the cases of a
definition or join choice not contradictory with the literals; and the cases
of an item not refuted at the level below, `lower`, together with them. -/
def Ctx.left (c : Ctx) (lower : List Lit → Bool) (ls : List Lit) : Source → List (List Lit)
  | .prem q => (if c.contra ls [q] = true then [] else [[q]]) ++
      (if c.entails ls q = true then [] else [[q.neg]])
  | .fact i => [i.concl] :: (if (i.cond ++ i.prem).all (c.entails ls) = true then [] else [[]])
  | .concl l => [[l]]
  | .cases cs => cs.filter (fun w => !c.contra ls w)
  | .trial cs => cs.filter (fun w => !lower (ls ++ w))

/-- Whether the cases left change the set: none is left, or one that is not
among the literals. Every case is of literals of the universe, which makes
settling end. -/
def Ctx.changes (c : Ctx) (ls : List Lit) : List (List Lit) → Bool
  | [] => true
  | [w] => w.all (fun l => c.gains.contains l) && !w.all (fun l => ls.contains l)
  | _ => false

/-- The first of the values `f` gives a list that `p` holds of. -/
def firstOf {α β : Type} (f : α → β) (p : β → Bool) : List α → Option β
  | [] => none
  | a :: as => if p (f a) = true then some (f a) else firstOf f p as

/-- The list from its `k`-th element on, modulo its length, and then the
elements before it. -/
def rotate {α : Type} (k : Nat) (l : List α) : List α := l.drop (k % l.length) ++ l.take (k % l.length)

/-- How many literals of the universe the set does not hold. -/
def Ctx.room (c : Ctx) (ls : List Lit) : Nat := (c.gains.filter (fun l => !ls.contains l)).length

/-- The cases left by a source that change the set, of the source the
strategy comes to first. -/
def Ctx.next (c : Ctx) (trying : Bool) (lower : List Lit → Bool) (ls : List Lit) :
    Option (List (List Lit)) :=
  firstOf (c.left lower ls) (c.changes ls) (rotate (c.strat.pick ls) (c.sources trying ls))

/- Compiled settling can stop testing a source as soon as two cases
survive. Register the equation before compiling close, its caller. -/
private def surviving {α : Type} (p : α → Bool) : Nat → List α → List α
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, x :: xs =>
    if p x then x :: surviving p n xs else surviving p (n + 1) xs
termination_by structural _ xs => xs

private theorem surviving_eq {α : Type} (p : α → Bool) (n : Nat) (xs : List α) :
    surviving p n xs = (xs.filter p).take n := by
  induction xs generalizing n with
  | nil => cases n <;> rfl
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ n => cases h : p x <;> simp [surviving, List.filter, h, ih]

private def Ctx.firstTwo (c : Ctx) (lower : List Lit → Bool) (ls : List Lit) :
    Source → List (List Lit)
  | .cases cs => surviving (fun w => !c.contra ls w) 2 cs
  | .trial cs => surviving (fun w => !lower (ls ++ w)) 2 cs
  | src => (c.left lower ls src).take 2

private theorem firstTwo_eq (c : Ctx) (lower : List Lit → Bool) (ls : List Lit) (src : Source) :
    c.firstTwo lower ls src = (c.left lower ls src).take 2 := by
  cases src <;> first | rfl | exact surviving_eq _ _ _

private def Ctx.nextFast (c : Ctx) (trying : Bool) (lower : List Lit → Bool) (ls : List Lit) :
    Option (List (List Lit)) :=
  firstOf (c.firstTwo lower ls) (c.changes ls) (rotate (c.strat.pick ls) (c.sources trying ls))

@[csimp] private theorem next_eq_fast : @Ctx.next = @Ctx.nextFast := by
  funext c trying lower ls
  unfold Ctx.next Ctx.nextFast
  generalize rotate _ _ = srcs
  induction srcs with
  | nil => rfl
  | cons src rest ih =>
    simp only [firstOf, firstTwo_eq, ih]
    match c.left lower ls src with
    | [] => rfl
    | [_] => rfl
    | _ :: _ :: _ => rfl

-- spec DER-1 4be01e2125bcf15a
-- spec DER-1 ee3c03778f722d9b
/-- The literals once nothing adds another, or none where the set is refuted:
the theory step finds it contradictory, or a source leaves no case. Each step
adds the one case a source leaves, a literal of which the set does not
hold. -/
def Ctx.close (c : Ctx) (trying : Bool) (lower : List Lit → Bool) (ls : List Lit) : Option (List Lit) :=
  if c.clash ls = true then none
  else
    match c.next trying lower ls with
    | none => some ls
    | some [] => none
    | some (w :: _) =>
      if _h : c.room (ls ++ w) < c.room ls then c.close trying lower (ls ++ w) else some ls
termination_by c.room ls

-- spec DER-1 987582820fe2eb61
/-- Whether a set of literals is refuted at a level: at level zero by
settling, and above it by settling and trying each case of each item at the
level below. -/
def Ctx.refutes (c : Ctx) : Nat → List Lit → Bool
  | 0, ls => (c.close false (fun _ => false) ls).isNone
  | n + 1, ls => (c.close true (c.refutes n) ls).isNone

-- spec DER-1 987582820fe2eb61
/-- The level the decision is made at. -/
def trialLevels : Nat := 2

/-- The literals of the completed problem and of the cases of its items. -/
def Elab.source (e : Elab) (pairs : List (Read × Read)) : List Lit :=
  e.st.lits ++ e.st.facts.map (·.concl) ++
    e.st.insts.flatMap (fun i => i.concl :: (i.prem ++ i.prem.map Lit.neg ++ (i.prem.flatMap failing).flatten)) ++
    e.st.defs.flatMap (fun d => d.cases.flatten) ++ e.st.choices.flatMap (fun ch => ch.cases.flatten) ++
    pairs.flatMap (fun pr => (pairCases pr).flatten)

/-- Every literal a set of the problem can gain: those of the problem and of
its items' cases, and those of the cases of an exclusion, of its negation and
of a disequality among them, whose own are items no more. -/
def Elab.gains (e : Elab) (pairs : List (Read × Read)) : List Lit :=
  e.source pairs ++ (e.source pairs).flatMap (fun l => ((litCases l).getD []).flatten)

/-- Whether two cases may be of one input: their first literals, each the
selector's equality with its case's number, do not differ by a constant. -/
def oneInput (w w' : List Lit) : Bool :=
  match w.head?, w'.head? with
  | some (.eq e), some (.eq e') => !((e - e').coeffs.isEmpty && (e - e').const != 0)
  | _, _ => true

/-- Two choices of one join as one: the cases of each input give the values
of both, and the choice names what either names. -/
def Choice.with (c d : Choice) : Choice :=
  { c with names := c.names ++ d.atom :: d.names,
           cases := c.cases.flatMap (fun w => (d.cases.filter (oneInput w)).map (w ++ ·)) }

def addToJoin (c : Choice) : List Choice → List Choice
  | [] => [c]
  | d :: ds => if d.join == c.join then d.with c :: ds else d :: addToJoin c ds

-- spec DER-1 83e95701dff776aa
/-- The one choice of each join, whose cases give all of its joined values. -/
def byJoin (cs : List Choice) : List Choice := cs.foldl (fun acc c => addToJoin c acc) []

/-- What the decision reads of the completed problem under a strategy, the
pairs of reads that are items being `pairs`. -/
def Elab.ctxWith (e : Elab) (s : Strategy) (pairs : List (Read × Read)) : Ctx :=
  ⟨s, e.st.reads, e.st.bounds, e.st.facts, e.st.insts, e.st.defs.map (·.cases), byJoin e.st.choices, pairs,
    e.gains pairs⟩

/-- What the decision reads of the completed problem under a strategy. -/
def Elab.ctx (e : Elab) (s : Strategy) : Ctx :=
  e.ctxWith s (openPairs s.theory e.st.reads e.st.bounds e.st.lits)

-- spec DER-1 987582820fe2eb61
/-- Whether the completed problem is refuted. -/
def Elab.refuted (e : Elab) (s : Strategy) : Bool := (e.ctx s).refutes trialLevels e.st.lits

/-- Whether probing decides a join's choice at a settled set: it is near and
no two of its cases are left. -/
def Ctx.decided (c : Ctx) (ls : List Lit) (ch : Choice) : Bool :=
  c.near ls ch && decide ((ch.cases.filter (fun w => !c.contra ls w)).length ≤ 1)

/-- The joins whose choice is undecided once the problem's own literals have
settled, in increasing order. -/
def Elab.undecided (e : Elab) (s : Strategy) : List Nat :=
  match (e.ctx s).close false (fun _ => false) e.st.lits with
  | none => []
  | some ls => ((byJoin e.st.choices).filter (fun ch => !(e.ctx s).decided ls ch)).foldl (fun acc ch =>
      insertSorted ch.join acc) []

-- spec DER-2 9c6eeaabad4794fd
/-- The outcome of a derivation. `over` is not proved: a required obligation
over a ceiling rejects under its own rule [DIAG-1], a separation certificate
over one fails [PAR-3], and a permission over one is not granted [PAR-1];
those rules are theirs. `undecided` is the outcome open, naming each join
whose choice is undecided once the problem's own literals have settled. -/
inductive Outcome where
  | proved
  | refuted
  | undecided (joins : List Nat)
  | over (c : Ceiling)
  deriving DecidableEq

-- spec DER-1 cc4d8a9848e0e6a5
-- spec DER-1 122abcdcc9ea679a
-- spec DER-2 2fbcece2b9dd10c5
/-- The one derivation of an obligation: over a ceiling when its problem,
the one with its negation, exceeds one; proved when the problem is refuted;
refuted when the problem with the obligation in place of its negation is,
that problem exceeding no ceiling; and otherwise open. A certificate's steps
are derived by this same function [PRF-1, part L10]. -/
def derive (s : Strategy) (p : Problem) : Outcome :=
  let e := elaborate p .negated
  match e.ceiling with
  | some w => .over w
  | none =>
    if e.refuted s then .proved
    else
      let e' := elaborate p .asserted
      if e'.ceiling.isNone && e'.refuted s then .refuted
      else .undecided (e.undecided s)

-- spec DER-1 122abcdcc9ea679a
/-- A state is contradictory to the derivation when its problem with no
obligation is refuted. -/
def contradictoryState (s : Strategy) (p : Problem) : Bool :=
  let e := elaborate p .absent
  e.ceiling.isNone && e.refuted s

/-- The first of each order. -/
def Strategy.canon : Strategy := ⟨TheoryChoice.first, fun _ => 0⟩

def deriveCanon (p : Problem) : Outcome := derive Strategy.canon p

/-! ## DER-3: the basis -/

/-- The ways a relation holds, from its row: the members of a disjunction,
`<` and `>` for a disequality, and any other relation's one. -/
def rowWays : Bool × List Lit → List (List Lit)
  | (true, ms) => ms.flatMap sides
  | (false, ms) => match oneOf ms with
    | some l => sides l
    | none => [ms]

-- spec DER-3 0021ce12063df7de
/-- Whether the basis finds a literal contradictory: the theory step does each
of its sides, or, where the literal is that a combination's truth value holds
one variant, each case of a definition of that value but the one that says it
holds the other, the case whole or one of its literals. The two definitions of
a disjunction are of that shape, so a disjunction is contradictory where each
member is, and a conjunction where one is; the one of an exclusive or is not,
so its members say nothing. `k` bounds how deep a combination nests, each
nested one having a definition of its own. -/
def dead (ask : List Lit → Bool) (defs : List Def) : Nat → Lit → Bool
  | 0, m => (sides m).all ask
  | k + 1, m => (sides m).all ask || defs.any (fun d => [true, false].any (fun b =>
      m == truthLit d.atom b &&
        d.cases.filter (fun w => w == [truthLit d.atom (!b)]) == [[truthLit d.atom (!b)]] &&
        d.cases.all (fun w => w == [truthLit d.atom (!b)] || ask w || w.any (dead ask defs k))))

/-- Whether a fact states the disjunction that the conjunction `r` denies: the
facts hold a truth value `True` whose ways to hold are the negations of the
row's members, each of which the theory step finds contradictory beside the
row. -/
def statedIn (T : List Atom) (known : List Lit) (ask : List Lit → Bool)
    (r : (Bool × List Lit) × Names) : Bool :=
  let ways := (r.1.2.map (r.2.flip T)).flatMap sides
  r.2.defs.any (fun d => known.contains (truthLit d.atom true) &&
    ways.all (fun w => d.cases.contains w) &&
    d.cases.all (fun w => w == [truthLit d.atom false] || (ways.contains w && ask (r.1.2 ++ w))))

-- spec DER-3 0021ce12063df7de
/-- Whether the basis finds the row `r` of an obligation's negation
contradictory by its members, or by a fact that states the obligation: each
member of a disjunction is contradictory, or one of a conjunction. -/
def byMembers (T : List Atom) (known : List Lit) (ask : List Lit → Bool)
    (r : (Bool × List Lit) × Names) : Bool :=
  if r.1.1 then r.1.2.all (dead ask r.2.defs r.2.defs.length)
  else r.1.2.any (dead ask r.2.defs r.2.defs.length) || statedIn T known ask r

-- spec DER-3 a5873759831319b1
-- spec DER-3 f9b5acf8017f1674
-- spec DER-3 0021ce12063df7de
/-- The basis decides an obligation when the theory step finds each way its
negation holds contradictory with the facts of the state that hold with no
condition, the join bounds and the type ranges, or when a fact or the
obligation's members decide it (`byMembers`): no instance formed, no
definition of a value opened, no join probed and no case tried. The theory
step reads a combination of the facts or of the negation as the variant its
truth value holds; the truth values are numbered from the completed problem's
first unused atom, as the derivation numbers them, and it reads neither their
definitions nor their parities. A range clause's negation is read as the
literals the problem holds for it. -/
def basis (ch : TheoryChoice) (p : Problem) : Bool :=
  let st := (St.init p .negated).1
  let T := truthTags p.ranges
  let start : Names := ⟨(complete p .negated).1.next, [], [], []⟩
  match p.goal with
  | .rel g =>
    let known := Names.conj T (St.init p .absent).1.lits start
    let ask := fun w => theory ch st.reads (st.bounds ++ (known.1 ++ w))
    let r := Names.row T g.neg true known.2
    (rowWays r.1).all ask || byMembers T known.1 ask r
  | .clause _ => theory ch st.reads (st.bounds ++ (Names.conj T st.lits start).1)

-- spec DER-3 d9b4280d707d87fd
/-- A branch condition is decided [OP-5] and a certificate is redundant
[PRF-1] when the basis decides the relation they are asked for; a stronger
derivation decides no further condition and makes no further certificate
redundant. -/
def redundant (ch : TheoryChoice) (p : Problem) : Bool := basis ch p

/-- A shortcut of an implementation proves only what the derivation proves:
where it gives an outcome, the derivation gives the same one under every
strategy, a problem over a ceiling included. -/
def ShortcutSound (shortcut : Problem → Option Outcome) : Prop :=
  ∀ (s : Strategy) (p : Problem) (o : Outcome), shortcut p = some o → derive s p = o

end Kernel.Der
