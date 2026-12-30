import Whitefoot.SyntaxStatements

/-!
# Checks of part L2's statements and joints

Each `#guard` fails the build when the model gives another result. They
evaluate natively, on the worked example EX-1, on samples and on generated
sources, what part L2's statements and the joints between the pieces of
their proofs state (`research/investigations/spec-redesign/LEAN-L2.md`, "The
pieces of the proofs"), and they keep the witness against the earlier form
of each statement that was corrected. Each check of a statement is a
function of this file that a guard calls, so that a run over the conformance
cases calls the same code.
-/

namespace SyntaxStatementChecks

open Kernel

/-! ## Reading sources -/

/-- The tokens raw formation gives a text, none when it fails. -/
def toksOf (s : String) : List Tok :=
  match formSegment 0 (bytesOf s) with
  | .ok ts => ts
  | .error _ => []

/-- The derivation tree and tokens of a source record that passes the
syntactic stages. -/
def derivedOf (s : String) : Option (Tree × List Tok) :=
  match judgeRecord .source (bytesOf s) with
  | .derived t toks => some (t, toks)
  | _ => none

/-- The float a numeric spelling denotes. -/
def denotes (s : String) : Option (String × Bool × Option FloatBits) :=
  (numericShape s).bind floatDenotes

mutual
/-- Whether two trees are one tree. -/
def treeEq : Tree → Tree → Bool
  | .leaf a, .leaf b => a.shape == b.shape && a.text == b.text && a.start == b.start && a.stop == b.stop
  | .node p ks, .node q ls => p == q && treeListEq ks ls
  | _, _ => false

/-- Whether two lists of trees are one list. -/
def treeListEq : List Tree → List Tree → Bool
  | [], [] => true
  | a :: as, b :: bs => treeEq a b && treeListEq as bs
  | _, _ => false
end

/-- The shape and text of each token, its range left out. -/
def tokKeys (ts : List Tok) : List (Shape × String) := ts.map fun t => (t.shape, t.text)

/-- Each element of a list with the elements before and after it. -/
def splitsOf {α : Type} : List α → List (List α × α × List α)
  | [] => []
  | x :: xs => ([], x, xs) :: (splitsOf xs).map fun (a, y, b) => (x :: a, y, b)

/-! ## The literal data -/

#guard rulesLit == iRules.toList
#guard namesLit == ntNames
#guard productionsLit == ntIsProduction.toList
#guard startsLit == startNames.map ntIndex
#guard nLaLit == nLa
#guard overlapLit == overlapMasks.toList
#guard firstLit == first2.toList
#guard followLit == follow2.toList

/-! ## The tables -/

/-- `TablesClosed`'s first half for a table: `FIRST_2` of each lowered rule's
right side lies in its left side's set. -/
def firstClosedUnder (T : Array F2) : Bool :=
  iRules.toList.all fun r => (seqSet T r.2).sub (T.getD r.1 F2.empty)

/-- `TablesClosed`'s second half for a table: `SOURCE_END` twice lies in each
start production's set, and what follows a nonterminal of a rule, then the
rule's set, lies in the nonterminal's. -/
def followClosedUnder (U : Array F2) : Bool :=
  startNames.all (fun s => endEnd.sub (U.getD (ntIndex s) F2.empty)) &&
    iRules.toList.all fun r => (splitsOf r.2).all fun (_, s, post) =>
      match s with
      | .t _ => true
      | .n b => ((seqSet first2 post).cat (U.getD r.1 F2.empty)).sub (U.getD b F2.empty)

/-- A nonterminal whose `FIRST_2` holds a string, to make a table wrong at. -/
def firstHeld : Nat := ((List.range ntNames.length).find? fun a => (first2.getD a F2.empty).one != 0).getD 0

/-- A nonterminal other than a start production whose `FOLLOW_2` holds a
string, to make a table wrong at. -/
def followHeld : Nat :=
  ((List.range ntNames.length).find? fun a =>
    !(startNames.map ntIndex).contains a && (follow2.getD a F2.empty).two.any (· != 0)).getD 0

#guard first2?.isSome && follow2?.isSome
#guard match first2? with
  | some T => firstClosedUnder T && !firstClosedUnder (T.set! firstHeld F2.empty)
  | none => false
#guard match follow2? with
  | some U => followClosedUnder U && !followClosedUnder (U.set! followHeld F2.empty) &&
      !followClosedUnder (U.set! (ntIndex "program") F2.empty)
  | none => false

/-- `GrammarFollowsInhabited` at a nonterminal: a pair of symbols its
`FOLLOW_2` holds. -/
def followInhabitedAt (a : Nat) : Bool :=
  let f := follow2.getD a F2.empty
  match (List.range nLa).find? (fun i => f.two.getD i 0 != 0) with
  | some i =>
    match (List.range nLa).find? (fun j => Nat.testBit (f.two.getD i 0) j) with
    | some j => f.has [i, j]
    | none => false
  | none => false

#guard (List.range ntNames.length).all followInhabitedAt

/-! ## Rounding -/

/-- Whether `roundBinary` gives bits exactly where a claimed interval holds
the rational: `RoundBinaryExact` at one point, with `inside` in place of
`FloatBits.holds`. -/
def roundAgrees (inside : FloatBits → FloatFmt → Ratio → Bool) (f : FloatFmt) (neg : Bool) (x : Ratio)
    (b : FloatBits) : Bool :=
  (roundBinary f neg x == some b) == (b.valid f && b.neg == neg && inside b f x)

/-- Nonzero bit patterns of a format: significands at and beside the ends of
a binade, at the least exponent, beside it, around one, and at and below the
largest, of both signs; the least subnormal, the powers of two and the
largest finite value among them. -/
def sampleBits (f : FloatFmt) : List FloatBits :=
  let p := f.prec
  let top : Int := f.emax - (p - 1 : Nat)
  let qs : List Int := [f.qmin, f.qmin + 1, f.qmin + 7, -((p - 1 : Nat) : Int), 0, 1, 30, top - 1, top]
  let ms : List Nat := [1, 2, 3, 5, pow2 (p - 1) - 1, pow2 (p - 1), pow2 (p - 1) + 1, pow2 (p - 1) + 3,
    pow2 p - 2, pow2 p - 1]
  ([false, true].flatMap fun neg => qs.flatMap fun q => ms.map fun m => ({ neg, m, q } : FloatBits)).filter
    (·.valid f)

/-- A rational moved a little up or down. -/
def nudge (x : Ratio) (up : Bool) : Ratio :=
  let k := pow2 20
  if up then ⟨x.num * k + 1, x.den * k⟩ else ⟨x.num * k - 1, x.den * k⟩

/-- Points at, inside and beside both ends of the rounding interval of bits. -/
def samplePoints (f : FloatFmt) (b : FloatBits) : List Ratio :=
  let lo := b.lower f
  let hi := b.upper
  [Ratio.ofBinary b.m b.q, lo, hi, nudge lo true, nudge lo false, nudge hi true, nudge hi false]

/-- Whether a claimed interval agrees with `roundBinary` at every sample of
both formats, for either sign of the rational. -/
def roundsAgree (inside : FloatBits → FloatFmt → Ratio → Bool) : Bool :=
  FloatFmt.all.all fun f => (sampleBits f).all fun b => (samplePoints f b).all fun x =>
    roundAgrees inside f b.neg x b && roundAgrees inside f (!b.neg) x b

#guard (sampleBits .f32).length ≥ 100 && (sampleBits .f64).length ≥ 100
#guard (sampleBits .f64).any (fun b => b.m == 1 && b.q == FloatFmt.f64.qmin)
#guard (sampleBits .f64).any (fun b => b.m == pow2 53 - 1 && b.q == FloatFmt.f64.emax - 52)
#guard roundsAgree fun b f x => b.holds f x
-- Ends held only where the significand is even: an interval closed for
-- every significand disagrees at a tie.
#guard !roundsAgree fun b f x => Ratio.le (b.lower f) x && Ratio.le x b.upper

/-! ## The lowered tree of a record -/

/-- The lowered rules of each nonterminal by index, in source order. -/
def armRules : Array (List Nat) :=
  (List.range iRules.size).foldl (fun acc r => acc.modify (ruleAt r).1 (· ++ [r]))
    (Array.replicate ntNames.length [])

/-- The rule, by index, that `chooseArm` takes at a position. -/
def chooseRule (sats : Array (List Nat)) (a p : Nat) : Option Nat :=
  match chooseArm sats a p with
  | none => none
  | some rhs => (armRules.getD a []).find? fun r => (ruleAt r).2 == rhs

mutual
/-- The lowered tree the recognizer's choices build for a symbol from a
position, with the position after it: `recognize` with the rules' indices
kept. -/
def buildSym (toks : Array Tok) (sats : Array (List Nat)) : Nat → ISym → Nat → Option (LTree × Nat)
  | 0, _, _ => none
  | _ + 1, .t i, p => if (laAt sats p).contains i then some (.leaf i (toks.getD p default), p + 1) else none
  | fuel + 1, .n a, p =>
    match chooseRule sats a p with
    | none => none
    | some r =>
      match buildSeq toks sats fuel (ruleAt r).2 p with
      | some (kids, q) => some (.node r kids, q)
      | none => none

/-- The lowered trees for a sequence of symbols from a position. -/
def buildSeq (toks : Array Tok) (sats : Array (List Nat)) : Nat → List ISym → Nat → Option (List LTree × Nat)
  | 0, _, _ => none
  | _ + 1, [], p => some ([], p)
  | fuel + 1, s :: rest, p =>
    match buildSym toks sats fuel s p with
    | none => none
    | some (k, q) =>
      match buildSeq toks sats fuel rest q with
      | some (ks, q') => some (k :: ks, q')
      | none => none
end

/-- The lowered tree of a token sequence from a start production. -/
def loweredOf (start : String) (toks : List Tok) : Option LTree :=
  let arr := toks.toArray
  match buildSym arr (arr.map tokSats) ((arr.size + 1) * 4096) (.n (ntIndex start)) 0 with
  | some (lt, p) => if p == arr.size then some lt else none
  | none => none

mutual
/-- Each node of a lowered tree with the position of its first token, the
tree first. -/
def nodesFrom (p : Nat) : LTree → List (Nat × LTree)
  | .leaf i t => [(p, .leaf i t)]
  | .node r kids => (p, .node r kids) :: nodesFromList p kids

/-- Each node of a list of lowered trees with the position of its first
token. -/
def nodesFromList (p : Nat) : List LTree → List (Nat × LTree)
  | [] => []
  | k :: ks => nodesFrom p k ++ nodesFromList (p + k.yield.length) ks
end

/-- `FollowSound` at a nonterminal child `b` of a node of `a`, the terminals
after the child being `ts`: for every string `w` of two symbols in
`FOLLOW_2(a)`, `ts` then `w` begins with a string of `FOLLOW_2(b)`. The
strings that begin with two terminals of `ts` need one test, those with one
a test for each first symbol of `w`, and those with none a test of every
string of `FOLLOW_2(a)`. -/
def followHolds (a b : Nat) (ts : List Nat) : Bool :=
  let fa := follow2.getD a F2.empty
  let fb := follow2.getD b F2.empty
  match ts with
  | x :: y :: _ => fa.two.all (· == 0) || fb.has [x, y]
  | [x] => (List.range nLa).all fun i => fa.two.getD i 0 == 0 || fb.has [x, i]
  | [] => (List.range nLa).all fun i => (fa.two.getD i 0 ||| fb.two.getD i 0) == fb.two.getD i 0

/-- Whether the symbols of each lookahead set overlap pairwise. -/
def laPairwise (las : List (List Nat)) : Bool :=
  las.all fun l => l.all fun i => l.all fun j => laOverlap i j

/-- `FirstSound` at a node of a lowered tree: its first two terminals lie in
its symbol's `FIRST_2`. -/
def firstAt (lt : LTree) : Bool := (symSet first2 lt.sym).has (lt.terms.take 2)

/-- `DerivationStepsBounded` at a node of a lowered tree. -/
def stepsAt (lt : LTree) : Bool := decide (lt.steps < (lt.yield.length + 1) * 4096)

/-- `ArmChoiceExact` at a node of a lowered tree whose tokens' lookahead sets
are `sats`, the node's first token at `p`: what follows the node may follow
it, the recognizer's choice there is its rule, and what follows each
nonterminal child may follow the child. -/
def armAt (sats : List (List Nat)) (p : Nat) (lt : LTree) : Bool :=
  match lt with
  | .leaf _ _ => true
  | .node r kids =>
    let pre := sats.take p
    let las := sats.drop (p + lt.yield.length)
    let a := (ruleAt r).1
    admissible a las &&
      chooseArm (pre ++ (LTree.yieldList kids).map tokSats ++ las).toArray a pre.length == some (ruleAt r).2 &&
      (splitsOf kids).all fun (_, k, k2) =>
        match k.sym with
        | .t _ => true
        | .n b => admissible b ((LTree.yieldList k2).map tokSats ++ las)

/-- `FollowSound` at a node of a lowered tree, for each nonterminal child. -/
def followAt (lt : LTree) : Bool :=
  match lt with
  | .leaf _ _ => true
  | .node r kids =>
    (splitsOf kids).all fun (_, k, k2) =>
      match k.sym with
      | .t _ => true
      | .n b => followHolds (ruleAt r).1 b (LTree.termsList k2)

/-- `LoweringExact` on a record's tree: the recognizer's lowered tree is well
formed, of the start production, and flattens to the derivation tree. -/
def loweringHolds (start : String) (t : Tree) (lt : LTree) : Bool :=
  lt.wf && lt.sym == ISym.n (ntIndex start) && treeListEq lt.flatten [t]

/-- The checks of the joints on a record's tokens and tree: `loweringHolds`,
and `firstAt`, `stepsAt`, `armAt` and `followAt` at every node. -/
def loweredHolds (start : String) (t : Tree) (toks : List Tok) : Bool :=
  match loweredOf start toks with
  | some lt =>
    let sats := toks.map tokSats
    loweringHolds start t lt &&
      (nodesFrom 0 lt).all fun (p, n) => firstAt n && stepsAt n && armAt sats p n && followAt n
  | none => false

/-- The worked example's tree and tokens. -/
def exDerived : Option (Tree × List Tok) :=
  match judgeRecord .source workedExample with
  | .derived t toks => some (t, toks)
  | _ => none

#guard match exDerived with
  | some (t, toks) => loweredHolds "program" t toks
  | none => false

-- The symbols each of EX-1's tokens satisfies overlap pairwise.
#guard match exDerived with
  | some (_, toks) => laPairwise (toks.map tokSats)
  | none => false

/-! ## The joints at every node in one pass

`loweredHolds` evaluates each joint at a node from the node alone, which
costs a pass over the node's subtree and, for `ArmChoiceExact`, over the
whole record: a record of `n` tokens whose lowered tree nests `d` deep costs
`n·d` and more, and a conformance case of 4,096 `use` steps nests 4,096 deep.
`passHolds` checks the same at every node in one pass: each node's first two
terminals, yield length and steps from its children's, and the lookahead sets
`ArmChoiceExact` reads from the record's own, each leaf being the record's
token at its position. -/

/-- What the joints read of a lowered tree: its first two terminals
(`terms.take 2`), its yield's length, its steps and its number of trees. -/
structure NodeSum where
  first : List Nat
  len : Nat
  steps : Nat
  size : Nat

/-- The first two terminals of trees one after the other, from each tree's
first two. -/
def firstOf (ss : List NodeSum) : List Nat := ss.foldr (fun s acc => (s.first ++ acc).take 2) []

/-- The first two lookahead sets of a record from a position: those of
`sats.toList.drop q` that `admissible` reads. -/
def setsAt (sats : Array (List Nat)) (q : Nat) : List (List Nat) := (sats.extract q (q + 2)).toList

/-- Whether a token is the record's token at its position. -/
def sameTok (a b : Tok) : Bool := a.shape == b.shape && a.text == b.text && a.start == b.start && a.stop == b.stop

/-- `ArmChoiceExact` and `FollowSound` at each child of a node of `a`, the
child's first token at `p`: the sets after a nonterminal child are
`admissible` for it, and the terminals after it, then the node's
`FOLLOW_2`, begin with a string of its own. -/
def kidsHold (sats : Array (List Nat)) (a : Nat) : Nat → List (LTree × NodeSum) → Bool
  | _, [] => true
  | p, (k, s) :: rest =>
    (match k.sym with
     | .t _ => true
     | .n b => admissible b (setsAt sats (p + s.len)) && followHolds a b (firstOf (rest.map (·.2)))) &&
      kidsHold sats a (p + s.len) rest

/-- The summary of a node of rule `r` from its children's. -/
def nodeSummary (r : Nat) (ss : List NodeSum) : NodeSum :=
  { first := firstOf ss, len := ss.foldl (fun n s => n + s.len) 0,
    steps := 1 + (if ntIsProduction.getD (ruleAt r).1 false then 1 else 0) + ss.foldl (fun n s => n + s.steps) 0,
    size := 1 + ss.foldl (fun n s => n + s.size) 0 }

/-- The joints at a node of rule `r` whose first token is at `p`, with
summary `s` and its children's summaries `ss`: `FirstSound`,
`DerivationStepsBounded`, `ArmChoiceExact` at the node, and `ArmChoiceExact`
and `FollowSound` at its children. -/
def nodeHolds (sats : Array (List Nat)) (p r : Nat) (kids : List LTree) (ss : List NodeSum) (s : NodeSum) :
    Bool :=
  let a := (ruleAt r).1
  (first2.getD a F2.empty).has s.first && decide (s.steps < (s.len + 1) * 4096) &&
    admissible a (setsAt sats (p + s.len)) && chooseArm sats a p == some (ruleAt r).2 &&
    kidsHold sats a p (kids.zip ss)

mutual
/-- The summary of a lowered tree whose first token is at `p` of a record's
tokens `toks`, whose lookahead sets are `sats`, and whether the joints hold
at each of its nodes (`nodeHolds`), and `FirstSound` and the record's token
at each leaf. -/
def walk (toks : Array Tok) (sats : Array (List Nat)) (p : Nat) : LTree → NodeSum × Bool
  | .leaf i tok =>
    ({ first := [i], len := 1, steps := 1, size := 1 },
      sameTok tok (toks.getD p default) && (symSet first2 (.t i)).has [i])
  | .node r kids =>
    let (ss, ok) := walkList toks sats p kids
    let s := nodeSummary r ss
    (s, ok && nodeHolds sats p r kids ss s)

/-- The summaries of lowered trees one after the other from `p`, and whether
the joints hold at each of their nodes. -/
def walkList (toks : Array Tok) (sats : Array (List Nat)) (p : Nat) : List LTree → List NodeSum × Bool
  | [] => ([], true)
  | k :: ks =>
    let (s, ok) := walk toks sats p k
    let (ss, ok') := walkList toks sats (p + s.len) ks
    (s :: ss, ok && ok')
end

/-- The one pass over a record's lowered tree: its summary, and whether
`FirstSound`, `DerivationStepsBounded`, `ArmChoiceExact` and `FollowSound`
hold at every node and the tree's leaves are the record's tokens. Each leaf
being the record's token at its position, the record's lookahead sets are,
at each node, the sets before it, those of its yield and those after it,
which `ArmChoiceExact` reads. -/
def walkRecord (toks : List Tok) (lt : LTree) : NodeSum × Bool :=
  let arr := toks.toArray
  let (s, ok) := walk arr (arr.map tokSats) 0 lt
  (s, ok && s.len == arr.size)

/-- The checks of the joints on a record's tokens, tree and lowered tree:
`loweringHolds`, and the one pass of `walkRecord`. -/
def passHolds (start : String) (t : Tree) (toks : List Tok) (lt : LTree) : Bool :=
  loweringHolds start t lt && (walkRecord toks lt).2

/-- Whether, at each node of the lowered tree of a record's tokens, the one
pass's summary is what the definitions give (`terms.take 2`, `yield.length`,
`steps`) and its verdict is what `firstAt`, `stepsAt`, `armAt` and
`followAt` give from the node alone. -/
def walkAgrees (toks : List Tok) (lt : LTree) : Bool :=
  let arr := toks.toArray
  let sats := arr.map tokSats
  (nodesFrom 0 lt).all fun (p, n) =>
    let (s, _) := walk arr sats p n
    let here := match n with
      | .leaf i _ => (symSet first2 (.t i)).has [i]
      | .node r kids => nodeHolds sats p r kids (walkList arr sats p kids).1 s
    s.first == n.terms.take 2 && s.len == n.yield.length && s.steps == n.steps &&
      here == (firstAt n && stepsAt n && armAt (toks.map tokSats) p n && followAt n)

/-- The tokens, tree and lowered tree of the record of a source. -/
def loweredRecord (src : Bytes) : Option (List Tok × Tree × LTree) :=
  match judgeRecord .source src with
  | .derived t toks => (loweredOf "program" toks).map fun lt => (toks, t, lt)
  | _ => none

-- On EX-1 the pass holds and agrees with the definitions at every node.
#guard match loweredRecord workedExample with
  | some (toks, t, lt) => passHolds "program" t toks lt && walkAgrees toks lt
  | none => false
-- Under other lookahead sets the recognizer's choice at some node of EX-1 is
-- not the node's rule, and the pass finds it.
#guard match loweredRecord workedExample with
  | some (toks, _, lt) =>
    let arr := toks.toArray
    !(walk arr (arr.map fun _ => [eofIndex]) 0 lt).2
  | none => false
-- A leaf that is not the record's token at its position fails the pass.
#guard match loweredRecord workedExample with
  | some (toks, _, lt) =>
    let arr := toks.toArray
    !(walk (arr.set! 0 (arr.getD 1 default)) (arr.map tokSats) 0 lt).2
  | none => false

-- `ArmChoiceExact`'s first part: `SOURCE_END` may follow each start
-- production.
#guard startNames.all fun s => admissible (ntIndex s) []

/-- An optional's decision: two arms, a consuming arm that does not repeat
the decision, then the empty exit arm. -/
def optDecision : Option Nat :=
  (List.range ntNames.length).find? fun a =>
    !(ntIsProduction.getD a false) &&
      match arms.getD a [] with
      | [(x, _), ([], _)] => !x.isEmpty && x.getLast? != some (ISym.n a)
      | _ => false

/-- The lookahead sets of every symbol at two positions. -/
def allSets : List (List Nat) := [List.range nLa, List.range nLa]

-- The witness against the first sketch of `ArmChoiceExact`, which admitted
-- any lookahead sets holding a string of `FOLLOW_2`: under the sets of every
-- symbol, the recognizer takes an optional's consuming arm at a tree of its
-- exit arm, and `admissible` excludes those sets.
#guard match optDecision with
  | some a =>
    match (armRules.getD a []).find? (fun r => (ruleAt r).2.isEmpty) with
    | some r =>
      (LTree.node r []).wf && (follow2.getD a F2.empty).two.any (· != 0) &&
        chooseArm allSets.toArray a 0 != some [] && !admissible a allSets
    | none => false
  | none => false

/-! ## Recognition off the start productions -/

-- `x` derives from `expr`, but the recognizer selects by `FOLLOW_2` and
-- `SOURCE_END` follows only a start production, so it fails from `expr`.
#guard (production? "expr").isSome && !(derive "expr" (toksOf "x")).toBool
-- A decision's name is no production, and the recognizer builds a tree from it.
#guard (production? "program#").isNone && (derive "program#" (toksOf "program no_heap;")).toBool

/-! ## A float that rounds to zero -/

-- `1.0e-400_f64` denotes bits whose significand is zero, and their canonical
-- spelling `0.0` denotes a zero and no bits.
#guard denotes "1.0e-400_f64" == some ("f64", false, some ({ neg := false, m := 0, q := 0 } : FloatBits)) &&
  charsText (canonicalFloat .f64 ({ neg := false, m := 0, q := 0 } : FloatBits)) == "0.0" &&
  denotes "0.0_f64" == some ("f64", false, none)

/-! ## The canonical float spelling -/

/-- Whether a numeric spelling is a legal literal [FORM-7]. -/
def legalNum (s : String) : Bool :=
  match numericShape s with
  | some sh => sh.legal
  | none => false

-- `2 ^ 52 + 14` is even, so its rounding interval is closed, and its low end
-- `4503599627370509.5` has as many bytes as `4503599627370510.0` and is
-- lexicographically least, with more significant digits. Against the search
-- that compared only the fewest significant digits and one more, which chose
-- the second.
#guard legalNum "4503599627370509.5_f64" && !legalNum "4503599627370510.0_f64" &&
  denotes "4503599627370509.5_f64" == denotes "4503599627370510.0_f64"
-- FORM-5 selects the eighteen-digit `10000000000000001.1`, as many bytes as
-- `10000000000000002.0` and lexicographically least.
#guard legalNum "10000000000000001.1_f64" && !legalNum "10000000000000002.0_f64" &&
  denotes "10000000000000001.1_f64" == denotes "10000000000000002.0_f64"
-- The binary32 value 100000024 has the open interval (100000020, 100000028).
#guard legalNum "100000020.1_f32" && !legalNum "100000021.0_f32" &&
  denotes "100000020.1_f32" == denotes "100000021.0_f32"
-- The canonical spellings of the case form7-pos-float-least-bytes-edges.
#guard ["0.30000000000000002_f64", "2.5e-324_f64", "3.4028234e38_f32", "16777215.5_f32", "0.0001_f64",
  "1.2e2_f64", "1.2345e10_f64", "1.5_f64", "6.022e23_f64"].all legalNum
-- Their neighbours of as many bytes that come later, and spellings with more
-- bytes.
#guard !(["0.30000000000000004_f64", "5.0e-324_f64", "3.4028235e38_f32", "16777216.0_f32", "1.0e-4_f64",
  "120.0_f64", "12.345e9_f64", "500.0_f64", "0.5e3_f64", "1.5e-0_f64", "1.50_f64"].any legalNum)
-- An exponent spelling ties a plain one and comes first, `.` sorting before `0`.
#guard legalNum "5.0e2_f64" && legalNum "1.0e2_f64" && !legalNum "100.0_f64"
-- The least subnormal double of each sign and the greatest finite double, whose
-- interval holds two seventeen-digit decimals.
#guard charsText (canonicalFloat .f64 { neg := false, m := 1, q := FloatFmt.qmin .f64 }) == "2.5e-324" &&
  charsText (canonicalFloat .f64 { neg := true, m := 1, q := FloatFmt.qmin .f64 }) == "-2.5e-324" &&
  charsText (canonicalFloat .f64 { neg := false, m := pow2 53 - 1, q := 971 }) == "1.7976931348623157e308"

/-- Whether a spelling, the bytes before `_suffix`, is a candidate of the
nonzero bits `b` [FORM-5], as `FloatCandidate` states it. -/
def isCandidate (suffix : String) (b : FloatBits) (s : List Char) : Bool :=
  match numericShape (charsText (s ++ '_' :: suffix.toList)) with
  | some (.float neg whole frac exp sfx) =>
    sfx == suffix && (exp.isNone || (whole.length == 1 && whole != ['0'])) &&
      floatDenotes (.float neg whole frac exp sfx) == some (suffix, neg, some b)
  | _ => false

/-- `FloatCanonicalIsLeast` at a float literal: where its spelling is a
candidate of nonzero bits, the canonical spelling of those bits is a
candidate too, and it is the literal's spelling or comes before it. -/
def checkFloatLeast (t : Tok) : Bool :=
  match literalShape? t with
  | some (.float neg whole frac exp suffix) =>
    let s := t.text.toList.take (t.text.length - (suffix.length + 1))
    (match floatFormat? suffix, floatDenotes (.float neg whole frac exp suffix) with
     | some f, some (_, _, some b) =>
       let c := canonicalFloat f b
       b.m == 0 || (exp.isSome && (whole.length != 1 || whole == ['0'])) ||
         (isCandidate suffix b s && isCandidate suffix b c && (s == c || spellingBefore c s))
     | _, _ => true)
  | _ => true

#guard
  let ts := toksOf ("4503599627370510.0_f64 4503599627370509.5_f64 1.5e-0_f64 1.50_f64 120.0_f64 " ++
    "1.0e-4_f64 16777216.0_f32 5.0e-324_f64 -0.30000000000000004_f64 1.7976931348623158e308_f64")
  ts.length == 10 && ts.all checkFloatLeast &&
    ts.all fun t => match literalShape? t with
      | some (.float neg whole frac exp suffix) =>
        (match floatDenotes (.float neg whole frac exp suffix) with
         | some (_, _, some b) => isCandidate suffix b ((t.text.toList.reverse.drop (suffix.length + 1)).reverse)
         | _ => false)
      | _ => false

/-! ## GIVE-1 -/

/-- `DeliveryRecursionExact` on a tree: where its tokens are shaped and its
statements are reachable, the recursion finds no failure exactly when the
path judgment does not. -/
def checkDelivery (t : Tree) : Bool :=
  let fuel := (t.tokens.length + 1) * 128
  !t.tokens.all (·.shaped) || !reachableAfterLeaving t ||
    ((giveFailures t).isEmpty == ((initializers t).all (pathsDeliver fuel) && deliveriesPlaced fuel false t))

/-- The statements a generated block holds. -/
def simple : List String :=
  ["give 1_u8;", "return 1_u8;", "break;", "break @a;", "continue;", "let z = 1_u8;"]

/-- A block of statements. -/
def blk (ss : List String) : String := "{\n" ++ String.join (ss.map (· ++ "\n")) ++ "}"

/-- Blocks of at most one simple statement. -/
def upToOne : List (List String) := [[]] ++ simple.map ([·])

/-- Blocks of at most two simple statements. -/
def upToTwo : List (List String) := upToOne ++ simple.flatMap fun a => simple.map fun b => [a, b]

/-- Statements of depth one: conditionals, loops, value conditionals and
chains of them, and matches, over blocks of simple statements. -/
def compound : List String :=
  (upToTwo.map fun b => "if c " ++ blk b) ++
  (upToOne.flatMap fun a => upToOne.map fun b => "if c " ++ blk a ++ " else " ++ blk b) ++
  (upToTwo.map fun b => "loop " ++ blk b) ++
  (upToTwo.map fun b => "loop @a " ++ blk b) ++
  (upToTwo.map fun b => "for (i in 0_u64..n) " ++ blk b) ++
  (upToOne.flatMap fun a => upToOne.map fun b => "let y = if c " ++ blk a ++ " else " ++ blk b) ++
  (upToOne.flatMap fun a => upToOne.flatMap fun b => upToOne.map fun k =>
    "let y = if c " ++ blk a ++ " else if d " ++ blk b ++ " else " ++ blk k) ++
  (upToOne.flatMap fun a => upToOne.map fun b =>
    "match e {\nA() => " ++ blk a ++ "\nB() => " ++ blk b ++ "\n}")

/-- Every statement of depth at most one. -/
def depthOne : List String := simple ++ compound

/-- A function whose binding's value conditional holds a statement in its
then-block, inside a loop or not. -/
def program (inLoop : Bool) (s : String) : String :=
  "fn f(c: Bool, d: Bool, n: u64, e: E) -> r: u8 pure {\n" ++ (if inLoop then "loop @a {\n" else "") ++
  "let x = if c " ++ blk [s] ++ " else " ++ blk ["give 9_u8;"] ++ "\n" ++ (if inLoop then "}\n" else "") ++
  "return 1_u8;\n}\n"

/-- The generated sources of the GIVE-1 check: each statement of depth at
most one in a value conditional's then-block, in and out of a loop. They
hold a chain whose first branch leaves and whose later branches deliver,
where the path judgment of `DeliveryRecursionExact` as first written read
only a chain's first two blocks. -/
def deliveryFamily : List String :=
  [false, true].flatMap fun inLoop => depthOne.map (program inLoop)

#guard
  let trees := deliveryFamily.filterMap derivedOf
  trees.length * 10 ≥ deliveryFamily.length * 8 &&
    (trees.filter fun (t, _) => reachableAfterLeaving t).length * 3 ≥ trees.length &&
    trees.all fun (t, _) => checkDelivery t

/-- A value conditional whose then-block holds 40 conditionals that each
reach their end two ways, then a delivery. -/
def manyWays : String :=
  "fn f(c: Bool) -> r: u8 pure {\nlet x = if c " ++
    blk (List.replicate 40 ("if c " ++ blk ["let z = 1_u8;"]) ++ ["give 1_u8;"]) ++ " else " ++
    blk ["give 2_u8;"] ++ "\nreturn x;\n}\n"

-- The then-block has 2^40 paths. The path judgment keeps each outcome once,
-- so it judges the binding, and agrees with the recursion.
#guard match derivedOf manyWays with
  | some (t, _) =>
    let fuel := (t.tokens.length + 1) * 128
    (giveFailures t).isEmpty && reachableAfterLeaving t && (initializers t).all (pathsDeliver fuel) &&
      checkDelivery t
  | none => false

/-! ## Shaped tokens -/

/-- `LexShaped` on a segment's tokens: each has the shape and text raw
formation gives its own bytes. -/
def checkLexShaped (toks : List Tok) : Bool := toks.all (·.shaped)

/-- A token of shape `upper` spelled `copy`, which raw formation never gives. -/
def copyTok : Tok := { shape := .upper, text := "copy", start := 0, stop := 4 }

/-- A token of shape `opname` spelled `entry`, which raw formation never
gives. -/
def entryTok : Tok := { shape := .opname, text := "entry", start := 0, stop := 5 }

-- The witnesses against `GrammarUnambiguous`, `RecognitionExact`'s
-- completeness and `AtomOnlyPositionsDeriveNoCall` over every token: an
-- unshaped token satisfies two terminal predicates that `laOverlap` calls
-- disjoint, a fixed atom and an external predicate.
#guard grammarTerms.contains (.fixed "copy") && !copyTok.shaped && satisfies copyTok (.fixed "copy") &&
  satisfies copyTok .typeid && !laOverlap (termIndex (.fixed "copy")) (termIndex .typeid)
#guard grammarTerms.contains (.fixed "entry") && !entryTok.shaped && satisfies entryTok (.fixed "entry") &&
  satisfies entryTok .opname && !laOverlap (termIndex (.fixed "entry")) (termIndex .opname)
-- The same spellings formed by raw formation are shaped.
#guard (toksOf "copy entry Copy x.wrap").all (·.shaped)

-- EX-1's tokens are shaped, so `ArmChoiceExact` at its nodes is not vacuous.
#guard match exDerived with
  | some (_, toks) => checkLexShaped toks && toks.length ≥ 200
  | none => false

/-! ## GIVE-1's witnesses -/

/-- A value conditional chain that delivers on its first branch and leaves
on the others. -/
def chained : String :=
  "fn f(c: Bool, d: Bool) -> r: u8 pure {\n  let x = if c {\n    give 1_u8;\n  } else if d {\n" ++
  "    return 2_u8;\n  } else {\n    return 3_u8;\n  }\n  return x;\n}\n"

-- The witness against the statement that counted every `value_if` as an
-- initializer: the chain's else-position conditional delivers on no path of
-- its own, while the chain is one initializer that GIVE-1 accepts.
#guard match derivedOf chained with
  | some (t, _) =>
    let fuel := (t.tokens.length + 1) * 128
    let ifs := t.subtrees.filter (·.prod == "value_if")
    (giveFailures t).isEmpty && ifs.length == 2 && (initializers t).length == 1 &&
      ifs.any (fun v => !pathsDeliver fuel v) && checkDelivery t
  | none => false

/-- A chain inside a loop inside a value conditional, whose second branch
breaks the loop. -/
def chainInLoop : String :=
  "fn f(a: Bool, b: Bool) -> r: u8 pure {\n  let x = if a {\n    loop {\n      let y = if a {\n" ++
  "        give 1_u8;\n      } else if b {\n        break;\n      } else {\n        give 3_u8;\n      }\n" ++
  "    }\n  } else {\n    give 2_u8;\n  }\n  return x;\n}\n"

-- The witness against the path judgment that took a binding's chain by its
-- conditional's blocks, two of the chain's three, so it missed the `break`.
#guard match derivedOf chainInLoop with
  | some (t, _) =>
    let fuel := (t.tokens.length + 1) * 128
    let chains := (t.subtrees.filterMap valueForm?).filter fun v => (v.kids.find? (·.prod == "value_if")).isSome
    chains.length == 1 &&
      chains.all (fun v => (formBlocks v).length == 2 && (initBranches fuel v).length == 3) &&
      checkDelivery t
  | none => false

/-- A leaf of punctuation. -/
def tk (s : String) : Tree := .leaf { shape := .punct, text := s, start := 0, stop := 0 }

/-- A tree no source derives: a block of 700 statements in four tokens. -/
def longTree : Tree :=
  .node "program" [.node "let_stmt" [.node "value_if"
    ([tk "{"] ++ List.replicate 700 (Tree.node "x" []) ++ [tk "}", tk "{", Tree.node "give_stmt" [], tk "}"])]]

-- The witness against the statement over every tree: on a tree no source
-- derives the fuel does not bound the block, so the path judgment sees no
-- path of it while the recursion finds the block open.
#guard
  let fuel := (longTree.tokens.length + 1) * 128
  (production? "x").isNone && reachableAfterLeaving longTree && !(giveFailures longTree).isEmpty &&
    (initializers longTree).all (pathsDeliver fuel) && deliveriesPlaced fuel false longTree

mutual
/-- A tree with each leaf's text replaced by `f` of it. -/
def respell (f : String → String) : Tree → Tree
  | .leaf t => .leaf { t with text := f t.text }
  | .node p kids => .node p (respellList f kids)

/-- `respell` of each tree of a list. -/
def respellList (f : String → String) : List Tree → List Tree
  | [] => []
  | k :: ks => respell f k :: respellList f ks
end

/-- The two binding names of an atomic statement spelled as braces: `aa` as
`{` and `bb` as `}`, each still a token of shape `lower`, which IDENT admits
by its shape [GRAM-1], so the tree is still a derivation. Raw formation never
gives such a token. -/
def braceNames (s : String) : String :=
  if s == "aa" then "{" else if s == "bb" then "}" else s

/-- A value conditional whose then-block ends in a loop around an atomic
statement of two bindings, whose block breaks the loop. -/
def braceLoop : String :=
  "fn f(c: Bool, p: u8, q: u8) -> r: u8 pure {\n  let x = if c {\n    loop {\n" ++
  "      atomic aa = &p, bb = &q {\n        break;\n      }\n    }\n  } else {\n    give 1_u8;\n  }\n" ++
  "  return x;\n}\n"

/-- A value conditional whose then-block delivers inside an atomic statement
of two bindings and then returns, and whose else-block returns; the binding
ends the body, since no path goes on after it. -/
def braceGive : String :=
  "fn f(c: Bool, p: u8, q: u8) -> r: u8 pure {\n  let x = if c {\n" ++
  "    atomic aa = &p, bb = &q {\n      give 1_u8;\n    }\n    return 2_u8;\n  } else {\n    return 3_u8;\n  }\n}\n"

-- The witnesses against `DeliveryRecursionExact` over tokens of any text.
-- With the binding names spelled as braces, the atomic statement's braced
-- blocks are its first place and then its statements, and the path judgment
-- reads the first, while `breaksTo` and `deliveries` read every child. In
-- `braceLoop` the recursion finds the loop's break and the branch open, and
-- the path judgment finds no path of the loop and accepts; in `braceGive` the
-- recursion counts the delivery, and the path judgment finds no delivering
-- path. Spelled as words, `checkDelivery` holds of both sources; spelled as
-- braces, their tokens are not all shaped, which the statement requires.
#guard match derivedOf braceLoop, derivedOf braceGive with
  | some (a, _), some (b, _) =>
    let wa := respell braceNames a
    let wb := respell braceNames b
    let fa := (wa.tokens.length + 1) * 128
    let fb := (wb.tokens.length + 1) * 128
    checkDelivery a && checkDelivery b &&
      reachableAfterLeaving wa && !(giveFailures wa).isEmpty &&
      (initializers wa).all (pathsDeliver fa) && deliveriesPlaced fa false wa &&
      reachableAfterLeaving wb && (giveFailures wb).isEmpty &&
      !(initializers wb).all (pathsDeliver fb) && deliveriesPlaced fb false wb &&
      (wa.tokens.filter (fun t => t.shape == .lower && (t.text == "{" || t.text == "}"))).length == 2 &&
      (wb.tokens.filter (fun t => t.shape == .lower && (t.text == "{" || t.text == "}"))).length == 2 &&
      !wa.tokens.all (·.shaped) && !wb.tokens.all (·.shaped)
  | _, _ => false

/-! ## Rendering -/

/-- Whether a tree's rendering forms tokens of the shapes and texts of a
list. -/
def formsAgain (t : Tree) (expected : List Tok) : Bool :=
  match formSegment 0 (bytesOf (rendering t)) with
  | .ok toks => tokKeys toks == tokKeys expected
  | .error _ => false

/-- `RenderLexes` on a tree: where its tokens are shaped and name no field by
a mode word, its rendering forms them again. -/
def checkRenderLexes (t : Tree) : Bool :=
  !(t.tokens.all (·.shaped)) || !modeStepFree t.tokens || formsAgain t t.tokens

/-- A field step named by a mode word. -/
def modeField : String := "fn f(x: P) -> r: u8 pure {\n  let y = x .wrap;\n  return y;\n}\n"

-- The witness against `RenderParseInverse` over every record: the source
-- derives, its rendering joins `x.wrap` into one operation name, so it forms
-- other tokens, and the rendering does not derive.
#guard match derivedOf modeField with
  | some (t, toks) =>
    !modeStepFree toks && (derivedOf (rendering t)).isNone && (toksOf (rendering t)).any (·.text == "x.wrap") &&
      !formsAgain t t.tokens
  | none => false

/-- Derived sources that are not canonical. -/
def uncanonical : List String := [
  "fn main() -> status: u8 pure {\n  let x  = 1_u8;\n  return x;\n}\n",
  "fn main() -> status: u8 pure {\nlet x = 1_u8;\n  return x;\n}\n",
  "fn main() -> status: u8 pure {\n  let x = 1_u8 ;\n  return x;\n}\n",
  "fn f(x: P) -> r: u8 pure {\n  let y = x .f;\n  return y;\n}\n"]

#guard match exDerived with
  | some (t, toks) => toks.all (·.shaped) && modeStepFree toks && checkRenderLexes t
  | none => false
#guard uncanonical.all fun src =>
  match derivedOf src with
  | some (t, toks) =>
    !canonical t (bytesOf src) && toks.all (·.shaped) && modeStepFree toks && checkRenderLexes t
  | none => false
-- A list of tokens other than the rendering's fails the comparison.
#guard match exDerived with
  | some (t, _) => formsAgain t t.tokens && !formsAgain t t.tokens.dropLast
  | none => false
-- The one pass over the lowered joints holds and agrees with the definitions
-- on these sources too.
#guard uncanonical.all fun src =>
  match loweredRecord (bytesOf src) with
  | some (toks, t, lt) => passHolds "program" t toks lt && walkAgrees toks lt
  | none => false

/-! ## The construct table, float literals and the rendering's derivation -/

/-- `ConstructTableTotal` on a derived tree: each construct form has exactly
one row of the construct table, whatever its callee resolves to. -/
def checkConstructTable (t : Tree) : Bool :=
  t.subtrees.all fun n =>
    (formOf n).isNone ||
      [CalleeClass.function, .operation, .construction, .exchange].all fun c => (rowsOf c n).length == 1

/-- The format, sign and value a float literal's shape spells, when its value
is not zero. -/
def floatValue? : LiteralShape → Option (FloatFmt × Bool × Ratio)
  | .float neg whole frac exp suffix =>
    match floatFormat? suffix with
    | none => none
    | some f =>
      let c := (whole ++ frac).foldl (fun n ch => n * 10 + (ch.toNat - '0'.toNat)) 0
      let e : Int := match exp with
        | none => 0
        | some (eneg, ds) =>
          let n : Int := ds.foldl (fun n ch => n * 10 + (ch.toNat - '0'.toNat)) 0
          if eneg then -n else n
      if c == 0 then none else some (f, neg, Ratio.ofDecimal c (e - frac.length))
  | _ => none

/-- `RoundBinaryExact` at a float literal's value: the bits `roundBinary`
gives it, the bits of the significands beside them, the least subnormal and
the largest finite value each agree with the rounding interval. -/
def checkRoundLiteral (t : Tok) : Bool :=
  match (literalShape? t).bind floatValue? with
  | none => true
  | some (f, neg, x) =>
    let top : FloatBits := { neg, m := pow2 f.prec - 1, q := f.emax - (f.prec - 1 : Nat) }
    let least : FloatBits := { neg, m := 1, q := f.qmin }
    let near := match roundBinary f neg x with
      | some b => [b, { b with m := b.m - 1 }, { b with m := b.m + 1 }]
      | none => []
    ((top :: least :: near).filter (·.m != 0)).all fun c => roundAgrees (fun b f x => b.holds f x) f neg x c

/-- Whether a token is a float literal of a nonzero value. -/
def isFloatLiteral (t : Tok) : Bool := ((literalShape? t).bind floatValue?).isSome

/-- The first half of `RenderParseInverse` on a record: where its tokens name
no field by a mode word, its rendering derives its tree again. -/
def checkRenderDerives (kind : RecordKind) (t : Tree) (toks : List Tok) : Bool :=
  !modeStepFree toks ||
    match judgeRecord kind (bytesOf (rendering t)) with
    | .derived t' _ => treeEq t'.erase t.erase
    | _ => false

#guard match exDerived with
  | some (t, toks) =>
    (t.subtrees.any fun n => (formOf n).isSome) && checkConstructTable t && checkRenderDerives .source t toks
  | none => false
#guard uncanonical.all fun src =>
  match judgeRecord .source (bytesOf src) with
  | .derived t toks => checkRenderDerives .source t toks
  | _ => false
#guard match derivedOf modeField with
  | some (t, toks) => checkRenderDerives .source t toks && !checkRenderDerives .source t (toks.filter (·.text != "."))
  | none => false
#guard
  let ts := toksOf "1.5_f64 0.1_f32 5.0e2_f64 1.0e-400_f64 1.0e400_f64 4503599627370509.5_f64 3.4028236e38_f32"
  ts.length == 7 && (ts.filter isFloatLiteral).length == 7 && ts.all checkRoundLiteral

end SyntaxStatementChecks
