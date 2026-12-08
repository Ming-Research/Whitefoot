import Whitefoot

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

/-- `FirstSound`, `FollowSound`, `ArmChoiceExact` and `DerivationStepsBounded`
at one node of a lowered tree whose tokens' lookahead sets are `sats`, the
node's first token at `p`: the node's lookahead lies in its symbol's
`FIRST_2`; what follows it may follow it; the recognizer's choice there is
its rule; what follows each nonterminal child may follow the child and lies
in the child's `FOLLOW_2`; and the recognizer's steps on it are fewer than
its tokens' fuel. -/
def nodeHolds (sats : List (List Nat)) (p : Nat) (lt : LTree) : Bool :=
  let n := lt.yield.length
  let pre := sats.take p
  let las := sats.drop (p + n)
  (symSet first2 lt.sym).has (lt.terms.take 2) && decide (lt.steps < (n + 1) * 4096) &&
    (match lt with
     | .leaf _ _ => true
     | .node r kids =>
       let a := (ruleAt r).1
       admissible a las &&
         chooseArm (pre ++ (LTree.yieldList kids).map tokSats ++ las).toArray a pre.length == some (ruleAt r).2 &&
         (splitsOf kids).all fun (_, k, k2) =>
           match k.sym with
           | .t _ => true
           | .n b => admissible b ((LTree.yieldList k2).map tokSats ++ las) && followHolds a b (LTree.termsList k2))

/-- The checks of the joints on a record's tokens and tree: the recognizer's
lowered tree is well formed and flattens to the derivation tree, and
`nodeHolds` holds at each of its nodes. -/
def loweredHolds (start : String) (t : Tree) (toks : List Tok) : Bool :=
  match loweredOf start toks with
  | some lt =>
    let sats := toks.map tokSats
    lt.wf && lt.sym == ISym.n (ntIndex start) && treeListEq lt.flatten [t] &&
      (nodesFrom 0 lt).all fun (p, n) => nodeHolds sats p n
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

/-! ## GIVE-1 -/

/-- `DeliveryRecursionExact` on a tree: where its statements are reachable,
the recursion finds no failure exactly when the path judgment does not. -/
def checkDelivery (t : Tree) : Bool :=
  let fuel := (t.tokens.length + 1) * 128
  !reachableAfterLeaving t ||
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

end SyntaxStatementChecks
