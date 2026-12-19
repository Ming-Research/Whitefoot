import Whitefoot.SyntaxProof.Embedded

/-!
# The certificates of the grammar's shape

Two certificates, computed as native code when this file is elaborated
(`nats%`) and inserted as literal numbers, and the checks the kernel runs on
them over the literal lowered rules of `SyntaxProof/Embedded.lean`. Nothing
here is trusted: `SyntaxProof/Shape.lean` derives `DerivationStepsBounded`
and `GrammarFollowsInhabited` from the two checks alone.

- The steps certificate gives each nonterminal whether it derives the empty
  string, a bound on the steps of such a derivation, and a rank; a terminal's
  rank is 4095. Each lowered rule is checked so that a tree of `n > 0` tokens
  takes at most `4096 * n` steps less its symbol's rank, and a tree of no
  token at most its nonterminal's bound, which is below 4096.
- The follow certificate gives each nonterminal a string of its `FIRST_2`
  and a string of its `FOLLOW_2`, each with an order: the `FIRST_2` string
  comes from a lowered rule of the nonterminal whose nonterminals come
  earlier, and the `FOLLOW_2` string from a start production or from a rule
  whose left side comes earlier.

The checks read packed numbers and pass each rule once, as "What the kernel
evaluates" of `research/investigations/spec-redesign/LEAN-L2.md` found the
kernel fast at; its row 871 names the piece's statements.
-/

namespace Kernel

/-! ## Computing the certificates -/

/-- Whether a symbol is a nonterminal flagged in `nul`. -/
private def certSymNul (nul : Array Bool) : ISym → Bool
  | .t _ => false
  | .n b => nul.getD b false

/-- The empty-derivation bound of a symbol under `e`; a terminal's is 0. -/
private def certSymEps (e : Array Nat) : ISym → Nat
  | .t _ => 0
  | .n b => e.getD b 0

/-- The rank of a symbol under `rk`; a terminal's is 4095. -/
private def certSymRank (rk : Array Nat) : ISym → Nat
  | .t _ => 4095
  | .n b => rk.getD b 4095

/-- The nonterminals that derive the empty string: the least set that holds
the left side of each rule whose right side is all such nonterminals. -/
private def certNullable (rules : List (Nat × List ISym)) (n : Nat) : Array Bool := Id.run do
  let mut nul := Array.replicate n false
  for _ in [0:n + 1] do
    let mut changed := false
    for (a, rhs) in rules do
      if !nul.getD a false && rhs.all (certSymNul nul) then
        nul := nul.set! a true
        changed := true
    if !changed then break
  return nul

/-- The least empty-derivation bounds with `2 + Σ e(rhs) ≤ e(a)` for each
rule whose right side is all nullable nonterminals. -/
private def certEps (rules : List (Nat × List ISym)) (nul : Array Bool) (n : Nat) : Array Nat := Id.run do
  let mut e := Array.replicate n 0
  for _ in [0:n + 1] do
    let mut changed := false
    for (a, rhs) in rules do
      if rhs.all (certSymNul nul) then
        let v := 2 + rhs.foldl (fun t s => t + certSymEps e s) 0
        if e.getD a 0 < v then
          e := e.set! a v
          changed := true
    if !changed then break
  return e

/-- The greatest ranks, at most 4095, with `R(a) + 2 + Σ e(others) ≤ R(s)`
for each position `s` of a rule whose other positions are all nullable. -/
private def certRank (rules : List (Nat × List ISym)) (nul : Array Bool) (e : Array Nat) (n : Nat) :
    Array Nat := Id.run do
  let mut rk := Array.replicate n 4095
  for _ in [0:n + 1] do
    let mut changed := false
    for (a, rhs) in rules do
      for j in [0:rhs.length] do
        let others := rhs.take j ++ rhs.drop (j + 1)
        if others.all (certSymNul nul) then
          let cost := 2 + others.foldl (fun t s => t + certSymEps e s) 0
          let v := certSymRank rk (rhs.getD j (.t 0)) - cost
          if v < rk.getD a 4095 then
            rk := rk.set! a v
            changed := true
    if !changed then break
  return rk

/-- The first two symbols of strings one after the other. -/
private def certCat (strs : List (List Nat)) : List Nat :=
  strs.foldr (fun s acc => (s ++ acc).take 2) []

/-- The certified `FIRST_2` string of a symbol, when it has one. -/
private def certFirstSym (w : Array (Option (List Nat × Nat))) : ISym → Option (List Nat)
  | .t x => some [x]
  | .n c => (w.getD c none).map (·.1)

/-- Each nonterminal's `FIRST_2` string and order: in round `k`, each
nonterminal with none takes the string of the first of its rules whose
nonterminals had one before the round, and the order `k`. -/
private def certFirst (rules : List (Nat × List ISym)) (n : Nat) : Array (Option (List Nat × Nat)) := Id.run do
  let mut w : Array (Option (List Nat × Nat)) := Array.replicate n none
  for round in [1:n + 2] do
    let prev := w
    let mut changed := false
    for (a, rhs) in rules do
      if (w.getD a none).isNone then
        if let some strs := rhs.mapM (certFirstSym prev) then
          w := w.set! a (some (certCat strs, round))
          changed := true
    if !changed then break
  return w

/-- Each nonterminal's `FOLLOW_2` string and order: a start production's is
`SOURCE_END` twice, of order 0; in round `k`, each nonterminal with none takes,
from the first position of a rule whose left side had one before the round,
the first two symbols of what follows the position and then that string, and
the order `k`. -/
private def certFollow (rules : List (Nat × List ISym)) (n : Nat) (starts : List Nat) (eof : Nat)
    (fw : Array (Option (List Nat × Nat))) : Array (Option (List Nat × Nat)) := Id.run do
  let mut w : Array (Option (List Nat × Nat)) := Array.replicate n none
  for s in starts do
    w := w.set! s (some ([eof, eof], 0))
  for round in [1:n + 2] do
    let prev := w
    let mut changed := false
    for (a, rhs) in rules do
      if let some (wa, _) := prev.getD a none then
        for j in [0:rhs.length] do
          if let .n b := rhs.getD j (.t 0) then
            if (w.getD b none).isNone then
              let post := (rhs.drop (j + 1)).map fun s => ((certFirstSym fw s).getD [])
              w := w.set! b (some ((certCat post ++ wa).take 2, round))
              changed := true
    if !changed then break
  return w

/-- Numbers as one number, `w` bits each, the first lowest. -/
private def certPack (w : Nat) : List Nat → Nat
  | [] => 0
  | v :: vs => v + 2 ^ w * certPack w vs

/-- A string of at most two symbols below 256 as a number: its length, then
each symbol in eight bits. -/
private def certStrCode : List Nat → Nat
  | [] => 0
  | [x] => 1 + 4 * x
  | [x, y] => 2 + 4 * x + 1024 * y
  | _ => 3

/-- The numbers of both certificates, in the order `shapeCertNats`
describes. -/
private def certNats : List Nat :=
  let rules := iRules.toList
  let n := ntNames.length
  let nul := certNullable rules n
  let e := certEps rules nul n
  let rk := certRank rules nul e n
  let fw := certFirst rules n
  let gw := certFollow rules n (startNames.map ntIndex) eofIndex fw
  let ns := List.range n
  [n,
   certPack 1 (ns.map fun a => if nul.getD a false then 1 else 0),
   certPack 16 (ns.map fun a => e.getD a 0),
   certPack 16 (ns.map fun a => rk.getD a 4095),
   rk.foldl min 4095,
   certPack 32 (ns.map fun a => ((fw.getD a none).map fun p => certStrCode p.1).getD 0),
   certPack 16 (ns.map fun a => ((fw.getD a none).map (·.2)).getD 0),
   certPack 16 (ns.map fun a => ((gw.getD a none).map fun p => p.1.headD 0 + 256 * p.1.getD 1 0).getD 0),
   certPack 16 (ns.map fun a => ((gw.getD a none).map (·.2)).getD 0)]

/-! ## The certificates -/

/-- The numbers of both certificates, computed as this file is elaborated:
the number of nonterminals; the mask of those that derive the empty string;
their empty-derivation bounds and their ranks, 16 bits each; the least rank;
each nonterminal's `FIRST_2` string, 32 bits each, and its order, 16 bits
each; its `FOLLOW_2` string and its order, 16 bits each. -/
def shapeCertNats : List Nat := nats% certNats

/-- The number at a position of a list, or 0 past its end. -/
def shapeNth : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, i + 1 => shapeNth xs i

/-- Field `i` of a number whose fields are `w` bits wide, the first lowest. -/
def shapeField (tbl w i : Nat) : Nat := (tbl >>> (w * i)) % 2 ^ w

/-- The number of nonterminals the certificates describe. -/
def shapeNts : Nat := shapeNth shapeCertNats 0

/-- Whether a nonterminal derives the empty string, as the steps
certificate gives it. -/
def shapeNul (a : Nat) : Bool := Nat.testBit (shapeNth shapeCertNats 1) a

/-- The bound the steps certificate gives the steps of a nonterminal's
derivation of no token. -/
def shapeEps (a : Nat) : Nat := shapeField (shapeNth shapeCertNats 2) 16 a

/-- The rank the steps certificate gives a symbol; a terminal's is 4095. -/
def shapeRank : ISym → Nat
  | .t _ => 4095
  | .n a => shapeField (shapeNth shapeCertNats 3) 16 a

/-- The least rank the steps certificate gives. -/
def shapeRlo : Nat := shapeNth shapeCertNats 4

/-- The string of at most two symbols a number stands for: its length, then
each symbol in eight bits. -/
def shapeStrOf (code : Nat) : List Nat := [code / 4 % 256, code / 1024 % 256].take (code % 4)

/-- The string of a nonterminal's `FIRST_2` the follow certificate gives. -/
def shapeFirstStr (c : Nat) : List Nat := shapeStrOf (shapeField (shapeNth shapeCertNats 5) 32 c)

/-- The order the follow certificate gives a nonterminal's `FIRST_2`
string. -/
def shapeFirstOrd (c : Nat) : Nat := shapeField (shapeNth shapeCertNats 6) 16 c

/-- The string of a nonterminal's `FOLLOW_2` the follow certificate gives. -/
def shapeFollowStr (b : Nat) : List Nat :=
  [shapeField (shapeNth shapeCertNats 7) 16 b % 256, shapeField (shapeNth shapeCertNats 7) 16 b / 256]

/-- The order the follow certificate gives a nonterminal's `FOLLOW_2`
string. -/
def shapeFollowOrd (b : Nat) : Nat := shapeField (shapeNth shapeCertNats 8) 16 b

/-! ## The steps check -/

/-- Whether every symbol of a list is a nonterminal that derives the empty
string. -/
def shapeAllNul : List ISym → Bool
  | [] => true
  | .t _ :: _ => false
  | .n b :: rest => shapeNul b && shapeAllNul rest

/-- The empty-derivation bounds of a list's nonterminals, added up. -/
def shapeSumEps : List ISym → Nat
  | [] => 0
  | .t _ :: rest => shapeSumEps rest
  | .n b :: rest => shapeEps b + shapeSumEps rest

/-- The empty-derivation bounds of a list's nonterminals that derive the
empty string, added up. -/
def shapeSumNulEps : List ISym → Nat
  | [] => 0
  | .t _ :: rest => shapeSumNulEps rest
  | .n b :: rest => (if shapeNul b then shapeEps b else 0) + shapeSumNulEps rest

/-- Whether each position of a right side, after the positions `pre`, whose
other positions all derive the empty string, has a rank at least the rule's
left side's rank `ra`, two, and the other positions' bounds. -/
def shapeUnits (ra : Nat) : List ISym → List ISym → Bool
  | _, [] => true
  | pre, s :: post =>
    (!(shapeAllNul pre && shapeAllNul post) ||
        decide (ra + 2 + shapeSumEps pre + shapeSumEps post ≤ shapeRank s)) &&
      shapeUnits ra (pre ++ [s]) post

/-- The steps check of a lowered rule: a right side of nullable nonterminals
makes the left side nullable with a bound below 4096 and at least two more
than theirs; each position whose others are nullable passes `shapeUnits`; the
left side's rank, two and the nullable positions' bounds are at most twice the
least rank; and no position's rank is below the least. -/
def shapeRuleSteps (a : Nat) (rhs : List ISym) : Bool :=
  (!shapeAllNul rhs || (shapeNul a && (decide (2 + shapeSumEps rhs ≤ shapeEps a) && decide (shapeEps a ≤ 4095)))) &&
    (shapeUnits (shapeRank (.n a)) [] rhs &&
      (decide (shapeRank (.n a) + 2 + shapeSumNulEps rhs ≤ 2 * shapeRlo) &&
        rhs.all fun s => decide (shapeRlo ≤ shapeRank s)))

/-- The steps check of every literal lowered rule. -/
def shapeStepsCertOk : Bool := rulesLit.all fun r => shapeRuleSteps r.1 r.2

/-- The kernel's run of the steps check. -/
theorem stepsCert_ok : shapeStepsCertOk = true := by decide +kernel

/-! ## The follow check -/

/-- A symbol's string under the follow certificate: a terminal itself, a
nonterminal its `FIRST_2` string. -/
def shapeSymStr : ISym → List Nat
  | .t x => [x]
  | .n c => shapeFirstStr c

/-- The first two symbols of a list's strings one after the other. -/
def shapeSeqStr : List ISym → List Nat
  | [] => []
  | s :: rest => (shapeSymStr s ++ shapeSeqStr rest).take 2

/-- Whether a symbol is a lookahead symbol or a nonterminal the certificate
describes. -/
def shapeSymGood : ISym → Bool
  | .t x => decide (x < nLaLit)
  | .n c => decide (c < shapeNts)

/-- Whether a rule's left side and every symbol of its right side are
`shapeSymGood`. -/
def shapeRuleGood (a : Nat) (rhs : List ISym) : Bool :=
  decide (a < shapeNts) && rhs.all shapeSymGood

/-- Whether a symbol is a terminal or a nonterminal whose `FIRST_2` order is
below `o`. -/
def shapeBefore (o : Nat) : ISym → Bool
  | .t _ => true
  | .n c => decide (shapeFirstOrd c < o)

/-- Whether a rule gives its left side's `FIRST_2` string from earlier
strings. -/
def shapeFirstRule (a : Nat) (rhs : List ISym) : Bool :=
  decide (shapeFirstStr a = shapeSeqStr rhs) && rhs.all (shapeBefore (shapeFirstOrd a))

/-- Whether a nonterminal `b` of a rule of `a`, followed by `post`, takes its
`FOLLOW_2` string from what follows it and `a`'s earlier string. -/
def shapeFollowRule (a b : Nat) (post : List ISym) : Bool :=
  decide (shapeFollowStr b = (shapeSeqStr post ++ shapeFollowStr a).take 2) &&
    decide (shapeFollowOrd a < shapeFollowOrd b)

/-- The left sides of the rules that pass `shapeFirstRule`, added to `acc`
and passed to `k`. -/
def shapeFirstPassK {α : Type} (acc : List Nat) : List (Nat × List ISym) → (List Nat → α) → α
  | [], k => k acc
  | r :: rs, k =>
    match shapeFirstRule r.1 r.2 with
    | true => shapeFirstPassK (r.1 :: acc) rs k
    | false => shapeFirstPassK acc rs k

/-- The nonterminals of the positions of a rule of `a` that pass
`shapeFollowRule`, added to `acc` and passed to `k`. -/
def shapeFollowSplitsK {α : Type} (a : Nat) (acc : List Nat) : List ISym → (List Nat → α) → α
  | [], k => k acc
  | .t _ :: post, k => shapeFollowSplitsK a acc post k
  | .n b :: post, k =>
    match shapeFollowRule a b post with
    | true => shapeFollowSplitsK a (b :: acc) post k
    | false => shapeFollowSplitsK a acc post k

/-- The nonterminals of the positions of the rules that pass
`shapeFollowRule`, added to `acc` and passed to `k`. -/
def shapeFollowPassK {α : Type} (acc : List Nat) : List (Nat × List ISym) → (List Nat → α) → α
  | [], k => k acc
  | r :: rs, k => shapeFollowSplitsK r.1 acc r.2 fun acc' => shapeFollowPassK acc' rs k

/-- Whether a number is in a list. -/
def shapeMem (c : Nat) : List Nat → Bool
  | [] => false
  | x :: xs => Nat.beq c x || shapeMem c xs

/-- The start productions whose certified `FOLLOW_2` string is `SOURCE_END`
twice. -/
def shapeFollowStart : List Nat :=
  startsLit.filter fun s => decide (shapeFollowStr s = [nLaLit - 1, nLaLit - 1])

/-- The follow check: the certificate describes every nonterminal; every rule
is `shapeRuleGood`; every certified string is of lookahead symbols; and every
nonterminal's `FIRST_2` and `FOLLOW_2` strings are given by some rule or, for
`FOLLOW_2`, by a start production. -/
def shapeFollowCertOk : Bool :=
  decide (shapeNts = namesLit.length) &&
    ((rulesLit.all fun r => shapeRuleGood r.1 r.2) &&
      (((List.range shapeNts).all fun c =>
          (shapeFirstStr c).all (fun x => decide (x < nLaLit)) &&
            (shapeFollowStr c).all (fun x => decide (x < nLaLit))) &&
        (shapeFirstPassK [] rulesLit (fun fa => (List.range shapeNts).all fun c => shapeMem c fa) &&
          shapeFollowPassK shapeFollowStart rulesLit (fun ga => (List.range shapeNts).all fun c => shapeMem c ga))))

/-- The kernel's run of the follow check. -/
theorem followCert_ok : shapeFollowCertOk = true := by decide +kernel

end Kernel
