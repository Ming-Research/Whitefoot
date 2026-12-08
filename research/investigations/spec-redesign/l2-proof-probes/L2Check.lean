import Whitefoot

/-!
# Checks of part L2's statements before their proofs

Research probes of item 504. Each `#eval` fails with the values it computed,
so that the summary of the failed build shows them.
-/

namespace L2Check

open Kernel

/-- Fails with the text, so that the build's summary shows it. -/
def report (s : String) : IO Unit := throw (IO.userError s)

def flag (b : Bool) : String := if b then "1" else "0"

def cut (n : Nat) (s : String) : String := charsText (s.toList.take n)

/-! ## Float literals -/

def legalNum (s : String) : Bool :=
  match numericShape s with
  | some sh => sh.legal
  | none => false

def denotes (s : String) : Option (String × Bool × Option FloatBits) :=
  (numericShape s).bind floatDenotes

#eval report ("F1 " ++
  flag (legalNum "4503599627370510.0_f64") ++ flag (legalNum "4503599627370509.5_f64") ++
  flag (denotes "4503599627370510.0_f64" == denotes "4503599627370509.5_f64") ++ " " ++
  flag (legalNum "10000000000000001.1_f64") ++ flag (legalNum "10000000000000002.0_f64") ++
  flag (denotes "10000000000000001.1_f64" == denotes "10000000000000002.0_f64") ++ " " ++
  flag (legalNum "16777215.5_f32") ++ flag (legalNum "16777216.0_f32") ++
  flag (legalNum "9007199254740991.5_f64") ++ flag (legalNum "9007199254740993.1_f64") ++
  flag (legalNum "9007199254740994.0_f64"))

/-- `canonicalFloat` with the candidates of the fewest digits and of up to
`extra` more. -/
def canonicalWide (f : FloatFormat) (b : FloatBits) (extra : Nat) : List Char :=
  let sign := if b.neg then ['-'] else []
  if b.m == 0 then sign ++ ['0', '.', '0']
  else
    let boundary := b.m == pow2 (f.precision - 1) && b.q > f.qmin
    let lo := if boundary then Ratio.ofBinary (4 * b.m - 1) (b.q - 2) else Ratio.ofBinary (2 * b.m - 1) (b.q - 1)
    let hi := Ratio.ofBinary (2 * b.m + 1) (b.q - 1)
    let closed := b.m % 2 == 0
    let v := Ratio.ofBinary b.m b.q
    let g0 : Int := ((decimalDigits v.num).length : Int) - ((decimalDigits v.den).length : Int)
    let d := floorLog (fun g => Ratio.ofDecimal 1 g) v g0
    let k0 := ((List.range 40).find? (fun k => !(decimalsIn lo hi closed d (k + 1)).isEmpty)).getD 0
    let cands := (List.range (extra + 1)).flatMap fun j => decimalsIn lo hi closed d (k0 + 1 + j)
    let pick := fun (acc : Option (List Char)) (s : List Char) =>
      match acc with
      | none => some s
      | some a => if spellingBefore s a then some s else some a
    let best := cands.foldl (fun (acc : Option (List Char)) (c : List Char × Int) =>
      pick (pick acc (plainSpelling c.1 c.2)) (sciSpelling c.1 c.2)) none
    sign ++ best.getD []

def fmt64 : FloatFormat := ⟨53, -1022, 1023⟩
def fmt32 : FloatFormat := ⟨24, -126, 127⟩

/-- The values `(base + j) * 2 ^ q` whose model spelling differs from the wide
one: how many, and the first with both spellings. -/
def floatFamily (f : FloatFormat) (q : Int) (base count extra : Nat) : String :=
  let bad := (List.range count).filterMap fun j =>
    let b : FloatBits := ⟨false, base + j, q⟩
    let a := canonicalFloat f b
    let w := canonicalWide f b extra
    if a == w then none else some (charsText a ++ "|" ++ charsText w)
  toString bad.length ++ " " ++ bad.head?.getD "-"

#eval report ("W1 fmt64 2^52+j: " ++ floatFamily fmt64 0 (2 ^ 52) 300 3)
#eval report ("W2 fmt64 2^53+2j: " ++ floatFamily fmt64 1 (2 ^ 52) 200 3)
#eval report ("W3 fmt64 1e16+2j: " ++ floatFamily fmt64 1 5000000000000000 200 3)
#eval report ("W4 fmt32 2^23+j: " ++ floatFamily fmt32 0 (2 ^ 23) 300 3 ++ "; 2^24+2j: " ++
  floatFamily fmt32 1 (2 ^ 23) 200 3 ++ "; 1e8+8j: " ++ floatFamily fmt32 3 12500000 150 3)

/-! ## Recognition from a production that is no start -/

def toksOf (s : String) : List Tok :=
  match formSegment 0 (bytesOf s) with
  | .ok ts => ts
  | .error _ => []

def derived (start s : String) : String :=
  match derive start (toksOf s) with
  | .ok n => "ok:" ++ n.prod
  | .error e => "err:" ++ cut 24 e.what

#eval report ("R1 " ++ derived "expr" "x" ++ " " ++ derived "if_stmt" "if c {\n}" ++ " " ++
  derived "stmt#" "let x = 1_u8;" ++ " " ++ derived "atom" "x" ++ " " ++ derived "program" "" ++ " " ++
  derived "graph_segment" "" ++ " " ++ derived "nosuch" "x")

/-! ## Delivery -/

def treeOf (src : String) : Option Tree :=
  match judgeRecord .source (bytesOf src) with
  | .derived t _ => some t
  | _ => none

/-- Reachable, no GIVE-1 failure, every initializer's paths deliver, deliveries placed. -/
def deliveryBits (t : Tree) : String :=
  let fuel := (t.tokens.length + 1) * 128
  flag (reachableAfterLeaving t) ++ flag ((giveFailures t).isEmpty) ++
    flag ((initializers t).all (pathsDeliver fuel)) ++ flag (deliveriesPlaced fuel false t)

def deliveryOf (src : String) : String :=
  match treeOf src with
  | some t => deliveryBits t
  | none => "underived"

def chained : String :=
  "fn f(c: Bool, d: Bool) -> r: u8 pure {\n  let x = if c {\n    give 1_u8;\n  } else if d {\n    return 2_u8;\n  } else {\n    return 3_u8;\n  }\n  return x;\n}\n"

def chainInLoop : String :=
  "fn f(a: Bool, b: Bool) -> r: u8 pure {\n  let x = if a {\n    loop {\n      let y = if a {\n        give 1_u8;\n      } else if b {\n        break;\n      } else {\n        give 3_u8;\n      }\n    }\n  } else {\n    give 2_u8;\n  }\n  return x;\n}\n"

def tk (s : String) : Tree := .leaf { shape := .punct, text := s, start := 0, stop := 0 }

def longTree : Tree :=
  .node "program" [.node "let_stmt" [.node "value_if"
    ([tk "{"] ++ List.replicate 700 (Tree.node "x" []) ++ [tk "}", tk "{", Tree.node "give_stmt" [], tk "}"])]]

#eval report ("D1 chained " ++ deliveryOf chained ++ " chainInLoop " ++ deliveryOf chainInLoop ++
  " longTree " ++ deliveryBits longTree)

/-! ## The rendering of a field named by a mode word -/

def renderOf (src : String) : String :=
  match judgeRecord .source (bytesOf src) with
  | .derived t _ =>
    let again := match judgeRecord .source (bytesOf (rendering t)) with
      | .derived t' _ => "derived:" ++ flag (t'.tokens.map (·.text) == t.tokens.map (·.text))
      | .segment fs => "segment:" ++ String.join ((fs.flatten.map (·.what)).map (cut 30))
      | .complete f => "complete:" ++ cut 30 f.what
    again ++ " canon:" ++ flag (canonical t (bytesOf src))
  | _ => "underived"

#eval report ("P1 x.wrap: " ++
  renderOf "fn f(x: P) -> r: u8 pure {\n  let y = x .wrap;\n  return y;\n}\n" ++ "; x.len: " ++
  renderOf "fn f(x: P) -> r: u8 pure {\n  let y = x .len;\n  return y;\n}\n" ++ "; a.b.sat: " ++
  renderOf "fn f(x: P) -> r: u8 pure {\n  let y = x.b .sat;\n  return y;\n}\n")

/-! ## The grammar's numbers -/

def leftCorners : List ISym → List Nat
  | [] => []
  | .t _ :: _ => []
  | .n b :: rest => b :: (if (first2.getD b F2.empty).eps then leftCorners rest else [])

def leftEdges : List (Nat × Nat) :=
  iRules.toList.flatMap fun r => (leftCorners r.2).map fun b => (r.1, b)

def rankStep (r : Array Nat) : Array Nat :=
  leftEdges.foldl (fun acc e => acc.modify e.1 fun x => max x (r.getD e.2 0 + 1)) r

def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => iter f n (f x)

def nullable (a : Nat) : Bool := (first2.getD a F2.empty).eps

def allNullable (rhs : List ISym) : Bool :=
  rhs.all fun s => match s with
    | .t _ => false
    | .n b => nullable b

def epsStep (e : Array Nat) : Array Nat :=
  iRules.toList.foldl (fun acc r =>
    if allNullable r.2 then
      let c := r.2.foldl (fun n s => match s with
        | .t _ => n
        | .n b => n + e.getD b 0) 2
      acc.modify r.1 fun x => max x c
    else acc) e

def rounds (step : Array F2 → Array F2) : Nat → Nat → Array F2 → Nat
  | 0, n, _ => n
  | fuel + 1, n, x =>
    let y := step x
    if y == x then n else rounds step fuel (n + 1) y

def followNonempty (a : Nat) : Bool :=
  let f := follow2.getD a F2.empty
  f.eps || f.one != 0 || f.two.any (· != 0)

def zeroTable (n : Nat) : Array Nat := Array.replicate n 0

#eval
  let n := ntNames.length
  let rank := iter rankStep 400 (zeroTable n)
  let eps := iter epsStep 400 (zeroTable n)
  let maxRank := rank.foldl max 0
  let maxEps := eps.foldl max 0
  let maxRhs := iRules.foldl (fun m r => max m r.2.length) 0
  let c := 2 + (maxRhs - 1) * maxEps
  report ("G1 productions " ++ toString grammar.length ++ " rules " ++ toString bnf.length ++
    " nts " ++ toString n ++ " nLa " ++ toString nLa ++ " maxRhs " ++ toString maxRhs ++
    " nullable " ++ toString ((List.range n).filter nullable).length ++
    " maxRank " ++ toString maxRank ++ " stable " ++ flag (rankStep rank == rank) ++
    " maxEps " ++ toString maxEps ++ " stable " ++ flag (epsStep eps == eps) ++
    " K " ++ toString (c * (maxRank + 1) + 2))

#eval
  let n := ntNames.length
  let followInit := startNames.foldl (fun acc s => acc.set! (ntIndex s) endEnd) (Array.replicate n F2.empty)
  let atomOccurrences := (grammar.foldl (fun acc p => acc ++ p.rhs.atoms) []).length
  report ("G2 firstRounds " ++ toString (rounds firstStep 3000 0 (Array.replicate n F2.empty)) ++
    " followRounds " ++ toString (rounds followStep 3000 0 followInit) ++
    " followNonemptyProductions " ++
      flag ((List.range n).all fun a => !(ntIsProduction.getD a false) || followNonempty a) ++
    " followNonemptyAll " ++ flag ((List.range n).all followNonempty) ++
    " atoms " ++ toString fixedAtoms.length ++ " of " ++ toString atomOccurrences ++
    " symbols " ++ toString (iRules.foldl (fun m r => m + r.2.length) 0))

/-! ## The worked example's steps and depth -/

partial def depth : Tree → Nat
  | .leaf _ => 0
  | .node _ kids => 1 + (kids.map depth).foldl max 0

def enough (arr : Array Tok) (sats : Array (List Nat)) (fuel : Nat) : Bool :=
  match recognize arr sats fuel [.sym (.n (ntIndex "program"))] 0 [] with
  | .ok _ => true
  | .error _ => false

/-- The least fuel that recognizes, between `lo`, which does not, and `hi`,
which does. -/
def minFuel (arr : Array Tok) (sats : Array (List Nat)) : Nat → Nat → Nat → Nat
  | 0, _, hi => hi
  | k + 1, lo, hi =>
    if lo + 1 ≥ hi then hi
    else
      let mid := (lo + hi) / 2
      if enough arr sats mid then minFuel arr sats k lo mid else minFuel arr sats k mid hi

#eval
  match judgeRecord .source workedExample with
  | .derived t toks =>
    let arr := toks.toArray
    let sats := arr.map tokSats
    report ("E1 tokens " ++ toString toks.length ++ " bytes " ++ toString workedExample.length ++
      " minFuel " ++ toString (minFuel arr sats 64 0 ((arr.size + 1) * 4096)) ++
      " depth " ++ toString (depth t) ++ " subtrees " ++ toString t.subtrees.length)
  | _ => report "E1 underived"

/-! ## The lexical and segment statements on every short byte string -/

def tokKey (t : Tok) : Shape × String × Nat × Nat := (t.shape, t.text, t.start, t.stop)

def losslessOk (pos : Nat) (bs : Bytes) : Bool :=
  match formSegment pos bs with
  | .error _ => true
  | .ok toks =>
    toks.all (fun t => pos ≤ t.start && t.start < t.stop && t.stop ≤ pos + bs.length &&
      bytesOf t.text == (bs.drop (t.start - pos)).take (t.stop - t.start)) &&
    (toks.zip (toks.drop 1)).all (fun ab => ab.1.stop ≤ ab.2.start) &&
    (List.range bs.length).all (fun i =>
      toks.any (fun t => t.start ≤ pos + i && pos + i < t.stop) || bs[i]? == some 0x20 || bs[i]? == some 0x0A)

def deterministicOk (pos : Nat) (bs : Bytes) : Bool :=
  let a := formSegment pos bs
  let z := formSegment 0 bs
  a.toOption.map (·.map tokKey) == z.toOption.map (·.map (fun t => tokKey (shiftTok pos t))) &&
    a.toBool == z.toBool

def partitionOk (kind : RecordKind) (bs : Bytes) : Bool :=
  let ss := segments kind bs
  !ss.isEmpty && ss.head?.map (·.1) == some 0 && ss.getLast?.map (·.2) == some bs.length &&
    (List.range ss.length).all (fun i =>
      i + 1 ≥ ss.length || (ss.getD i (0, 0)).2 == (ss.getD (i + 1) (0, 0)).1) &&
    (bs.isEmpty || ss.all (fun s => s.1 < s.2))

def localOk (kind : RecordKind) (pos : Nat) (bs : Bytes) : Bool :=
  (judgeSegment kind pos bs).1.isEmpty == (judgeSegment kind 0 bs).1.isEmpty

def strs (alpha : List Bytes) : Nat → List Bytes
  | 0 => [[]]
  | n + 1 => (strs alpha n).flatMap fun s => alpha.map (· ++ s)

def upTo (alpha : List Bytes) (n : Nat) : List Bytes := (List.range (n + 1)).flatMap (strs alpha)

def failing (xs : List Bytes) (ok : Bytes → Bool) : String :=
  let bad := xs.filter (fun b => !ok b)
  toString bad.length ++ (match bad.head? with
    | some b => " " ++ toString b
    | none => "")

/-- Every string of at most four of these bytes. -/
def byteStrings : List Bytes :=
  upTo ([0x61, 0x2E, 0x20, 0x0A, 0x31, 0x2D, 0x22, 0x27, 0x5C, 0x40, 0x65, 0x2B, 0x5F, 0x41, 0x2F, 0x3D, 0xC3, 0xA9].map ([·])) 4

/-- Every string of at most four of these pieces. -/
def pieceStrings : List Bytes :=
  upTo (["fn", "a", " ", "\n", ";", "x", "pkg", "entry", "1", "wrap", ".", "program"].map bytesOf) 4

#eval report ("S1 strings " ++ toString byteStrings.length ++ " lossless@5 " ++ failing byteStrings (losslessOk 5) ++
  " lossless@0 " ++ failing byteStrings (losslessOk 0) ++ " deterministic@7 " ++ failing byteStrings (deterministicOk 7))

#eval report ("S2 localSource@3 " ++ failing byteStrings (localOk .source 3) ++
  " localGraph@3 " ++ failing byteStrings (localOk .graph 3) ++
  " partSource " ++ failing byteStrings (partitionOk .source) ++
  " partGraph " ++ failing byteStrings (partitionOk .graph))

#eval report ("S3 pieces " ++ toString pieceStrings.length ++ " partSource " ++ failing pieceStrings (partitionOk .source) ++
  " partGraph " ++ failing pieceStrings (partitionOk .graph) ++
  " localSource@9 " ++ failing pieceStrings (localOk .source 9) ++
  " localGraph@9 " ++ failing pieceStrings (localOk .graph 9) ++
  " lossless@2 " ++ failing pieceStrings (losslessOk 2))

/-! ## Integer match arms -/

def armLists : Nat → List (List (Option Int))
  | 0 => [[]]
  | n + 1 => (armLists n).flatMap fun l => ([none, some 0, some 1, some 2] : List (Option Int)).map (· :: l)

def sel (arms : List (Option Int)) (v : Int) (i : Nat) : Bool :=
  arms[i]? == some (some v) || (arms[i]? == some none && !arms.contains (some v))

def matchOk (arms : List (Option Int)) : Bool :=
  !admittedArmSet arms || ([0, 1, 2, 3] : List Int).all fun v =>
    let hits := (List.range arms.length).filter (sel arms v)
    hits.length ≤ 1 && (!(arms.contains none || arms.contains (some v)) || hits.length == 1)

#eval report ("M1 armLists " ++
  toString (((List.range 6).flatMap armLists).filter (fun a => !matchOk a)).length)

end L2Check
