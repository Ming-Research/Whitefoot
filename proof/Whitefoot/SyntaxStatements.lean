import Whitefoot.Forms
import Whitefoot.Example

/-!
# The statements of part L2

The sentences of chapters 3 and 4 that state a consequence of the lexical
structure, the grammar or the construct table rather than a definition, each
written as a closed `Prop`. `theorems.txt` lists each with its part and
whether it is proved; `lake exe theorems` checks the list against this
library.
-/

namespace Kernel

/-- A token with its range moved `d` bytes on. -/
def shiftTok (d : Nat) (t : Tok) : Tok := { t with start := t.start + d, stop := t.stop + d }

-- spec FORM-3 5c776bf93856e6c2
/-- FORM-3: raw formation partitions a segment into tokens and trivia without
normalization: its tokens lie in order inside the segment, each token's
bytes are the bytes of its range, and every byte outside every token is an
ASCII space or LF. -/
def LexLossless : Prop :=
  ∀ (pos : Nat) (bs : Bytes) (toks : List Tok), formSegment pos bs = .ok toks →
    (∀ t ∈ toks, pos ≤ t.start ∧ t.start < t.stop ∧ t.stop ≤ pos + bs.length ∧
      bytesOf t.text = (bs.drop (t.start - pos)).take (t.stop - t.start)) ∧
    toks.Pairwise (fun a b => a.stop ≤ b.start) ∧
    ∀ i, i < bs.length → (∀ t ∈ toks, ¬ (t.start ≤ pos + i ∧ pos + i < t.stop)) →
      bs[i]? = some 0x20 ∨ bs[i]? = some 0x0A

-- spec FORM-3 aabbf8b5a0acbb59
/-- FORM-3: raw formation is context-free: what a segment forms, and whether
it forms, depends on its bytes alone, its offset only moving the tokens'
ranges. -/
def LexDeterministic : Prop :=
  ∀ (pos : Nat) (bs : Bytes),
    (formSegment pos bs).toOption = ((formSegment 0 bs).toOption).map (·.map (shiftTok pos)) ∧
    (formSegment pos bs).toBool = (formSegment 0 bs).toBool

-- spec GRAM-2 2bd9a9920bc36a07
/-- GRAM-2: the diagnostic segments of a record partition it: they are
adjacent half-open ranges from its start to its end, and each segment of a
nonempty record is nonempty. -/
def SegmentsPartition : Prop :=
  ∀ (kind : RecordKind) (bs : Bytes),
    let ss := segments kind bs
    ss ≠ [] ∧ ss.head?.map (·.1) = some 0 ∧ ss.getLast?.map (·.2) = some bs.length ∧
    (∀ i, i + 1 < ss.length → (ss.getD i (0, 0)).2 = (ss.getD (i + 1) (0, 0)).1) ∧
    (bs ≠ [] → ∀ s ∈ ss, s.1 < s.2)

-- spec GRAM-2 2bd9a9920bc36a07
/-- GRAM-2: segment judgment judges each segment on its bytes alone: whether
a segment passes does not depend on where it lies in its record. -/
def SegmentLocal : Prop :=
  ∀ (kind : RecordKind) (pos : Nat) (bs : Bytes),
    (judgeSegment kind pos bs).1.isEmpty = (judgeSegment kind 0 bs).1.isEmpty

-- spec GRAM-1 d52277df76464631
/-- GRAM-1: every choice, optional and repetition decision of the grammar has
pairwise-disjoint strong-LL(2) `SELECT_2` languages. -/
def GrammarStrongLL2 : Prop := strongLL2 = true

/-- The derivation trees of an EBNF right-hand side: the nodes a derivation of
it adds to its production's node, each production reference one node of that
production whose children its right-hand side derives [GRAM-1]. -/
inductive Shapes : Ebnf → List Node → Prop
  | term {x : Terminal} {tok : Tok} : satisfies tok x = true → Shapes (.term x) [.leaf tok]
  | ref {name : String} {p : Production} {kids : List Node} :
      production? name = some p → Shapes p.rhs kids → Shapes (.ref name) [.node name kids]
  | seqNil : Shapes (.seq []) []
  | seqCons {x : Ebnf} {xs : List Ebnf} {a b : List Node} :
      Shapes x a → Shapes (.seq xs) b → Shapes (.seq (x :: xs)) (a ++ b)
  | alt {x : Ebnf} {xs : List Ebnf} {a : List Node} : x ∈ xs → Shapes x a → Shapes (.alt xs) a
  | optNone {x : Ebnf} : Shapes (.opt x) []
  | optSome {x : Ebnf} {a : List Node} : Shapes x a → Shapes (.opt x) a
  | starNil {x : Ebnf} : Shapes (.star x) []
  | starCons {x : Ebnf} {a b : List Node} : Shapes x a → Shapes (.star x) b → Shapes (.star x) (a ++ b)
  | plus {x : Ebnf} {a b : List Node} : Shapes x a → Shapes (.star x) b → Shapes (.plus x) (a ++ b)

-- spec GRAM-1 d52277df76464631
/-- GRAM-1: the grammar is unambiguous: a token sequence has at most one
derivation tree from a production. -/
def GrammarUnambiguous : Prop :=
  ∀ (start : String) (a b : Node), Shapes (.ref start) [a] → Shapes (.ref start) [b] →
    a.tokens = b.tokens → a = b

-- spec GRAM-1 bb84541d59b803b1
/-- GRAM-1: the table-driven recognizer accepts exactly the token sequences
a production derives, and the tree it builds is their derivation tree. -/
def RecognitionExact : Prop :=
  ∀ (start : String) (toks : List Tok),
    (∀ n, derive start toks = .ok n → Shapes (.ref start) [n] ∧ n.tokens = toks) ∧
    (Derives (.ref start) toks → ∃ n, derive start toks = .ok n)

mutual
/-- A tree with every token's range taken away, so that two trees of one
derivation at different offsets compare equal. -/
def Node.erase : Node → Node
  | .leaf t => .leaf { t with start := 0, stop := 0 }
  | .node p kids => .node p (Node.eraseList kids)

/-- `Node.erase` of each tree of a list. -/
def Node.eraseList : List Node → List Node
  | [] => []
  | n :: ns => Node.erase n :: Node.eraseList ns
end

-- spec FORM-1 768b9547936d6bbc
-- spec FORM-2 8525c9c82002d7b3
/-- FORM-1 and FORM-2: the canonical rendering of a record's derivation
forest derives that forest again, and two canonical records of one forest
are one byte sequence, so each source has exactly one legal byte sequence. -/
def RenderParseInverse : Prop :=
  ∀ (kind : RecordKind) (bs : Bytes) (t : Node) (toks : List Tok),
    judgeRecord kind bs = .derived t toks →
      (∃ t' toks', judgeRecord kind (bytesOf (rendering t)) = .derived t' toks' ∧ t'.erase = t.erase) ∧
      ∀ (bs' : Bytes) (t' : Node) (toks' : List Tok), judgeRecord kind bs' = .derived t' toks' →
        t'.erase = t.erase → canonical t bs = true → canonical t' bs' = true → bs = bs'

/-- The type and the value an integer literal's shape denotes. -/
def intValue? : LiteralShape → Option (String × Int)
  | .int neg digits suffix =>
    let n : Nat := digits.foldl (fun n c => n * 10 + (c.toNat - '0'.toNat)) 0
    some (suffix, if neg then -(n : Int) else (n : Int))
  | _ => none

-- spec FORM-7 c4f0c6ad48296c42
/-- FORM-7: an integer of a type has one legal spelling. -/
def IntegerSpellingUnique : Prop :=
  ∀ (a b : String) (sa sb : LiteralShape), numericShape a = some sa → numericShape b = some sb →
    sa.legal = true → sb.legal = true → (intValue? sa).isSome = true → intValue? sa = intValue? sb → a = b

-- spec FORM-7 c4f0c6ad48296c42
/-- FORM-7: a Unicode scalar value has one legal spelling as a text item
inside a quote. -/
def TextItemSpellingUnique : Prop :=
  ∀ (q : Nat) (a b : TextItem), a.legal q = true → b.legal q = true → a.value = b.value → a = b

/-- The float a float literal's shape denotes: its suffix, its sign, and its
bits, none for a zero. -/
def floatDenotes : LiteralShape → Option (String × Bool × Option FloatBits)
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
      if c == 0 then some (suffix, neg, none)
      else (roundBinary f neg (Ratio.ofDecimal c (e - frac.length))).map fun b => (suffix, neg, some b)
  | _ => none

-- spec FORM-7 c4f0c6ad48296c42
/-- FORM-7: a finite float of a type has one legal spelling. -/
def FloatSpellingUnique : Prop :=
  ∀ (a b : String) (sa sb : LiteralShape), numericShape a = some sa → numericShape b = some sb →
    sa.legal = true → sb.legal = true → (floatDenotes sa).isSome = true → floatDenotes sa = floatDenotes sb → a = b

-- spec FORM-5 29930012a4d0a6f2
/-- FORM-5: a candidate spelling, the bytes before `_suffix`, of a nonzero
finite bit pattern `b`: a matching decimal that rounds to `b`, whose integer
component is one nonzero digit when it has an exponent. -/
def FloatCandidate (suffix : String) (b : FloatBits) (s : List Char) : Prop :=
  ∃ (neg : Bool) (whole frac : List Char) (exp : Option (Bool × List Char)),
    numericShape (charsText (s ++ '_' :: suffix.toList)) = some (.float neg whole frac exp suffix) ∧
    (exp.isSome = true → whole.length = 1 ∧ whole ≠ ['0']) ∧
    floatDenotes (.float neg whole frac exp suffix) = some (suffix, neg, some b)

-- spec FORM-5 29930012a4d0a6f2
/-- FORM-5: the spelling `canonicalFloat` gives a nonzero finite bit pattern
is a candidate, and no other candidate has fewer bytes or, with as many, less
bytes. `canonicalFloat` compares only the candidates with the fewest
significant digits and with one more, so this states that no candidate with
still more digits comes first. -/
def FloatCanonicalIsLeast : Prop :=
  ∀ (suffix : String) (f : FloatFormat) (b : FloatBits) (s : List Char),
    floatFormat? suffix = some f → FloatCandidate suffix b s →
    FloatCandidate suffix b (canonicalFloat f b) ∧
    (s = canonicalFloat f b ∨ spellingBefore (canonicalFloat f b) s = true)

mutual
/-- The production references of a right-hand side. -/
def Ebnf.refs : Ebnf → List String
  | .term _ => []
  | .ref name => [name]
  | .seq xs => Ebnf.refsList xs
  | .alt xs => Ebnf.refsList xs
  | .opt x => Ebnf.refs x
  | .star x => Ebnf.refs x
  | .plus x => Ebnf.refs x

/-- The production references of a list of right-hand sides. -/
def Ebnf.refsList : List Ebnf → List String
  | [] => []
  | x :: xs => Ebnf.refs x ++ Ebnf.refsList xs
end

-- spec GRAM-9 656a34885a4c89f1
-- spec GRAM-9 88049d042cc39ca9
-- spec GRAM-9 90ea105103a36ad5
-- spec GRAM-9 af858b76a8c02f23
-- spec GRAM-9 7653e91e51063bee
-- spec GRAM-9 b1aeed106cac2c4f
-- spec GRAM-9 06a123e7dfa086e2
-- spec GRAM-9 8df741cd0724dc23
-- spec GRAM-9 956b0aa8bff9782a
-- spec GRAM-9 fe93df0aa22e8c85
-- spec GRAM-9 1f4ed5a4d316a0d1
/-- The atom-only positions of GRAM-9's table: each production with the
occurrence it restricts to an atom. -/
def atomOnlyOccurrences : List (String × String) := [
  ("atom_list", "every list element"),
  ("fieldinit", "the value after the colon"),
  ("infix_tail", "the right operand"),
  ("truth_apply", "every operand"),
  ("psuffix", "the subscript offset or slice lower endpoint"),
  ("range_tail", "the slice upper endpoint"),
  ("for_binding", "both endpoints")
]

-- spec GRAM-9 656a34885a4c89f1
/-- Whether every operand of each atom-only production is an `atom`: the only
productions it refers to are `atom` and the operators, row names and range
tail beside it [GRAM-9]. -/
def atomOnlyAreAtoms : Bool :=
  atomOnlyOccurrences.all fun (p, _) =>
    match production? p with
    | some pr =>
      let rs := pr.rhs.refs
      rs.contains "atom" && rs.all (["atom", "range_tail", "infix_op", "compare_op", "truth_row"].contains ·)
    | none => false

-- spec GRAM-9 656a34885a4c89f1
-- spec GRAM-9 b5dab309f856a892
-- spec GRAM-6 9c8db1892cd262d1
-- spec GRAM-6 2e232aa53123a416
/-- GRAM-9 and GRAM-6: every operand of an atom-only position is an atom, and
no token sequence an atom derives is a call or a truth application, so a
computed value reaches another operation only through a binding and an infix
expression is one operation over two atoms, with no precedence. -/
def AtomOnlyPositionsDeriveNoCall : Prop :=
  atomOnlyAreAtoms = true ∧
  ∀ (toks : List Tok), Derives (.ref "atom") toks →
    ¬ Derives (.ref "call") toks ∧ ¬ Derives (.ref "truth_apply") toks

-- spec GRAM-7 64dd436f2c9b916a
-- spec GRAM-7 f9f0ff176e0edd68
/-- GRAM-7: the statement and value forms of a conditional never compete at
one decision: only a binding's right side and a value conditional's else
refer to a value form, and only a statement and a conditional statement's
else to a statement form, so no expression position holds a conditional. -/
def ConditionalFormsNeverCompete : Prop :=
  (∀ p ∈ grammar, (p.rhs.refs.contains "value_if" = true ∨ p.rhs.refs.contains "value_match" = true) →
    p.name = "let_stmt" ∨ p.name = "value_if") ∧
  (∀ p ∈ grammar, (p.rhs.refs.contains "if_stmt" = true ∨ p.rhs.refs.contains "match_stmt" = true) →
    p.name = "stmt" ∨ p.name = "if_stmt")

/-- How a control path through statements ends relative to a value
initializer: it delivers, it leaves the initializer (a return, or a break or
continue to a loop outside it), it breaks out of or continues the loop at a
depth inside the initializer, or it reaches the end of the statements. -/
inductive PathEnd where
  | delivers
  | leaves
  | breakTo (depth : Nat)
  | continueTo (depth : Nat)
  | through
  deriving DecidableEq, Repr

/-- The depth of the loop a break or continue resolves to among the loops
inside the initializer, innermost first [TYPE-6]. -/
def loopDepth (label : Option String) (loops : List (Option String)) : Option Nat :=
  match label with
  | none => if loops.isEmpty then none else some 0
  | some l => loops.findIdx? (· == some l)

mutual
/-- The control paths of a statement relative to the value initializer that
holds it: how many deliveries each makes and how it ends. A delivery ends
its path. A loop's body paths that reach its end or continue it go round
again; a break resolving to it goes on after it, and a counted loop may also
run no iteration. A value initializer the statement holds delivers to
itself, so its delivering paths go on after it. -/
def stmtPaths : Nat → List (Option String) → Node → List (Nat × PathEnd)
  | 0, _, _ => []
  | fuel + 1, loops, n =>
    let s := n.stmt
    match s.prod with
    | "give_stmt" => [(1, .delivers)]
    | "return_stmt" => [(0, .leaves)]
    | "break_stmt" =>
      match loopDepth (labelOf s.kids) loops with
      | some d => [(0, .breakTo d)]
      | none => [(0, .leaves)]
    | "continue_stmt" =>
      match loopDepth (labelOf s.kids) loops with
      | some d => [(0, .continueTo d)]
      | none => [(0, .leaves)]
    | "if_stmt" =>
      let bs := formBlocks s
      let elsePaths := if bs.length ≥ 2 then [] else [(0, PathEnd.through)]
      bs.flatMap (blockPaths fuel loops) ++ elsePaths
    | "match_stmt" | "atomic_stmt" => (formBlocks s).flatMap (blockPaths fuel loops)
    | "loop_stmt" | "for_stmt" =>
      let body := (formBlocks s).flatMap (blockPaths fuel (labelOf s.kids :: loops))
      let out := body.filterMap fun (k, e) =>
        match e with
        | .delivers => some (k, PathEnd.delivers)
        | .leaves => some (k, .leaves)
        | .breakTo 0 => some (k, .through)
        | .breakTo (d + 1) => some (k, .breakTo d)
        | .continueTo 0 => none
        | .continueTo (d + 1) => some (k, .continueTo d)
        | .through => none
      if s.prod == "for_stmt" then (0, .through) :: out else out
    | "let_stmt" =>
      match valueForm? s with
      | some v =>
        (formBlocks v).flatMap (blockPaths fuel loops) |>.filterMap fun (_, e) =>
          match e with
          | .delivers => some (0, PathEnd.through)
          | .through => none
          | e => some (0, e)
      | none => [(0, .through)]
    | _ => [(0, .through)]

/-- The control paths of a statement list: each path of its first statement,
continued by the paths of the rest when it reaches its end. -/
def blockPaths : Nat → List (Option String) → List Node → List (Nat × PathEnd)
  | 0, _, _ => []
  | _ + 1, _, [] => [(0, .through)]
  | fuel + 1, loops, s :: rest =>
    (stmtPaths fuel loops s).flatMap fun (k, e) =>
      if e == .through then (blockPaths fuel loops rest).map fun (j, e') => (k + j, e') else [(k, e)]
end

/-- Whether every path of every arm or branch of a value initializer ends in
exactly one delivery or leaves the initializer, and some path delivers
[GIVE-1]. -/
def pathsDeliver (fuel : Nat) (v : Node) : Bool :=
  let ps := (initBranches fuel v).flatMap (blockPaths fuel [])
  ps.all (fun (k, e) => (e == .delivers && k == 1) || e == .leaves) && ps.any (fun (_, e) => e == .delivers)

/-- The value initializers of a tree. -/
def initializers (t : Node) : List Node :=
  t.subtrees.filter fun n => n.prod == "value_if" || n.prod == "value_match"

/-- Whether every statement of every block of a tree other than a delivery is
followed only when some path of it reaches its end: FN-11's reachability,
which leaves a statement after a delivery to GIVE-1. -/
def reachableAfterLeaving (t : Node) : Bool :=
  let fuel := (t.tokens.length + 1) * 128
  t.subtrees.all fun n =>
    (bracedBlocks n.kids).all fun b =>
      b.dropLast.all fun s =>
        s.stmt.prod == "give_stmt" || (stmtPaths fuel [] s).any (·.2 == .through)

/-- Whether no delivery of a subtree lies outside a value initializer and no
statement follows a delivery in one block [GIVE-1]. -/
def deliveriesPlaced : Nat → Bool → Node → Bool
  | 0, _, _ => true
  | _ + 1, _, .leaf _ => true
  | fuel + 1, inInit, .node p kids =>
    !(p == "give_stmt" && !inInit) &&
      (bracedBlocks kids).all (fun b => !b.dropLast.any (·.stmt.prod == "give_stmt")) &&
      kids.all (deliveriesPlaced fuel (inInit || p == "value_match" || p == "value_if"))

-- spec GIVE-1 4eb0a7954523054f
-- spec GIVE-1 88bbdfe15bf7874c
/-- GIVE-1: on a tree whose statements are reachable [FN-11], the structural
recursion on the last statement of each arm or branch rejects exactly what
the path judgment rejects: that every path of every value initializer ends
in exactly one delivery or cannot reach its continuation and some path
delivers, that no delivery lies outside a value initializer, and that no
statement follows a delivery. -/
def DeliveryRecursionExact : Prop :=
  ∀ (t : Node), reachableAfterLeaving t = true →
    (giveFailures t = [] ↔
      ((initializers t).all (pathsDeliver ((t.tokens.length + 1) * 128)) = true ∧
        deliveriesPlaced ((t.tokens.length + 1) * 128) false t = true))

/-- Whether an integer match's arms form one admitted set: each arm is a
decoded value or `none` for the else arm; at least one value arm, pairwise
distinct values, and at most one else arm, the final one [GRAM-14]. -/
def admittedArmSet (arms : List (Option Int)) : Bool :=
  let values := arms.filterMap id
  !values.isEmpty && values.eraseDups.length == values.length &&
    (arms.filter (·.isNone)).length ≤ 1 && ((arms.filter (·.isNone)).isEmpty || arms.getLast? == some none)

/-- Arm `i` of an integer match selects value `v`: its decoded value is `v`,
or it is the else arm and no value arm has `v` [GRAM-12]. -/
def ArmSelects (arms : List (Option Int)) (v : Int) (i : Nat) : Prop :=
  arms[i]? = some (some v) ∨ (arms[i]? = some none ∧ some v ∉ arms)

-- spec GRAM-12 2ca4eea02d24bb49
-- spec GRAM-14 742ea3f085879ef4
/-- GRAM-12 and GRAM-14: in an admitted arm set at most one arm selects a
value, and one does when the set has an else arm or a value arm of it. -/
def IntegerMatchSelectsOne : Prop :=
  ∀ (arms : List (Option Int)), admittedArmSet arms = true → ∀ v : Int,
    (∀ i j, ArmSelects arms v i → ArmSelects arms v j → i = j) ∧
    (none ∈ arms ∨ some v ∈ arms → ∃ i, ArmSelects arms v i)

-- spec GRAM-13 4157197529794437
/-- GRAM-13: every construct form of a derived tree has exactly one row of
the construct table, whatever its callee resolves to. -/
def ConstructTableTotal : Prop :=
  ∀ (kind : RecordKind) (bs : Bytes) (t : Node) (toks : List Tok) (callee : CalleeClass),
    judgeRecord kind bs = .derived t toks →
    ∀ n ∈ t.subtrees, (formOf n).isSome = true → (rowsOf callee n).length = 1

-- spec EX-1 68c3aa40c534a821
/-- EX-1: the worked example passes every syntactic stage, is its own
canonical rendering and meets GIVE-1. -/
def WorkedExampleCanonical : Prop :=
  ∃ (t : Node) (toks : List Tok), judgeRecord .source workedExample = .derived t toks ∧
    canonical t workedExample = true ∧ giveFailures t = []

end Kernel
