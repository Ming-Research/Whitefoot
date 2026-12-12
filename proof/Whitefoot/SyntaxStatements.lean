import Whitefoot.Constructs
import Whitefoot.Example
import Whitefoot.SyntaxProof.Embedded
import Whitefoot.SyntaxProof.FloatInterval

/-!
# The statements of part L2

The sentences of chapters 3 and 4 that state a consequence of the lexical
structure, the grammar or the construct table rather than a definition, each
written as a closed `Prop`, and the joint statements between the pieces of
their proofs: a statement one piece proves and others take only as the
premise of an implication (`research/investigations/spec-redesign/LEAN-L2.md`,
"The pieces of the proofs"). `theorems.txt` lists each with its part and
whether it is proved; `lake exe theorems` checks the list against this
library.
-/

namespace Kernel

/-- A token with its range moved `d` bytes on. -/
def shiftTok (d : Nat) (t : Tok) : Tok := { t with start := t.start + d, stop := t.stop + d }

/-- Whether a token has the shape and text that raw formation gives its own
bytes alone [FORM-3]. Raw formation gives only such tokens (`LexShaped`);
a token of another shape, such as an `upper` token spelled `copy`, can
satisfy two terminal predicates that no formed token satisfies together. -/
def Tok.shaped (t : Tok) : Bool :=
  match formSegment 0 (bytesOf t.text) with
  | .ok [u] => u.shape == t.shape && u.text == t.text
  | _ => false

/-- A token with its range taken away. -/
def eraseTok (t : Tok) : Tok := { t with start := 0, stop := 0 }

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

/-- Joint of part L2's pieces: every token raw formation gives a segment has
the shape and text raw formation gives its own bytes [FORM-3]. -/
def LexShaped : Prop :=
  ∀ (pos : Nat) (bs : Bytes) (toks : List Tok), formSegment pos bs = .ok toks → ∀ t ∈ toks, t.shaped = true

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
inductive Shapes : Ebnf → List Tree → Prop
  | term {x : Terminal} {tok : Tok} : satisfies tok x = true → Shapes (.term x) [.leaf tok]
  | ref {name : String} {p : Production} {kids : List Tree} :
      production? name = some p → Shapes p.rhs kids → Shapes (.ref name) [.node name kids]
  | seqNil : Shapes (.seq []) []
  | seqCons {x : Ebnf} {xs : List Ebnf} {a b : List Tree} :
      Shapes x a → Shapes (.seq xs) b → Shapes (.seq (x :: xs)) (a ++ b)
  | alt {x : Ebnf} {xs : List Ebnf} {a : List Tree} : x ∈ xs → Shapes x a → Shapes (.alt xs) a
  | optNone {x : Ebnf} : Shapes (.opt x) []
  | optSome {x : Ebnf} {a : List Tree} : Shapes x a → Shapes (.opt x) a
  | starNil {x : Ebnf} : Shapes (.star x) []
  | starCons {x : Ebnf} {a b : List Tree} : Shapes x a → Shapes (.star x) b → Shapes (.star x) (a ++ b)
  | plus {x : Ebnf} {a b : List Tree} : Shapes x a → Shapes (.star x) b → Shapes (.plus x) (a ++ b)

-- spec GRAM-1 d52277df76464631
/-- GRAM-1: the grammar is unambiguous: a sequence of the tokens raw
formation gives, each `Tok.shaped`, has at most one derivation tree from a
production. -/
def GrammarUnambiguous : Prop :=
  ∀ (start : String) (a b : Tree), Shapes (.ref start) [a] → Shapes (.ref start) [b] →
    (∀ t ∈ a.tokens, t.shaped = true) → a.tokens = b.tokens → a = b

-- spec GRAM-1 bb84541d59b803b1
/-- GRAM-1: the table-driven recognizer accepts exactly the token sequences
a start production derives, and the tree it builds is their derivation tree.
A tree it builds from any production is a derivation; it recognizes every
sequence of tokens raw formation gives that a start production derives,
`SOURCE_END` following only a start production. -/
def RecognitionExact : Prop :=
  ∀ (start : String) (toks : List Tok),
    ((production? start).isSome = true →
      ∀ n, derive start toks = .ok n → Shapes (.ref start) [n] ∧ n.tokens = toks) ∧
    (start ∈ startNames → (∀ t ∈ toks, t.shaped = true) →
      Derives (.ref start) toks → ∃ n, derive start toks = .ok n)

mutual
/-- A tree with every token's range taken away, so that two trees of one
derivation at different offsets compare equal. -/
def Tree.erase : Tree → Tree
  | .leaf t => .leaf { t with start := 0, stop := 0 }
  | .node p kids => .node p (Tree.eraseList kids)

/-- `Tree.erase` of each tree of a list. -/
def Tree.eraseList : List Tree → List Tree
  | [] => []
  | n :: ns => Tree.erase n :: Tree.eraseList ns
end

/-- Whether no lower word of a token list is followed by `.` and a mode word:
a field step named by one of the six words that FORM-3 reserves from field
binding, which the rendering would join to the word before it as one
operation name. -/
def modeStepFree : List Tok → Bool
  | a :: rest@(b :: c :: _) =>
    !(a.shape == .lower && b.text == "." && modeWords.contains c.text) && modeStepFree rest
  | _ => true

-- spec FORM-1 768b9547936d6bbc
-- spec FORM-2 8525c9c82002d7b3
/-- FORM-1 and FORM-2: the canonical rendering of a record's derivation
forest derives that forest again, and two canonical records of one forest
are one byte sequence, so each source has exactly one legal byte sequence.
The first holds of a record that names no field by a mode word, which FORM-3
reserves from field binding and a later stage rejects. -/
def RenderParseInverse : Prop :=
  ∀ (kind : RecordKind) (bs : Bytes) (t : Tree) (toks : List Tok),
    judgeRecord kind bs = .derived t toks →
      (modeStepFree toks = true →
        ∃ t' toks', judgeRecord kind (bytesOf (rendering t)) = .derived t' toks' ∧ t'.erase = t.erase) ∧
      ∀ (bs' : Bytes) (t' : Tree) (toks' : List Tok), judgeRecord kind bs' = .derived t' toks' →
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
bytes. `canonicalFloat` searches each plain and scientific layout of each
length for its least decimal of the rounding interval, so this states that
the search misses no candidate. -/
def FloatCanonicalIsLeast : Prop :=
  ∀ (suffix : String) (f : FloatFmt) (b : FloatBits) (s : List Char),
    floatFormat? suffix = some f → b.m ≠ 0 → FloatCandidate suffix b s →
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
no sequence of tokens raw formation gives that an atom derives is a call or a
truth application, so a computed value reaches another operation only
through a binding and an infix expression is one operation over two atoms,
with no precedence. -/
def AtomOnlyPositionsDeriveNoCall : Prop :=
  atomOnlyAreAtoms = true ∧
  ∀ (toks : List Tok), (∀ t ∈ toks, t.shaped = true) → Derives (.ref "atom") toks →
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
itself, so its delivering paths go on after it; its arms or branches are
those of its whole chain [GIVE-1]. -/
def stmtPaths : Nat → List (Option String) → Tree → List (Nat × PathEnd)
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
        (initBranches fuel v).flatMap (blockPaths fuel loops) |>.filterMap fun (_, e) =>
          match e with
          | .delivers => some (0, PathEnd.through)
          | .through => none
          | e => some (0, e)
      | none => [(0, .through)]
    | _ => [(0, .through)]

/-- The control paths of a statement list: each path of its first statement,
continued by the paths of the rest when it reaches its end. A path is kept
as its deliveries and its end, each once: the judgments read only which
of them occur, and a block of `k` statements that each reach their end two
ways has `2^k` paths. -/
def blockPaths : Nat → List (Option String) → List Tree → List (Nat × PathEnd)
  | 0, _, _ => []
  | _ + 1, _, [] => [(0, .through)]
  | fuel + 1, loops, s :: rest =>
    ((stmtPaths fuel loops s).eraseDups.flatMap fun (k, e) =>
      if e == .through then (blockPaths fuel loops rest).map fun (j, e') => (k + j, e') else [(k, e)]).eraseDups
end

/-- Whether every path of every arm or branch of a value initializer ends in
exactly one delivery or leaves the initializer, and some path delivers
[GIVE-1]. -/
def pathsDeliver (fuel : Nat) (v : Tree) : Bool :=
  let ps := (initBranches fuel v).flatMap (blockPaths fuel [])
  ps.all (fun (k, e) => (e == .delivers && k == 1) || e == .leaves) && ps.any (fun (_, e) => e == .delivers)

/-- The value initializers of a tree: the value forms its bindings hold. The
else-position conditional of a chain is a branch of its chain's
initializer, not an initializer of its own [GIVE-1]. -/
def initializers (t : Tree) : List Tree :=
  t.subtrees.filterMap valueForm?

/-- Whether every statement of every block of a tree other than a delivery is
followed only when some path of it reaches its end: FN-11's reachability,
which leaves a statement after a delivery to GIVE-1. -/
def reachableAfterLeaving (t : Tree) : Bool :=
  let fuel := (t.tokens.length + 1) * 128
  t.subtrees.all fun n =>
    (bracedBlocks n.kids).all fun b =>
      b.dropLast.all fun s =>
        s.stmt.prod == "give_stmt" || (stmtPaths fuel [] s).any (·.2 == .through)

/-- Whether no delivery of a subtree lies outside a value initializer and no
statement follows a delivery in one block [GIVE-1]. -/
def deliveriesPlaced : Nat → Bool → Tree → Bool
  | 0, _, _ => true
  | _ + 1, _, .leaf _ => true
  | fuel + 1, inInit, .node p kids =>
    !(p == "give_stmt" && !inInit) &&
      (bracedBlocks kids).all (fun b => !b.dropLast.any (·.stmt.prod == "give_stmt")) &&
      kids.all (deliveriesPlaced fuel (inInit || p == "value_match" || p == "value_if"))

-- spec GIVE-1 4eb0a7954523054f
-- spec GIVE-1 88bbdfe15bf7874c
/-- GIVE-1: on a derivation tree over tokens raw formation gives of a source
whose statements are reachable [FN-11], the structural recursion on the last
statement of each arm or branch rejects exactly what the path judgment
rejects: that every path of every value initializer ends in exactly one
delivery or cannot reach its continuation and some path delivers, that no
delivery lies outside a value initializer, and that no statement follows a
delivery. Over a token whose text is not its shape's, such as a binding name
spelled `{`, a statement's braced blocks are not its production's, and the
two judgments read different blocks. -/
def DeliveryRecursionExact : Prop :=
  ∀ (t : Tree), Shapes (.ref "program") [t] → (∀ x ∈ t.tokens, x.shaped = true) →
    reachableAfterLeaving t = true →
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
  ∀ (kind : RecordKind) (bs : Bytes) (t : Tree) (toks : List Tok) (callee : CalleeClass),
    judgeRecord kind bs = .derived t toks →
    ∀ n ∈ t.subtrees, (formOf n).isSome = true → (rowsOf callee n).length = 1

-- spec EX-1 68c3aa40c534a821
/-- EX-1: the worked example passes every syntactic stage, is its own
canonical rendering and meets GIVE-1. -/
def WorkedExampleCanonical : Prop :=
  ∃ (t : Tree) (toks : List Tok), judgeRecord .source workedExample = .derived t toks ∧
    canonical t workedExample = true ∧ giveFailures t = []

/-! ## The joints of the pieces of the proofs

Each statement below is proved by one piece and taken by others only as the
premise of an implication; `LEAN-L2.md`, "The pieces of the proofs", names
them. -/

/-- Joint: a positive rational rounds to nonzero bits of a format exactly
when they are bits of the format of its sign and it lies in their rounding
interval, closed where the significand is even [FORM-5]. -/
def RoundBinaryExact : Prop :=
  ∀ (f : FloatFmt) (neg : Bool) (x : Ratio) (b : FloatBits), 0 < x.num → 0 < x.den → b.m ≠ 0 →
    (roundBinary f neg x = some b ↔ (b.valid f = true ∧ b.neg = neg ∧ b.holds f x = true))

/-- Joint: the lowered rules by index, the nonterminals' names, which of them
are productions, the start productions' indices, the number of lookahead
symbols and the overlap masks are the literals `Embedded.lean` embeds. -/
def GrammarDataLiteral : Prop :=
  iRules.toList = rulesLit ∧ ntNames = namesLit ∧ ntIsProduction.toList = productionsLit ∧
    startNames.map ntIndex = startsLit ∧ nLa = nLaLit ∧ overlapMasks.toList = overlapLit

/-- Joint: `FIRST_2` and `FOLLOW_2` settle, and each nonterminal's set lies
in the literal table's. -/
def GrammarTablesBounded : Prop :=
  first2?.isSome = true ∧ follow2?.isSome = true ∧
    ∀ a, (first2.getD a F2.empty).le (firstLit.getD a F2.empty) ∧
      (follow2.getD a F2.empty).le (followLit.getD a F2.empty)

/-- Joint: a settled table holds each lowered rule's contribution: `FIRST_2`
of a rule's right side lies in its left side's; `SOURCE_END` twice lies in
each start production's `FOLLOW_2`; and what follows a nonterminal of a
rule's right side, then the rule's `FOLLOW_2`, lies in the nonterminal's. -/
def TablesClosed : Prop :=
  (∀ T, first2? = some T → ∀ r ∈ iRules.toList, (seqSet T r.2).le (T.getD r.1 F2.empty)) ∧
  (∀ U, follow2? = some U →
    (∀ s ∈ startNames, endEnd.le (U.getD (ntIndex s) F2.empty)) ∧
    ∀ r ∈ iRules.toList, ∀ (pre post : List ISym) (b : Nat), r.2 = pre ++ ISym.n b :: post →
      ((seqSet first2 post).cat (U.getD r.1 F2.empty)).le (U.getD b F2.empty))

/-- Joint: the first two terminals of a lowered tree lie in its symbol's
`FIRST_2`. -/
def FirstSound : Prop :=
  ∀ lt : LTree, lt.wf = true → (symSet first2 lt.sym).has (lt.terms.take 2) = true

/-- Joint: at a node of a lowered tree, the terminals of the children after a
nonterminal child, then a string of the node's `FOLLOW_2`, begin with a
string of the child's `FOLLOW_2`. -/
def FollowSound : Prop :=
  ∀ (r : Nat) (k1 : List LTree) (k : LTree) (k2 : List LTree) (b : Nat) (w : List Nat),
    (LTree.node r (k1 ++ k :: k2)).wf = true → k.sym = .n b → w.length = 2 →
    (follow2.getD (ruleAt r).1 F2.empty).has w = true →
    (follow2.getD b F2.empty).has ((LTree.termsList k2 ++ w).take 2) = true

/-- Joint: where what follows a nonterminal may follow it (`admissible`), the
recognizer's choice of an arm [GRAM-1] at a node of a lowered tree over
shaped tokens is the node's rule, and what follows each nonterminal child
may follow the child; `SOURCE_END` may follow each start production. It is
stated over lookahead sets, so what follows a node needs no token: the sets
it admits are those of a shaped token, of the end of input and of one
symbol. Of the two sets the recognizer reads, one whose symbols do not
overlap pairwise is excluded: under the sets of every symbol the recognizer
takes an optional's consuming arm at a tree of its exit arm. -/
def ArmChoiceExact : Prop :=
  (∀ s ∈ startNames, admissible (ntIndex s) [] = true) ∧
  ∀ (r : Nat) (kids : List LTree) (pre las : List (List Nat)),
    (LTree.node r kids).wf = true → (∀ t ∈ LTree.yieldList kids, t.shaped = true) →
    admissible (ruleAt r).1 las = true →
    chooseArm (pre ++ (LTree.yieldList kids).map tokSats ++ las).toArray (ruleAt r).1 pre.length =
        some (ruleAt r).2 ∧
      ∀ (k1 : List LTree) (k : LTree) (k2 : List LTree) (b : Nat), kids = k1 ++ k :: k2 → k.sym = .n b →
        admissible b ((LTree.yieldList k2).map tokSats ++ las) = true

/-- Joint: a production's derivation trees are the flattenings of the lowered
grammar's trees of it, a decision's children joining its production's node
[GRAM-1]. -/
def LoweringExact : Prop :=
  ∀ (name : String) (p : Production) (t : Tree), production? name = some p →
    (Shapes (.ref name) [t] ↔ ∃ lt : LTree, lt.wf = true ∧ lt.sym = .n (ntIndex name) ∧ lt.flatten = [t])

/-- Joint: the recognizer takes fewer steps on a lowered tree than the fuel
`derive` gives its tokens. -/
def DerivationStepsBounded : Prop :=
  ∀ lt : LTree, lt.wf = true → lt.steps < (lt.yield.length + 1) * 4096

/-- Joint: every nonterminal's `FOLLOW_2` holds a string. -/
def GrammarFollowsInhabited : Prop :=
  ∀ a, a < ntNames.length → ∃ i j, (follow2.getD a F2.empty).has [i, j] = true

/-- Joint: the rendering of a start production's tree over tokens raw
formation gives, with no field named by a mode word, forms its tokens
again. -/
def RenderLexes : Prop :=
  ∀ (kind : RecordKind) (t : Tree), Shapes (.ref kind.start) [t] → (∀ x ∈ t.tokens, x.shaped = true) →
    modeStepFree t.tokens = true →
    ∃ toks, formSegment 0 (bytesOf (rendering t)) = .ok toks ∧ toks.map eraseTok = t.tokens.map eraseTok

end Kernel
