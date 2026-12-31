module

public import Whitefoot.Analysis

/-!
# Derivation and recognition (GRAM-1 to GRAM-5)

`Derives` is the derivation relation read off the EBNF data: which token
sequences each right-hand side derives. The recognizer is the table-driven
strong-LL(2) parser that GRAM-1 describes: at each decision it selects the
arm one of whose `SELECT_2` rows both lookahead tokens match, and it builds
one node for each production it expands; a decision's arm adds its children
to the node of its production. It keeps an explicit stack, so a long source
needs no deep recursion.
-/

@[expose] public section


namespace Kernel

-- spec GRAM-1 d52277df76464631
-- spec GRAM-1 b6827a7eb1261cb3
/-- The token sequences an EBNF right-hand side derives, every production
reference standing for its production's right-hand side [GRAM-1]. -/
inductive Derives : Ebnf → List Tok → Prop
  | term {x : Terminal} {tok : Tok} : satisfies tok x = true → Derives (.term x) [tok]
  | ref {name : String} {p : Production} {ts : List Tok} :
      production? name = some p → Derives p.rhs ts → Derives (.ref name) ts
  | seqNil : Derives (.seq []) []
  | seqCons {x : Ebnf} {xs : List Ebnf} {ts us : List Tok} :
      Derives x ts → Derives (.seq xs) us → Derives (.seq (x :: xs)) (ts ++ us)
  | alt {x : Ebnf} {xs : List Ebnf} {ts : List Tok} : x ∈ xs → Derives x ts → Derives (.alt xs) ts
  | optNone {x : Ebnf} : Derives (.opt x) []
  | optSome {x : Ebnf} {ts : List Tok} : Derives x ts → Derives (.opt x) ts
  | starNil {x : Ebnf} : Derives (.star x) []
  | starCons {x : Ebnf} {ts us : List Tok} :
      Derives x ts → Derives (.star x) us → Derives (.star x) (ts ++ us)
  | plus {x : Ebnf} {ts us : List Tok} :
      Derives x ts → Derives (.star x) us → Derives (.plus x) (ts ++ us)

-- spec GRAM-1 2e5bc02187015cce
-- spec FORM-6 8f4ded3f7ae1375d
/-- A node of a derivation tree: a token that satisfies a terminal, or one
node of a production with its children in order. Every production maps to
one node kind [GRAM-1]; a decision adds its arm's children to its
production's node. A leaf belongs to the production that derives it there,
which gives a fixed atom that two productions admit its meaning [FORM-6]. -/
inductive Tree where
  | leaf (tok : Tok)
  | node (prod : String) (kids : List Tree)
  deriving Repr, Inhabited

mutual
/-- Whether two derivation trees are one: the same productions, and tokens
of the same shape, bytes and span. -/
def Tree.same : Tree → Tree → Bool
  | .leaf a, .leaf b => a.shape == b.shape && a.text == b.text && a.start == b.start && a.stop == b.stop
  | .node p ks, .node q ls => p == q && Tree.sameList ks ls
  | _, _ => false

/-- `Tree.same` of two lists of trees, tree by tree. -/
def Tree.sameList : List Tree → List Tree → Bool
  | [], [] => true
  | a :: as, b :: bs => Tree.same a b && Tree.sameList as bs
  | _, _ => false
end

mutual
/-- The tokens of a node, in order. -/
def Tree.tokens : Tree → List Tok
  | .leaf t => [t]
  | .node _ kids => Tree.tokensList kids

/-- The tokens of a list of nodes, in order. -/
def Tree.tokensList : List Tree → List Tok
  | [] => []
  | n :: ns => Tree.tokens n ++ Tree.tokensList ns
end

mutual
/-- The nodes and leaves of a tree, counted. -/
def Tree.size : Tree → Nat
  | .leaf _ => 1
  | .node _ kids => Tree.sizeList kids + 1

/-- The nodes and leaves of a list of trees, counted. -/
def Tree.sizeList : List Tree → Nat
  | [] => 0
  | n :: ns => Tree.size n + Tree.sizeList ns
end

/-- The production of a node, empty for a leaf. -/
def Tree.prod : Tree → String
  | .leaf _ => ""
  | .node p _ => p

/-- The children of a node. -/
def Tree.kids : Tree → List Tree
  | .leaf _ => []
  | .node _ ks => ks

/-- The nonterminal names by index. -/
def ntArray : Array String := ntNames.toArray

/-- Whether each nonterminal is a production rather than a decision. -/
def ntIsProduction : Array Bool := ntArray.map isProductionName

/-- The fixed-atom index of each spelling and the indices of the external
predicates. -/
def externalIndices : List (Terminal × Nat) :=
  [Terminal.digits, .ident, .typeid, .label, .opname, .literal, .string].filterMap fun x =>
    if grammarTerms.contains x then some (x, termIndex x) else none

-- spec FORM-3 9e260310892805a0
/-- The terminal predicates a token satisfies, by index: at most one fixed
atom, the one its bytes spell, and each external predicate it satisfies
[FORM-3]. -/
def tokSats (t : Tok) : List Nat :=
  let i := termIndex (.fixed t.text)
  let fixed := if i < eofIndex then [i] else []
  fixed ++ externalIndices.filterMap fun (x, j) => if satisfies t x then some j else none

/-- The lookahead symbols at a position: those its token satisfies, or
`SOURCE_END` past the end. -/
def laAt (sats : Array (List Nat)) (p : Nat) : List Nat := sats.getD p [eofIndex]

/-- The mask of a list of indices. -/
def maskOf (xs : List Nat) : Nat := xs.foldl (fun m i => m ||| bit i) 0

/-- Select an arm using a supplied grammar table. Proofs can reason about
this operation with the table as a variable. -/
def chooseArmWith (table : Array (List (List ISym × Array Nat)))
    (sats : Array (List Nat)) (a p : Nat) : Option (List ISym) :=
  match table.getD a [] with
  | [(rhs, _)] => some rhs
  | xs =>
    let first := laAt sats p
    let second := maskOf (laAt sats (p + 1))
    (xs.find? fun (_, sel) => first.any fun i => (sel.getD i 0 &&& second) != 0).map (·.1)

-- spec GRAM-1 b3d1d3a822dc937b
-- spec GRAM-1 ec2d66ccfd8190e3
/-- The arm a nonterminal takes at a position: its one rule when it is a
production, and at a decision the first arm one of whose `SELECT_2` rows
both lookahead positions match [GRAM-1]. -/
def chooseArm : (sats : Array (List Nat)) → (a p : Nat) → Option (List ISym) :=
  chooseArmWith arms

/-- An entry of the recognizer's stack: a symbol to recognize, or the close
of a production's node with the children of its parent so far. -/
inductive Work where
  | sym (s : ISym)
  | close (prod : String) (saved : List Tree)

/-- A derivation failure at a position. -/
def deriveFailure (toks : Array Tok) (p : Nat) (what : String) : SyntaxFailure :=
  let start := if p < toks.size then (toks.getD p default).start else
    (toks.back?.map (·.stop)).getD 0
  let stop := if p < toks.size then (toks.getD p default).stop else start
  { cls := .derivation, rule := "GRAM-1", start, stop, what }

-- spec GRAM-1 bb84541d59b803b1
/-- The recognizer's loop over its stack, the position and the current
node's children in reverse. -/
def recognize (toks : Array Tok) (sats : Array (List Nat)) :
    Nat → List Work → Nat → List Tree → Except SyntaxFailure (List Tree × Nat)
  | 0, _, p, _ => .error (deriveFailure toks p "recognition did not end")
  | _, [], p, kids => .ok (kids.reverse, p)
  | fuel + 1, w :: st, p, kids =>
    match w with
    | .sym (.t i) =>
      if (laAt sats p).contains i then
        recognize toks sats fuel st (p + 1) (.leaf (toks.getD p default) :: kids)
      else
        .error (deriveFailure toks p s!"expected {repr (termsArray.getD i default)}")
    | .sym (.n a) =>
      match chooseArm sats a p with
      | none => .error (deriveFailure toks p s!"no row of {ntArray.getD a ""}")
      | some rhs =>
        if ntIsProduction.getD a false then
          recognize toks sats fuel (rhs.map Work.sym ++ Work.close (ntArray.getD a "") kids :: st) p []
        else
          recognize toks sats fuel (rhs.map Work.sym ++ st) p kids
    | .close name saved =>
      recognize toks sats fuel st p (.node name kids.reverse :: saved)

-- spec GRAM-2 e0e09f898a116e42
-- spec GRAM-3 bbd72cb3f698b6d6
-- spec GRAM-4 4b554601c0d49cb6
-- spec GRAM-5 7f5426d2bf35a0ac
-- spec FORM-1 953165b20a304b98
-- spec FORM-3 622fea38008cb0c6
-- spec FORM-3 ee852348b1f285d9
-- spec FORM-3 920c512325f77821
/-- The derivation tree of a token sequence from a start production, or the
failure that rejects it: a source record and each of its segments derive
`program`, a graph record `graph_file` and each of its segments
`graph_segment` [GRAM-2], every type, statement, expression and place in
them by the productions of [GRAM-3], [GRAM-4] and [GRAM-5]. An unknown
construct [FORM-1], a name in a slot whose class it does not satisfy and a
dotted call-or-targs spelling [FORM-3] are failures of this derivation at a
frontier where no row matches; which rule such a failure cites is
attribution. -/
def derive (start : String) (toks : List Tok) : Except SyntaxFailure Tree :=
  let arr := toks.toArray
  let sats := arr.map tokSats
  match recognize arr sats ((arr.size + 1) * 4096) [.sym (.n (ntIndex start))] 0 [] with
  | .ok ([n], p) =>
    if p == arr.size then .ok n else .error (deriveFailure arr p "a token after the derivation")
  | .ok _ => .error (deriveFailure arr 0 "no tree")
  | .error e => .error e

end Kernel
