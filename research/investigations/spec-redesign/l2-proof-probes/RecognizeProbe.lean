import Std.Data.HashMap
import Fixtures.SyntaxStatementChecks

/-!
# An oracle for `RecognitionExact` and `GrammarUnambiguous`

A recognizer of the EBNF data that reads no `FIRST_2`, `FOLLOW_2` or
`SELECT_2` table: for a production and a token position it lists every end
position at which the production derives the tokens between, with at most
two distinct derivation trees there, the trees `Shapes (.ref name)` admits.
A run over the conformance cases compares it with the table-driven
recognizer `derive`:

- (S) where `derive start toks` gives a tree, the oracle's trees of `start`
  over all of `toks` are exactly that tree;
- (C) where the oracle derives all of `toks` from `start`, `derive` gives a
  tree;
- (U) no production derives one span of tokens with two distinct trees.

Every node of the grammar has a number of its own, and each node's results at
a position are computed once. A node entered again at the same position
before its result is known (a left-recursive reference, or a repetition
whose body derives no token) is counted in `cycles` and gives nothing there;
a run that counts one reports it. A token list whose combinations of
results pass `limit` stops there and is reported unfinished, not judged.
The grammar is a parameter, so the controls run the same code on a small
grammar of their own. `../LEAN-L2.md`, "The run over the conformance
cases", gives the runs.
-/

namespace RecognizeProbe

open Kernel SyntaxStatementChecks

/-- An EBNF node with the number of its memo entries; a sequence is a chain
of `cons` cells, so that each of its suffixes has entries of its own, and
`x+` is `x` then `x*`, both over one node of `x`. -/
inductive A where
  | term (id : Nat) (x : Terminal)
  | ref (name : String)
  | prod (id : Nat) (name : String) (body : A)
  | cons (id : Nat) (x : A) (rest : A)
  | nil
  | alt (id : Nat) (xs : List A)
  | opt (id : Nat) (x : A)
  | star (id : Nat) (x : A)
  deriving Inhabited

/-- The number of a node's memo entries. -/
def A.key : A → Nat
  | .term id _ | .prod id _ _ | .cons id _ _ | .alt id _ | .opt id _ | .star id _ => id
  | .ref _ | .nil => 0

mutual
/-- A right-hand side numbered from `n`, with the next free number. -/
partial def annotate (n : Nat) : Ebnf → A × Nat
  | .term x => (.term n x, n + 1)
  | .ref m => (.ref m, n)
  | .seq xs => annotateSeq n xs
  | .alt xs =>
    let (as', n') := annotateList (n + 1) xs
    (.alt n as', n')
  | .opt x =>
    let (a, n') := annotate (n + 1) x
    (.opt n a, n')
  | .star x =>
    let (a, n') := annotate (n + 1) x
    (.star n a, n')
  | .plus x =>
    let (a, n') := annotate (n + 3) x
    (.cons n a (.cons (n + 1) (.star (n + 2) a) .nil), n')

/-- A sequence numbered from `n`. -/
partial def annotateSeq (n : Nat) : List Ebnf → A × Nat
  | [] => (.nil, n)
  | x :: xs =>
    let (a, n1) := annotate (n + 1) x
    let (r, n2) := annotateSeq n1 xs
    (.cons n a r, n2)

/-- The arms of a choice numbered from `n`. -/
partial def annotateList (n : Nat) : List Ebnf → List A × Nat
  | [] => ([], n)
  | x :: xs =>
    let (a, n1) := annotate n x
    let (as', n2) := annotateList n1 xs
    (a :: as', n2)
end

/-- Each production of a grammar by name, the first of a name as
`production?` takes it. -/
def tableOf (ps : List Production) : Std.HashMap String A :=
  (ps.foldl (fun (m, n) p =>
    if m.contains p.name then (m, n)
    else
      let (body, n') := annotate (n + 1) p.rhs
      (m.insert p.name (.prod n p.name body), n')) (({} : Std.HashMap String A), 1)).1

/-- The results of a node at a position: each end with at most two distinct
lists of trees. -/
abbrev R := Array (Nat × List (List Tree))

/-- What a run keeps: each node's results by position, the nodes entered
again before their result, each production span with two trees, the
production results, the combinations of results tried, and whether they
passed the limit. -/
structure St where
  memo : Std.HashMap Nat (Option R) := {}
  cycles : Nat := 0
  ambiguous : List (String × Nat × Nat) := []
  entries : Nat := 0
  work : Nat := 0
  aborted : Bool := false

instance : Inhabited St := ⟨{}⟩

/-- The tokens, the grammar and the limit on combinations of a run. -/
structure Env where
  toks : Array Tok
  table : Std.HashMap String A
  limit : Nat

abbrev M := ReaderT Env (StateM St)

/-- A list of trees added to at most two distinct ones. -/
def addTree (ls : List (List Tree)) (l : List Tree) : List (List Tree) :=
  if ls.length ≥ 2 || ls.any (treeListEq · l) then ls else ls ++ [l]

/-- Results being gathered, by end. -/
abbrev Acc := Std.HashMap Nat (List (List Tree))

/-- A list of trees ending at `k` added to the results being gathered. -/
def accAdd (acc : Acc) (k : Nat) (l : List Tree) : Acc :=
  acc.insert k (addTree (acc.getD k []) l)

/-- The results gathered. -/
def accOut (acc : Acc) : R := acc.fold (fun r k v => r.push (k, v)) #[]

mutual
/-- The results of a node at a position, each computed once. -/
partial def ends (a : A) (i : Nat) : M R := do
  match a with
  | .ref name =>
    match (← read).table[name]? with
    | some p => ends p i
    | none => return #[]
  | .nil => return #[(i, [[]])]
  | _ =>
    let key := a.key * ((← read).toks.size + 2) + i
    match (← get).memo[key]? with
    | some (some r) => return r
    | some none =>
      modify fun s => { s with cycles := s.cycles + 1 }
      return #[]
    | none =>
      if (← get).work > (← read).limit then
        modify fun s => { s with aborted := true }
        return #[]
      modify fun s => { s with memo := s.memo.insert key none }
      let r ← compute a i
      modify fun s => { s with memo := s.memo.insert key (some r) }
      return r

/-- The results of a node at a position from its children's. -/
partial def compute (a : A) (i : Nat) : M R := do
  match a with
  | .term _ x =>
    match (← read).toks[i]? with
    | some t => return if satisfies t x then #[(i + 1, [[Tree.leaf t]])] else #[]
    | none => return #[]
  | .prod _ name body =>
    let r ← ends body i
    let out : R := r.map fun (j, ls) => (j, ls.map fun ks => [Tree.node name ks])
    for (j, ls) in out do
      if ls.length ≥ 2 then
        modify fun s => { s with ambiguous := (name, i, j) :: s.ambiguous }
    modify fun s => { s with entries := s.entries + out.size }
    return out
  | .cons _ x rest =>
    let mut acc : Acc := {}
    let mut n := 0
    for (j, firsts) in ← ends x i do
      for (k, lasts) in ← ends rest j do
        for f in firsts do
          for l in lasts do
            acc := accAdd acc k (f ++ l)
            n := n + 1
    modify fun s => { s with work := s.work + n }
    return accOut acc
  | .alt _ xs =>
    let mut acc : Acc := {}
    for x in xs do
      for (j, ls) in ← ends x i do
        for l in ls do
          acc := accAdd acc j l
    return accOut acc
  | .opt _ x =>
    let mut acc : Acc := accAdd {} i []
    for (j, ls) in ← ends x i do
      for l in ls do
        acc := accAdd acc j l
    return accOut acc
  | .star _ x =>
    let mut acc : Acc := accAdd {} i []
    let mut n := 0
    for (j, firsts) in ← ends x i do
      for (k, lasts) in ← ends a j do
        for f in firsts do
          for l in lasts do
            acc := accAdd acc k (f ++ l)
            n := n + 1
    modify fun s => { s with work := s.work + n }
    return accOut acc
  | .ref _ | .nil => ends a i
end

/-- The most combinations of results one token list may try. -/
def workLimit : Nat := 100000000

/-- The oracle's trees of a production over all of a token list, and what
the run kept. -/
def oracle (table : Std.HashMap String A) (start : String) (toks : List Tok) : List (List Tree) × St :=
  let env : Env := { toks := toks.toArray, table, limit := workLimit }
  let (r, st) := Id.run (((ends (.ref start) 0).run env).run {})
  (((r.toList.find? (·.1 == toks.length)).map (·.2)).getD [], st)

/-- The grammar of the model, numbered once. -/
def grammarTable : Std.HashMap String A := tableOf grammar

/-- What the run over the cases counts. -/
structure Counts where
  lists : Nat := 0
  derived : Nat := 0
  oracleDerived : Nat := 0
  entries : Nat := 0
  cycles : Nat := 0
  sFail : List String := []
  cFail : List String := []
  uFail : List String := []
  unfinished : List String := []

/-- (S), (C) and (U) on one token list: `d` is what the recognizer gives it,
`trees` and `st` what the oracle gives and kept. A list whose run passed
the limit is counted unfinished and judged by none of them. -/
def judge (label : String) (d : Except SyntaxFailure Tree) (trees : List (List Tree)) (st : St) (c : Counts) :
    Counts :=
  if st.aborted then { c with unfinished := label :: c.unfinished } else
  let c := { c with
    lists := c.lists + 1, entries := c.entries + st.entries, cycles := c.cycles + st.cycles,
    oracleDerived := c.oracleDerived + (if trees.isEmpty then 0 else 1) }
  let c := match d with
    | .ok n =>
      let same := match trees with
        | [l] => treeListEq [n] l
        | _ => false
      { c with derived := c.derived + 1, sFail := if same then c.sFail else label :: c.sFail }
    | .error _ => c
  let c := if !trees.isEmpty && !d.toBool then { c with cFail := label :: c.cFail } else c
  match st.ambiguous with
  | (p, i, j) :: _ => { c with uFail := s!"{label}: {p} over tokens {i} to {j}" :: c.uFail }
  | [] => c

/-- (S), (C) and (U) on one token list derived from `start`. -/
def checkTokens (label start : String) (toks : List Tok) (c : Counts) : Counts :=
  let (trees, st) := oracle grammarTable start toks
  judge label (derive start toks) trees st c

/-- The checks on each segment of a record and, when every segment forms,
on the whole record. -/
def checkRecord (label : String) (kind : RecordKind) (bs : Bytes) (c : Counts) : Counts := Id.run do
  let mut c := c
  let mut all : List Tok := []
  let mut formed := true
  for (s, e) in segments kind bs do
    match formSegment s ((bs.drop s).take (e - s)) with
    | .ok toks =>
      c := checkTokens s!"{label}@{s}" kind.segmentStart toks c
      all := all ++ toks
    | .error _ => formed := false
  if formed then c := checkTokens label kind.start all c
  return c

/-- The checks on every record of a case. -/
def checkCase (id : String) (records : List (String × RecordKind × Bytes)) (c : Counts) : Counts :=
  records.foldl (fun c (name, kind, bs) => checkRecord s!"{id}:{(name.splitOn "/").getLast!}" kind bs c) c

/-- A tree with its first leaf's token taken from another token. -/
partial def replaceFirstLeaf (t : Tree) (tok : Tok) : Tree × Bool :=
  match t with
  | .leaf _ => (.leaf tok, true)
  | .node p kids =>
    let (kids', done) := kids.foldl (fun (acc, done) k =>
      if done then (acc ++ [k], true) else
        let (k', d) := replaceFirstLeaf k tok
        (acc ++ [k'], d)) ([], false)
    (.node p kids', done)

/-- Whether `judge` reports a failure of (S), (C) or (U) on one token list. -/
def reports (c : Counts) : Bool × Bool × Bool := (!c.sFail.isEmpty, !c.cFail.isEmpty, !c.uFail.isEmpty)

/-- The controls, each run through `judge` and each a failure it must report,
beside the same input unchanged, which it must pass: EX-1's recognizer tree
with its first leaf changed fails (S); a grammar whose start production
chooses between two productions that derive one token has a span with two
trees and fails (U), while one that chooses between two equal terminals has
one tree and passes; and `expr` derives `x` while `derive` from `expr`, which
is no start production, fails, which (C) reports. -/
def controls : List (String × Bool) :=
  let sCatches := match exDerived with
    | some (t, toks) =>
      match toks with
      | _ :: second :: _ =>
        let (t', _) := replaceFirstLeaf t second
        let (trees, st) := oracle grammarTable "program" toks
        reports (judge "S" (.ok t') trees st {}) == (true, false, false) &&
          reports (judge "S" (derive "program" toks) trees st {}) == (false, false, false)
      | _ => false
    | none => false
  let x : Ebnf := .term (.fixed "x")
  let twoProductions : List Production :=
    [{ name := "s", owner := "T", rhs := .alt [.ref "a", .ref "b"] },
     { name := "a", owner := "T", rhs := x }, { name := "b", owner := "T", rhs := x }]
  let twoTerminals : List Production := [{ name := "s", owner := "T", rhs := .alt [x, x] }]
  let (twoTrees, stTwo) := oracle (tableOf twoProductions) "s" (toksOf "x")
  let (oneTree, stOne) := oracle (tableOf twoTerminals) "s" (toksOf "x")
  let noTree : Except SyntaxFailure Tree := .error default
  let uCatches := twoTrees.length == 2 && (reports (judge "U" noTree twoTrees stTwo {})).2.2 &&
    oneTree.length == 1 && !(reports (judge "U" noTree oneTree stOne {})).2.2
  let (exprTrees, stExpr) := oracle grammarTable "expr" (toksOf "x")
  let cCatches := reports (judge "C" (derive "expr" (toksOf "x")) exprTrees stExpr {}) == (false, true, false)
  [("S: a changed leaf differs from the oracle's tree", sCatches),
   ("U: two productions over one token give two trees, two equal terminals one", uCatches),
   ("C: the oracle derives x from expr, derive does not", cCatches)]

/-- The lines a run ends with: the counts, the failures of each check, the
lists left unfinished and the controls. -/
def summary (c : Counts) : List String :=
  let few (l : List String) := ", ".intercalate (l.reverse.take 8)
  [s!"R lists={c.lists} entries={c.entries} cycles={c.cycles}",
   s!"R S checked={c.derived} failing={c.sFail.length} {few c.sFail}",
   s!"R C checked={c.oracleDerived} failing={c.cFail.length} {few c.cFail}",
   s!"R U checked={c.lists} failing={c.uFail.length} {few c.uFail}",
   s!"R unfinished={c.unfinished.length} {few c.unfinished}"] ++
  controls.map fun (n, ok) => s!"R control {if ok then "reports" else "MISSES"}: {n}"

end RecognizeProbe
