import Cases
import CaseSyntax
import Whitefoot.Delivery
import Whitefoot.Example
import Whitefoot.Prelude.Cancellation
import Whitefoot.Prelude.Records

/-!
`lake exe syntax`, run from this directory, checks the model of the
lexical structure and the grammar of `spec/` (part L2) three ways.

1. It reads the `wf-ebnf` fences of `../spec/kernel-spec.md` and
   compares each production, in document order, with the grammar data of
   `Whitefoot/Grammar.lean`: its name, its owning rule and the structure of
   its right-hand side. It compares the worked example and PRE-1 in
   `../spec/kernel-appendix.md` with the library's literals, including
   the ordered declaration records and their parsed contract trees.
2. It checks that the grammar data is strong LL(2) (`strongLL2`), and prints
   each decision whose arms share a `SELECT_2` row.
3. It judges every conformance case of the manifest by the syntactic stages,
   and compares the result with the case's expected verdict. An accept or run case, and a reject case
   whose rule a later stage judges, passes every syntactic stage. A reject
   case whose rule is a lexical or grammar rule fails, in some segment or
   stage, a judgment of a class that the rule's conditions belong to: raw
   lexical formation, terminal membership, the value of a literal,
   derivation or the canonical rendering. Which rule a class's failure cites,
   and which of several defects comes first, attribute a rejection and are
   not compared.

It exits 1 on any difference, and prints the cases it leaves uncompared.
-/

open Kernel

/-- A string without its leading and trailing whitespace. -/
def trimChars (s : String) : String :=
  ofChars ((s.toList.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse

/-- A token of the EBNF of a fence. -/
inductive ETok where
  | str (s : String)
  | name (s : String)
  | lp
  | rp
  | bar
  | quest
  | star
  | plus
  deriving Repr, BEq

/-- The tokens of an EBNF right-hand side. -/
partial def lexEbnf (cs : List Char) (acc : Array ETok) : Except String (Array ETok) :=
  match cs with
  | [] => .ok acc
  | c :: rest =>
    if c.isWhitespace then lexEbnf rest acc
    else if c == '"' then
      let body := rest.takeWhile (· != '"')
      match rest.drop body.length with
      | _ :: more => lexEbnf more (acc.push (.str (ofChars body)))
      | [] => .error "an unterminated quoted atom"
    else if c.isAlpha || c == '_' then
      let w := cs.takeWhile fun x => x.isAlphanum || x == '_'
      lexEbnf (cs.drop w.length) (acc.push (.name (ofChars w)))
    else
      match c with
      | '(' => lexEbnf rest (acc.push .lp)
      | ')' => lexEbnf rest (acc.push .rp)
      | '|' => lexEbnf rest (acc.push .bar)
      | '?' => lexEbnf rest (acc.push .quest)
      | '*' => lexEbnf rest (acc.push .star)
      | '+' => lexEbnf rest (acc.push .plus)
      | _ => .error s!"the character {c}"

/-- The terminal or production a name in a fence denotes. -/
def nameNode (n : String) : Ebnf :=
  match n with
  | "IDENT" => .term .ident
  | "TYPEID" => .term .typeid
  | "LABEL" => .term .label
  | "OPNAME" => .term .opname
  | "STRING" => .term .string
  | "literal" => .term .literal
  | _ => .ref n

/-- Whether a token begins a primary. -/
def beginsPrimary : Option ETok → Bool
  | some (.str _) | some (.name _) | some .lp => true
  | _ => false

mutual
/-- A choice: sequences separated by `|`; one sequence alone is itself. -/
partial def pAlt (ts : Array ETok) (i : Nat) : Except String (Ebnf × Nat) := do
  let (first, j) ← pSeq ts i
  let mut arms := #[first]
  let mut k := j
  while ts[k]? == some ETok.bar do
    let (a, k') ← pSeq ts (k + 1)
    arms := arms.push a
    k := k'
  return (if arms.size == 1 then first else .alt arms.toList, k)

/-- A sequence of one or more repeated primaries; one alone is itself. -/
partial def pSeq (ts : Array ETok) (i : Nat) : Except String (Ebnf × Nat) := do
  let mut items : Array Ebnf := #[]
  let mut k := i
  while beginsPrimary ts[k]? do
    let (x, k') ← pPost ts k
    items := items.push x
    k := k'
  match items.toList with
  | [] => throw s!"an empty sequence at token {k}"
  | [x] => return (x, k)
  | xs => return (.seq xs, k)

/-- A primary followed by any `?`, `*` and `+`. -/
partial def pPost (ts : Array ETok) (i : Nat) : Except String (Ebnf × Nat) := do
  let (x, j) ← pPrim ts i
  let mut e := x
  let mut k := j
  let mut going := true
  while going do
    match ts[k]? with
    | some .quest =>
      e := .opt e
      k := k + 1
    | some .star =>
      e := .star e
      k := k + 1
    | some .plus =>
      e := .plus e
      k := k + 1
    | _ => going := false
  return (e, k)

/-- A quoted atom, a name, or a parenthesized choice. -/
partial def pPrim (ts : Array ETok) (i : Nat) : Except String (Ebnf × Nat) := do
  match ts[i]? with
  | some (.str s) => return (if s == "[0-9]+" then .term .digits else .term (.fixed s), i + 1)
  | some (.name n) => return (nameNode n, i + 1)
  | some .lp =>
    let (x, k) ← pAlt ts (i + 1)
    if ts[k]? == some ETok.rp then return (x, k + 1) else throw s!"no `)` at token {k}"
  | _ => throw s!"no primary at token {i}"
end

/-- The productions of every `wf-ebnf` fence of a document, in order, each
with its fence's rule. -/
def fenceProductions (text : String) : Except String (List Production) := do
  let mut out : Array Production := #[]
  let mut rule : Option String := none
  let mut cur : Option (String × String) := none
  for line in text.splitOn "\n" do
    if line.startsWith "```wf-ebnf" then
      rule := some (trimChars (ofChars (line.toList.drop 10)))
    else if line.startsWith "```" then
      if let (some r, some (n, body)) := (rule, cur) then
        let ts ← lexEbnf body.toList #[]
        let (e, k) ← pAlt ts 0
        if k != ts.size then throw s!"{n}: tokens left after its right-hand side"
        out := out.push { name := n, owner := r, rhs := e }
      rule := none
      cur := none
    else if let some r := rule then
      let parts := line.splitOn ":="
      if !line.startsWith " " && parts.length ≥ 2 then
        if let some (n, body) := cur then
          let ts ← lexEbnf body.toList #[]
          let (e, k) ← pAlt ts 0
          if k != ts.size then throw s!"{n}: tokens left after its right-hand side"
          out := out.push { name := n, owner := r, rhs := e }
        cur := some (trimChars (parts.headD ""), ":=".intercalate (parts.drop 1))
      else if let some (n, body) := cur then
        cur := some (n, body ++ " " ++ line)
  return out.toList

/-- The differences between the fences' productions and the grammar data. -/
def fenceDifferences (fromDoc : List Production) : List String :=
  let n := max fromDoc.length grammar.length
  (List.range n).filterMap fun i =>
    match fromDoc[i]?, grammar[i]? with
    | some d, some g =>
      if d.name != g.name then some s!"production {i}: the document has {d.name}, the data {g.name}"
      else if d.owner != g.owner then some s!"{d.name}: the document's rule is {d.owner}, the data's {g.owner}"
      else if reprStr d.rhs != reprStr g.rhs then
        some s!"{d.name}: the document has {reprStr d.rhs}\n  the data has {reprStr g.rhs}"
      else none
    | some d, none => some s!"production {i}: the document has {d.name}, the data has none"
    | none, some g => some s!"production {i}: the data has {g.name}, the document has none"
    | none, none => none

/-- The rules a semantic judgment of part L2 owns that need a context of the
later parts, whose cases are counted, not compared, beyond their syntax. -/
def contextRules : List String := ["GRAM-6", "GRAM-8", "GRAM-12", "GRAM-14", "GIVE-2"]

/-- The bytes of a file. -/
def readBytes (path : System.FilePath) : IO Bytes := do
  return (← IO.FS.readBinFile path).toList.map (·.toNat)

/-- The records of a case: its file, or the `.wf`, `.wfm` and `.wfg` files
under its directory, in path order. -/
def caseRecords (source : String) : IO (List (String × RecordKind × Bytes)) := do
  let path : System.FilePath := "../" ++ source
  if ← path.isDir then
    let files ← System.FilePath.walkDir path
    let mut out := #[]
    for f in files.qsort (fun a b => decide (a.toString < b.toString)) do
      match f.extension with
      | some "wf" | some "wfm" => out := out.push (f.toString, RecordKind.source, ← readBytes f)
      | some "wfg" => out := out.push (f.toString, RecordKind.graph, ← readBytes f)
      | _ => pure ()
    return out.toList
  else
    return [(source, .source, ← readBytes path)]

/-- Compare names, fields, types, readonly marks, variants and payloads in
declaration order. The theorem check also compares all generic bounds. -/
private def nominalMatches (item : Tree) (expected : String × Decl) : Bool := Id.run do
  let (name, d) := expected
  let [node] := item.kids | return false
  let expectedProd := if d.isOpaque then "struct_decl" else "enum_decl"
  if node.prod != expectedProd then return false
  let names := node.kids.filterMap fun
    | .leaf t => if t.shape == .upper then some t.text else none
    | _ => none
  if names != [name] then return false
  let gs := (Prelude.children node "generics").flatMap (Prelude.children · "gparam")
  let ts := gs.filterMap fun g =>
    (g.tokens.head?.filter (·.shape == .upper)).map (·.text)
  let field := fun (f : Field) =>
    (if f.readonly then ["readonly"] else []) ++ [f.name, ":",
      match f.ty with
      | .int 64 false => "u64"
      | .param i => ts[i]?.getD "?"
      | _ => "?"]
  let fs := (Prelude.children node "field").map fun f => f.tokens.map (·.text)
  let vs := (Prelude.children node "variant").map fun v => v.tokens.map (·.text)
  let variants := d.variants.map fun v =>
    [v.name, "("] ++ (List.intercalate [","] (v.fields.map field)) ++ [")", ";"]
  return fs == d.fields.map (fun f => field f ++ [";"]) && vs == variants

private def preludeMatches (lines : List String) : Bool := Id.run do
  if lines.countP (·.startsWith "[PRE-1]") != 1 || lines.countP (·.startsWith "## B.") != 1 then
    return false
  let pre := (lines.dropWhile (!·.startsWith "[PRE-1]")).takeWhile (!·.startsWith "## B.")
  let [_, structs, _, enums, _, functions, _] :=
    ("\n".intercalate pre).splitOn "```" | return false
  if functions != "\n" ++ "\n".intercalate Prelude.functionLines ++ "\n" then return false
  let some t := Prelude.parseFence [structs, enums] | return false
  if t.kids.length != Prelude.nominals.length then return false
  if !(t.kids.zip Prelude.nominals).all (fun (n, d) => nominalMatches n d) then return false
  let some parsed := Prelude.readFunctions Prelude.functionLines | return false
  return parsed.length == Prelude.functions.length &&
    (parsed.zip Prelude.functions).all fun (x, y) =>
      x.name == y.name && x.header == y.header && x.rangeNames == y.rangeNames &&
        Tree.sameList x.contract.toList y.contract.toList

/-- Whether the lines in the model (`Prelude/Cancellation.lean`) of the functions
of `std::time` with bodies are appendix B's: the structs they read lie in the
module's record, and the bodies are its two other fences, the comparisons of
instants first. -/
private def cancellationMatches (lines : List String) : Bool := Id.run do
  let marker := "`std::time`, the record `time/module.wfm`:"
  let section_ := ((lines.dropWhile (· != marker)).drop 1).takeWhile fun l => !(l.startsWith "`std::")
  let [_, record, _, instants, _, bodies, _] := ("\n".intercalate section_).splitOn "```" | return false
  return instants == "\n" ++ "\n".intercalate Prelude.instantLines ++ "\n" &&
    (record.splitOn ("\n".intercalate Prelude.instantTypeLines)).length == 2 &&
    bodies == "\n" ++ "\n".intercalate Prelude.cancellationLines ++ "\n" &&
    (record.splitOn ("\n".intercalate Prelude.cancellationTypeLines)).length == 2

def main : IO UInt32 := do
  let mut problems : Array String := #[]
  -- 1. The fences.
  let doc ← IO.FS.readFile "../spec/kernel-spec.md"
  match fenceProductions doc with
  | .error e => problems := problems.push s!"fences: the EBNF reader fails: {e}"
  | .ok ps =>
    let diffs := fenceDifferences ps
    for d in diffs do problems := problems.push s!"fences: {d}"
    IO.println s!"syntax: {ps.length} productions in the fences, {grammar.length} in the data, {diffs.length} differences"
  -- The worked example: the lines of `Example.lean` are the appendix's fence.
  let appendix := (← IO.FS.readFile "../spec/kernel-appendix.md").splitOn "\n"
  let fence := ((appendix.dropWhile (!·.startsWith "[EX-1]")).dropWhile (· != "```")).drop 1
    |>.takeWhile (· != "```")
  if fence != workedExampleLines then
    problems := problems.push "EX-1: the lines of Whitefoot/Example.lean are not the appendix's fence"
  if !preludeMatches appendix then
    problems := problems.push "PRE-1: the appendix and the modeled declarations differ"
  if !cancellationMatches appendix then
    problems := problems.push "PRE-2: the appendix and the modeled bodies of the cancellation functions differ"
  -- 2. Strong LL(2).
  IO.println s!"syntax: {ntNames.length} nonterminals, {bnf.length} lowered rules, {grammarTerms.length} terminal predicates"
  if first2?.isNone then problems := problems.push "grammar: FIRST_2 does not settle"
  if follow2?.isNone then problems := problems.push "grammar: FOLLOW_2 does not settle"
  for (d, i, j) in conflicts do
    problems := problems.push s!"grammar: arms {i} and {j} of {d} share a SELECT_2 row"
  for r in bnf do
    for s in r.rhs do
      if let .n m := s then
        if !ntNames.contains m then problems := problems.push s!"grammar: {r.lhs} refers to {m}, which no production defines"
  IO.println s!"syntax: strongLL2 = {strongLL2}"
  -- 3. The cases.
  match ← Conformance.load with
  | .error why => problems := problems.push s!"cases: {why}"
  | .ok cases =>
    let mut compared := 0
    let mut uncompared : Array String := #[]
    let mut differences : Array String := #[]
    let mut byKind : Array (String × Nat × Nat) := #[]
    for c in cases do
      let id := c.id
      let source := c.source
      let expect := c.kind
      let rejections := c.rejections
      let records ← caseRecords source
      let judged := judgeCase records
      compared := compared + 1
      if rejections.any contextRules.contains && judged.units.isEmpty then
        uncompared := uncompared.push id
      let difference := compareCase expect rejections judged
      match difference with
      | some d => differences := differences.push s!"{id}: {d}"
      | none => pure ()
      let k := if expect == "reject" then
          (if rejections.all (fun r => (ruleOutcomes r).contains .later) then "reject-later" else "reject-syntax")
        else expect
      let (seen, differs) := (byKind.find? (·.1 == k)).map (·.2) |>.getD (0, 0)
      let differs' := if difference.isSome then differs + 1 else differs
      byKind := (byKind.filter (·.1 != k)).push (k, seen + 1, differs')
    for d in differences do
      IO.println d
    for (k, seen, differs) in byKind do
      IO.println s!"syntax: {k}: {seen} cases, {differs} differ"
    IO.println (s!"syntax: {compared} cases judged, {differences.size} differ; {uncompared.size} cases pass the " ++
      s!"syntactic stages and wait for the context of parts L3 and L13 for {", ".intercalate contextRules}")
    for d in differences do problems := problems.push s!"case {d}"
  if problems.isEmpty then
    IO.println "syntax: no differences"
    return 0
  -- Piped standard output is buffered and standard error is not: flushing
  -- first keeps the problems last, where the end of the output is read.
  (← IO.getStdout).flush
  IO.eprintln s!"syntax: {problems.size} problems"
  for p in problems.toList.take 40 do
    IO.eprintln p
  return 1
