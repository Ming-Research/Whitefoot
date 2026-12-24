import Lean
import Whitefoot

/-!
`lake exe theorems`, run from this directory, checks the theorem table of
the model of `spec/next/`, `Whitefoot/theorems.txt`, against the declarations
under `Whitefoot`. Each line is `STATEMENT PART proved THEOREM` or
`STATEMENT PART open`. The check fails when a line has another form or a part
outside L1 to L14; when a listed statement is not a definition of namespace
`Kernel` whose type is `Prop`; when a closed `Prop` definition of the draft
model is not listed; when a `proved` line's theorem is missing or its type is
not exactly its statement; and when a statement is listed twice.

It also checks the model's data against the draft's text: each row of TYPE-1's table
of primitive types against `Kernel.primitiveTable`, cell by cell; each row of the type property
table in chapter 6 and in appendix B against `Kernel.table` and
`Kernel.hostTable`, cell by cell; each column's values against the table of
values; and the modifier, the type parameters' bounds and the number of const
parameters of each opaque struct and prelude enum the appendices declare
against `Kernel.Prelude.decls` and `Kernel.Host.decls`; and each host opaque
struct's cells in its module's table of the columns Changes by itself and
Settles once in appendix B against its `changes` and `settles` in
`Kernel.Host.decls`. It reports every
problem it finds.
-/

open Lean

def words (line : String) : List String :=
  (line.splitOn " ").filter (· != "")

def validPart (part : String) : Bool :=
  (List.range 14).any fun k => part == s!"L{k + 1}"

def ofChars (cs : List Char) : String :=
  cs.foldl String.push ""

/-- A text without its leading and trailing white space. -/
def trimText (s : String) : String :=
  ofChars ((s.toList.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse

/-- Whether a text ends with another. -/
def endsWithText (s suffix : String) : Bool :=
  suffix.toList.reverse.isPrefixOf s.toList.reverse

/-- The cells of a Markdown table row, trimmed. -/
def rowCells (line : String) : List String :=
  (((line.splitOn "|").map trimText).drop 1).dropLast

/-- The header row and the data rows of each table whose header row starts
with `head`, in order. -/
def tablesHeaded (text head : String) : Array (List String × Array (List String)) := Id.run do
  let mut out : Array (List String × Array (List String)) := #[]
  let mut header : Option (List String) := none
  let mut rows : Array (List String) := #[]
  let mut separator := false
  for line in text.splitOn "\n" do
    match header with
    | none =>
      if line.startsWith head then
        header := some (rowCells line)
        rows := #[]
        separator := true
    | some h =>
      if separator then
        separator := false
      else if line.startsWith "|" then
        rows := rows.push (rowCells line)
      else
        out := out.push (h, rows)
        header := none
  if let some h := header then
    out := out.push (h, rows)
  return out

/-- A value as the table of values writes it, without its backticks. -/
def unticked (s : String) : String :=
  let cs := s.toList
  if cs.length ≥ 2 && cs.head? == some '`' && cs.getLast? == some '`' then ofChars (cs.drop 1).dropLast
  else s

/-- Whether two lists hold the same values, each once. -/
def sameSet (a b : List String) : Bool :=
  a.length == b.length && a.all (b.contains ·) && b.all (a.contains ·) && a.eraseDups.length == a.length

/-- The problems of one table's rows against the model's rows. -/
def rowProblems (place : String) (spec : Array (List String)) (model : List Kernel.TypeRow) :
    Array String := Id.run do
  let mut problems : Array String := #[]
  if spec.size != model.length then
    problems := problems.push s!"{place}: the draft has {spec.size} rows, the library {model.length}"
  for (cells, row) in spec.toList.zip model do
    let lean := row.cells
    if cells != lean then
      let first := (cells.zip lean).find? (fun (a, b) => a != b)
      let which := match first with
        | some (a, b) => s!"the draft has `{a}` where the library has `{b}`"
        | none => s!"the draft has {cells.length} cells, the library {lean.length}"
      let form := cells.headD "?"
      problems := problems.push s!"{place}: the row of {form} differs: {which}"
  return problems

/-- The text of a bound as a declaration writes it after `: `. -/
def boundText : Kernel.Bound → String
  | .none => "" | .drop => "drop" | .copy => "copy" | .int => "Int" | .eq => "Eq"
  | .float => "Float"

/-- A declaration line of the appendices: its keyword (`struct` or `enum`),
its modifier, its name, its type parameters' bounds and its number of const
parameters. -/
structure DeclLine where
  kind : String
  modifier : String
  name : String
  bounds : List String
  consts : Nat

/-- The declaration a line of the appendices opens, if it opens an opaque
struct or an enum. -/
def declLine (line : String) : Option DeclLine :=
  let ws := words line
  let ws := if ws.head? == some "public" then ws.drop 1 else ws
  let (kind, modifier, rest) := match ws with
    | "opaque" :: "nocopy" :: "struct" :: r => ("struct", "nocopy", r)
    | "opaque" :: "nodrop" :: "struct" :: r => ("struct", "nodrop", r)
    | "opaque" :: "struct" :: r => ("struct", "", r)
    | "enum" :: r => ("enum", "", r)
    | _ => ("", "", [])
  if kind == "" then none else
  let text := (" ".intercalate rest).toList
  let nameChars := text.takeWhile Char.isAlphanum
  let after := text.drop nameChars.length
  let params := if after.head? == some '<' then
      ((ofChars ((after.drop 1).takeWhile (· != '>'))).splitOn ", ").map trimText
    else []
  let consts := (params.filter (·.startsWith "const ")).length
  let bounds := (params.filter (!·.startsWith "const ")).map fun p =>
    match p.splitOn ": " with
    | [_, b] => b
    | _ => ""
  some { kind, modifier, name := ofChars nameChars, bounds, consts }

/-- The library's declaration of a name the appendices declare: the prelude's
of that name, or the host module's whose path ends in it. -/
def libraryDecl (name : String) : Option Kernel.Decl :=
  ((Kernel.Prelude.decls ++ Kernel.Host.decls).find? fun (d, _) =>
    match d with
    | .prelude n => n == name
    | .host p => endsWithText p ("::" ++ name)
    | .program _ _ => false).map (·.2)

/-- The text of a modifier as a declaration writes it. -/
def modifierText : Kernel.Modifier → String
  | .none => "" | .nocopy => "nocopy" | .nodrop => "nodrop"

/-- The problems of the model's prelude and host declarations against the
appendices' declaration lines: each opaque struct the appendices declare, and
each enum of appendix A, has a library declaration of its kind, modifier,
type parameters' bounds and number of const parameters, and the library
declares nothing else. -/
def declProblems (appendix : String) : Array String := Id.run do
  let mut problems : Array String := #[]
  let mut seen : Array String := #[]
  let mut inA := false
  let mut number := 0
  for line in appendix.splitOn "\n" do
    number := number + 1
    if line.startsWith "## " then
      inA := line.startsWith "## A."
    let place := s!"../spec/next/kernel-appendix.md:{number}"
    match declLine line with
    | none => pure ()
    | some dl =>
      if dl.kind == "enum" && !inA then continue
      seen := seen.push dl.name
      match libraryDecl dl.name with
      | none => problems := problems.push s!"{place}: the library declares no {dl.name}"
      | some d =>
        let kind := match d.kind with | .struct => "struct" | .enum => "enum"
        if kind != dl.kind then
          problems := problems.push s!"{place}: {dl.name} is a {dl.kind}, the model's a {kind}"
        if dl.kind == "struct" && !d.isOpaque then
          problems := problems.push s!"{place}: the model's {dl.name} is not opaque"
        if modifierText d.modifier != dl.modifier then
          problems := problems.push
            s!"{place}: {dl.name} carries `{dl.modifier}`, the model's `{modifierText d.modifier}`"
        if d.tparams.map boundText != dl.bounds then
          problems := problems.push
            s!"{place}: {dl.name}'s type parameters are bounded {dl.bounds}, the model's {d.tparams.map boundText}"
        if d.cparams != dl.consts then
          problems := problems.push
            s!"{place}: {dl.name} has {dl.consts} const parameters, the model's {d.cparams}"
  for (d, _) in Kernel.Prelude.decls ++ Kernel.Host.decls do
    let name := match d with
      | .prelude n => n
      | .host p => (p.splitOn "::").getLastD p
      | .program _ n => n
    if !seen.contains name then
      problems := problems.push s!"the library declares {name}, which the appendices do not"
  return problems

/-- The problems of the model's host declarations against appendix B's
module tables of the columns Changes by itself and Settles once: each row names
one host opaque struct whose `changes` and `settles` are its cells, `yes` or
`no`, and each host opaque struct has exactly one row. -/
def hostCellProblems (appendix : String) : Array String := Id.run do
  let mut problems : Array String := #[]
  let mut named : Array String := #[]
  for (_, rows) in tablesHeaded appendix "| Opaque struct | Changes by itself | Settles once |" do
    for cells in rows do
      let name := unticked (cells.headD "")
      named := named.push name
      match libraryDecl name with
      | none => problems := problems.push s!"../spec/next/kernel-appendix.md: a host module's table names {name}, which the model does not declare"
      | some d =>
        for (column, cell, value) in [("Changes by itself", cells.getD 1 "", d.changes),
            ("Settles once", cells.getD 2 "", d.settles)] do
          if cell != "yes" && cell != "no" then
            problems := problems.push s!"../spec/next/kernel-appendix.md: {name}'s cell of {column} is `{cell}`, neither yes nor no"
          else if value != (cell == "yes") then
            problems := problems.push
              s!"../spec/next/kernel-appendix.md: {name}'s cell of {column} is `{cell}`, the model's `{if value then "yes" else "no"}`"
  for (d, _) in Kernel.Host.decls do
    let name := match d with
      | .host p => (p.splitOn "::").getLastD p
      | .prelude n | .program _ n => n
    let rows := (named.filter (· == name)).size
    if rows != 1 then
      problems := problems.push
        s!"../spec/next/kernel-appendix.md: the host modules' tables have {rows} rows of {name}, not one"
  return problems

/-- The problems of the model's primitive types against TYPE-1's table:
each row's keyword, class and width, in order, a width of `none` being no
width. -/
def primitiveProblems (spec : String) : Array String := Id.run do
  let label := "../spec/next/kernel-spec.md, TYPE-1"
  match tablesHeaded spec "| Production keyword |" with
  | #[(_, rows)] =>
    let mut problems : Array String := #[]
    if rows.size != Kernel.primitiveTable.length then
      problems := problems.push s!"{label}: {rows.size} rows, the model's table {Kernel.primitiveTable.length}"
    for (row, lib) in rows.toList.zip Kernel.primitiveTable do
      let width := match lib.2.2 with
        | some n => toString n
        | none => "none"
      let libRow := [lib.1, lib.2.1, width]
      let specRow := row.map unticked
      if specRow != libRow then
        problems := problems.push s!"{label}: the row {specRow} is not the model's {libRow}"
    return problems
  | ts => return #[s!"{label}: {ts.size} tables of primitive types, not one"]

/-- The problems of the model's property table against the draft's text. -/
def tableProblems (spec appendix : String) : Array String := Id.run do
  let mut problems : Array String := #[]
  let head := "| Type form |"
  match tablesHeaded spec head, tablesHeaded appendix head with
  | #[(h, rows)], #[(_, hostRows)] =>
    if h.drop 1 != Kernel.columnValues.map (·.1) then
      problems := problems.push
        s!"../spec/next/kernel-spec.md: the property table's columns {h.drop 1} are not the model's {Kernel.columnValues.map (·.1)}"
    problems := problems ++ rowProblems "../spec/next/kernel-spec.md, TYPE-12" rows Kernel.table
    problems := problems ++ rowProblems "../spec/next/kernel-appendix.md, appendix B" hostRows
      Kernel.hostTable
  | a, b =>
    problems := problems.push
      s!"the draft has {a.size} property tables in chapter 6 and {b.size} in the appendices, not one each"
  match tablesHeaded spec "| Column | Value |" with
  | #[(_, values)] =>
    for (column, lean) in Kernel.columnValues do
      let draft := (values.toList.filter (·.headD "" == column)).map fun r => unticked (r.getD 1 "")
      if !sameSet draft lean then
        problems := problems.push
          s!"../spec/next/kernel-spec.md: the column {column} has the values {draft}, the library {lean}"
    for r in values do
      let column := r.headD ""
      if !(Kernel.columnValues.any (·.1 == column)) then
        problems := problems.push
          s!"../spec/next/kernel-spec.md: the table of values names a column {column} the model lacks"
  | a =>
    problems := problems.push s!"the draft has {a.size} tables of values, not one"
  return problems ++ declProblems appendix ++ hostCellProblems appendix

/-- The name of a declaration of namespace `Kernel`. -/
def kernelName (s : String) : Name := (`Kernel).append s.toName

def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Whitefoot }] {}
  let mut problems : Array String := #[]
  -- Every closed `Prop` definition under the draft root: a statement.
  let mut statements : Array Name := #[]
  for i in [0:env.header.moduleNames.size] do
    if (`Whitefoot).isPrefixOf env.header.moduleNames[i]! then
      for n in env.header.moduleData[i]!.constNames do
        if let some (.defnInfo d) := env.find? n then
          if d.type.isProp && !n.isInternal then
            statements := statements.push n
  let mut listed : Array Name := #[]
  let mut number := 0
  let mut proved := 0
  for line in (← IO.FS.readFile "Whitefoot/theorems.txt").splitOn "\n" do
    number := number + 1
    let place := s!"Whitefoot/theorems.txt:{number}"
    let ws := words line
    if ws.isEmpty || (ws.head?.getD "").startsWith "#" then continue
    let parsed : Option (String × String × Option String) :=
      match ws with
      | [s, p, "proved", t] => some (s, p, some t)
      | [s, p, "open"] => some (s, p, none)
      | _ => none
    match parsed with
    | none =>
      problems := problems.push
        s!"{place}: not `STATEMENT PART proved THEOREM` or `STATEMENT PART open`: {line}"
    | some (stmt, part, proof?) =>
      if !validPart part then
        problems := problems.push s!"{place}: {part} is not a part of the model, L1 to L14"
      let name := kernelName stmt
      if listed.contains name then
        problems := problems.push s!"{place}: {stmt} is listed twice"
      listed := listed.push name
      match env.find? name with
      | some (.defnInfo d) =>
        if !d.type.isProp then
          problems := problems.push s!"{place}: {name} is a definition whose type is not Prop"
        else if !statements.contains name then
          problems := problems.push s!"{place}: {name} is not a definition under Whitefoot"
      | some _ => problems := problems.push s!"{place}: {name} is not a definition"
      | none => problems := problems.push s!"{place}: the draft model has no statement {name}"
      if let some t := proof? then
        let tname := kernelName t
        match env.find? tname with
        | some (.thmInfo th) =>
          if th.type == mkConst name then
            proved := proved + 1
          else
            problems := problems.push
              s!"{place}: the theorem {tname} does not have exactly the type {name}"
        | some _ => problems := problems.push s!"{place}: {tname} is not a theorem"
        | none => problems := problems.push s!"{place}: the draft model has no theorem {tname}"
  for n in statements do
    if !listed.contains n then
      problems := problems.push s!"{n} is a closed Prop definition of the draft model that Whitefoot/theorems.txt does not list"
  let tables := tableProblems (← IO.FS.readFile "../spec/next/kernel-spec.md")
    (← IO.FS.readFile "../spec/next/kernel-appendix.md")
  problems := problems ++ tables
  problems := problems ++ primitiveProblems (← IO.FS.readFile "../spec/next/kernel-spec.md")
  if problems.isEmpty then
    IO.println s!"theorems: {listed.size} statements listed, {proved} proved, {listed.size - proved} open"
    IO.println (s!"tables: {Kernel.table.length + Kernel.hostTable.length} property table rows, " ++
      s!"{Kernel.columnValues.length} columns, {(Kernel.Prelude.decls ++ Kernel.Host.decls).length} " ++
      s!"declarations and {Kernel.Host.decls.length} host modules' rows agree with the draft")
    return 0
  for p in problems do
    IO.eprintln p
  IO.eprintln s!"theorems: {problems.size} problems"
  return 1
