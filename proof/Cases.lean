import Std.Data.HashSet
import Lean.Data.Json

/-!
# Reading the conformance cases

The cases of `../tests/conformance/manifest.jsonl`, as `lake exe syntax` and
`lake exe runs` read them: one JSON object a line, beside blank lines and
comment lines that start with `#`.
-/

namespace Conformance

/-- Resolve the initial directory only when the invocation has one. -/
inductive ArrangedBytes where
  | exact (bytes : List UInt8)
  | initial (suffix : List UInt8)
  deriving BEq

def ArrangedBytes.resolve (directory : List UInt8) : ArrangedBytes → List UInt8
  | .exact bs => bs
  | .initial bs => directory ++ [47] ++ bs

inductive FixtureContent where
  | file (data : ArrangedBytes)
  | directory
  | link (target : List UInt8)
  deriving BEq

/-- The invocation supplied to the host. An absent argument vector uses the
executable's own name. Equal stream labels name one open file description. -/
structure Arrangement where
  argv : Option (List ArrangedBytes) := none
  stdin : Option (List UInt8) := none
  files : List (List UInt8 × FixtureContent) := []
  stdout : Option String := none
  stderr : Option String := none
  deriving BEq

def Arrangement.arguments (a : Arrangement) (directory executable : List UInt8) : List (List UInt8) :=
  match a.argv with
  | none => [executable]
  | some xs => xs.map (ArrangedBytes.resolve directory)

namespace Arrangement
open Lean (Json)

private def digit (c : Char) : Except String Nat :=
  if c.isDigit then pure (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then pure (c.toNat - 'a'.toNat + 10)
  else throw "expected lowercase hex"

private def pairs : List Char → Except String (List UInt8)
  | [] => pure []
  | [_] => throw "odd byte string length"
  | a :: b :: rest => do
    let value := (← digit a) * 16 + (← digit b)
    return value.toUInt8 :: (← pairs rest)

private def bytes (j : Json) : Except String (List UInt8) := do
  pairs (← j.getStr?).toList

private def arranged : Json → Except String ArrangedBytes
  | .obj fields => do
    match fields.toList with
    | [("initial", suffix)] => return .initial (← bytes suffix)
    | _ => throw "expected just an initial directory suffix"
  | j => .exact <$> bytes j

private def fixture (j : Json) : Except String (List UInt8 × FixtureContent) := do
  let path ← bytes (← j.getObjVal? "path")
  match (j.getObjVal? "bytes").toOption, (j.getObjVal? "directory").toOption,
      (j.getObjVal? "link").toOption with
  | some data, none, none => return (path, .file (← arranged data))
  | none, some (.bool true), none => return (path, .directory)
  | none, none, some target => return (path, .link (← bytes target))
  | _, _, _ => throw "expected one of bytes, directory or link"

def parse (j : Json) : Except String Arrangement := do
  let fields ← j.getObj?
  let mut a : Arrangement := {}
  for (name, value) in fields.toList do
    match name with
    | "argv" =>
      let args ← (← value.getArr?).toList.mapM arranged
      if args.isEmpty then throw "argv needs an invoked name"
      a := { a with argv := some args }
    | "stdin" => a := { a with stdin := some (← bytes value) }
    | "files" => a := { a with files := (← (← value.getArr?).toList.mapM fixture) }
    | "redirect" =>
      for (stream, label) in (← value.getObj?).toList do
        match stream with
        | "stdout" => a := { a with stdout := some (← label.getStr?) }
        | "stderr" => a := { a with stderr := some (← label.getStr?) }
        | _ => throw s!"unknown redirect stream {stream}"
    | _ => throw s!"unknown arrangement field {name}"
  return a

end Arrangement

structure Diagnostic where
  rule : String
  ordinal : Nat
  start : Nat
  stop : Nat
  expected : Option (List String)
  deriving BEq, Repr

/-- A single ordered diagnostic still constrains more than a rule alone. -/
inductive Rejection where
  | single (rule : String) (span : Option (Nat × Nat))
  | ordered (items : List Diagnostic)
  deriving BEq, Repr

structure Case where
  id : String
  source : String
  rules : List String
  kind : String
  arrange : Option Arrangement := none
  exit : Option Int := none
  rejection : Option Rejection := none

def Case.multiple (c : Case) : Bool :=
  match c.rejection with
  | some (.ordered _) => true
  | _ => false

def Case.rejections (c : Case) : List String :=
  match c.rejection with
  | some (.single rule _) => [rule]
  | some (.ordered items) => items.map (·.rule)
  | none => []

private def onlyFields (j : Lean.Json) (allowed : List String) : Except String Unit := do
  for (k, _) in (← j.getObj?).toList do
    unless allowed.contains k do throw s!"unexpected field {k}"

private def readRule (j : Lean.Json) (rules : List String) : Except String String := do
  let rule ← j.getObjValAs? String "rule"
  unless rules.contains rule do throw s!"unlisted rule {rule}"
  return rule

private def readDiagnostic (j : Lean.Json) (rules : List String) : Except String Diagnostic := do
  onlyFields j ["rule", "source_ordinal", "byte_start", "byte_end", "expected"]
  let rule ← readRule j rules
  let ordinal ← j.getObjValAs? Nat "source_ordinal"
  let start ← j.getObjValAs? Nat "byte_start"
  let stop ← j.getObjValAs? Nat "byte_end"
  if stop < start then throw "reversed diagnostic"
  let expected ← match (j.getObjVal? "expected").toOption with
    | none => pure none
    | some _ => do
      let ts ← j.getObjValAs? (List String) "expected"
      if ts.isEmpty || ts.any String.isEmpty || ts.eraseDups != ts then throw "invalid terminals"
      pure (some ts)
  return ⟨rule, ordinal, start, stop, expected⟩

private def readRejection (j : Lean.Json) (rules : List String) : Except String Rejection := do
  if let some ds := (j.getObjVal? "diagnostics").toOption then
    onlyFields j ["kind", "diagnostics"]
    let items ← (← ds.getArr?).toList.mapM fun d => readDiagnostic d rules
    if items.isEmpty then throw "empty diagnostics"
    for (a,b) in items.zip items.tail do
      if b.ordinal < a.ordinal || (a.ordinal == b.ordinal && b.start < a.start) then
        throw "diagnostics out of source order"
    return .ordered items
  onlyFields j ["kind", "rule", "span"]
  let rule ← readRule j rules
  let some s := (j.getObjVal? "span").toOption | return .single rule none
  onlyFields s ["start", "end"]
  let lo ← s.getObjValAs? Nat "start"
  let hi ← s.getObjValAs? Nat "end"
  if hi < lo then throw "reversed span"
  return .single rule (some (lo, hi))

/-- A line of the manifest, or why it is not a case. The case's source is the
file `cases/<id>.wf`, or for a module program the directory `cases/<id>`. -/
def parseLine (line : String) : IO (Except String Case) := do
  let read : Except String Case := do
    let j ← Lean.Json.parse line
    let id ← j.getObjValAs? String "id"
    unless (← j.getObjValAs? String "status") == "runnable" do throw "expected runnable case"
    let rules ← j.getObjValAs? (List String) "rules"
    let expect ← j.getObjVal? "expect"
    let kind ← expect.getObjValAs? String "kind"
    let exit ← if kind == "run" then some <$> expect.getObjValAs? Int "exit" else pure none
    let arrange ← match j.getObjVal? "arrange" with
      | .ok a => some <$> Arrangement.parse a
      | .error _ => pure none
    let rejection ← match kind with
      | "reject" => some <$> readRejection expect rules
      | "accept" => do onlyFields expect ["kind"]; pure none
      | "run" => do onlyFields expect ["kind", "exit"]; pure none
      | _ => throw s!"unknown verdict {kind}"
    pure { id, source := s!"tests/conformance/cases/{id}", rules, kind, arrange, exit, rejection }
  match read with
  | .error e => return .error s!"a manifest line is not a case ({e}): {line}"
  | .ok c =>
    if ← System.FilePath.isDir s!"../{c.source}" then
      if let some (.single _ (some _)) := c.rejection then
        return .error s!"{c.id}: span needs a single source"
      return .ok c
    return .ok { c with source := c.source ++ ".wf" }

/-- Compare identities in both directions. A file and a directory under
one ID count as two sources, even if their contents agree. -/
def checkIds (wanted actual : List String) (what : String) (label : String := "case") : Except String Unit := do
  let mut ids : Std.HashSet String := {}
  for id in wanted do
    if ids.contains id then throw s!"duplicate {label} {id}"
    ids := ids.insert id
  let mut seen : Std.HashSet String := {}
  for id in actual do
    if seen.contains id then throw s!"duplicate {what} {id}"
    unless ids.contains id do throw s!"unexpected {what} {id}"
    seen := seen.insert id
  for id in wanted do
    unless seen.contains id do throw s!"missing {what} {id}"

private def sourceIds : IO (List String) := do
  let root : System.FilePath := "../tests/conformance/cases"
  let mut ids := #[]
  for entry in ← root.readDir do
    if ← entry.path.isDir then
      ids := ids.push entry.fileName
    else if entry.fileName.endsWith ".wf" then
      ids := ids.push (entry.fileName.dropEnd 3).toString
  return ids.toList

/-- The manifest's cases, or the first line that is not one. -/
def load : IO (Except String (List Case)) := do
  let mut cases : Array Case := #[]
  for line in (← IO.FS.readFile "../tests/conformance/manifest.jsonl").splitOn "\n" do
    if line.toList.all Char.isWhitespace || line.startsWith "#" then continue
    match ← parseLine line with
    | .ok c => cases := cases.push c
    | .error e => return .error e
  let rows := cases.toList
  let sources ← sourceIds
  return do
    checkIds (rows.map (·.id)) sources "source"
    pure rows

end Conformance
