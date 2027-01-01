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

/-- One case: its id, its source relative to the repository, the kind its
expectation names, the exit status a run case's expectation names, and the
rule of each rejection its expectation names, in order. -/
structure Case where
  id : String
  source : String
  rules : List String
  multiple : Bool
  kind : String
  arrange : Option Arrangement := none
  exit : Option Int := none
  rejections : List String

/-- A line of the manifest, or why it is not a case. The case's source is the
file `cases/<id>.wf`, or for a module program the directory `cases/<id>`. -/
def parseLine (line : String) : IO (Except String Case) := do
  let read : Except String Case := do
    let j ← Lean.Json.parse line
    let id ← j.getObjValAs? String "id"
    let rules ← j.getObjValAs? (List String) "rules"
    let expect ← j.getObjVal? "expect"
    let kind ← expect.getObjValAs? String "kind"
    let exit ← if kind == "run" then some <$> expect.getObjValAs? Int "exit" else pure none
    let arrange ← match j.getObjVal? "arrange" with
      | .ok a => some <$> Arrangement.parse a
      | .error _ => pure none
    let multiple := (expect.getObjVal? "diagnostics").toOption.isSome
    let rejections ←
      if multiple then do
        let ds ← expect.getObjValAs? (Array Lean.Json) "diagnostics"
        ds.toList.mapM fun d => d.getObjValAs? String "rule"
      else if kind == "reject" then do
        let rule ← expect.getObjValAs? String "rule"
        pure [rule]
      else if kind == "run" || kind == "accept" then pure []
      else throw s!"unknown verdict {kind}"
    pure { id, source := s!"tests/conformance/cases/{id}", rules, kind, arrange, exit, multiple, rejections }
  match read with
  | .error e => return .error s!"a manifest line is not a case ({e}): {line}"
  | .ok c =>
    if ← System.FilePath.isDir s!"../{c.source}" then return .ok c
    return .ok { c with source := c.source ++ ".wf" }

/-- The manifest's cases, or the first line that is not one. -/
def load : IO (Except String (List Case)) := do
  let mut cases : Array Case := #[]
  for line in (← IO.FS.readFile "../tests/conformance/manifest.jsonl").splitOn "\n" do
    if line.toList.all Char.isWhitespace || line.startsWith "#" then continue
    match ← parseLine line with
    | .ok c => cases := cases.push c
    | .error e => return .error e
  return .ok cases.toList

end Conformance
