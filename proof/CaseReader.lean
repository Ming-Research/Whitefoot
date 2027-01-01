import Cases
import CaseSyntax
import Whitefoot.ReadProgram.Report

/-!
`lake exe reader CASE...`, run from this directory, judges each named
conformance case with the reader of source programs (`programReader`) and
reports what its checks give, from the one list `readerChecks`. An argument that
ends in `.wf`, or holds a `/`, is the path of a program that is no case.
`--entry FN` selects a function of a graph's own package as the entry, which is
otherwise the first entry its graph names.

For each program it prints its entry and fuel, the forms that were not read,
each failing check with its rule, its place and what is not met, the time of
each check that takes over half a second, and a line that begins with `RESULT`
whose fields a tab divides: the case, the expected kind, rule and place, the
result, the first failing check, its rule, its place, how the two compare, what
is not met, the unread forms, the entry, the fuel and the milliseconds.

A refusal at a lexical or grammar judgment is compared by its class, as
`lake exe syntax` compares it (`compareCase`), and has no rule or place of its
own. A place is compared only where the manifest pins one. The place of a point
or a node is the statement it is in, so such a place can agree only by holding
the pinned one.

It exits 1 where a name is no case, and 0 otherwise: what a refusal means is
for its reader to say.
-/

open Kernel Kernel.ReadProgram

namespace CaseReader

def std : Modules.DirId := ["<std>"]

partial def walk (root : System.FilePath) (pre : Modules.DirId) :
    IO (List Modules.DirId × List (Modules.FileId × Bytes)) := do
  let mut dirs : List Modules.DirId := [pre]
  let mut files : List (Modules.FileId × Bytes) := []
  for e in (← root.readDir).qsort (fun a b => a.fileName < b.fileName) do
    if ← e.path.isDir then
      let (d, f) ← walk e.path (pre ++ [e.fileName])
      dirs := dirs ++ d
      files := files ++ f
    else files := files ++ [((pre, e.fileName), (← IO.FS.readBinFile e.path).toList.map (·.toNat))]
  return (dirs, files)

/-- The source program a build makes of a file or of a directory, beside the
records of the standard library. A file that names nothing of the library is
read without it. -/
def program (path : System.FilePath) : IO SourceProgram := do
  let (sd, sf) ← walk "../lib/std" std
  let sf := sf.filter fun x => x.1.2 == "modules.wfg" || x.1.2 == "module.wfm"
  let kind := fun (x : Modules.FileId × Bytes) =>
    (x.1, (if x.1.2 == "modules.wfg" then RecordKind.graph else .source), x.2)
  if ← path.isDir then
    let (d, f) ← walk path []
    return { host := { dirs := d ++ sd, files := (f ++ sf).map (·.1) }, stdRoot := std, main := .graph [],
             records := (f ++ sf).map kind }
  let bytes ← IO.FS.readBinFile path
  let uses := (((String.fromUTF8? bytes).getD "std::").splitOn "std::").length != 1
  let text := bytes.toList.map (·.toNat)
  let main : Modules.FileId := ([], "main.wf")
  let sd := if uses then sd else []
  let sf := if uses then sf else []
  return { host := { dirs := [] :: sd, files := main :: sf.map (·.1) }, stdRoot := std, main := .bundle [main],
           records := (main, .source, text) :: sf.map kind }

/-- Evaluate now, and give the milliseconds it took. -/
@[noinline] def timed {α : Type} (f : Unit → α) : IO (α × Nat) := do
  let t ← IO.monoMsNow
  let r ← (IO.lazyPure f : IO α)
  return (r, (← IO.monoMsNow) - t)

/-- A constructor's own name. -/
def short (s : String) : String := (s.splitOn ".").getLast?.getD s

/-- A text on one line, cut to a length. -/
def line (s : String) (most : Nat := 600) : String :=
  let cs := s.toList.map fun c => if c == '\n' || c == '\t' then ' ' else c
  if cs.length > most then String.ofList (cs.take most) ++ "..." else String.ofList cs

def showSite (s : Modules.Site) : String :=
  s!"{"/".intercalate (s.file.1 ++ [s.file.2])}:{s.start}..{s.stop}"

def showPlace : Option Location → String
  | none => "none"
  | some l => (if l.exact then "" else "in ") ++ showSite l.site

/-- How the place of a refusal compares with the pinned one. -/
def comparePlace (pinned : Option (Nat × Nat)) : Option Location → String
  | found => match pinned, found with
    | none, _ => "place not pinned"
    | some _, none => "place not reported"
    | some (a, b), some l =>
      if l.site.start == a && l.site.stop == b then "same place"
      else if !l.exact && l.site.start ≤ a && b ≤ l.site.stop then "holds the pinned place"
      else "another place"

/-- Whether a finding is of a rule the case expects. -/
def sameRule (expected : List String) (f : Finding) : Bool := f.rules.any expected.contains

/-- How a result compares with the case. -/
def compareResult (c : Conformance.Case) (p : SourceProgram) (result : Result) (first : Option Failed)
    (place : Option Location) : String :=
  let wanted := c.kind != "reject"
  match result with
  | .noVerdict => "no verdict"
  | .accepted => if wanted then "agrees" else "accepted, to be refused"
  | .noEntry => if wanted then "agrees, without an entry" else "not refused, without an entry"
  | .refused =>
    match first with
    | none => "refused without a check"
    | some f =>
      if f.name == syntaxCheck then
        let own := p.records.filter fun r => r.1.1.head? != std.head?
        match compareCase c.kind c.rejections (judgeCase (own.map fun (id, kind, bs) => (id.2, kind, bs))) with
        | none => "agrees by class"
        | some d => "class differs: " ++ d
      else if wanted then "refused, to be accepted"
      else
        let pinned := match c.span, c.places with
          | some s, _ => some s
          | none, (_, a, b) :: _ => some (a, b)
          | none, [] => none
        (if f.found.head?.any (sameRule c.rejections) then "same rule"
          else if f.found.any (sameRule c.rejections) then "same rule, not first" else "another rule") ++
          ", " ++ comparePlace pinned place

/-- The entry a graph's program is judged at where none is given: the first its
graph names. Each other entry of the graph is composed with it
(`selectedComposition`). -/
def firstEntry (p : SourceProgram) (fuel : Nat) : Option Modules.DeclRef :=
  match p.main with
  | .bundle _ => none
  | .graph _ =>
    let raw := typedProgram (inputs p none fuel) p
    (Modules.namedEntries raw).head?.map (Modules.entryFunction raw.ownRoot)

/-- The case of a program that is none: nothing is expected of it. -/
def unexpected (path : String) : Conformance.Case :=
  { id := path, source := path, rules := [], multiple := false, kind := "none", rejections := [] }

def judge (c : Conformance.Case) (path : System.FilePath) (entry : Option Modules.DeclRef) : IO Unit := do
  let out ← IO.getStdout
  let say := fun (s : String) => do out.putStrLn s; out.flush
  let fuel := 64
  let begun ← IO.monoMsNow
  let p ← program path
  say s!"== {c.id}"
  let entry := entry <|> firstEntry p fuel
  let g := inputs p entry fuel
  let (read, ms) ← timed fun _ => readParallel g p
  let (r, ms') ← timed fun _ => readingReport g p read
  say s!"  read in {ms} + {ms'} ms; entry {if r.entry then "selected" else "none"}; fuel {fuel}"
  for (form, site) in r.unread do
    say s!"  unread {line form} at {(site.map showSite).getD "no site"}"
  for part in r.absent do say s!"  not whole: {part}"
  let mut failed : List Failed := []
  let given := readingOf g p read
  for check in readOnce g p read do
    let (found, ms) ← timed check.failures
    if ms > 500 then say s!"  {check.name}: {ms} ms"
    if !found.isEmpty then
      failed := failed ++ [{ name := check.name, found := found.map (explainCertificate given) }]
      -- What follows reads the records, or a reading that is not whole.
      if check.name == syntaxCheck || (check.name == readingCheck && !(r.unread.isEmpty && r.absent.isEmpty)) then break
  let shown := reported r failed
  for f in shown do
    for x in f.found.take 12 do
      let cls := (x.cls.map fun c => s!" class {short (reprStr c)}").getD ""
      say s!"  {f.name}:{cls} rule {x.rule}, place {showPlace (locate g p given x.spot)}: {line x.what}"
  let result := resultOf r failed
  let first := firstFailed r failed
  let head := first.bind (·.found.head?)
  let syntactic := first.any (·.name == syntaxCheck)
  let place := head.bind fun x => locate g p given x.spot
  let expectedPlace := match c.span with
    | some (a, b) => s!"{a}..{b}"
    | none => if c.places.isEmpty then "not pinned" else ", ".intercalate (c.places.map fun (n, a, b) => s!"{n}:{a}..{b}")
  let classes := ((first.map (·.found)).getD []).filterMap (·.cls)
  say ("\t".intercalate ["RESULT", c.id, c.kind, "/".intercalate c.rejections, expectedPlace, short (reprStr result),
    (first.map (·.name)).getD "none",
    if syntactic && !classes.isEmpty then "class " ++ "/".intercalate (classes.eraseDups.map fun c => short (reprStr c))
      else (head.map Finding.rule).getD "none",
    if syntactic && !classes.isEmpty then "outside the model" else showPlace place,
    if c.kind == "none" then "no case" else compareResult c p result first place,
    line ((head.map (·.what)).getD "none"),
    if r.unread.isEmpty then "none" else line (", ".intercalate (r.unread.map (·.1)).eraseDups),
    if r.entry then "selected" else "none", toString fuel, toString ((← IO.monoMsNow) - begun)])

end CaseReader

def main (args : List String) : IO UInt32 := do
  let (entry, names) := match args with
    | "--entry" :: fn :: rest => (some (Modules.DeclRef.decl ⟨[], []⟩ fn), rest)
    | _ => (none, args)
  if names.isEmpty then
    IO.eprintln "reader: name the cases, or the paths of programs, to judge"
    return 1
  let cases ← match ← Conformance.load with
    | .error why => throw (IO.userError why)
    | .ok cs => pure cs
  let mut missing := false
  for name in names do
    if name.endsWith ".wf" || name.contains '/' then
      CaseReader.judge (CaseReader.unexpected name) name entry
    else
      match cases.find? (·.id == name) with
      | some c => CaseReader.judge c ("../" ++ c.source) entry
      | none =>
        IO.eprintln s!"reader: {name} is no case of the manifest"
        missing := true
  return if missing then 1 else 0
