import Cases
import Fixtures.ProgramSource
import Whitefoot.ReadProgram.Parallel.Defs
import Whitefoot.Prelude.Cancellation

/-! Temporary (W2452): what `strayCallees` reports on each named case. -/

open Kernel Kernel.ReadProgram

def tmpStd : Modules.DirId := ["<std>"]

partial def tmpWalk (root : System.FilePath) (pre : Modules.DirId) :
    IO (List Modules.DirId × List (Modules.FileId × Bytes)) := do
  let mut dirs : List Modules.DirId := [pre]
  let mut files : List (Modules.FileId × Bytes) := []
  for e in (← root.readDir).qsort (fun a b => a.fileName < b.fileName) do
    if ← e.path.isDir then
      let (d, f) ← tmpWalk e.path (pre ++ [e.fileName])
      dirs := dirs ++ d
      files := files ++ f
    else files := files ++ [((pre, e.fileName), (← IO.FS.readBinFile e.path).toList.map (·.toNat))]
  return (dirs, files)

def tmpProgram (path : System.FilePath) : IO SourceProgram := do
  let (sd, sf) ← tmpWalk "../lib/std" tmpStd
  let sf := sf.filter fun x => x.1.2 == "modules.wfg" || x.1.2 == "module.wfm" || x.1.2.endsWith ".wf"
  let (timeFile, timeText) := Prelude.timeImplementation tmpStd
  let sf := sf ++ [(timeFile, timeText.toUTF8.toList.map (·.toNat))]
  let kind := fun (x : Modules.FileId × Bytes) =>
    (x.1, (if x.1.2 == "modules.wfg" then RecordKind.graph else .source), x.2)
  if ← path.isDir then
    let (d, f) ← tmpWalk path []
    return { host := { dirs := d ++ sd, files := (f ++ sf).map (·.1) }, stdRoot := tmpStd, main := .graph [],
             records := (f ++ sf).map kind }
  let bytes ← IO.FS.readBinFile path
  let uses := (((String.fromUTF8? bytes).getD "std::").splitOn "std::").length != 1
  let main : Modules.FileId := ([], "main.wf")
  let sd := if uses then sd else []
  let sf := if uses then sf else []
  return { host := { dirs := [] :: sd, files := main :: sf.map (·.1) }, stdRoot := tmpStd, main := .bundle [main],
           records := (main, .source, bytes.toList.map (·.toNat)) :: sf.map kind }

def main (args : List String) : IO UInt32 := do
  let cases ← match ← Conformance.load with
    | .error why => throw (IO.userError why)
    | .ok cs => pure cs
  let out ← IO.getStdout
  match args with
  | ["list"] =>
    for c in cases do
      if c.kind == "run" || c.kind == "accept" then out.putStrLn c.id
  | _ =>
    for name in args do
      let some c := cases.find? (·.id == name) | throw (IO.userError s!"no case {name}")
      let src ← tmpProgram ("../" ++ c.source)
      let g : Given := match src.main with
        | .bundle _ => Fixtures.given
        | .graph _ =>
          let raw := typedProgram { Fixtures.given with entry := none } src
          { Fixtures.given with entry := (Modules.namedEntries raw).head?.map (Modules.entryFunction raw.ownRoot) }
      let b := builtOf g src
      let o := outerOf b
      let prm := rowInputs b o (selectedOf b)
      let show_ := fun (us : List ReadRecords.Unread) =>
        " ".intercalate ((us.take 4).map fun u => s!"{reprStr u.form}@{u.site.file.2}:{u.site.start}..{u.site.stop}")
      let stray := b.strayCallees prm
      -- every call the check looks at, which shows it read the program
      let all := b.strayFrom prm fun _ => []
      let sites := programSites b o
      let linked := if sites.isEmpty then "no site" else
        match readCallsChecked b o sites with
        | .error us => s!"unread bodies {us.length}"
        | .ok calls => s!"linked {(b.strayCallees calls.points.code.base.params).length} of {(b.strayFrom calls.points.code.base.params fun _ => []).length}"
      out.putStrLn ("\t".intercalate ["RESULT", name, toString stray.length, toString all.length,
        toString b.units.length, linked, (show_ stray).replace "\n" " "])
  return 0
