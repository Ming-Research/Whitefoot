import Whitefoot.ReadRecords.Graphs
import Whitefoot.ReadRecords.Program

/-!
# A case's directory as a module program

`lake exe runs` judges graph formation on every conformance case with a
`modules.wfg` and on the standard library (`Runs.lean`). This reads each
one's directory tree, and each graph record from its bytes by `readGraph`; a
record that does not derive is reported as unreadable, which a case whose
expected rejection is a lexical, grammar or canonical one is. The
conformance cases hold no symbolic link, so the tree it reads has none.
-/

namespace Kernel.Modules.Reader

open Kernel.Modules

/-- The directory the standard library's records are read under. -/
def stdDir : DirId := ["<std>"]

/-- The components of a path below a root, which the path extends. -/
def below (root path : System.FilePath) : List String :=
  (path.components.drop root.components.length).filter (· != "")

/-- The directories and regular files under `root`, named below `pre`. -/
def readTree (root : System.FilePath) (pre : DirId) : IO Host := do
  let entries ← root.walkDir
  let mut dirs : List DirId := [pre]
  let mut files : List FileId := []
  for e in entries do
    let rel := below root e
    if ← e.isDir then
      dirs := dirs ++ [pre ++ rel]
    else
      files := files ++ [(pre ++ rel.dropLast, rel.getLast?.getD "")]
  return { dirs, files }

/-- The host path of a file read under `pre` from `root`. -/
def hostPath (root : System.FilePath) (pre : DirId) (f : FileId) : System.FilePath :=
  ((f.1.drop pre.length) ++ [f.2]).foldl (fun (acc : System.FilePath) (c : String) => acc / c) root

/-- A record's bytes. -/
def readBytes (path : System.FilePath) : IO Bytes := do
  return (← IO.FS.readBinFile path).toList.map (·.toNat)

/-- The graph record a `modules.wfg`'s bytes derive. -/
def graphIn (f : FileId) (bs : Bytes) : Except String GraphRecord :=
  match ReadRecords.treeOf .graph bs with
  | none => .error "the record does not derive"
  | some t => if (ReadRecords.unreadGraph f t).isEmpty then .ok (ReadRecords.readGraph f t)
    else .error "a form of the record is not read"

/-- Every graph record of a tree. -/
def readGraphs (root : System.FilePath) (pre : DirId) (h : Host) :
    IO (Except String (List (DirId × GraphRecord))) := do
  let mut graphs : List (DirId × GraphRecord) := []
  for f in h.files do
    if f.2 == "modules.wfg" then
      match graphIn f (← readBytes (hostPath root pre f)) with
      | .ok g => graphs := graphs ++ [(f.1, g)]
      | .error why => return .error s!"{hostPath root pre f}: {why}"
  return .ok graphs

/-- A case's module program as graph formation reads it: the case's tree
and the standard library's, their graph records, and no record content,
which graph formation does not read. -/
def readModuleProgram (caseRoot stdRoot : System.FilePath) : IO (Except String Program) := do
  let caseHost ← readTree caseRoot []
  let stdHost ← readTree stdRoot stdDir
  match ← readGraphs caseRoot [] caseHost, ← readGraphs stdRoot stdDir stdHost with
  | .ok g1, .ok g2 =>
    let host : Host := { dirs := caseHost.dirs ++ stdHost.dirs, files := caseHost.files ++ stdHost.files }
    return .ok { host, stdRoot := stdDir, graphs := g1 ++ g2, records := [], main := .graph [] }
  | .error why, _ => return .error why
  | _, .error why => return .error why

/-- The standard library as a program of its own. -/
def readStdProgram (stdRoot : System.FilePath) : IO (Except String Program) := do
  let stdHost ← readTree stdRoot stdDir
  match ← readGraphs stdRoot stdDir stdHost with
  | .ok g => return .ok { host := stdHost, stdRoot := stdDir, graphs := g, records := [], main := .graph stdDir }
  | .error why => return .error why

/-- A graph record without its sites, for comparing a transcription with
what the reader reads. -/
def graphShape (g : GraphRecord) : GraphRecord :=
  { bindings := g.bindings.map (fun b => { b with site := default }),
    rows := g.rows.map (fun r => { r with site := default, deps := r.deps.map fun d => (d.1, default) }),
    entries := g.entries.map (fun e => { e with site := default }) }

end Kernel.Modules.Reader
