import Fixtures.GraphReader
import Whitefoot.Safety
import Whitefoot.Prelude.Cancellation

/-! Raw records shared by syntax and the program reader. No verdict,
rule list or arrangement is an input to the reading. -/
namespace Kernel.CaseSources
open Modules

structure Files where
  host : Host
  records : List (FileId × RecordKind × Bytes)

def name (f : FileId) : String := "/".intercalate (f.1 ++ [f.2])

/-- Keep non-record files in the host tree. Preserve file order independently
of directory enumeration and preserve even bytes that do not decode. -/
def directory (root : System.FilePath) (pre : DirId) : IO Files := do
  let h ← Modules.Reader.readTree root pre
  let files := sortBy (fun a b => decide (name a < name b)) h.files
  let mut records := #[]
  for f in files do
    let path := Modules.Reader.hostPath root pre f
    match path.extension with
    | some "wf" | some "wfm" => records := records.push (f, RecordKind.source, ← Modules.Reader.readBytes path)
    | some "wfg" => records := records.push (f, RecordKind.graph, ← Modules.Reader.readBytes path)
    | _ => pure ()
  return ⟨{ h with files }, records.toList⟩

def read (path : System.FilePath) : IO (Main × Files) := do
  if ← path.isDir then
    let files ← directory path []
    unless files.host.files.contains ([], "modules.wfg") do
      throw (IO.userError s!"{path}: missing module graph")
    return (.graph [], files)
  let some file := path.fileName | throw (IO.userError s!"{path}: missing source name")
  let f : FileId := ([], file)
  return (.bundle [f], ⟨{ dirs := [[]], files := [f] }, [(f, .source, ← Modules.Reader.readBytes path)]⟩)

/-- Install PRE-2 before reading declarations and calls, once per library. -/
def standard (root : System.FilePath) : IO Files := do
  let lib ← directory root Modules.Reader.stdDir
  let (file, text) := Prelude.timeImplementation Modules.Reader.stdDir
  if lib.host.files.contains file then throw (IO.userError "duplicate PRE-2 implementation")
  return ⟨{ lib.host with files := lib.host.files ++ [file] },
    lib.records ++ [(file, .source, bytesOf text)]⟩

def program (input : Main × Files) (lib : Files) : SourceProgram :=
  let (main, src) := input
  { main, stdRoot := Modules.Reader.stdDir
    host := { dirs := src.host.dirs ++ lib.host.dirs, files := src.host.files ++ lib.host.files,
              links := src.host.links ++ lib.host.links }
    records := src.records ++ lib.records }

/-- Section A needs graph records alone. Keep a failed graph derivation
visible even if no module in the bound unit refers to that graph. -/
def graphs (p : SourceProgram) : Except String Program := do
  let mut gs := #[]
  for (f, _, bs) in p.records do
    if f.2 == "modules.wfg" then
      match Modules.Reader.graphIn f bs with
      | .ok g => gs := gs.push (f.1, g)
      | .error why => throw s!"{name f}: {why}"
  return { host := p.host, stdRoot := p.stdRoot, main := p.main, records := [], graphs := gs.toList }

end Kernel.CaseSources
