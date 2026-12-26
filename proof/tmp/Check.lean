import Whitefoot.ReadRecords.Program
import Fixtures.Probes
import Fixtures.GraphReader
import RunChecks.Records
open Kernel Kernel.Modules
open Kernel.ReadRecords (readItem unreadIn readGraph unreadGraph treeOf)

partial def files (d : System.FilePath) : IO (Array System.FilePath) := do
  let mut out := #[]
  for e in (← d.readDir) do
    if ← e.path.isDir then out := out ++ (← files e.path) else out := out.push e.path
  return out

def bytes (p : System.FilePath) : IO Bytes := do return (← IO.FS.readBinFile p).toList.map (·.toNat)

def diffAt (a b : String) : String := Id.run do
  let xs := a.toList.toArray
  let ys := b.toList.toArray
  let mut i := 0
  while i < xs.size && i < ys.size && xs[i]! == ys[i]! do i := i + 1
  let lo := i - 60
  let cut (z : Array Char) := String.ofList ((z.toList.drop lo).take 220) |>.replace "\n" " "
  return s!"\n    T {cut xs}\n    R {cut ys}"

def flat (s : String) : String := String.ofList (s.toList.foldr (fun c acc => if (c == ' ' || c == '\n') && acc.head? == some ' ' then acc else (if c == '\n' then ' ' else c) :: acc) [])

def main : IO UInt32 := do
  let mut n := 0
  let mut nitems := 0
  let mut forms : List (String × Nat) := []
  for root in ["../tests/conformance/cases", "../tests/conformance/next/cases", "../lib/std", "../tests/programs"] do
    unless ← System.FilePath.pathExists root do continue
    for p in (← files root) do
      if p.extension == some "wf" || p.extension == some "wfm" then
        let some t := treeOf .source (← bytes p) | continue
        n := n + 1
        let f : FileId := ([], p.toString)
        for i in t.kids do
          nitems := nitems + 1
          let (v, us) := readItem f i
          for u in unreadIn f i do
            let k := reprStr u.form
            forms := (k, (forms.lookup k).getD 0 + 1) :: forms.filter (·.1 != k)
          if let .decl d := v then
            let r : RecordView := { items := [v], uses := us }
            unless L3.SourceRecord.shape d do IO.println s!"SHAPE {p} {d.name}"
            unless L3.SourceRecord.kindShape d do IO.println s!"KIND {p} {d.name}"
            unless L3.SourceRecord.paths f r d do IO.println s!"PATHS {p} {d.name}"
          if let .aliasItem a := v then
            unless L3.SourceRecord.aliasClass a do IO.println s!"ALIAS {p} {a.name}"
      if p.extension == some "wfg" then
        if let some t := treeOf .graph (← bytes p) then
          let f : FileId := ([], "modules.wfg")
          let g := readGraph f t
          unless (unreadGraph f t).isEmpty do IO.println s!"GRAPH-UNREAD {p}"
          match Reader.parseGraph f (← IO.FS.readFile p) with
          | .ok h =>
            unless Reader.graphShape g == Reader.graphShape h do IO.println s!"GRAPH {p}"
            unless g.rows.map (·.site) == h.rows.map (·.site) do IO.println s!"GRAPH-SITES {p}"
          | .error e => IO.println s!"GRAPH-OLD {p} {e}"
  IO.println s!"{n} records {nitems} items; unread {forms}"
  let mut ok := 0
  for pr in Fixtures.probes do
    let some p := pr.program | continue
    unless pr.inManifest do continue
    for (f, r) in p.records do
      if f.1.take 1 == ["<std>"] then continue
      let mut path : System.FilePath := "../tests/conformance/cases"
      match p.main with
      | .bundle _ =>
        path := path / f.2
        unless ← path.pathExists do path := (("../tests/conformance/next/cases" : System.FilePath)) / f.2
      | .graph _ => path := (f.1 ++ [f.2]).foldl (fun (a : System.FilePath) (b : String) => a / b) (path / pr.id)
      unless ← path.pathExists do IO.println s!"NOFILE {path}"; continue
      match treeOf .source (← bytes path) with
      | none => IO.println s!"NOTREE {path}"
      | some t =>
        let got : RecordView := L3.SourceRecord.assemble (t.kids.map (readItem f))
        let a := Records.siteless { r with frontiers := [] }
        let b := Records.siteless got
        if a == b then ok := ok + 1
        else
          IO.println s!"PROBE {pr.id} {f.2} items {a.items.length} {b.items.length}"
          for (x, y) in a.items.zip b.items do
            unless x == y do IO.println (diffAt (flat (reprStr x)) (flat (reprStr y)))
        let named (l : List Modules.Use) := l.filterMap fun (u : Modules.Use) => match u.kind with | UseKind.path dom q => some (reprStr dom ++ q.text ++ reprStr u.role) | _ => none
        unless named r.uses == named got.uses do IO.println s!"USES {pr.id} {f.2}\n    T {named r.uses}\n    R {named got.uses}"
  IO.println s!"{ok} transcriptions agree apart from sites"
  return 0
