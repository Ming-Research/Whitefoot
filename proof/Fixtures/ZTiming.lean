import Fixtures
import Whitefoot

-- Temporary probe of the build's times, taken back by the next commit: it
-- reports, as errors short enough for the check's summary, how long each
-- rebuilt module took after its last import was built, how long its object
-- code took after it, the chain of modules that ended last, and the slowest
-- lines of the profiler that the modules' stored logs hold.

namespace ZTiming

partial def walkFiles (p : System.FilePath) : IO (Array System.FilePath) := do
  let mut out : Array System.FilePath := #[]
  for e in ← p.readDir do
    if ← e.path.isDir then out := out ++ (← walkFiles e.path)
    else out := out.push e.path
  return out

def msOf (t : IO.FS.SystemTime) : Int := t.sec * 1000 + Int.ofNat (t.nsec.toNat / 1000000)

def stemOf (s : String) : String × String :=
  let s := (s.splitOn ".lake/build/").getLast!
  let s := (s.splitOn "lib/lean/").getLast!
  let s := (s.splitOn "ir/").getLast!
  match s.splitOn "." with
  | [] => (s, "")
  | a :: rest => (a, ".".intercalate rest)

def tenths (ms : Int) : String :=
  let d := ms / 100
  if d < 0 then "-" else s!"{d / 10}.{(d % 10).toNat}"

def short (s : String) : String :=
  let s := (s.splitOn "Whitefoot/").getLast!
  (s.splitOn "Fixtures/").getLast!

structure MInfo where
  stem : String
  olean : Int
  done : Int
  imports : List String

def importsOf (stem : String) : IO (List String) := do
  let path : System.FilePath := stem ++ ".lean"
  if !(← path.pathExists) then return []
  let text ← IO.FS.readFile path
  return (text.splitOn "\n").filterMap fun l =>
    if l.startsWith "import " then
      some ("/".intercalate (((l.splitOn " ").getD 1 "").splitOn "."))
    else none

def mods : IO (Array MInfo × Int × Int) := do
  let files ← walkFiles ".lake/build"
  let mut rows : Array (Int × String × String) := #[]
  for f in files do
    let md ← f.metadata
    let (st, ext) := stemOf f.toString
    rows := rows.push (msOf md.modified, st, ext)
  let newest := rows.foldl (fun m r => max m r.1) 0
  let rows := rows.filter (fun r => r.1 + 3600000 ≥ newest)
  let first := rows.foldl (fun m r => min m r.1) newest
  let stems := (rows.filter (·.2.2 == "olean")).map (·.2.1)
  let mut out : Array MInfo := #[]
  for st in stems do
    let mine := rows.filter (·.2.1 == st)
    let ol := (mine.filter (·.2.2 == "olean")).foldl (fun m r => max m r.1) 0
    let dn := mine.foldl (fun m r => max m r.1) 0
    out := out.push { stem := st, olean := ol, done := dn, imports := ← importsOf st }
  return (out, first, newest)

def elabOf (ms : Array MInfo) (m : MInfo) : Int :=
  let start := m.imports.foldl (fun t i =>
    match ms.find? (·.stem == i) with
    | some j => max t j.olean
    | none => t) 0
  if start == 0 then -1 else m.olean - start

def report : IO (Array String) := do
  let (ms, first, newest) ← mods
  let byElab := ms.qsort (fun a b => elabOf ms a > elabOf ms b)
  let byComp := ms.qsort (fun a b => a.done - a.olean > b.done - b.olean)
  let line (xs : List MInfo) (f : MInfo → Int) : String :=
    " ".intercalate (xs.map fun m => short m.stem ++ ":" ++ tenths (f m))
  -- the chain that ended last, by olean times
  let last := ms.foldl (fun (b : Option MInfo) m =>
    match b with | some x => if m.olean > x.olean then some m else some x | none => some m) none
  let mut chain : List String := []
  let mut cur : Option MInfo := last
  for _ in [0:40] do
    match cur with
    | none => break
    | some m =>
      chain := (short m.stem ++ ":" ++ tenths (elabOf ms m) ++ "@" ++ tenths (m.olean - first)) :: chain
      let preds := m.imports.filterMap fun i => ms.find? (·.stem == i)
      cur := preds.foldl (fun (b : Option MInfo) p =>
        match b with | some x => if p.olean > x.olean then some p else some x | none => some p) none
  return #[
    s!"rebuilt {ms.size}, span {tenths (newest - first)} s; elab after last import (s):",
    line (byElab.toList.take 8) (elabOf ms),
    line ((byElab.toList.drop 8).take 8) (elabOf ms),
    "object code after olean (s):",
    line (byComp.toList.take 8) (fun m => m.done - m.olean),
    line ((byComp.toList.drop 8).take 8) (fun m => m.done - m.olean),
    "chain ending last (elab@end):",
    " ".intercalate (chain.take 8),
    " ".intercalate ((chain.drop 8).take 8),
    " ".intercalate ((chain.drop 16).take 8)]

def digits (cs : List Char) : Nat :=
  cs.foldl (fun n c => if c.isDigit then n * 10 + (c.toNat - '0'.toNat) else n) 0

def tookMs (p : String) : Int :=
  match p.splitOn " took " with
  | _ :: rest :: _ =>
    let cs := rest.toList.takeWhile (· != ' ')
    let intPart := cs.takeWhile Char.isDigit
    let afterDot := ((cs.dropWhile (· != '.')).drop 1).takeWhile Char.isDigit
    if cs.contains 'm' then Int.ofNat (digits intPart)
    else Int.ofNat (digits intPart * 1000 + digits ((afterDot ++ ['0', '0', '0']).take 3))
  | _ => 0

def profile : IO (Array String) := do
  let files ← walkFiles ".lake/build"
  let mut out : Array (Int × String) := #[]
  for f in files do
    let s := f.toString
    if s.endsWith ".trace" || s.endsWith ".json" || s.endsWith ".log" then
      let md ← f.metadata
      if md.byteSize < 20000000 then
        let text ← IO.FS.readFile f
        let pieces := (text.splitOn "\\n").flatMap (·.splitOn "\n")
        for h in pieces do
          if (h.splitOn " took ").length > 1 && h.length < 400 then
            out := out.push (tookMs h, short (stemOf s).1 ++ ": " ++ h)
  let out := out.qsort (fun a b => a.1 > b.1)
  return #[s!"{out.size} profiler lines"] ++ (out.toList.take 15).toArray.map (·.2)

def pick (xs : Array String) (i : Nat) : String :=
  "\n".intercalate ((xs.toList.drop (3 * i)).take 3)

end ZTiming

#eval show IO Unit from do throw <| IO.userError (ZTiming.pick (← ZTiming.report) 0)
#eval show IO Unit from do throw <| IO.userError (ZTiming.pick (← ZTiming.report) 1)
#eval show IO Unit from do throw <| IO.userError (ZTiming.pick (← ZTiming.report) 2)
#eval show IO Unit from do throw <| IO.userError (ZTiming.pick (← ZTiming.report) 3)
#eval show IO Unit from do throw <| IO.userError (ZTiming.pick (← ZTiming.profile) 0)
#eval show IO Unit from do throw <| IO.userError (ZTiming.pick (← ZTiming.profile) 1)
