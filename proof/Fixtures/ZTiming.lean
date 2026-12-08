import Fixtures
import Whitefoot

/-!
Temporary probe of the build's times, taken back by the next commit. It reads
Lake's duration of each job from the build stage's log, as far as the log is
written when this file is built, and reports as errors short enough for the
check's summary: the CPU, the slowest jobs, sums by group, the jobs that ended
last with the 30-second window they ended in, and the span of the rebuilt
files under `.lake/build`.
-/

namespace ZTiming

partial def walkFiles (p : System.FilePath) : IO (Array System.FilePath) := do
  let mut acc : Array System.FilePath := #[]
  for e in ← p.readDir do
    if ← e.path.isDir then acc := acc ++ (← walkFiles e.path)
    else acc := acc.push e.path
  return acc

def msOf (t : IO.FS.SystemTime) : Int := t.sec * 1000 + Int.ofNat (t.nsec.toNat / 1000000)

def digitsOf (cs : List Char) : Nat :=
  cs.foldl (fun n c => if c.isDigit then n * 10 + (c.toNat - '0'.toNat) else n) 0

/-- Milliseconds of one token of Lake's duration, such as `195ms`, `1.2s` or `2m`. -/
def tokMs (t : String) : Nat :=
  let cs := t.toList
  let num := cs.takeWhile (fun c => c.isDigit || c == '.')
  let unit := String.ofList (cs.drop num.length)
  let i := digitsOf (num.takeWhile Char.isDigit)
  let f := digitsOf (((num.dropWhile (· != '.')).drop 1 ++ ['0', '0', '0']).take 3)
  if unit == "ms" then i
  else if unit == "s" then i * 1000 + f
  else if unit == "m" || unit == "min" then i * 60000 + f * 60
  else if unit == "h" then i * 3600000
  else 0

def durMs (s : String) : Nat := (s.splitOn " ").foldl (fun a t => a + tokMs t) 0

def strip (s : String) : String :=
  String.ofList ((s.toList.dropWhile (· == ' ')).reverse.dropWhile (· == ' ')).reverse

/-- A job Lake reports as built, with its duration, from one line of its output. -/
def builtOf (l : String) : Option (String × Nat) :=
  match l.splitOn "] Built " with
  | _ :: rest :: _ =>
    match rest.splitOn " (" with
    | name :: d :: _ => some (strip name, durMs ((d.splitOn ")").headD ""))
    | name :: _ => some (strip name, 0)
    | [] => none
  | _ => none

def short (s : String) : String :=
  let cs := s.toList
  if s.startsWith "WhitefootProof." then "P." ++ String.ofList (cs.drop 15)
  else if s.startsWith "Whitefoot." then "W." ++ String.ofList (cs.drop 10)
  else if s.startsWith "Fixtures." then "F." ++ String.ofList (cs.drop 9)
  else s

def tenths (ms : Int) : String :=
  let d := ms / 100
  if d < 0 then "-" else s!"{d / 10}.{(d % 10).toNat}"

/-- The modules this work adds. -/
def newMods : List String :=
  ["Whitefoot.Names", "Whitefoot.Declarations", "Whitefoot.Generics", "Whitefoot.Typing",
   "Whitefoot.Chapter6", "Whitefoot.Chapter6Statements", "Fixtures.Chapter6",
   "Fixtures.Chapter6Testing"]

/-- The module a job builds: its name up to the first `:`. -/
def modOf (job : String) : String := (job.splitOn ":").headD job

structure Job where
  name : String
  ms : Nat
  window : Nat

def logPath : IO (Option System.FilePath) := do
  let some tmp ← IO.getEnv "RUNNER_TEMP" | return none
  for label in ["proof-build-cached", "proof-build"] do
    let p : System.FilePath := tmp ++ "/proof-logs/" ++ label ++ ".log"
    if ← p.pathExists then return some p
  return none

def jobs : IO (Array Job × String) := do
  let some p ← logPath | return (#[], "no log")
  let text ← IO.FS.readFile p
  let mut acc : Array Job := #[]
  let mut window := 0
  for l in text.splitOn "\n" do
    if (l.splitOn "== RUNNING ").length > 1 then window := window + 1
    match builtOf l with
    | some (n, ms) => acc := acc.push { name := n, ms := ms, window := window }
    | none => pure ()
  return (acc, s!"{p.fileName.getD ""} {text.length} B")

def cpu : IO String := do
  let p : System.FilePath := "/proc/cpuinfo"
  if !(← p.pathExists) then return "cpu ?"
  let text ← IO.FS.readFile p
  let names := (text.splitOn "\n").filter (·.startsWith "model name")
  return s!"{names.length} cpus, " ++ ((names.headD "").splitOn ": ").getLast!

def sumOf (xs : Array Job) : Int := Int.ofNat (xs.foldl (fun a j => a + j.ms) 0)

def line (xs : List Job) : String :=
  " ".intercalate (xs.map fun j => short j.name ++ " " ++ tenths j.ms)

def report : IO (Array String) := do
  let (js, what) ← jobs
  let c ← cpu
  let sorted := js.qsort (fun a b => a.ms > b.ms)
  let isNew (j : Job) := newMods.contains (modOf j.name)
  let isFix (j : Job) := (modOf j.name).startsWith "Fixtures"
  let facet (j : Job) := ((j.name.splitOn ":").drop 1).headD "lean"
  let facets := (js.map facet).toList.eraseDups
  let byFacet := " ".intercalate (facets.map fun f =>
    s!"{f}:{(js.filter (facet · == f)).size}/{tenths (sumOf (js.filter (facet · == f)))}")
  let lastW := js.foldl (fun m j => max m j.window) 0
  let late := (js.filter (·.window + 2 ≥ lastW)).toList
  -- the rebuilt files' span under `.lake/build`
  let files ← walkFiles ".lake/build"
  let mut times : Array Int := #[]
  for f in files do
    times := times.push (msOf (← f.metadata).modified)
  let newest := times.foldl max 0
  let recent := times.filter (· + 3600000 ≥ newest)
  let first := recent.foldl min newest
  IO.FS.writeFile ".lake/ztiming-now" ""
  let now := msOf (← System.FilePath.metadata ".lake/ztiming-now").modified
  return #[
    s!"{c}; {what}; {js.size} jobs sum {tenths (sumOf js)} s; windows {lastW}; files {recent.size} span {tenths (newest - first)} s, now {tenths (now - first)} s",
    s!"new {(js.filter isNew).size}/{tenths (sumOf (js.filter isNew))} fixtures {(js.filter isFix).size}/{tenths (sumOf (js.filter isFix))} other {(js.filter (fun j => !isNew j && !isFix j)).size}/{tenths (sumOf (js.filter (fun j => !isNew j && !isFix j)))}",
    "facets " ++ byFacet,
    "slowest: " ++ line (sorted.toList.take 7),
    line ((sorted.toList.drop 7).take 8),
    line ((sorted.toList.drop 15).take 8),
    "new: " ++ line ((sorted.filter isNew).toList.take 8),
    line (((sorted.filter isNew).toList.drop 8).take 8),
    line (((sorted.filter isNew).toList.drop 16).take 8),
    s!"ended last (window {lastW}): " ++ line ((late.reverse.take 8)),
    line ((late.reverse.drop 8).take 8),
    " ".intercalate ((late.reverse.drop 16).take 12 |>.map fun j => short j.name ++ "@" ++ toString j.window)]

def pick (xs : Array String) (i : Nat) : String :=
  "\n".intercalate ((xs.toList.drop (3 * i)).take 3)

end ZTiming

#eval show IO Unit from do throw <| IO.userError (ZTiming.pick (← ZTiming.report) 0)
#eval show IO Unit from do throw <| IO.userError (ZTiming.pick (← ZTiming.report) 1)
#eval show IO Unit from do throw <| IO.userError (ZTiming.pick (← ZTiming.report) 2)
#eval show IO Unit from do throw <| IO.userError (ZTiming.pick (← ZTiming.report) 3)
