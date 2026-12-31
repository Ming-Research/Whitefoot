import Fixtures.KeptFactsCornersTesting
import Fixtures.RangeFactsTesting
import Fixtures.MemberResultCases

/- Temporary evaluator comparison for #2137. -/
namespace Trial2137
open Kernel (StateSetting Stated)
open Kernel.Der

/-- Lines go to a file at once: the output of `#eval` is lost with a job that is stopped. -/
def say (line : String) : IO Unit := do
  let some path ← IO.getEnv "TRIAL_LOG" | throw (IO.userError "TRIAL_LOG")
  IO.FS.withFile path .append fun h => h.putStrLn line

def timed {α : Type} (label : String) (f : Unit → α) : IO α := do
  let t ← IO.monoMsNow
  let x ← IO.lazyPure f
  let u ← IO.monoMsNow
  say s!"{label} {u-t} ms"
  return x

/-! ## The evaluator with each change by itself, and what it asks -/

structure Way where
  two : Bool := false
  held : Bool := false
  on : Bool := false

structure Seen where
  theory : Nat := 0
  theoryNs : Nat := 0
  worstNs : Nat := 0
  sources : Nat := 0
  sourcesNs : Nat := 0
  fills : Nat := 0
  filled : Nat := 0
  fillsNs : Nat := 0
  settles : Nat := 0
  trials : Nat := 0
  skipped : Nat := 0
  unasked : Nat := 0
  deriving Repr

structure Run where
  way : Way
  c : Ctx
  seen : IO.Ref Seen
  deadline : Nat

def Run.clock {α : Type} (r : Run) (f : Unit → α) (note : Seen → α → Nat → Seen) : IO α := do
  let t ← IO.monoNanosNow
  let x ← IO.lazyPure f
  let u ← IO.monoNanosNow
  r.seen.modify fun s => note s x (u - t)
  if u > r.deadline then throw (IO.userError "stopped at the deadline")
  return x

def Run.clash (r : Run) (ls : List Lit) : IO Bool :=
  r.clock (fun _ => r.c.clash ls) fun s _ ns =>
    { s with theory := s.theory + 1, theoryNs := s.theoryNs + ns, worstNs := max s.worstNs ns }

def allOf {α : Type} (f : α → IO Bool) : List α → IO Bool
  | [] => return true
  | x :: xs => do if ← f x then allOf f xs else return false

def Run.entails (r : Run) (ls : List Lit) (l : Lit) : IO Bool := allOf (fun w => r.clash (ls ++ w)) (failing l)

def Run.survivors (r : Run) (drop : List Lit → IO Bool) : Nat → List (List Lit) → IO (List (List Lit))
  | _, [] => return []
  | n, w :: ws => do
    if r.way.two && n == 2 then
      r.seen.modify fun s => { s with unasked := s.unasked + (w :: ws).length }
      return []
    if ← drop w then r.survivors drop n ws else return w :: (← r.survivors drop (n + 1) ws)

partial def Run.settle (r : Run) (trying : Bool) (lower : List Lit → IO Bool) (ls : List Lit) : IO (Option (List Lit)) := do
  r.seen.modify fun s => { s with settles := s.settles + 1 }
  if ← r.clash ls then return none
  let srcs ← r.clock (fun _ => r.c.sources trying ls) fun s _ ns =>
    { s with sources := s.sources + 1, sourcesNs := s.sourcesNs + ns }
  for src in srcs do
    if r.way.held && src.heldIn ls then
      r.seen.modify fun s => { s with skipped := s.skipped + 1 }
      continue
    let left : List (List Lit) ← match src with
      | .prem q => do
        let a ← r.clash (ls ++ [q])
        let b ← r.entails ls q
        pure ((if a then [] else [[q]]) ++ (if b then [] else [[q.neg]]))
      | .fact i => do
        let b ← allOf (r.entails ls) (i.cond ++ i.prem)
        pure ([i.concl] :: (if b then [] else [[]]))
      | .concl l => pure [[l]]
      | .cases cs => r.survivors (fun w => r.clash (ls ++ w)) 0 cs
      | .trial cs => r.survivors (fun w => do
          r.seen.modify fun s => { s with trials := s.trials + 1 }
          lower (ls ++ w)) 0 cs
    if r.c.changes ls left then
      match left with
      | [] => return none
      | w :: _ => return (← r.settle trying lower (ls ++ w))
  return some ls

partial def Run.tries (r : Run) : Nat → List Lit → IO (Option (List Lit))
  | 0, ls => r.settle false (fun _ => pure false) ls
  | n + 1, ls => do
    let some N ← r.tries n ls | return none
    let seed ← if r.way.on then pure N else do
      let some N ← r.settle false (fun _ => pure false) ls | return none
      pure N
    if ← r.clock (fun _ => r.c.completes seed) (fun s x ns =>
        { s with fills := s.fills + 1, filled := s.filled + (if x then 1 else 0), fillsNs := s.fillsNs + ns }) then
      return some seed
    r.settle true (fun w => return (← r.tries n w).isNone) (if r.way.on then N else ls)

def ways : List (String × Way) :=
  [("original", {}), ("two survivors", { two := true }), ("held skipped", { held := true }),
   ("both", { two := true, held := true }), ("both, on from below", { two := true, held := true, on := true })]

def count (label : String) (c : Ctx) (ls : List Lit) (way : Way) (seconds : Nat) : IO (Option Bool) := do
  let t ← IO.monoNanosNow
  let r : Run := { way, c, seen := ← IO.mkRef {}, deadline := t + seconds * 1000000000 }
  let x ← try pure (some (← r.tries trialLevels ls).isNone) catch _ => pure none
  let u ← IO.monoNanosNow
  say s!"{label}: {(u - t) / 1000000} ms result={x} {repr (← r.seen.get)}"
  return x

/-! ## Whole questions -/

open Kernel.ObligationProblem in
/-- `plainFacts` and `plainGoal` leave out the reading of a clause at the oldest version of each part. -/
def mapped {σ : StateSetting} (st : Kernel.State σ) (g : Stated) (plainFacts plainGoal : Bool := false) : Option Problem := do
  let us := g.readUses
  let (t, m) := st.valuesFor (us.map (·.root)) (entryVersion st) (some us)
  let g' ← g.checkedValues σ m []
  let p ← problemOf t (mappedTyped st t m us) [] false g' [] (mappedMade m us)
  if !plainFacts && !plainGoal then return p
  let E := envOf t (mappedTyped st t m us) (mappedMade m us) t.facts [] false g'
  let (goal, _) ← (goalTr E false g').toOption
  return { p with
    schemas := if plainFacts then t.facts.filterMap fun f => (schemaTr E f).toOption else p.schemas
    goal := if plainGoal then goal else p.goal }

open Kernel.ObligationProblem DerivedObligationsTesting in
def measureGoal {σ : StateSetting} (label : String) (st : Kernel.State σ) (g : Stated) (ws : List (String × Way) := [])
    (seconds : Nat := 60) (whole : Bool := true) : IO Unit := do
  say s!"BEGIN {label}"
  unless st.WellFormed do throw (IO.userError s!"state {label}")
  let some p ← timed s!"{label} translation" (fun _ => mapped st g) | throw (IO.userError s!"mapping {label}")
  unless decide p.WellFormed do throw (IO.userError s!"problem {label}")
  let (e, c) ← timed s!"{label} elaboration" fun _ =>
    let e := elaborate p .negated
    (e, e.ctx e.sparseOrder)
  unless e.ceiling.isNone do throw (IO.userError s!"ceiling {label}")
  say s!"{label} atoms={e.atomCount} lits={e.st.lits.length} insts={c.insts.length} facts={c.facts.length} defs={c.defs.length} choices={c.choices.length} pairs={c.pairs.length} gains={c.gains.length}"
  for (name, way) in ws do let _ ← count s!"{label}, {name}" c e.st.lits way seconds
  if whole then
    let x ← timed s!"{label} whole" (fun _ => derived st g)
    say s!"{label} result={x}"

/-! ## The loop's two calls with the clauses read at the versions they are stated of -/

def affine (e : Affine) : String := s!"{e.const}{reprStr e.coeffs}"
def showLit : Lit → String
  | .eq e => "=" ++ affine e
  | .le e => "≤" ++ affine e
  | .ne e => "≠" ++ affine e
  | _ => "other"
def showRead (r : Kernel.Der.Read) : String :=
  let step : Step → String
    | .sel i => s!".{i}"
    | .sub e => s!"[{affine e}]"
  s!"{r.atom}=v{r.ver}" ++ String.join (r.path.map step)

def dump (c : Ctx) (ls : List Lit) : IO Unit := do
  say s!"reads {c.reads.map showRead}"
  say s!"bounds {c.bounds.map showLit}"
  say s!"root {ls.map showLit}"
  for i in c.insts ++ c.facts do
    say s!"cond {i.cond.map showLit} if {i.prem.map showLit} then {showLit i.concl}"
  for d in c.defs do say s!"def {d.map (·.map showLit)}"
  for j in c.choices do say s!"join {j.join} {j.cases.map (·.map showLit)}"
  let some m := c.tries 0 ls | say "refuted at 0"
  say s!"added {(m.drop ls.length).map showLit}"

def ablate {σ : StateSetting} (label : String) (st : Kernel.State σ) (g : Stated) : IO Unit := do
  for (pf, pg) in [(false, false), (true, false), (false, true), (true, true)] do
    let some p := mapped st g pf pg | throw (IO.userError "mapping")
    let e := elaborate p .negated
    let c := e.ctx e.sparseOrder
    say s!"{label} plain facts={pf} plain goal={pg} ceiling={e.ceiling.isSome} formed={decide p.WellFormed} atoms={e.atomCount}"
    if pf && pg then dump c e.st.lits
    for n in [0, 1, 2, 3] do
      let x ← timed s!"{label} level {n}" fun _ => (c.tries n e.st.lits).isNone
      say s!"{label} level {n} result={x}"

/-! ## The remainder case of MemberClauses -/

open Kernel MemberResults in
def remainder (divisor : String) : IO Unit := do
  let label := s!"remainder {divisor}"
  let src := readSource (.node "program" (judgedItems (linesBytes
    ["fn bounded(x: u64, y: u64) -> result: unit pure contract {", "  requires x <= y;", "} {", "  return unit;", "}",
     "fn probe(a: u64) -> result: unit pure contract {", "  requires a < 1000_u64;", "} {", "  for (i in 0_u64..8_u64) {",
     "    let r = a % 3_u64;", s!"    let q = a / {divisor}_u64;", "    let v = q * 3_u64;", "    let sum = v + r;",
     "    bounded(x: sum, y: a);", "  }", "  return unit;", "}"])))
  let some f := src.fn? "probe" | throw (IO.userError "no probe")
  let m := SoloMember.iteration [0]
  let c := soloCode params src f [m]
  let states ← timed s!"{label} states" fun _ => siteStatesOf c (siteDerivationFor src c)
  for (p, before, info) in c.owedCalls.filter (fun x => m.holds f.name x.1) do
    let some st := states.lookup p | throw (IO.userError "no state")
    let (view, args) ← timed s!"{label} arguments" fun _ => callArgView (siteActs st before) info
    for o in info.owed args do
      let some s ← timed s!"{label} row instances" fun _ => rowProblem view o | throw (IO.userError "row")
      match o with
      | .holds _ _ g _ => measureGoal label s g [("both, on from below", { two := true, held := true, on := true })] 100
      | _ => say "another obligation"

end Trial2137

namespace RangeFactsTesting
open Kernel RelProbe StateProbe
open DerivedObligations (le lt)
def joined (k : Nat) : Runs := (List.range k).foldl (fun st i => Rebound.bumped st "vr" s!"call{i}")
  ((ite ((entered [("ws", .arr .pair, false), ("i", u64, false), ("m", u64, false)]
    [.rel (lt (n "i") (len (n "ws"))), .rel (lt (n "m") (len (n "ws"))), is (len (n "ws")) 9, Rebound.every]).applyAll [.read "vi" "i" [], .read "vm2" "m" []])
    [.form "ra" "ws" [.index "vi"] (.ref .pair) none, .declare "r" "r" "ra" "r1"]
    [.form "rb" "ws" [.index "vm2"] (.ref .pair) none, .declare "r" "r" "rb" "r2"]).applyAll [.read "vr" "r" []])
end RangeFactsTesting

namespace Trial2137
open KeptFactsCornersTesting KeptFactsCornersTesting.Ranges RangeFactsTesting.Rebound
open DerivedObligationsTesting (hi lo)
open DerivedObligations (le at_)
open RelProbe (lit)

def run : IO Unit := do
  let once := bumped RangeFactsTesting.Rebound.element "vr" "one"
  let one := (eitherI 5).applyAll [.through "vr" [.index "vi", .field "lo"] (.value "one") "g0"]
  let two := one.applyAll [.through "vr" [.index "vi", .field "lo"] (.value "one") "g1"]
  ablate "two calls" twice RangeFactsTesting.Rebound.every
  for (label, st) in [("one", once), ("two", twice), ("again", RangeFactsTesting.Rebound.again), ("joined", RangeFactsTesting.joined 2)] do
    measureGoal (label ++ " length") st length
    measureGoal (label ++ " hi i") st (.rel (le (hi (at_ "ws" "i")) (lit 5)))
    measureGoal (label ++ " every") st RangeFactsTesting.Rebound.every
  measureGoal "two hi i 4" twice (.rel (le (hi (at_ "ws" "i")) (lit 4)))
  measureGoal "206" one (viaR 5)
  measureGoal "207" two (viaR 5)
  measureGoal "204" (thru 2 (eitherI 5)) (viaR 4)
  measureGoal "calls hi i" Chains.calls (.rel (le (hi (at_ "ws" "i")) (lit 5)))
  measureGoal "calls lo i" Chains.calls (.rel (le (lo (at_ "ws" "i")) (lit 5)))
  measureGoal "calls hi 5" Chains.calls (Elements.every hi 5)
  measureGoal "calls hi 4" Chains.calls (Elements.every hi 4)
  measureGoal "calls lo 4" Chains.calls (Elements.every lo 4)
  measureGoal "143" (beside 2 (either [bound, hU "us" 5])) (viaR 5) ways 60
  measureGoal "200" (thru 1 (eitherI 5)) (viaR 5) ways 60
  measureGoal "145" (beside 2 (either [bound, hU "us" 6])) (viaR 6)
  measureGoal "198" (secret 2 (either [bound, hU "us" 5])) (viaR 5)
  remainder "3"
  let last := ways.drop 1
  measureGoal "201" (thru 2 (eitherI 5)) (viaR 5) last 60 (whole := false)
  measureGoal "calls lo 5" Chains.calls (Elements.every lo 5) last 60 (whole := false)
  measureGoal "201" (thru 2 (eitherI 5)) (viaR 5)
  measureGoal "calls lo 5" Chains.calls (Elements.every lo 5)
  remainder "2"
  say "END"
end Trial2137
