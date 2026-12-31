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
def measureGoal {σ : StateSetting} (label : String) (st : Kernel.State σ) (g : Stated) : IO Unit := do
  say s!"BEGIN {label}"
  unless st.WellFormed do throw (IO.userError s!"state {label}")
  let some p ← timed s!"{label} translation" (fun _ => mapped st g) | throw (IO.userError s!"mapping {label}")
  unless decide p.WellFormed do throw (IO.userError s!"problem {label}")
  let (e, c) ← timed s!"{label} elaboration" fun _ =>
    let e := elaborate p .negated
    (e, e.ctx e.sparseOrder)
  unless e.ceiling.isNone do throw (IO.userError s!"ceiling {label}")
  say s!"{label} atoms={e.atomCount} lits={e.st.lits.length} insts={c.insts.length} facts={c.facts.length} defs={c.defs.length} choices={c.choices.length} pairs={c.pairs.length} gains={c.gains.length}"
  let _ ← timed s!"{label} level 0" fun _ => c.answer 0 e.st.lits
  let _ ← timed s!"{label} complete set" fun _ =>
    ((c.start e.st.lits).bind (c.tries 0)).map c.completes
  let _ ← timed s!"{label} level 1" fun _ => c.answer 1 e.st.lits
  let x ← timed s!"{label} whole" (fun _ => derived st g)
  say s!"{label} result={x}"

/-! ## Where an open question stays open -/

def affine (e : Affine) : String := s!"{e.const}{reprStr e.coeffs}"
def showLit : Lit → String
  | .eq e => "=" ++ affine e
  | .le e => "≤" ++ affine e
  | .ne e => "≠" ++ affine e
  | .dom n es b => s!"dom{n}{es.map affine}{b}"
  | _ => "other"
def showRead (r : Kernel.Der.Read) : String :=
  let step : Step → String
    | .sel i => s!".{i}"
    | .sub e => s!"[{affine e}]"
  s!"{r.atom}=v{r.ver}" ++ String.join (r.path.map step)

/-- What an open set lacks. -/
def lacking (label : String) (c : Ctx) (p q : Held) : IO Unit := do
  say s!"{label} added {(q.ls.drop p.ls.length).map showLit}"
  for i in c.insts do
    if !i.cond.all (c.follows q) then say s!"{label} condition not entailed {i.cond.map showLit} of {showLit i.concl}"
    else
      let ps := i.prem.filter fun l => !q.ls.contains l
      if !ps.isEmpty then say s!"{label} premises not held {ps.map showLit} of {showLit i.concl}"
  for i in c.facts do
    if !(i.cond ++ i.prem).all (c.follows q) then
      say s!"{label} fact not entailed {(i.cond ++ i.prem).map showLit} of {showLit i.concl}"
  for j in c.choices do
    let ws := j.cases.filter fun w => (c.add q w).isSome
    if ws.length != 1 then say s!"{label} join {j.join} leaves {ws.length} near={c.near q.ls j}"
  for d in c.defs do
    let ws := d.filter fun w => (c.add q w).isSome
    if ws.length != 1 then say s!"{label} definition leaves {ws.map (·.map showLit)}"

def explore {σ : StateSetting} (label : String) (st : Kernel.State σ) (g : Stated) : IO Unit := do
  let some prob := mapped st g | throw (IO.userError "mapping")
  let e := elaborate prob .negated
  let c := e.ctx e.sparseOrder
  say s!"{label} reads {c.reads.map showRead}"
  say s!"{label} root {e.st.lits.map showLit}"
  for i in c.insts ++ c.facts do
    say s!"{label} given {i.cond.map showLit} if {i.prem.map showLit} then {showLit i.concl}"
  for d in c.defs do say s!"{label} def {d.map (·.map showLit)}"
  for j in c.choices do say s!"{label} join {j.join} {j.cases.map (·.map showLit)}"
  for r in c.pairs do say s!"{label} pair {showRead r.1} {showRead r.2}"
  let some p := (c.start e.st.lits).bind (c.tries 0) | say s!"{label} refuted at 0"
  let combos := c.choices.foldl (fun acc ch => acc.flatMap fun ls => ch.cases.map (ls ++ ·)) [[]]
  let mut opens := 0
  for w in combos do
    if let some q := (c.add p w).bind (c.tries 0) then
      opens := opens + 1
      if opens ≤ 2 then
        say s!"{label} open with every join fixed by {w.map showLit}"
        lacking label c p q
        for n in [1, 2] do say s!"{label} at level {n} refuted={(c.tries n q).isNone}"
  say s!"{label} joins fixed: {combos.length} cases, {opens} open at level 0"
  for x in c.items p.ls do
    if x.any (holdsCase p.ls) then continue
    let one := x.map fun w => ((c.add p w).bind (c.tries 1)).isNone
    say s!"{label} item {x.map (·.map showLit)} refuted at level 1 {one}"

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
      | .holds _ _ g _ => measureGoal label s g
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
  for (label, st) in [("one", once), ("two", twice), ("again", RangeFactsTesting.Rebound.again),
      ("joined", RangeFactsTesting.joined 2)] do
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
  measureGoal "143" (beside 2 (either [bound, hU "us" 5])) (viaR 5)
  measureGoal "145" (beside 2 (either [bound, hU "us" 6])) (viaR 6)
  measureGoal "198" (secret 2 (either [bound, hU "us" 5])) (viaR 5)
  measureGoal "200" (thru 1 (eitherI 5)) (viaR 5)
  measureGoal "201" (thru 2 (eitherI 5)) (viaR 5)
  measureGoal "calls lo 5" Chains.calls (Elements.every lo 5)
  remainder "3"
  remainder "2"
  explore "201" (thru 2 (eitherI 5)) (viaR 5)
  explore "calls lo 5" Chains.calls (Elements.every lo 5)
  say "END"
end Trial2137
