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

/-! ## An open question with what it lacks supplied -/

def one (a : Atom) : Lit := .eq (Affine.var a - Affine.ofConst 1)
def zero (a : Atom) : Lit := .eq (Affine.var a)
def same (ps : List (Atom × Atom)) : List Lit := ps.map fun p => .eq (Affine.var p.1 - Affine.var p.2)

def supplied {σ : StateSetting} (label : String) (st : Kernel.State σ) (g : Stated)
    (extras : List (String × List Lit)) : IO Unit := do
  let some prob := mapped st g | throw (IO.userError "mapping")
  let e := elaborate prob .negated
  let c := e.ctx e.sparseOrder
  for (name, ls) in extras do
    say s!"{label} with {name}: levels 0..3 {[0, 1, 2, 3].map fun n => c.answer n (e.st.lits ++ ls)}"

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
open Kernel (Stated)
open DerivedObligationsTesting (derived eq hi lo)
open DerivedObligations (le at_)
open RelProbe (lit n)

/-- The other refusals `1205.md` leaves to #2137, each given two minutes on a thread of its own. -/
def bounded (label : String) (f : Unit → Bool) : IO Unit := do
  let t ← IO.monoMsNow
  let task ← IO.asTask (IO.lazyPure f) .dedicated
  for _ in [0:12000] do
    if ← IO.hasFinished task then break
    IO.sleep 10
  let u ← IO.monoMsNow
  if ← IO.hasFinished task then
    say s!"{label} whole {u-t} ms result={← IO.ofExcept (← IO.wait task)}"
  else say s!"{label} not finished in {u-t} ms"

def loHigh : Stated := Elements.every lo 9
def others : IO Unit := do
  for m in [1, 2] do
    bounded s!"next element, {m}" fun _ => derived (beside m (base [shifted])) shifted
    bounded s!"others hi 5, {m}" fun _ => derived (hiOnce (beside m (base [bound]))) (except h 5)
    bounded s!"back, {m}" fun _ => derived (beside m (base [inside, inverse])) (back)
    bounded s!"inverse, {m}" fun _ => derived (beside m (base [inside, inverse])) inverse
  bounded "lo 9, 2" fun _ => derived (beside 2 (base [loHigh])) loHigh
  bounded "copy at i" fun _ => derived (copyOf "ws" "t" (beside 2 (base [inside, inverse]))) (.rel (eq (hi (.index (n "t") (hi (at_ "t" "i")))) (n "i")))
  bounded "copy" fun _ => derived (copyOf "ws" "t" (beside 2 (base [inside, inverse]))) (mixed "t" "t")
  bounded "paid c 9" fun _ => derived (paid 2 "c") (pays 9)

def run : IO Unit := do
  let hiK := [(1004118, 1004144), (1004119, 1004147)]
  let lens := [(27, 2), (28, 5)]
  let holds := [(1004116, 1004138), (1004117, 1004141), (1004120, 1004150), (1004121, 1004153)]
  supplied "201" (thru 2 (eitherI 5)) (viaR 5) [("nothing", []),
    ("the first comparison true", [zero 25]), ("the first comparison false", [one 25]),
    ("the second comparison true", [zero 24]), ("the second comparison false", [one 24]),
    ("hi, lengths and presence kept", same (hiK ++ lens ++ holds)), ("hi only kept", same hiK),
    ("lengths and presence kept", same (lens ++ holds))]
  supplied "204" (thru 2 (eitherI 5)) (viaR 4) [("hi, lengths and presence kept", same (hiK ++ lens ++ holds))]
  supplied "calls lo 5" Chains.calls (Elements.every lo 5) [("nothing", []), ("hi at i present", [one 1004126]),
    ("lo at i present", [one 1004123]), ("the element at i present", [one 1004122]), ("hi at k present", [one 1004124])]
  supplied "calls lo 4" Chains.calls (Elements.every lo 4) [("hi at i present", [one 1004126])]
  others
  say "END"
end Trial2137
