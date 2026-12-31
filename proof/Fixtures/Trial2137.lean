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

/-! ## A prototype: sets extended with their solution, and sets known open reused -/

structure Cost where
  asked : Nat := 0
  solveNs : Nat := 0
  testNs : Nat := 0
  fmNs : Nat := 0
  startNs : Nat := 0
  tried : Nat := 0
  known : Nat := 0
  passes : Nat := 0
  deriving Repr

/-- A set of literals with the solution of its equalities, the links not ready, and `bounds` in front. -/
structure Prep where
  ls : List Lit
  sol : Sol
  links : List Link

structure Fast where
  c : Ctx
  fresh : Atom
  pool : Bool
  cost : IO.Ref Cost
  deadline : Nat

def eqsOf (ls : List Lit) : List Affine := ls.filterMap fun | .eq e => some e | _ => none

def solveSeq (ch : TheoryChoice) : Sol → List Affine → Option Sol
  | sol, [] => some sol
  | sol, e :: es => match reduceEq ch sol (sol.apply e) with
    | none => none
    | some sol => solveSeq ch sol es

partial def closeLinks (ch : TheoryChoice) (sol : Sol) (ls : List Link) : Option (Sol × List Link) :=
  match takeNthWhere (Link.ready sol) 0 ls with
  | none => some (sol, ls)
  | some (l, ⟨rest, _⟩) => match reduceEq ch sol (sol.apply l.eq) with
    | none => none
    | some sol => closeLinks ch sol rest

def tests (sol : Sol) (ls : List Lit) : Bool :=
  exclClash sol ls || domClash sol ls || sameClash sol ls || ls.any fun
    | .ne e => sol.apply e == 0
    | .excl e s => (sol.apply e).isConst && s.contains (sol.apply e).const
    | .inSet e s => (sol.apply e).isConst && !s.contains (sol.apply e).const
    | _ => false

def Fast.time {α : Type} (r : Fast) (note : Cost → Nat → Cost) (f : Unit → α) : IO α := do
  let t ← IO.monoNanosNow
  let x ← IO.lazyPure f
  let u ← IO.monoNanosNow
  r.cost.modify fun s => note s (u - t)
  if u > r.deadline then throw (IO.userError "stopped at the deadline")
  return x

/-- The set with a case's literals, or none where the theory step finds it contradictory. -/
def Fast.ext (r : Fast) (p : Prep) (w : List Lit) : IO (Option Prep) := do
  r.cost.modify fun s => { s with asked := s.asked + 1 }
  let ch := r.c.strat.theory
  let new := w.filter fun l => !p.ls.contains l
  let some (sol, links) ← r.time (fun s ns => { s with solveNs := s.solveNs + ns }) fun _ =>
      (solveSeq ch p.sol (eqsOf new)).bind fun sol => closeLinks ch sol (p.links ++ sameLinks new r.c.reads)
    | return none
  let ls := p.ls ++ new
  let all := r.c.bounds ++ ls
  if ← r.time (fun s ns => { s with testNs := s.testNs + ns }) fun _ => tests sol all then return none
  let rows ← r.time (fun s ns => { s with testNs := s.testNs + ns }) fun _ =>
    let apart := apartFrom sol all
    all.filterMap fun | .le e => some (strictEnd apart (tighten (sol.apply e))) | _ => none
  if ← r.time (fun s ns => { s with fmNs := s.fmNs + ns }) fun _ => fm ch rows then return none
  return some { ls, sol, links }

def Fast.start (r : Fast) (ls : List Lit) : IO (Option Prep) := do
  let ch := r.c.strat.theory
  let some (sol, links) ← r.time (fun s ns => { s with startNs := s.startNs + ns }) fun _ =>
      (solveSeq ch ⟨[], r.fresh⟩ (eqsOf (r.c.bounds ++ ls))).bind fun sol => closeLinks ch sol (links (r.c.bounds ++ ls) r.c.reads)
    | return none
  r.ext { ls, sol, links } []

def Fast.entails (r : Fast) (p : Prep) (l : Lit) : IO Bool :=
  allOf (fun w => return (← r.ext p w).isNone) (failing l)

partial def Fast.settle (r : Fast) (p : Prep) : IO (Option Prep) := do
  r.cost.modify fun s => { s with passes := s.passes + 1 }
  let mut cur := p
  let mut changed := false
  for src in r.c.sources false p.ls do
    if src.heldIn cur.ls then continue
    let mut left : List (List Lit × Option Prep) := []
    match src with
    | .prem q =>
      if let some x ← r.ext cur [q] then left := [([q], some x)]
      if !(← r.entails cur q) then left := left ++ [([q.neg], none)]
    | .fact i =>
      left := [([i.concl], none)]
      if !(← allOf (r.entails cur) (i.cond ++ i.prem)) then left := left ++ [([], none)]
    | .concl l => left := [([l], none)]
    | .cases cs | .trial cs =>
      for w in cs do
        if left.length < 2 then
          if let some x ← r.ext cur w then left := left ++ [(w, some x)]
    if r.c.changes cur.ls (left.map (·.1)) then
      match left with
      | [] => return none
      | (w, x) :: _ =>
        let x ← match x with
          | some x => pure (some x)
          | none => r.ext cur w
        let some x := x | return none
        cur := x
        changed := true
  if changed then r.settle cur else return some cur

partial def Fast.level (r : Fast) : Nat → Prep → IO (Option Prep)
  | 0, p => r.settle p
  | n + 1, p => do
    let some q ← r.level n p | return none
    let mut cur := q
    let mut pool : List (List Lit) := []
    let mut again := true
    while again do
      again := false
      for cs in r.c.items cur.ls do
        if cs.any (holdsCase cur.ls) then continue
        let mut left : List (List Lit × Option Prep) := []
        for w in cs do
          if left.length < 2 then
            if r.pool && pool.any (fun S => w.all S.contains) then
              r.cost.modify fun s => { s with known := s.known + 1 }
              left := left ++ [(w, none)]
            else
              r.cost.modify fun s => { s with tried := s.tried + 1 }
              let x ← match ← r.ext cur w with
                | some x => r.level n x
                | none => pure none
              if let some x := x then
                left := left ++ [(w, some x)]
                pool := x.ls :: pool
        if r.c.changes cur.ls (left.map (·.1)) then
          match left with
          | [] => return none
          | (w, x) :: _ =>
            let x ← match x with
              | some x => pure (some x)
              | none => match ← r.ext cur w with
                | some x => r.level n x
                | none => pure none
            let some x := x | return none
            cur := x
            pool := pool.filter fun S => x.ls.all S.contains
            again := true
    return some cur

/-- `Ctx.fill` over sets with their solutions; the steps left of `n` where one is found. -/
partial def Fast.fill (r : Fast) : Nat → List Prep → IO (Option (Nat × Prep))
  | 0, _ => return none
  | _, [] => return none
  | n + 1, p :: todo => do
    let mut open? : Option Source := none
    for src in r.c.sources true p.ls do
      if src.heldIn p.ls then continue
      if let .fact i := src then
        if !(← allOf (r.entails p) (i.cond ++ i.prem)) then continue
      open? := some src
      break
    match open? with
    | none => return some (n, p)
    | some src =>
      let next ← (Ctx.offers p.ls src).filterMapM (r.ext p)
      r.fill n (next ++ todo)

def prototype (label : String) (c : Ctx) (ls : List Lit) (seconds : Nat) : IO Unit := do
  for pool in [true, false] do
    let t ← IO.monoNanosNow
    let fresh := freshAbove (litAtoms (c.bounds ++ ls ++ c.gains) ++ readAtoms c.reads)
    let r : Fast := { c, fresh, pool, cost := ← IO.mkRef {}, deadline := t + seconds * 1000000000 }
    let run : IO String := do
      let some p ← r.start ls | return "true"
      let some p ← r.level 0 p | return "true"
      say s!"{label}, prototype at level 0: {((← IO.monoNanosNow) - t) / 1000000} ms"
      if pool then
        let f ← IO.monoNanosNow
        let x ← r.fill 200 [p]
        say s!"{label}, prototype fill: {((← IO.monoNanosNow) - f) / 1000000} ms steps={x.map fun x => 200 - x.1} asked={(← r.cost.get).asked} complete={x.map fun x => c.complete x.2.ls}"
      r.cost.set {}
      let f ← IO.monoNanosNow
      for n in [1, 2] do
        let x ← r.level n p
        say s!"{label}, prototype pool={pool} up to level {n}: {((← IO.monoNanosNow) - f) / 1000000} ms refuted={x.isNone} {repr (← r.cost.get)}"
        if x.isNone then return "true"
      return "false"
    let x ← try run catch _ => pure "stopped"
    say s!"{label}, prototype pool={pool}: {((← IO.monoNanosNow) - t) / 1000000} ms result={x}"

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
  prototype label c e.st.lits seconds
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
  let one := (eitherI 5).applyAll [.through "vr" [.index "vi", .field "lo"] (.value "one") "g0"]
  let two := one.applyAll [.through "vr" [.index "vi", .field "lo"] (.value "one") "g1"]
  measureGoal "again hi i" RangeFactsTesting.Rebound.again (.rel (le (hi (at_ "ws" "i")) (lit 5)))
  measureGoal "206" one (viaR 5)
  measureGoal "207" two (viaR 5)
  measureGoal "204" (thru 2 (eitherI 5)) (viaR 4)
  measureGoal "calls hi 4" Chains.calls (Elements.every hi 4)
  measureGoal "calls lo i" Chains.calls (.rel (le (lo (at_ "ws" "i")) (lit 5)))
  measureGoal "calls lo 4" Chains.calls (Elements.every lo 4)
  measureGoal "143" (beside 2 (either [bound, hU "us" 5])) (viaR 5)
  measureGoal "200" (thru 1 (eitherI 5)) (viaR 5)
  measureGoal "201" (thru 2 (eitherI 5)) (viaR 5) (whole := false)
  measureGoal "calls lo 5" Chains.calls (Elements.every lo 5) (whole := false)
  remainder "3"
  remainder "2"
  say "END"
end Trial2137
