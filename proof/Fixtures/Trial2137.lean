import Fixtures.KeptFactsCornersTesting
import Fixtures.RangeFactsTesting

/- Temporary evaluator comparison for #2137. -/
namespace Trial2137
open Kernel (StateSetting Stated)
open Kernel.Der

def shared (c : Ctx) (trying : Bool) (ls : List Lit) : List Source :=
  let live := c.live ls
  let near := litAtoms ls ++ ((live.flatMap (fun i => litAtoms i.prem ++ i.concl.atoms) ++
      c.defs.flatMap casesAtoms ++ c.pairs.flatMap (fun pr => pr.1.atoms ++ pr.2.atoms)))
  let choices := c.choices.filter (fun ch => (ch.atom :: ch.names).any (fun a => near.contains a))
  let items := live.map implCases ++ c.defs ++ c.pairs.map pairCases ++ ls.filterMap litCases
  (live.flatMap (·.prem)).eraseDups.map Source.prem ++
    (live.filter (fun i => i.prem.all (fun q => ls.contains q))).map (fun i => .concl i.concl) ++
    c.facts.map .fact ++ c.defs.map .cases ++ choices.map (fun ch => .cases ch.cases) ++
    (if trying then items.map .trial else [])

/-- A diagnostic variant. A proof must justify skipping a held trial even
after the current literals have grown since the lower level was last asked. -/
def settle (share : Bool) (c : Ctx) (trying : Bool) (lower : List Lit → Bool) :
    Nat → List Lit → Option (List Lit)
  | 0, _ => panic! "room did not decrease"
  | n + 1, ls =>
    if c.clash ls then none else
    let srcs := if share then shared c trying ls else c.sources trying ls
    match srcs.findSome? (fun src =>
      if c.kept ls src then none else
      let remaining := c.left lower ls src
      if c.changes ls remaining then some remaining else none) with
    | none => some ls
    | some [] => none
    | some (w :: _) => settle share c trying lower n (ls ++ w)

def trial (share : Bool) (c : Ctx) : Nat → List Lit → Bool
  | 0, ls => (settle share c false (fun _ => false) (c.gains.length + 1) ls).isNone
  | n + 1, ls => (settle share c true (trial share c n) (c.gains.length + 1) ls).isNone

def timed {α : Type} (label : String) (f : Unit → α) : IO α := do
  let t ← IO.monoMsNow
  let x ← IO.lazyPure f
  let u ← IO.monoMsNow
  IO.println s!"{label} {u-t} ms"
  return x

def answer (label : String) (f : Unit → Bool) : IO Bool := do
  let x ← timed label f
  IO.println s!"{label} result={x}"
  return x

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
  IO.println s!"reads {c.reads.map showRead}"
  IO.println s!"bounds {c.bounds.map showLit}"
  IO.println s!"root {ls.map showLit}"
  for i in c.insts ++ c.facts do
    IO.println s!"cond {i.cond.map showLit} if {i.prem.map showLit} then {showLit i.concl}"
  for d in c.defs do IO.println s!"def {d.map (·.map showLit)}"
  for j in c.choices do IO.println s!"join {j.join} {j.cases.map (·.map showLit)}"
  let some m ← timed "settle 0" (fun _ => c.close false (fun _ => false) ls)
    | IO.println "refuted at 0"
  IO.println s!"added {(m.drop ls.length).map showLit}"
  let items := c.items m
  let todo := items.filter (fun cs => !c.kept m (.trial cs))
  IO.println s!"live {(c.live m).length} items {items.length} cases {items.flatten.length} uncovered {todo.length} cases {todo.flatten.length}"

open Kernel.ObligationProblem in
def mapped {σ : StateSetting} (st : Kernel.State σ) (g : Stated) : Option Problem := do
  let us := g.readUses
  let (t, m) := st.valuesFor (us.map (·.root)) (entryVersion st) (some us)
  let g' ← g.checkedValues σ m []
  problemOf t (mappedTyped st t m us) [] false g' [] (mappedMade m us)

def probe {σ : StateSetting} (label : String) (st : Kernel.State σ) (g : Stated)
    (full : Bool) (compare : Bool) : IO Unit := do
  IO.println s!"BEGIN {label}"
  unless st.WellFormed do throw (IO.userError "state")
  let some p ← timed "map + translate" (fun _ => mapped st g)
    | throw (IO.userError "no direct problem")
  unless (← answer "problem WF" (fun _ => decide p.WellFormed)) do throw (IO.userError "problem")
  let (e, c) ← timed "elaborate + context" fun _ =>
    let e := elaborate p .negated
    (e, e.ctx Strategy.canon)
  unless e.ceiling.isNone do throw (IO.userError "ceiling")
  let ls := e.st.lits
  IO.println s!"atoms {e.atomCount} bounds {c.bounds.length} pairs {c.pairs.length} gains {c.gains.length}"
  dump c ls
  if !full then return
  let _ ← answer "root completes" (fun _ => c.completes ls)
  let _ ← answer "tries 1" (fun _ => c.tries 1 ls)
  let orig ← answer "tries 2" (fun _ => c.tries 2 ls)
  let fast ← answer "skip held + share" (fun _ => trial true c 2 ls)
  unless orig == fast do throw (IO.userError "skip + share disagrees")
  if compare then
    let skip ← answer "skip held" (fun _ => trial false c 2 ls)
    unless orig == skip do throw (IO.userError "skip disagrees")
    let raw ← answer "refutes 2" (fun _ => c.refutes 2 ls)
    unless orig == raw do throw (IO.userError "refutes disagrees")

open KeptFactsCornersTesting KeptFactsCornersTesting.Ranges RangeFactsTesting.Rebound in
def run : IO Unit := do
  let once := bumped RangeFactsTesting.Rebound.element "vr" "one"
  let twice := bumped once "vr" "two"
  let one := (eitherI 5).applyAll [.through "vr" [.index "vi", .field "lo"] (.value "one") "g0"]
  let two := one.applyAll [.through "vr" [.index "vi", .field "lo"] (.value "one") "g1"]
  probe "calls" Chains.calls (Elements.every DerivedObligationsTesting.lo 5) false false
  probe "loop one" once RangeFactsTesting.Rebound.every true false
  probe "loop two" twice RangeFactsTesting.Rebound.every true false
  probe "one write" one (viaR 5) true false
  probe "two writes" two (viaR 5) true true

end Trial2137
