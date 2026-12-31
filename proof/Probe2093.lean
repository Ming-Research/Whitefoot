import Lean
import Whitefoot.SecondCaseStatements

/-! Which part of the second program's bound the kernel cannot evaluate within its stack. Not
part of the change. -/

namespace Probe2093

open Kernel Kernel.ObligationProblem

def questions : List (Nat × Nat × Query String) :=
  secondCaseIndices.flatMap fun u => u.questions.map fun q => (u.fn, u.node, q)

def isWrite (q : Nat × Nat × Query String) : Bool := q.1 == 1

def asked : Option (State secondCaseStateSetting × Stated) := do
  let (fn, j, q) ← questions.find? isWrite
  let st ← secondCaseStateAt fn j
  let b ← secondCaseProg[fn]?
  match q.toObligation b j st with
  | some (.entails [] s) => some (st, s)
  | _ => none

structure Posed where
  st : State secondCaseStateSetting
  env : Env secondCaseStateSetting
  goal : Stated

def posed : Option Posed := do
  let (st, g) ← asked
  let us := g.readUses
  let (t, m) := st.valuesFor (us.map (·.root)) (entryVersion st) (some us)
  let g' ← g.checkedValues secondCaseStateSetting m []
  some ⟨t, { st := t, typed := mappedTyped st t m us, made := mappedMade m us }, g'⟩

def rounds (p : Posed) : Nat → Env secondCaseStateSetting
  | 0 => p.env
  | n + 1 => (rounds p n).fill p.st.facts [] false p.goal

def filled (n : Nat) : Option Posed := posed.map fun p => { p with env := rounds p n }

def problem : Option Der.Problem := posed.bind fun p =>
  problemOf p.st p.env.typed [] false p.goal [] p.env.made

def on (f : Posed → Bool) (n : Nat) : Bool := (filled n).any f
def of (f : Der.Problem → Bool) : Bool := problem.any f

def short (n : Nat) : Bool := Nat.ble n 100000

def aState : Bool := asked.isSome
def aPosed : Bool := posed.isSome
def b1labels : Bool := on (fun p => short p.env.labels.length) 1
def b1keys : Bool := on (fun p => short p.env.keys.length) 1
def b1doms : Bool := on (fun p => short p.env.doms.length) 1
def b2keys : Bool := on (fun p => short p.env.keys.length) 2
def b2doms : Bool := on (fun p => short p.env.doms.length) 2
def b3vers : Bool := on (fun p => short p.env.vers.length) 3
def b3keys : Bool := on (fun p => short p.env.keys.length) 3
def b3doms : Bool := on (fun p => short p.env.doms.length) 3
def b3sound : Bool := on (fun p => p.env.sound) 3
def cFacts : Bool := of fun p => short p.facts.length
def cRanges : Bool := of fun p => short p.ranges.length
def cSchemas : Bool := of fun p => short p.schemas.length
def cVers : Bool := of fun p => short p.vers.length
def cJoins : Bool := of fun p => short p.joins.length
def cDomains : Bool := of fun p => p.domains.isEmpty
def dFormed : Bool := of fun p => decide p.WellFormed
def eReads : Bool := of fun p => short (Der.complete p .negated).1.reads.length
def eCount : Bool := of fun p => short (Der.complete p .negated).1.atomCount
def eNamed : Bool := of fun p => short (Der.elaborate p .negated).atomCount
def eBounds : Bool := of fun p => short (Der.elaborate p .negated).st.bounds.length
def fProved : Bool := of Der.provedBy
def fNoDomains : Bool := of fun p => Der.provedBy { p with domains := [] }
def gAnswer : Bool := asked.any fun x => derivesHolds x.1 [] x.2
def hPr : Bool := (questions.find? isWrite).any fun (fn, j, q) => secondCasePr fn j q

#eval questions.map fun q => (q.1, q.2.1)
#eval (problem.map fun p => (p.facts.length, p.ranges.length, p.schemas.length, p.vers.length, p.reads.length,
  p.joins.length, p.domains.length))
#eval (Probe2093.posed.map fun p => (p.st.nodes.length, p.st.facts.length))
#eval ((filled 3).map fun p => (p.env.labels.length, p.env.vers.length, p.env.keys.length, p.env.doms.length))

open Lean Meta in
def says (c : Name) : MetaM Unit := do
  let t0 ← IO.monoMsNow
  let said ← match Lean.Kernel.whnf (← getEnv) {} (mkConst c) with
    | .ok e => pure (if e.isConstOf ``Bool.true then "true" else if e.isConstOf ``Bool.false then "FALSE" else "STUCK")
    | .error e => pure (((← (e.toMessageData {}).toString).take 120).toString)
  IO.println s!"KERNEL {c}: {said} in {(← IO.monoMsNow) - t0} ms"

run_meta for c in [``aState, ``aPosed, ``b1labels, ``b1keys, ``b1doms, ``b2keys, ``b2doms, ``b3vers, ``b3keys, ``b3doms,
    ``b3sound, ``cFacts, ``cRanges, ``cSchemas, ``cVers, ``cJoins, ``cDomains, ``dFormed, ``eReads, ``eCount, ``eNamed,
    ``eBounds, ``fNoDomains, ``fProved, ``gAnswer, ``hPr] do says c

end Probe2093
