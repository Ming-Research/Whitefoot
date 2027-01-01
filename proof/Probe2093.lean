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

abbrev Step := Env secondCaseStateSetting → Env secondCaseStateSetting

def parts (p : Posed) : List Step :=
  let fs := p.st.facts
  [settle (goalTr · false p.goal) 4096, settle typedFacts 4096, settleEach factTr fs,
   fun E => settleEach (schemaTr · · E.defs) fs E,
   fun E => settleEach verTr E.reached E, fun E => settleEach slotFrame E.reached E,
   fun E => settleEach nodeFacts E.reached E, fun E => settleEach truthTr E.reached E,
   fun E => settleEach tagTr E.reached E, fun E => settleEach exTr E.reached E,
   fun E => settleEach presentTr E.st.facts E, fun E => settleEach copiedTr E.st.facts E,
   fun E => settleEach joinedFact E.st.joins E,
   fun E => settleEach (leftTr · E.originDefs (plainDefs E.defs)) E.keys E,
   fun E => settleEach (fun E k => joinTr E [] [] 0 k) E.keys E]

def short (n : Nat) : Bool := Nat.ble n 100000
def through (k : Nat) (f : Env secondCaseStateSetting → Bool) : Bool :=
  posed.any fun p => f (((parts p).take k).foldl (fun E step => step E) p.env)
def keysAt (k : Nat) : Bool := through k fun E => short E.keys.length

def aPosed : Bool := posed.isSome
def k01goal : Bool := keysAt 1
def k02typed : Bool := keysAt 2
def k03facts : Bool := keysAt 3
def factsAt (n : Nat) : Bool := through 2 fun E => short (settleEach factTr (E.st.facts.take n) E).keys.length
def n01 : Bool := factsAt 1
def n02 : Bool := factsAt 2
def n04 : Bool := factsAt 4
def n08 : Bool := factsAt 8
def n14 : Bool := factsAt 14
def n20 : Bool := factsAt 20
def k04schemas : Bool := keysAt 4
def k05vers : Bool := keysAt 5
def k06slots : Bool := keysAt 6
def k07nodes : Bool := keysAt 7
def k08truths : Bool := keysAt 8
def k09tags : Bool := keysAt 9
def k10existence : Bool := keysAt 10
def k11present : Bool := keysAt 11
def k12copied : Bool := keysAt 12
def k13joined : Bool := keysAt 13
def k14left : Bool := keysAt 14
def k15joins : Bool := keysAt 15
def tReads : Bool := through 1 fun E => short E.earlierReads.length
def tCopies : Bool := through 1 fun E => (typedCopies E).toOption.any fun ls => short ls.length
def tFacts : Bool := through 1 fun E => match typedFacts E with | .ok ls => short ls.length | .error _ => true
def tOwn : Bool := through 1 fun E => match skipAll (termTr E { needs := true }) E.earlierReads with
  | .ok ls => short ls.length
  | .error _ => true
def fFirst : Bool := through 2 fun E => E.st.facts.all fun f => match factTr E f with | .ok _ => true | .error _ => true
def dDefs : Bool := through 3 fun E => short E.defs.length
def dReached : Bool := through 3 fun E => short E.reached.length
def dOrigins : Bool := through 13 fun E => short E.originDefs.length
def problem : Option Der.Problem := posed.bind fun p =>
  problemOf p.st p.env.typed [] false p.goal [] p.env.made
def eFormed : Bool := problem.any fun p => decide p.WellFormed
def fProved : Bool := problem.any Der.provedBy
def gAnswer : Bool := asked.any fun x => derivesHolds x.1 [] x.2
def hPr : Bool := (questions.find? isWrite).any fun (fn, j, q) => secondCasePr fn j q

#eval questions.map fun q => (q.1, q.2.1)
#eval (problem.map fun p => (p.facts.length, p.ranges.length, p.schemas.length, p.vers.length, p.reads.length,
  p.joins.length, p.domains.length))
#eval (Probe2093.posed.map fun p => (p.st.nodes.length, p.st.facts.length))

open Lean Meta in
def says (c : Name) : MetaM Unit := do
  let t0 ← IO.monoMsNow
  let said ← match Lean.Kernel.whnf (← getEnv) {} (mkConst c) with
    | .ok e => pure (if e.isConstOf ``Bool.true then "true" else if e.isConstOf ``Bool.false then "FALSE" else "STUCK")
    | .error e => pure (((← (e.toMessageData {}).toString).take 120).toString)
  IO.println s!"KERNEL {c}: {said} in {(← IO.monoMsNow) - t0} ms"

run_meta for c in [``aPosed, ``k01goal, ``k02typed, ``n01, ``n02, ``n04, ``n08, ``n14, ``n20, ``k03facts, ``k04schemas, ``k05vers, ``k06slots, ``k07nodes, ``k08truths, ``k09tags, ``k10existence, ``k11present, ``k12copied, ``k13joined, ``k14left, ``k15joins, ``tReads, ``tCopies, ``tFacts, ``tOwn, ``fFirst, ``dDefs, ``dReached, ``dOrigins, ``eFormed, ``fProved, ``gAnswer, ``hPr] do says c

end Probe2093
