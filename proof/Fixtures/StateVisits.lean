import Fixtures.OverlapStates
import Fixtures.SecondCase
import Whitefoot.FirstCaseProof.DivisionClosure

/-! Occurrences are indexed before any two equal machine keys are shared. -/
namespace StateVisits

open Kernel

abbrev M := Machine SourcePt
abbrev Key := FactsKey firstCaseStateSetting

def closed (S : List Key) :=
  closedFacts guardedDivisionFactsSpec ValidityDigest.step guardedDivisionCode ({} : Env).unordered
    (envFreeNoCopies guardedDivisionCode) guardedDivisionFix Machine.sameKeyB S

example : closed guardedDivisionKeys = true := guardedDivision_factsClosure

theorem missingVisit {S : List Key} {env : Env} {ms : List M}
    (ex : Execution guardedDivisionCode env.unordered ms) (i : Nat) (m : M)
    (atTurn : (fromStart ms)[i]? = some m) (live : m.ended = none)
    (missing : ¬ ∃ e ∈ S, guardedDivisionFix e.m = m.dropTrace ∧
      (arrivalRecords guardedDivisionFactsSpec.sym.joinOf guardedDivisionFactsSpec.sym.preds
        guardedDivisionFactsSpec.sym.opens (fromStart ms))[i]? = some e.records ∧
      e.past = guardedDivisionFactsSpec.hist m.trace) : closed S ≠ true := by
  intro pass
  unfold closed at pass
  exact missing (closedFacts_members pass (fun _ h => (Bool.and_eq_true_iff.mp h).1)
    ValidityDigest.ofTrace_push (fun _ _ h => fixUp_of_sameKeyB _ _ h) (fixUp_withTrace _ _)
    guardedDivision_codeFixed ex i m atTurn live)

-- Use the full point and strand. This filter may remove additional
-- keys, but every key representing this indexed visit must be removed.
def readyAtDivision (m : M) : Bool :=
  (readyOf m).any fun sf => sf.1 == [0] && sf.2.point == divisionPoint

def omitDivision (S : List Key) : List Key :=
  S.filter fun e => !(readyAtDivision (guardedDivisionFix e.m))

theorem omittedDivision {env : Env} {ms : List M} (ex : Execution guardedDivisionCode env.unordered ms)
    (i : Nat) (m : M) (atTurn : (fromStart ms)[i]? = some m) (live : m.ended = none)
    (atDivision : readyAtDivision m.dropTrace = true) (S : List Key) :
    closed (omitDivision S) ≠ true := by
  apply missingVisit ex i m atTurn live
  rintro ⟨e, mem, eq, -⟩
  have no := (List.mem_filter.mp mem).2
  simp [eq, atDivision] at no

theorem missingEdge {S : List Key} {e : Key} (kept : e ∈ S) {sx : StrandId × M}
    (step : sx ∈ strandSteps guardedDivisionCode ({} : Env).unordered (guardedDivisionFix e.m))
    (lost : FactsKey.memIn Machine.sameKeyB S
      (edgeKey guardedDivisionFactsSpec ValidityDigest.step e (guardedDivisionFix e.m) sx.2) = false) :
    closed S ≠ true := by
  intro pass
  unfold closed at pass
  have h := ((keyChecks_parts (keyChecks_of pass kept)).2.2 sx step).2
  exact Bool.false_ne_true (lost.symm.trans h)

def schedule := beginsAtOneSchedule ++ [[0], [0]]
def machines := FirstCaseStates.stepsThrough guardedDivisionCode firstCaseEnv.unordered schedule
  (Machine.start guardedDivisionCode)

theorem scheduled (ss : List StrandId) (m : M) (rest : List M)
    (ex : Execution guardedDivisionCode firstCaseEnv.unordered (m :: rest)) :
    Execution guardedDivisionCode firstCaseEnv.unordered
      ((FirstCaseStates.stepsThrough guardedDivisionCode firstCaseEnv.unordered ss m).reverse ++ rest) := by
  induction ss generalizing m rest with
  | nil => simpa [FirstCaseStates.stepsThrough] using ex
  | cons s ss ih =>
    cases h : stepBy guardedDivisionCode firstCaseEnv.unordered m s with
    | none => simpa [FirstCaseStates.stepsThrough, h] using ex
    | some n =>
      simpa [FirstCaseStates.stepsThrough, h] using ih n (m :: rest) (Execution.cons_strand h ex)

theorem executedFrom {ms : List M} (ss : List StrandId) (m : M)
    (start : m = Machine.start guardedDivisionCode)
    (eq : ms = FirstCaseStates.stepsThrough guardedDivisionCode firstCaseEnv.unordered ss m) :
    Execution guardedDivisionCode firstCaseEnv.unordered ms.reverse := by
  subst eq
  have h := scheduled ss m [] (by
    unfold Execution
    exact start)
  rwa [List.append_nil] at h

theorem machines_eq : machines = FirstCaseStates.stepsThrough guardedDivisionCode firstCaseEnv.unordered schedule
    (Machine.start guardedDivisionCode) := by
  rw [machines]

-- A proof about these machines runs none of their steps.
attribute [irreducible] machines

theorem executed : Execution guardedDivisionCode firstCaseEnv.unordered machines.reverse :=
  executedFrom schedule _ rfl machines_eq

example (i : Nat) (m : M) (atTurn : machines[i]? = some m) (live : m.ended = none)
    (ready : readyAtDivision m.dropTrace = true) : closed (omitDivision guardedDivisionKeys) ≠ true :=
  omittedDivision (env := firstCaseEnv) executed i m (by simpa [fromStart] using atTurn)
    live ready guardedDivisionKeys

structure Visit where
  turn : Nat
  strand : StrandId
  act : ActId
  point : SourcePt
  entered : Bool
  deriving DecidableEq

def visit (i : Nat) (as : List (StepArrival SourcePt)) (s : StrandId) (f : Frame SourcePt) : Visit :=
  ⟨i, s, f.act, f.point, as.any fun a => a.strand == s && a.frame.act == f.act && a.frame.point == f.point⟩

def expected (ms : List M) : List Visit :=
  ms.zipIdx.flatMap fun (m, i) => (readyOf m).map fun (s, f) => visit i (arrivalsAt ms i) s f

-- Match the operands by their current versions. A header also contributes
-- non-strict bounds, so the source of a fact alone cannot identify the test.
private def fillBounds {σ : StateSetting} (st : State σ) (a : ArrivalAt σ) (v : SValuation) : Bool := Id.run do
  let some binder := (st.rootVer SecondCaseBody.iF).bind st.valueOf | return false
  let some count := (st.rootVer "count").bind st.valueOf | return false
  let fr := frameOf σ st (evalAll σ v st) a.entry a.store a.history
  let applies := fun (f : Fact) =>
    v.holds f.cond && f.selectedAt fr && decideStated σ.toRelSetting fr f.stated
  let limit := fun (f : Fact) => match f.source, f.stated with
    | .entry, .rel (.cmp .le (.name x) (.lit 64 false 4)) => x == count
    | _, _ => false
  let inside := fun (f : Fact) => match f.source, f.stated with
    | .header, .rel (.cmp .lt (.name x) (.name y)) => x == binder && y == count
    | _, _ => false
  let enough := fun (fs : List Fact) =>
    fs.any (fun f => limit f && applies f) && fs.any (fun f => inside f && applies f)
  -- Remove just the strict guard. The old coverage and source checks must
  -- still succeed on this very arrival, while the two-fact check must fail.
  let weak := { st with facts := st.facts.filter fun f => !(inside f) }
  let report := checkCovers σ weak a v (fun _ => "")
  let nonStrict := weak.facts.any fun f => match f.source, f.stated with
    | .header, .rel (.cmp .le _ (.name x)) => x == binder && applies f
    | _, _ => false
  return enough st.facts && !enough weak.facts && nonStrict && report.problems.isEmpty &&
    report.facts.contains .entry && report.facts.contains .header

-- Require an actual witness, even if a default valuation would pass.
def evidence {σ : StateSetting} (F : FactsSpec σ) (advance : FactsCarry → M → FactsCarry)
    (ms : List M) : Option (List Visit) := do
  let mut previous : Option FactsCarry := none
  let mut seen := #[]
  for (m, i) in ms.zipIdx do
    let as := match previous with
      | none => startArrivals m
      | some k => stepArrivals k.prev m
    let k := match previous with
      | none => factsStart F m
      | some k => advance k m
    guard k.problems.isEmpty
    for (s, f) in readyOf m do
      let w ← k.wits.lookup f.act
      let st ← stateAt F.sym F.derives (SPt.of f.point)
      let a := arrivalRead σ F.hist F.referent (some k.records) s f m
      let v := witnessValuation F.src a f.act f.point w
      let report := checkCovers σ st a v (fun _ => "")
      guard report.problems.isEmpty
      if f.point == divisionPoint then guard (report.facts.contains .branch)
      if f.point == ({ fn := "fill", pos := [0, 0, 1] } : SourcePt) then
        guard (fillBounds st a v)
      guard (checkCarried σ st a v).isEmpty
      seen := seen.push (visit i as s f)
    previous := some k
  return seen.toList

def division : Bool := Id.run do
  unless machines.length == schedule.length + 1 do return false
  let F := guardedDivisionFactsSpec
  let some xs := evidence F (factsStep F) machines | return false
  let wanted := expected machines
  let [v] := xs.filter (fun x => x.entered && x.point == divisionPoint && x.strand == [0]) | return false
  let some st := stateAt F.sym F.derives (SPt.of v.point) | return false
  unless divisorGuarded st (referentName valueBinding) && xs == wanted && xs.erase v != wanted do return false
  let some before := machines[v.turn - 1]? | return false
  let some after := machines[v.turn]? | return false
  let rs := arrivalRecords F.sym.joinOf F.sym.preds F.sym.opens machines
  let sameVisit := fun (m : M) (i : Nat) (e : Key) =>
    Machine.sameKeyB (guardedDivisionFix e.m) m.dropTrace && decide (rs[i]? = some e.records) &&
      decide (e.past = F.hist m.trace)
  unless readyAtDivision after.dropTrace do return false
  let remaining := omitDivision guardedDivisionKeys
  let some e := remaining.find? (sameVisit before (v.turn - 1)) | return false
  let fixed := guardedDivisionFix e.m
  let some (_, next) := (strandSteps guardedDivisionCode firstCaseEnv.unordered fixed).find?
    (fun sx => sx.1 == v.strand && Machine.sameKeyB sx.2.dropTrace after.dropTrace) | return false
  let some actual := stepBy guardedDivisionCode firstCaseEnv.unordered before v.strand | return false
  unless Machine.sameKeyB actual after do return false
  let target := edgeKey F ValidityDigest.step e fixed next
  return !(remaining.any (sameVisit after v.turn)) && FactsKey.memIn Machine.sameKeyB guardedDivisionKeys target &&
    !(FactsKey.memIn Machine.sameKeyB remaining target) &&
    !(keyChecks F ValidityDigest.step guardedDivisionCode firstCaseEnv.unordered
      (envFreeNoCopies guardedDivisionCode) guardedDivisionFix Machine.sameKeyB remaining e)

#guard division

def repeated : Bool := Id.run do
  let ms := SecondCaseRuns.secondMachines
  let some xs := evidence (SecondCaseWalk.spec secondCaseSym) (SecondCaseWalk.advance secondCaseSym) ms | return false
  let wanted := expected ms
  let writes := fun (ys : List Visit) => ys.filter fun v => v.entered &&
    v.point == ({ fn := "fill", pos := [0, 0, 1] } : SourcePt)
  let [a, b, c, d] := writes xs | return false
  for (v, i) in [a, b, c, d].zipIdx do
    let some m := ms[v.turn]? | return false
    unless v.strand == a.strand && v.act == a.act &&
        sameHeld (m.store.get? (.binding v.act SecondCaseBody.iF)) (some (.owned (.int 64 false i))) &&
        sameHeld (m.store.get? (.binding v.act "count")) (some (.owned (.int 64 false 4))) do return false
  let altered := xs.map fun v => if v == b then a else v
  return xs == wanted && a.turn < b.turn && b.turn < c.turn && c.turn < d.turn &&
    writes altered == [a, a, c, d] && (altered.zip wanted).find? (fun p => p.1 != p.2) == some (a, b)

#guard repeated

open Fixture OverlapStatesProbe in
#guard Id.run do
  let some tree := DeclaredPlaces.treeOf callsReading | return false
  let S := subject tree (some [{ fn := "f", first := [2], count := 2 }])
  unless S.projectionFailures.isEmpty && (S.run.visits.any (·.launch)) do return false
  return S.steps.all fun step =>
    let x := step.here
    match step.value, S.state (SPt.of x.frame.point) with
    | some v, some st =>
      let a := S.read x
      (checkCovers _ st a v (fun _ => "")).problems.isEmpty && (checkCarried _ st a v).isEmpty
    | _, _ => false

end StateVisits
