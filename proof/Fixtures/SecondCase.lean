import Fixtures.FirstCaseStates
import Fixtures.Lowering
import Whitefoot.SecondCaseStatements

/-!
# The second whole program's runs

`Whitefoot/SecondCase.lean` gives the second whole program's rows and
`Whitefoot/SecondCaseState.lean` its symbolic code. These guards run its one
execution under the empty environment and check, with the machine's stores
as the oracle, what the statements of the program will say of it: the
execution ends with status 0; chapter 12's views and GIVE-1 find nothing;
part L7's reader gives `fill` its one requirement; every point of the
symbolic code has a state; and at every arrival the state there covers what
the store holds [STATE-1], decided as for the first case
(`FirstCaseStates.walkCoversWith`).
-/

namespace SecondCaseRuns

open Kernel

/-- The machines of the program's one execution under the empty
environment, from its start. -/
def secondMachines : List (Machine SourcePt) :=
  FirstCaseProbe.picked secondCaseCode {} 2000 (Machine.start secondCaseCode)

-- The execution ends with status 0.
#guard (secondMachines.getLast?.bind (·.ended)) == some (.owned (exitStatusValue 0))

-- Chapter 12's views and GIVE-1 find nothing.
#guard (sourceRejections secondCaseParams secondCaseSource secondCaseTyping).isEmpty
#guard (giveFailures secondCaseTree).isEmpty

-- `fill` requires `count <= 4_u64`, and `total` requires nothing.
#guard match (secondCaseContract secondCaseSource "fill").requires with
  | [.rel (.cmp .le (.name "count") (.lit 64 false 4))] => true
  | _ => false
#guard (secondCaseContract secondCaseSource "total").requires.isEmpty

-- Every point of the symbolic code has a state.
#guard !secondCaseSym.table.isEmpty
#guard secondCaseSym.table.all fun (q, _) => secondCaseStates.any (·.1 == q)

/-- STATE-1 decided at every arrival of the execution. -/
def coverProblems : List String :=
  FirstCaseStates.walkCoversWith secondCaseStateSetting secondCaseDerives (fun _ => ()) secondCaseCode
    secondCaseSym secondMachines referentBinding

#eval show IO Unit from do
  unless coverProblems.isEmpty do
    throw (IO.userError ("second case's states: " ++ " | ".intercalate coverProblems))

#guard coverProblems.isEmpty

/-- The value the binding `x` of the activation of the first frame at point
`pt` holds there, in the machines of a run. -/
def heldAt {P : Type} [BEq P] (ms : List (Machine P)) (pt : P) (x : String) : Option Held :=
  ms.findSome? fun m =>
    m.strands.findSome? fun st =>
      match st.frames with
      | f :: _ => if f.point == pt then m.store.get? (Place.binding f.act x) else none
      | [] => none

-- `main` tests `sum == 18_u64` with `sum` holding 18.
#guard heldAt secondMachines { fn := "main", pos := [3] } (binderName "sum" [2]) == some (.owned (.int 64 false 18))

-- The array at scope exit has no handles or allocations to release.
#guard match heldAt secondMachines { fn := "main", pos := [3] } (binderName "values" [0]) with
  | some (.owned v) => !v.releaseWork
  | _ => false

/-! ## The requirement at the call -/

-- Part L8's state at the call derives `fill`'s requirement.
#guard (callRejections secondCaseSym secondCaseDerives).isEmpty

/-! ## Chapter 7's reading -/

open OwnFixture SecondCaseBody

/-- The subscript bounds [OP-4] in the written form read by
`NoHoleObserved` and the resolved form on the reference parameter. -/
def secondCaseFacts : List (Nat × Query String) :=
  [(1, iSymF), (2, iSymT)].flatMap fun (fn, i) =>
    [(fn, .ltLen i (via "values")), (fn, .ltLen i ⟨.refParam "values", []⟩)]

/-- The integers parts hold, in order. -/
def partInts : Parts → List Int
  | .full (.int _ _ z) rest => z :: partInts rest
  | .full _ rest => partInts rest
  | _ => []

/-- A patch giving the value of an operation chapter 7 does not model: the
aggregate of its operands the lowering writes to binding `x` becomes `op` of
their integers, and every other write stays. -/
def opPatch (x : String) (op : List Int → Owned) : Row Pt → Row Pt :=
  patchRow (fun p h =>
    match p.root, p.path, h with
    | .binding _ y, [], .owned (.agg _ _ ps) => if y == x then .owned (op (partInts ps)) else h
    | _, _, _ => h) id

/-- `a +wrap b` of `u64`s [OP-17]. -/
def wrapAdd : List Int → Owned
  | [a, b] => .int 64 false ((a + b) % 18446744073709551616)
  | _ => .unit

/-- `a +wrap b + 1`, a wrong sum the controls give `fill`. -/
def wrapAddOne : List Int → Owned
  | [a, b] => .int 64 false ((a + b + 1) % 18446744073709551616)
  | _ => .unit

/-- The loop's advance of its binder by one. -/
def succOf : List Int → Owned
  | [a] => .int 64 false ((a + 1) % 18446744073709551616)
  | _ => .unit

/-- A counted loop's test `a < b`. -/
def below : List Int → Owned
  | [a, b] => Owned.bool (decide (a < b))
  | _ => .unit

/-- The test `a == b`. -/
def same : List Int → Owned
  | [a, b] => Owned.bool (a == b)
  | _ => .unit

/-- The values of the operations of the transcription, at the nodes that
compute them, `fill`'s sum by `add`. -/
def secondCasePatches (add : List Int → Owned) : List (Pt × (Row Pt → Row Pt)) := [
  ((0, 3), opPatch testM same),
  ((1, 0), opPatch moreF below),
  ((1, 2), opPatch vF add),
  ((1, 4), opPatch iF succOf),
  ((1, 5), opPatch moreF below),
  ((2, 1), opPatch moreT below),
  ((2, 4), opPatch sumT wrapAdd),
  ((2, 5), opPatch iT succOf),
  ((2, 6), opPatch moreT below)]

/-- The transcription lowered, with the facts its judgment needs and the
values of its operations. -/
def secondCaseLowered : Lowered :=
  { prog := secondCaseProg, facts := secondCaseFacts, patch := secondCasePatches wrapAdd }

/-- The lowered run, checked at every step against the transcription under
the library's cells (`checkRun`). -/
def loweredReport : Report := checkRun secondCaseLowered 600 secondCaseCells

#eval show IO Unit from do
  let ended := loweredReport.machine.ended == some (.owned (exitStatusValue 0))
  unless loweredReport.findings.isEmpty && ended do
    throw (IO.userError s!"lowered run: ended with status 0: {ended}; findings: {loweredReport.findings}")

#guard loweredReport.findings.isEmpty
#guard loweredReport.machine.ended == some (.owned (exitStatusValue 0))

/-- The machines of the lowered run. -/
def loweredMachines : List (Machine Pt) := FirstCaseProbe.picked secondCaseLowered {} 600 (Machine.start secondCaseLowered)

-- `main` tests `sum == 18_u64` with `sum` holding 18, as the rows' run does.
#guard heldAt loweredMachines (0, 4) sumM == some (.owned (.int 64 false 18))

/-- Whether the analysis of each function under the fixtures' cells and the
facts list is the analysis under the library's cells and part L8's answers:
the same states on entry to and after each node, and the same rejections. -/
def analysesAgree (pr : Nat → Nat → Query String → Bool) (facts : List (Nat × Query String)) : Bool :=
  (List.range secondCaseProg.length).all fun fn =>
    match secondCaseProg[fn]? with
    | some b =>
      let a := analyzeBody cells (fun _ q => facts.contains (fn, q)) b
      let a' := analyzeBody secondCaseCells (pr fn) b
      a.pass.ins == a'.pass.ins && a.pass.outs == a'.pass.outs && a.rejections == a'.rejections
    | none => false

#eval show IO Unit from do
  let rs := checkOwnership secondCaseCells secondCasePr secondCaseProg
  unless rs.isEmpty && accepted secondCaseCells secondCasePr secondCaseProg do
    throw (IO.userError s!"part L4 under part L8's answers: {repr rs}")
  let fs := checkOwnership cells secondCaseLowered.pr secondCaseProg
  unless accepted cells secondCaseLowered.pr secondCaseProg do
    throw (IO.userError s!"part L4 under the facts list: {repr fs}")
  unless analysesAgree secondCasePr secondCaseFacts do
    throw (IO.userError "the analyses under the facts list and under part L8's answers differ")

-- Part L4 accepts the transcription under part L8's answers, as under the
-- facts list.
#guard accepted secondCaseCells secondCasePr secondCaseProg
#guard analysesAgree secondCasePr secondCaseFacts
#guard namesFormed secondCaseProg
#guard programFormed secondCaseCells secondCasePr secondCaseProg
#guard callsTyped secondCaseCells secondCaseProg
#guard writesFromRows secondCaseProg
#guard [(1, iSymF), (2, iSymT)].all fun (fn, i) =>
  let p := cElem "values" i
  boundedIn (secondCasePr fn 3) p && boundedIn (secondCaseLowered.pr fn 3) p

-- `fill`'s subscript question is the obligation `i < 4`, the length its type
-- fixes.
#guard match secondCaseStateAt 1 3, secondCaseProg[1]? with
  | some st, some b =>
    match (Query.ltLen iSymF ⟨.refParam "values", []⟩ : Query String).toObligation b st with
    | some (.entails [] (.rel (.cmp .lt (.name "i") (.lit 64 false 4)))) => true
    | _ => false
  | _, _ => false

/-- The questions each node asks, where its first event forms a subscript. -/
def askedAt : List ((Nat × Nat) × List (Query String)) :=
  [1, 2].map fun fn => ((fn, 3), (secondCaseFacts.filter (·.1 == fn)).map (·.2))

/-- At each machine of the lowered run, each ready frame at a node that asks
a question, read as an arrival: the store, the store its activation began
with, and each root at its binding: whether the question's obligation holds
in the arrival's frame exactly where the question holds in the store. -/
def agreementChecks : List Bool :=
  loweredMachines.flatMap fun m =>
    (readyOf m).filterMap fun (_, f) =>
      match askedAt.lookup f.point, secondCaseProg[f.point.1]?, secondCaseStateAt f.point.1 f.point.2 with
      | some qs, some b, some st =>
        let entry := ((loweredMachines.find? fun m' =>
          m'.strands.any fun s => s.frames.any (·.act == f.act)).map (·.store)).getD m.store
        let a : ArrivalAt secondCaseStateSetting :=
          { store := m.store, entry, history := (),
            place := fun r => placesAt m.store f.act referentBinding (localName r),
            took := fun _ => none }
        let val : Valuation := fun s =>
          match b.syms.find? (·.1 == s) with
          | some (_, x) => natOf ((m.store.get? (Place.binding f.act x)).getD (.owned .unit))
          | none => s.own
        some (!qs.isEmpty && qs.all (secondCasePr f.point.1 f.point.2) &&
          queryAgreesAt secondCaseCells b st a val m.store f.act qs)
      | _, _, _ => none

-- Four iterations of each loop ask, and the obligations agree each time.
#guard agreementChecks.length == 8
#guard agreementChecks.all id

-- Compare the actual premises of NoHoleObserved with the questions on the
-- reference parameters' targets and with the verdict of the body judgment.
#eval show IO Unit from do
  let without := secondCasePrIn secondCaseUnboundStates
  let never := fun (_ _ : Nat) (_ : Query String) => false
  for (fn, q) in secondCaseFacts do
    let p := cElem "values" (if fn == 1 then iSymF else iSymT)
    IO.println s!"function {fn} node 3: resolved {secondCasePr fn 3 q}, without requirement {without fn 3 q}, boundedIn on written place {boundedIn (secondCasePr fn 3) p}, boundedIn from list {boundedIn (secondCaseLowered.pr fn 3) p}"
  IO.println s!"accepted without requirement {accepted secondCaseCells without secondCaseProg}, answering no {accepted secondCaseCells never secondCaseProg}, analyses agree without fill answer {analysesAgree secondCasePr (secondCaseFacts.drop 1)}"
  IO.println s!"formed {programFormed secondCaseCells secondCasePr secondCaseProg}, typed {callsTyped secondCaseCells secondCaseProg}, names {namesFormed secondCaseProg}, row writes {writesFromRows secondCaseProg}"
  IO.println s!"lowered status 0 {loweredReport.exit == some 0}, findings {loweredReport.findings}"
  IO.println s!"covered {coverProblems.isEmpty}, agreement {agreementChecks}"

/-! ## Controls, each refused for its reason -/

-- (1) Without `fill`'s requirement, part L4 refuses the transcription, at
-- `fill`'s subscript.
#guard !accepted secondCaseCells (secondCasePrIn secondCaseUnboundStates) secondCaseProg
#guard match secondCaseProg[1]? with
  | some b => (analyzeBody secondCaseCells (secondCasePrIn secondCaseUnboundStates 1) b).rejections.any (·.node == 3)
  | none => false

-- (2) A derivation that answers no refuses it there too.
#guard !accepted secondCaseCells (fun _ _ _ => false) secondCaseProg

-- (3) Passing the count 5, the call's requirement is not derived, and the
-- rows' run stops at `fill`'s subscript, its fifth offset past the end.
#guard match callRejections (secondCaseSymOf secondCaseOverSource) secondCaseDerives with
  | [⟨site, .holds .requirement 0 _ none, _⟩] => site == "[1].0 call"
  | _ => false
/-- The machines of the run of the variant passing 5. -/
def overMachines : List (Machine SourcePt) :=
  FirstCaseProbe.picked secondCaseOverCode {} 2000 (Machine.start secondCaseOverCode)
#guard match overMachines.getLast? with
  | some m =>
    match readyOf m, stepStrand secondCaseOverCode {} m [] with
    | [([], f)], .stop (.stuck why) =>
      f.point == FirstCaseProbe.sp "fill" [0, 0, 1] &&
      m.store.get? (Place.binding f.act iF) == some (.owned (cU64 4)) &&
      why == whyWriteUndefined
    | _, _ => false
  | none => false

-- (4) A state with a fact the run does not meet, `fill`'s requirement read
-- as `count <= 3_u64`: STATE-1 fails at `fill`'s arrivals only.
/-- The program's symbolic code with `fill`'s requirement read as
`count <= 3_u64`. -/
def wrongSym : SrcCode secondCaseStateSetting :=
  let sp := secondCaseStateParams secondCaseSource
  srcCode secondCaseParams
    { sp with entry := fun f => (sp.entry f).map fun e =>
        if f.name == "fill" then
          { e with contract := { e.contract with requires := [.rel (.cmp .le (.name "count") (.lit 64 false 3))] } }
        else e }
    secondCaseSource
/-- STATE-1 decided at every arrival, under the wrong requirement. -/
def wrongProblems : List String :=
  FirstCaseStates.walkCoversWith secondCaseStateSetting secondCaseDerives (fun _ => ()) secondCaseCode
    wrongSym secondMachines referentBinding
#guard FirstCaseStates.foundAt wrongProblems "fill at" "the fact entry requirement 0"
#guard wrongProblems.all (·.startsWith "fill at")

-- Compare deleting the entry fact with changing the bound it states.
#eval show IO Unit from do
  let arrivals := arrivalsOf secondCaseStateSetting (fun _ => ()) secondCaseSym.joinOf secondCaseSym.preds
    referentBinding secondMachines
  let visits := (arrivalSteps secondMachines).zip arrivals
  if let some ((sa, _), (dst, a)) := visits.find? (fun x => x.2.1.fn == "fill") then
    if let some st := secondCaseStates.lookup (SPt.of dst) then
      let v : SValuation :=
        { place := a.place, took := a.took, own := fun _ => none,
          base := entryBaseOf a.entry sa.frame.act ["values", "count", "base"] ["values"] }
      let smaller := { st with facts := st.facts.filter (·.id != "entry requirement 0") }
      let check := fun s => (checkCovers secondCaseStateSetting s a v (fun _ => "")).problems
      IO.println s!"fill entry facts {st.facts.length} -> {smaller.facts.length}, problems {check st} -> {check smaller}"
  IO.println s!"changed bound: {wrongProblems.head?}"

-- (5) With `fill` computing `base +wrap i + 1`, the lowered run sums 22 and
-- ends with status 1.
/-- The lowered transcription with the wrong sum. -/
def wrongSumLowered : Lowered := { secondCaseLowered with patch := secondCasePatches wrapAddOne }
#guard (checkRun wrongSumLowered 600 secondCaseCells).machine.ended == some (.owned (exitStatusValue 1))
#guard heldAt (FirstCaseProbe.picked wrongSumLowered {} 600 (Machine.start wrongSumLowered)) (0, 4) sumM ==
  some (.owned (.int 64 false 22))

-- (6) Without the facts list's answer for `fill`, the analyses differ.
#guard !analysesAgree secondCasePr (secondCaseFacts.drop 1)

end SecondCaseRuns
