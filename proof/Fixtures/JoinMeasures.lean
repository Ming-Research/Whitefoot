import Fixtures.StateJudgments
import Fixtures.JoinPartBounds
import Whitefoot.StateAcceptance

namespace JoinMeasures

open Kernel Fixture DeclaredPlaces StateJudgmentsProbe

-- Separate the conditional comparison from the same comparison given
-- unconditionally before the fork. Check the actual skipped-arm valuation.
section
open StateCounter StateCounter.ConditionalFact RelProbe StateProbe
open StateCounter.UntakenValue (CxI cxI)

private def unconditional (s : CxI) : CxI :=
  { s with facts := s.facts.map fun f => if f.id == "ordered" then { f with cond := [] } else f }

#guard joinFormed "J" (unconditional fork) [unconditional moved, unconditional fork]
#guard (join cxI "J" (unconditional fork) [unconditional moved, unconditional fork]).facts.any
  fun f => f.source == .join && f.plain && both f.stated.names
#guard (checkCarried cxI joined a v).isEmpty
#guard !(probsC (joined.addFact "false bound" []
  (.rel (.cmp .lt (n "J x value") (n "J y value"))) .join)).isEmpty

#guard !(checkCarried cxI (joined.carry "false carry" (.cmp .lt (n "J x value") (n "J y value"))) a v).isEmpty

end

section
open StateCounter StateCounter.VacatedRoot

-- Only continuing inputs contribute versions. The other path may
-- consume x and leave the loop entirely.
#guard h.keptByNexts entering [entering] && !h.keptByNexts entering [entering, gone]
#guard hWhole.keptByNexts entering [gone, back] && !h.keptByNexts entering [gone, back]
#guard ReboundSummary.onlySummary.replacesBinding "r" && !ReboundSummary.onlySummary.replacesBinding "xs"

end

open RelProbe StateProbe StateCounter

private def model : StateSetting := { JoinPartBounds.px with rowPaths := fun _ _ => [{path := []}] }
private def start (run : Bool) : State model :=
  let sig : EntrySig model :=
    { fn := "f", params := [("p", T.ref (T.arr (T.arr u64)), true)], ctx := {},
      ranges := if run then [("p", .contiguous)] else [],
      contract := { params := ["p"], result := "result", requires := [], ensures := [] } }
  (entryRoots model sig).addValue "i" (.lit (.int 64 false 0)) u64

private def row (run via : Bool) : State model :=
  let s := start run
  let r := if via then s.readThrough "row" "&p" [.index "i"] else s.readInto "row" "p^" [.index "i"]
  r.measureOf "len" "row" "len"

private def kind (s : State model) : String :=
  match s.node? "row" with
  | some ⟨_, .val (.read ..), _⟩ => "read"
  | some ⟨_, .val (.slot ..), _⟩ => "slot"
  | some ⟨_, .val (.refRead ..), _⟩ => "refRead"
  | _ => "other"

-- The projection check constrains which measurements may be
-- associated with the referent version. Inspect both lookups independently.
#eval show IO Unit from do
  for run in [false, true] do
    for via in [false, true] do
      let s := row run via
      let ver := entryVerName "p^"
      let path := [SStep.index "i"]
      let listed := (s.measuresOfVer ver).contains (path, "len")
      let value := s.measureAt? ver path "len"
      let formed := joinFormed "test" (start run) [s, start run]
      IO.println s!"run {run}, through {via}, {kind s}, listed {listed}, value {repr value}, formed {formed}"
      unless s.WellFormed && s.isVal "len" && formed do throw (IO.userError "measure input or join")
      if !run && via then
        unless listed && value == some "len" do throw (IO.userError "ordinary reference length")

private def report {σ : StateSetting} (j : String) (fork : State σ) (arms : List (State σ)) : IO Unit := do
  let live := joinRemaining σ arms
  let out := join σ j fork arms
  IO.println s!"{j} formed {joinFormed j fork arms}, live {live.map Prod.fst}, lengths {repr (lengthEnds live "rows")}"
  for (r, ver) in fork.roots do
    let some ty := fork.tyOf ver | continue
    let candidates := measuredPlaces live r ty
    for (p, m) in candidates do
      IO.println s!"{r}{SPath.key p}.{m} ends {repr (measureEnds live r p m)}"
    for (i, st) in live do
      let some u := st.rootVer r | continue
      for node in st.nodes do
        let .val (.measure y m) := node.kind | continue
        let some base := st.node? y | continue
        let kind := match base.kind with
          | .val (.read ..) => "read"
          | .val (.slot ..) => "slot"
          | .val (.refRead ..) => "refRead"
          | _ => "other"
        if r == "rows^" then IO.println s!"arm {i} {node.name} reads {kind} {y}.{m}"
      for (p, m) in st.measuresOfVer u do
        IO.println s!"arm {i} {r}{SPath.key p}.{m} lookup {repr (st.measureAt? u p m)}"
  for f in out.facts do
    if f.source == .join then IO.println s!"fact {f.id} {f.stated.names} plain {f.plain}"
  for c in out.carried do IO.println s!"carried {c.id} {c.rel.names}"

private def check (i : Nat) (text : String) (strong : Bool) : IO Unit := do
  let some tree := treeOf (text ++ "\nfn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}\n")
    | throw (IO.userError s!"join {i} has no tree")
  let src := readSource tree
  let sp := declaredParams tree none
  let prm := paramsFor []
  let c := Kernel.srcCode prm sp src
  let states := statesOf c srcDerives
  let bad := unformedSteps c srcDerives states
  let refused := refusalsOf sp src c srcDerives
  let calls := callRejections c srcDerives
  IO.println s!"join {i}, stronger {strong}, unformed {repr bad}, calls {calls.length}, {repr refused}"
  IO.println s!"missing {repr (missingCalls prm sp src c)}, gaps {repr ((incompleteFlow prm src c states).map SPt.of)}"
  for x in entryRejections c srcDerives ++ invariantRejections c srcDerives do
    match x.fault with
    | .obligation (.defined _ j _) => IO.println s!"undefined read in clause {j} at {repr x.point}"
    | .obligation (.holds _ j _ _) => IO.println s!"unproved clause {j} at {repr x.point}"
    | _ => IO.println s!"other refusal at {repr x.point}"
  let mut found := false
  let mut joins := 0
  for (q, edge) in c.table do
    if q.fn != "turn" then continue
    match edge with
    | .join j f ins =>
      let some fork := states.lookup f | throw (IO.userError "missing fork")
      let some arms := ins.mapM (fun (p, acts) => (states.lookup p).map (·.applyAll acts))
        | throw (IO.userError "missing input")
      joins := joins + 1
      if !strong then report j fork arms
      unless joinFormed j fork arms && (joinRemaining _ arms).length == 2 do
        throw (IO.userError s!"join {i} needs both arms")
    | .invariant .. => found := true
    | _ => pure ()
  IO.println s!"joins {joins}, invariant {found}"
  unless joins > 0 && found && bad.isEmpty && calls.isEmpty && (missingCalls prm sp src c).isEmpty &&
      (incompleteFlow prm src c states).isEmpty && refused == { invariant := refused.invariant } do
    throw (IO.userError s!"join {i} failed before the comparison")
  if strong then
    unless (invariantRejections c srcDerives).any (fun x => match x.fault with
      | .obligation _ => true
      | _ => false) do throw (IO.userError s!"join {i} lost the false bound")
  else if i == 0 || i == 6 then
    unless refused.invariant == 0 do throw (IO.userError s!"join {i} lost the upper bound")

#eval show IO Unit from do
  let mut failures := #[]
  for (text, i) in ((include_str "../../tests/conformance/JoinMeasures.txt").splitOn "---\n").zipIdx do
    for strong in [false, true] do
      try
        check i (if strong then text.replace "<= 2_u64;" "<= 1_u64;" else text) strong
      catch e => failures := failures.push e.toString
  unless failures.isEmpty do throw (IO.userError (String.intercalate "\n" failures.toList))

end JoinMeasures
