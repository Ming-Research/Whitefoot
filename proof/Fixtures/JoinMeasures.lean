import Fixtures.StateJudgments
import Fixtures.JoinPartBounds
import Whitefoot.StateAcceptance

namespace JoinMeasures

open Kernel Fixture DeclaredPlaces StateJudgmentsProbe

-- Separate the conditional comparison from the same comparison given
-- unconditionally before the fork. Check the actual skipped-arm valuation.
section
open StateCounter StateCounter.ConditionalFact StateCounter.UntakenValue RelProbe StateProbe

private def unconditional (s : CxI) : CxI :=
  { s with facts := s.facts.map fun f => if f.id == "ordered" then { f with cond := [] } else f }

#guard joinFormed "J" (unconditional fork) [unconditional moved, unconditional fork]
#guard (join cxI "J" (unconditional fork) [unconditional moved, unconditional fork]).facts.any
  fun f => f.source == .join && f.plain && both f.stated.names
#guard (checkCarried cxI joined a v).isEmpty
#guard !(probsC (joined.addFact "false bound" []
  (.rel (.cmp .lt (n "J x value") (n "J y value"))) .join)).isEmpty

end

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
  let mut found := false
  for (q, edge) in c.table do
    if q.fn != "turn" then continue
    match edge with
    | .join j f ins =>
      let some fork := states.lookup f | throw (IO.userError "missing fork")
      let some arms := ins.mapM (fun (p, acts) => (states.lookup p).map (·.applyAll acts))
        | throw (IO.userError "missing input")
      if !strong then report j fork arms
      unless joinFormed j fork arms && (joinRemaining _ arms).length == 2 do
        throw (IO.userError s!"join {i} needs both arms")
    | .invariant .. => found := true
    | _ => pure ()
  unless found && bad.isEmpty && calls.isEmpty && (missingCalls prm sp src c).isEmpty &&
      (incompleteFlow prm src c states).isEmpty && refused == { invariant := refused.invariant } do
    throw (IO.userError s!"join {i} failed before the comparison")
  if strong then
    unless (invariantRejections c srcDerives).any (fun x => match x.fault with
      | .obligation _ => true
      | _ => false) do throw (IO.userError s!"join {i} lost the false bound")
  else if i == 0 || i == 6 then
    unless refused.invariant == 0 do throw (IO.userError s!"join {i} lost the upper bound")

#eval show IO Unit from do
  for (text, i) in ((include_str "JoinMeasures.txt").splitOn "---\n").zipIdx do
    check i text false
    check i (text.replace "<= 2_u64;" "<= 1_u64;") true

end JoinMeasures
