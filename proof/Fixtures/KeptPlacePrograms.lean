import Fixtures.ProgramCalls
import Whitefoot.ReadProgram.Parallel.Defs

/-! Source controls for OWN-7, REF-1 and the conditional calls of #2445.
State failures and ownership failures are checked separately. -/

namespace Kernel.ReadProgram.Fixtures.KeptPlacePrograms

private def held := [("state", "invariant held: v[0_u64] is Held;")]

#eval judged "1a" (processBundle (include_str "../../research/investigations/kept-place-facts/programs/1a-original.wf")) held
#eval judged "1c" (processBundle (include_str "../../research/investigations/kept-place-facts/programs/1c-join-no-nesting.wf")) []
#eval judged "1e" (processBundle (include_str "../../research/investigations/kept-place-facts/programs/1e-one-range-element.wf")) held

private def payload := include_str "../../research/investigations/kept-place-facts/programs/3d-direct-payload-write.wf"

local instance : DecidableEq Ty := Ty.decEq

private def selection (text : String) (expected : List String) : IO Unit := do
  let src := processBundle text
  let r ← IO.ofExcept ((readParallel given src).mapError fun forms =>
    s!"unread payload body: {reprStr forms}")
  let ps := r.calls.points
  letI := r.built.typeSys
  let answers : Nat → Nat → Query Ty → Bool := fun k j q =>
    let name := (ps.bodies.parts[k]?.map Prod.fst).getD ""
    (r.calls.functions.fn? name).any fun f =>
      ((r.calls.nodeStates name j).withRow f.boundary).pr q
  let issues := checkOwnership r.calls.cells answers ps.bodies.prog
  let states := refused src
  unless r.unread.isEmpty && issues.map (·.rule) == expected && states.isEmpty do
    throw (IO.userError s!"3d: {reprStr (r.unread.map (·.form))} {reprStr issues} {states}")

#eval selection payload ["REF-1"]
#eval selection (payload.replace "&b.side.Held.cells[2_u64]" "&p^[2_u64]") []

private def calls (label text : String) (requirement later : Bool) : IO Unit := do
  let run := fun s => refused (processBundle s)
  let asked := ("requirement", "need(v: ws);")
  let five := run text
  let four := run (text.replace "v^[k].lo <= 5_u64" "v^[k].lo <= 4_u64")
  let rest := five.filter (· != asked)
  unless five.contains asked == requirement && !rest.isEmpty == later &&
      rest.all (fun f => f.1 == "state") && four.contains asked do
    throw (IO.userError s!"{label}: five {five}, four {four}")

#eval calls "4a" (include_str "../../research/investigations/kept-place-facts/programs/4a-two-ifs.wf") true true
#eval calls "4e" (include_str "../../research/investigations/kept-place-facts/programs/4e-two-bool-parameters.wf") true true
#eval calls "4n" (include_str "../../research/investigations/kept-place-facts/programs/4n-helper-with-ensures.wf") false false
#eval calls "4q" (include_str "../../research/investigations/kept-place-facts/programs/4q-arms-fixed-by-one-item.wf") false true

end Kernel.ReadProgram.Fixtures.KeptPlacePrograms
