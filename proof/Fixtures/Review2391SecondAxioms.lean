import Fixtures.Review2391Axioms

open Lean Elab Command
#check_cell_dependencies

run_cmd do
  let env ← getEnv
  let mut fixtures := 0
  let mut model := 0
  for i in [0:env.header.moduleNames.size] do
    let name := env.header.moduleNames[i]!
    let count := env.header.moduleData[i]!.constNames.size
    if (`Fixtures).isPrefixOf name && name != `Fixtures.Review2391Axioms then
      fixtures := fixtures + count
    if (`Whitefoot).isPrefixOf name then model := model + count
  unless fixtures == 1135 && model == 154026 do
    throwError "unexpected counts {fixtures}, {model}"
