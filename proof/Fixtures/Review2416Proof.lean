import Lean
import Whitefoot.DescribeProof.Expressions.ExchangeComposition
import Whitefoot.DescribeProof.Expressions.ExchangeOrdinary

open Kernel Kernel.DescribeProof

example : ExchangeSourceFacts → ExchangeSecondTarget := exchange_second_of_sources

-- ExchangeWords summarizes integer values. The fact that the moves
-- really happened must come from the walk and acts, even for one move.
example {σ : StateSetting} {s : Store} {act : ActId} {x : String} {z : Int}
    (h : s.root? (.binding act x) = some (.owned (.int 64 false z))) :
    ExchangeWords (σ := σ) act s s [.write x [] .consumed "first", .write x [] .consumed "second"] := by
  refine ⟨Emptied.refl s, ?_⟩
  intro r k mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with eq | eq <;> cases eq <;> exact ⟨s,z,Emptied.refl s,h⟩

open Lean Elab Command in
run_cmd do
  for n in [``ExchangeSite.cuts, ``ExchangePrefix.alias_value, ``ExchangePrefix.ordinary,
            ``exchange_range_same, ``exchange_second_of_sources, ``exchanges_of_prefixes,
            ``values_of_prefixes, ``expressions_of_prefixes] do
    let axs ← liftCoreM <| collectAxioms n
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"

-- Report the registry status of these individual obligations using
-- the statement and proof criteria from Theorems.lean.
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for n in [``ExchangeDescriptorWalk, ``ExchangeSourceFacts, ``ExchangeSecondTarget] do
    let some (.defnInfo d) := env.find? n | continue
    if !d.type.isProp || n.isInternal then continue
    let short := (n.replacePrefix `Kernel .anonymous).toString
    let file := System.FilePath.mk "Whitefoot/open" / short
    let registered ← if ← file.pathExists then do pure ((← IO.FS.readFile file) == short ++ "\n") else pure false
    let mut exactProof := false
    for i in [0:env.header.moduleNames.size] do
      if (`Whitefoot).isPrefixOf env.header.moduleNames[i]! then
        for name in env.header.moduleData[i]!.constNames do
          if (`Kernel).isPrefixOf name then
            if let some (.thmInfo th) := env.find? name then
              if let .const statement [] := th.type then
                if n == statement then exactProof := true
    logInfo m!"{n} is a closed statement, open file = {registered}, imported proof = {exactProof}"
