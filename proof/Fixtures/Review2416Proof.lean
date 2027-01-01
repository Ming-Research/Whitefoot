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
  refine ⟨Emptied.refl s, ?_, fun _ _ at_ _ => at_⟩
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
  for n in [``ExchangeSourceFacts, ``ExchangeSecondTarget] do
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

/-- Whether the statement or the value of `start`, or of a constant they name,
names `target`. -/
partial def dependsOn (env : Lean.Environment) (start target : Lean.Name) : Bool :=
  let rec visit (todo : List Lean.Name) (seen : Lean.NameSet) : Bool :=
    match todo with
    | [] => false
    | n :: rest =>
      if n == target then true
      else if seen.contains n then visit rest seen
      else
        let next := match env.find? n with
          | some c =>
            let value := (c.value? (allowOpaque := true)).map (·.getUsedConstants.toList) |>.getD []
            let parts := match c with
              | .inductInfo i => i.ctors
              | _ => []
            c.type.getUsedConstants.toList ++ value ++ parts
          | none => []
        visit (next ++ rest) (seen.insert n)
  visit [start] {}

-- The place of an exchange event is a premise of the proofs. What a reader
-- accepts, the trusted base and the three guarantees do not name it.
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let premises := [``ExchangesAtTheirEvents, ``OwnershipPremises, ``ReferentVersions.ParameterUsesChecked]
  for n in premises do
    unless env.contains n do throwError "{n} is missing"
  unless dependsOn env ``OwnershipPremises ``ExchangesAtTheirEvents do
    throwError "the search does not find the premise where it is stated"
  for n in [``Reader.Accepts, ``Reader.TrustedBase, ``Reader.NeverStuck, ``Reader.FactsHold, ``Reader.RaceFree] do
    unless env.contains n do throwError "{n} is missing"
    for premise in premises do
      if dependsOn env n premise then throwError "{n} depends on {premise}"

-- `referenceValid` says when an act may use a reference. What a reader accepts, the
-- trusted base and the three guarantees do not name it either.
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  unless dependsOn env ``ActTaken ``referenceValid do
    throwError "the search does not find the definition where it is used"
  for n in [``Reader.Accepts, ``Reader.TrustedBase, ``Reader.NeverStuck, ``Reader.FactsHold, ``Reader.RaceFree] do
    if dependsOn env n ``referenceValid then throwError "{n} depends on referenceValid"

-- #2457 is needed for the reads. It cannot justify the second target,
-- whose prefix already contains both reads and the first write.
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let uses := ``ReferentVersions.ParameterUsesChecked
  for n in [``exchanges_of_prefixes, ``values_of_prefixes] do
    unless dependsOn env n uses do
      throwError "missing parameter-use control at {n}"
    for later in [``ExpressionsTakeActs, ``RowTakesActs] do
      if dependsOn env n later then throwError "{n} depends on {later}"
  unless dependsOn env ``exchanges_of_found ``WrittenPlacesLed do
    throwError "missing conditional write-path control"
  for n in [``ordinary_exchange_paths, ``exchange_second_at, ``exchanges_at_cuts, ``exchanges_of_prefixes,
            ``values_of_prefixes, ``expressions_of_prefixes] do
    unless env.contains n do throwError "{n} is missing"
    if dependsOn env n ``WrittenPlacesLed then throwError "{n} depends on WrittenPlacesLed"
  for n in [``ExchangeSourceFacts, ``ExchangeSecondTarget, ``exchange_second_of_sources, ``exchange_second_at] do
    unless env.contains n do throwError "{n} is missing"
    if dependsOn env n uses then throwError "{n} depends on {uses}"
