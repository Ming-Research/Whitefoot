import Lean

/-! Prints which declarations of chosen modules every module of `proof/` uses,
from the built library: `lake env lean --run FILE MODULE...`, in `proof/`.
`D i module line name` lists the declarations, `I i j...` the ones declaration
`i` uses, `U module j...` the ones a module uses, and `M module other...` the
modules of `proof/` whose constants a module uses. It serves the estimate in
`lean-split-estimate.md` and goes when that record does. -/

open Lean

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let hot := args.map String.toName
  let env ← importModules #[{ module := `WhitefootProof }, { module := `Whitefoot }, { module := `Fixtures }] {}
  let names := env.header.moduleNames
  let mut ids : NameMap Nat := {}
  let mut count := 0
  -- A declaration written in the source has a range; an auxiliary one counts
  -- as the longest prefix that has one.
  let owner : Name → Name := fun name => Id.run do
    let mut n := name
    while !n.isAnonymous do
      if (declRangeExt.find? env n).isSome && env.getModuleIdxFor? n == env.getModuleIdxFor? name then return n
      n := n.getPrefix
    return name
  for i in [0:names.size] do
    if hot.contains names[i]! then
      for name in env.header.moduleData[i]!.constNames do
        let base := owner name
        unless ids.contains base do
          ids := ids.insert base count
          let line := (declRangeExt.find? env base).map (·.range.pos.line) |>.getD 0
          IO.println s!"D {count} {names[i]!} {line} {base}"
          count := count + 1
  let uses : ConstantInfo → List Nat := fun info =>
    let all := info.getUsedConstantsAsSet
    all.toList.filterMap (fun n => ids.find? (owner n))
  for i in [0:names.size] do
    let module := names[i]!
    unless (`Whitefoot).isPrefixOf module || (`Fixtures).isPrefixOf module do continue
    let mut used : Std.HashSet Nat := {}
    let mut modules : Std.HashSet Name := {}
    let mut own : Std.HashMap Nat (Std.HashSet Nat) := {}
    for info in env.header.moduleData[i]!.constants do
      let here := uses info
      for n in info.getUsedConstantsAsSet do
        if let some j := env.getModuleIdxFor? n then
          let other := names[j]!
          if other != module && ((`Whitefoot).isPrefixOf other || (`WhitefootProof).isPrefixOf other || (`Fixtures).isPrefixOf other) then
            modules := modules.insert other
      if hot.contains module then
        let some me := ids.find? (owner info.name) | continue
        own := own.insert me (here.foldl (·.insert ·) (own.getD me {}))
      used := here.foldl (·.insert ·) used
    IO.println s!"M {module} {" ".intercalate (modules.toList.map toString)}"
    for (me, set) in own.toList do
      IO.println s!"I {me} {" ".intercalate (set.toList.map toString)}"
    IO.println s!"U {module} {" ".intercalate (used.toList.map toString)}"
