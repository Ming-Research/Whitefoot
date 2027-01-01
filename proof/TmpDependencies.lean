import Lean
import Whitefoot.DescribeStatements.Premises
import Whitefoot.ReadProgram.Referents

open Lean Elab Command

private def below (env : Environment) (root : Name) : NameMap Name := Id.run do
  let mut seen : NameMap Name := (∅ : NameMap Name).insert root .anonymous
  let mut todo := #[root]
  while h : todo.size > 0 do
    let n := todo[todo.size - 1]
    todo := todo.pop
    let some ci := env.find? n | continue
    let own := ci.type.getUsedConstants ++ (if ci matches .thmInfo _ then #[] else
      (ci.value?.map (·.getUsedConstants)).getD #[])
    let more := match ci with
      | .inductInfo i => i.ctors.toArray
      | _ => #[]
    for m in own ++ more do
      unless seen.contains m do
        seen := seen.insert m n
        todo := todo.push m
  return seen

private def changed : List Name :=
  [`Kernel.RelClause.reads, `Kernel.ReadUse.foot, `Kernel.Rel.comparedUses, `Kernel.Stated.comparedAfter,
   `Kernel.Stated.usesBefore, `Kernel.Term.tested, `Kernel.Lifted.reads, `Kernel.carriedReads,
   `Kernel.FootRead.spares, `Kernel.sparedAlong, `Kernel.ReadUse.keepPosition, `Kernel.ObservedPart.present, `Kernel.ObservedPart, `Kernel.partAlike, `Kernel.ReadUse.position,
   `Kernel.contractsCompared, `Kernel.CallViewsAgree, `Kernel.BoundaryRead,
   `Kernel.ReadProgram.Callable.boundary, `Kernel.ReadProgram.Built.contractSetting,
   `Kernel.ReadProgram.Ranges.Referent]

run_cmd do
  let env ← getEnv
  let mut out := ""
  for root in [`Kernel.Reader.Accepts, `Kernel.Reader.NeverStuck, `Kernel.Reader.FactsHold, `Kernel.Reader.RaceFree,
      `Kernel.DescribePremises, `Kernel.ReadProgram.readParallel] do
    let seen := below env root
    out := out ++ s!"DEPENDS {root}: {if env.contains root then "present" else "ABSENT"}, {seen.toList.length} constants\n"
    for c in changed do
      if seen.contains c then
        let mut path := s!"{c}"
        let mut at_ := c
        for _ in [0:12] do
          at_ := (seen.find? at_).getD .anonymous
          if at_ == .anonymous then break
          path := path ++ s!" < {at_}"
        out := out ++ s!"DEPENDS   {path}\n"
      else out := out ++ s!"DEPENDS   no {c}{if env.contains c then "" else " (ABSENT)"}\n"
  logInfo out
