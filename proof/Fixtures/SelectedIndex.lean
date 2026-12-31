import Fixtures.StateJudgments

/-! # An invariant reads the element named in a requirement [DER-1]. -/

namespace SelectedIndex

open Kernel Fixture DeclaredPlaces StateJudgmentsProbe

private def source := include_str "SelectedIndex.wf"

open ObligationProblem in
/-- Distinguish a missing observation, an unproved bound and a missing tag. -/
private def selectionReport {σ : StateSetting} (st : State σ) (g : Stated) : String :=
  let us := g.readUses
  let asked := us.flatMap (pathRequests st us)
  let choices := us.flatMap (pathChoices st)
  let positions := (onePath choices).map fun r =>
    ((r.readUses []).map (fun u => (u.root, positionSource st us u)), derivesStated st [] [] (.rel r))
  let mapped := derivesWith st [] [] g asked
  let hs := heldIn st us (fun hs ks => asks st us [] (hs ++ ks)) [] g
  let uses := (hs ++ [g]).flatMap Stated.readUses
  let (t, raw) := st.valuesFor (uses.map (·.root)) (entryVersion st) (some (uses.flatMap (pathRequests st uses)))
  let m := { raw with requests := some uses }
  let problem : Option (Bool × List (Nat × Nat × List Nat)) := do
    let facts ← hs.mapM (Stated.checkedValues σ m · [])
    let goal ← g.checkedValues σ m []
    let p ← problemOf t (mappedTyped st t m uses) [] false goal facts (mappedMade m uses)
    return (decide p.WellFormed, p.reads.map fun r => (r.atom, r.ver, Der.pathAtoms r.path))
  s!"paths={choices.length}, positions={repr positions}, mapped={mapped}, held={hs.length}, inputs={m.inputs.length}, problem={repr problem}"

private def check (what text : String) (expected : Nat) : IO Unit := do
  let some tree := treeOf text | throw (IO.userError s!"{what}: no tree")
  let src := readSource tree
  let d := typeDeclsOf tree
  let d := { d with enums := ("Option", [("None", []), ("Some", [("value", .int .u64)])]) :: d.enums }
  let sp := sourceParams src (fnInfos tree src d) d
  let prm := paramsFor []
  let c := Kernel.srcCode prm sp src
  let got := refusalsOf sp src c srcDerives
  let bad := codeProblems prm src c srcDerives
  let mut seen := false
  for (_, into) in c.table do
    let .invariant p acts inv _ := into | continue
    let some st := stateAt c srcDerives p | throw (IO.userError s!"{what}: no invariant state")
    let here := st.applyAll acts
    let g := Stated.rel inv.rel
    let defined := g.owedSelections.map fun r => srcDerives here (r.obligation .localInvariant 0)
    let tag := srcDerives here (.holds .localInvariant 0 g inv.certificate)
    unless !defined.isEmpty && defined.all id && tag == (expected == 0) do
      throw (IO.userError s!"{what}: defined={repr defined}, tag={tag}, {selectionReport here g}")
    seen := true
  unless seen do throw (IO.userError s!"{what}: missing invariant")
  unless bad.isEmpty && got == { invariant := expected } do
    throw (IO.userError s!"{what}: {repr got}, {bad}")

#eval check "another element" (source.replace "let j = i + 1_u64" "let j = i + 2_u64") 1
#eval check "the named element" (source.replace "v^[j]" "v^[k]") 0
#eval check "whole observation" (source.replace "pure contract" "reads(v) contract") 0
#eval check "the same element" source 0

/-! ## The index that a branch chooses

Right after the branch `j` is `i` or `k`, and the invariant holds because the element at
each has the variant. Without either requirement only the invariant is refused. -/

private def chosen := include_str "SelectedJoin.wf"

/-- The same with a binding between the branch and the invariant. -/
private def later := chosen.replace "  invariant present" "  let after = b;\n  invariant present"

#guard later != chosen
#eval check "the element each arm chooses, a binding later" later 0
#eval check "a binding later, the second arm's element unknown" (later.replace "  requires v^[k] is Some;\n" "") 1
#eval check "a binding later, the first arm's element unknown" (later.replace "  requires v^[i] is Some;\n" "") 1

#eval check "the element each arm chooses" chosen 0
#eval check "the second arm's element unknown" (chosen.replace "  requires v^[k] is Some;\n" "") 1
#eval check "the first arm's element unknown" (chosen.replace "  requires v^[i] is Some;\n" "") 1

end SelectedIndex
