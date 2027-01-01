import Whitefoot.ReadProgram.ConstantObligations
import Fixtures.ProgramCalls

/-! The five REL-3 sources. A declaration can owe a bound even if
every constructor in the program supplies a safe index. -/

namespace Kernel.ReadProgram.Fixtures.ConstantInvariants

/-- Independent semantic control for the two Fits constructions.
An absent operand or a missing declaration cannot count as false. -/
private def evaluated (b : Built) : List (Option Bool) :=
  let store : Store := { roots := b.constants.map fun c => (.constant (constantName c.id), .owned c.value) }
  b.constants.flatMap fun c =>
    (b.carrying.declared c.type).map fun i =>
      let f : RelFrame b.relationInput.relSetting :=
        { entry := store, now := store, history := [],
          roots := [⟨i.binder, .constant (constantName c.id), .owned c.value, .owned c.type⟩] }
      match i.stated with
      | .rel r => evalRel b.relationInput.relSetting f r
      | .range _ => none

private def check (label text : String) (expected : List Nat) (count : Nat) (truth : Option Bool := none) : IO Unit := do
  let src := processBundle text
  let failures := (refusalsWith (fun b _ => b.deriveAt) src).map fun (why, site) =>
    (why, site.map (lineAt src))
  let b := builtOf given src
  let c := b.carrying
  let value := fun x => (constantNamed b.constants x).map (·.value)
  let domains := c.table.flatMap fun (id, _) =>
    let t := Ty.named id [] [] []
    (InvariantDomains.failures b.relationInput.chapterSetting value (.owned t) (c.declared t)).map Prod.fst
  let counts := c.table.map fun (_, d) => d.invariants.length
  let actual := evaluated b
  unless actual == truth.toList.map some do
    throw (IO.userError s!"{label}: constant evaluations {reprStr actual}")
  let some rejected := b.constantFailures | throw (IO.userError s!"{label}: no carried set")
  let wanted := if truth == some false then [0] else []
  unless rejected.map Prod.snd == wanted do
    throw (IO.userError s!"{label}: rejected constant clauses {rejected.map Prod.snd}")
  unless b.unreadInvariants.isEmpty && counts.sum == count && failures.isEmpty && domains == expected do
    throw (IO.userError s!"{label}: clauses {counts}, missing reads {domains}, state failures {reprStr failures}")

#eval check "field named len"
  (include_str "../../tests/conformance/cases/inv1-neg-len-field-factor.wf") [] 0
#eval check "constant at bound"
  (include_str "../../tests/conformance/cases/inv2-pos-a-constant-owes-an-invariant-over-another-constant-s-element.wf") [] 1 (some true)
#eval check "constant above bound"
  (include_str "../../tests/conformance/cases/inv2-neg-a-constant-owes-an-invariant-over-another-constant-s-element.wf") [] 1 (some false)
#eval check "earlier bound"
  (include_str "../../tests/conformance/cases/rel4-pos-a-type-invariant-reads-an-element-by-a-field.wf") [] 2
#eval check "later bound"
  (include_str "../../tests/conformance/cases/rel4-neg-a-type-invariant-reads-an-element-by-a-field.wf") [0] 2

private def fixedIndex (index : String) :=
  "const limits: Array<u64, 2> =[1_u64, 2_u64];\n\nstruct Fit {\n  n: u64;\n  invariant fits(v): v.n <= limits[" ++
    index ++ "];\n}\n\nfn main() -> result: unit pure {\n  return unit;\n}\n"

#eval check "last element" (fixedIndex "1_u64") [] 1
#eval check "one past end" (fixedIndex "2_u64") [0] 1

private def indexed (limit lower : String) :=
  "const values: Array<u64, 3> =[7_u64, 2_u64, 5_u64];\n\nfn read(i: u64) -> result: unit pure contract {\n  requires i < " ++
    limit ++ ";\n} {\n  invariant lower: " ++ lower ++ " <= values[i];\n  return unit;\n}\n\nfn main() -> result: unit pure {\n  return unit;\n}\n"

private def indexedFailures (limit lower : String) :=
  let src := processBundle (indexed limit lower)
  (refusalsWith (fun b _ => b.deriveAt) src).map fun (_, site) => site.map (lineAt src)

#guard (indexedFailures "3_u64" "2_u64").isEmpty
#guard (indexedFailures "3_u64" "3_u64").eraseDups == [some "invariant lower: 3_u64 <= values[i];"]
#guard (indexedFailures "4_u64" "2_u64").eraseDups == [some "invariant lower: 2_u64 <= values[i];"]

private def constructionPair (label text before after : String) : IO Unit := do
  let original := builtOf given (processBundle text)
  let changed := builtOf given (processBundle (text.replace before after))
  let ids := fun (b : Built) => b.constantFailures.map fun rs => rs.map Prod.snd
  unless evaluated original == [some false] && evaluated changed == [some true] &&
      ids original == some [0] && ids changed == some [] do
    throw (IO.userError s!"{label}: {reprStr (evaluated original, evaluated changed, ids original, ids changed)}")

#eval constructionPair "generic"
  (include_str "../../tests/conformance/cases/inv2-neg-a-constant-of-a-generic-struct-owes-its-invariant.wf")
  "99_u64" "9_u64"
#eval constructionPair "sum"
  (include_str "../../tests/conformance/cases/inv2-neg-a-constant-owes-an-invariant-over-a-sum.wf")
  "right: 2_u64" "right: 3_u64"

end Kernel.ReadProgram.Fixtures.ConstantInvariants
