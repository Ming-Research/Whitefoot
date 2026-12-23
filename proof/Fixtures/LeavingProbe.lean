import Fixtures.PartEdges
import Fixtures.FirstCaseCorners
import Fixtures.FirstCase
import Whitefoot.FirstCaseState

/-!
# Which forms of #1834 the model lacks (a probe, removed with its answer)

Each line says how a program's run ends and what its symbolic code lacks. The
module always fails, so that the check prints the lines.
-/

namespace LeavingProbe

open Kernel Fixture DeclaredPlaces

private def firstDecl := "fn first(part: &[u64]) -> made: u64 reads(part) {\n  let x = part^[0_u64];\n  return x;\n}\n\n"
private def clearDecl := "fn clear(part: &[u64]) -> result: unit writes(part) {\n  set part^[0_u64] = 9_u64;\n  return unit;\n}\n\n"
private def v := "  let v = array_filled::<u64, 3>(value: 1_u64);"

private def runs : List (String × String) := [
  ("form by let", program "" [v, "  let part = &v[1_u64..3_u64];", "  let y = 0_u64;"]),
  ("form by give", program "" [v, "  let part = if 1_u64 == 1_u64 {", "    give &v[1_u64..3_u64];", "  } else {",
    "    give &v[0_u64..2_u64];", "  }", "  let y = 0_u64;"]),
  ("read a local", program "" [v, "  let part = &v[1_u64..3_u64];", "  let y = part^[0_u64];"]),
  ("write a local", program "" [v, "  let part = &v[1_u64..3_u64];", "  set part^[0_u64] = 9_u64;", "  let y = v[1_u64];"]),
  ("slice a slice", program "" [v, "  let part = &v[1_u64..3_u64];", "  let q = &part^[1_u64..2_u64];", "  let y = q^[0_u64];"]),
  ("pass to a reader", program firstDecl [v, "  let y = first(part: &v[1_u64..3_u64]);"]),
  ("pass to a writer", program clearDecl [v, "  clear(part: &v[1_u64..3_u64]);", "  let y = v[1_u64];"]),
  ("pass a local to a writer", program clearDecl [v, "  let part = &v[1_u64..3_u64];", "  clear(part: part);", "  let y = v[1_u64];"]),
  ("the rejected whole array", program firstDecl [v, "  let y = first(part: &v);"]),
  ("length of a local", program "" [v, "  let part = &v[1_u64..3_u64];", "  let y = part^.len;"]),
  ("length of an array", program "" [v, "  let y = v.len;"])]

private def stopText (tree : Tree) : String :=
  match Kernel.run (codeOf (readSource tree)) {} 900 with
  | .ended .. => "ends"
  | .stopped stops _ => s!"stops: {reprStr stops}"
  | _ => "out of fuel"

private def lacks {σ : StateSetting} (prm : Params) (src : Source) (c : SrcCode σ)
    (derives : State σ → Obligation → Bool) : String :=
  let states := Kernel.statesOf c derives
  let points := (incompleteFlow prm src c states).map fun p => s!"{p.fn} {p.pos}.{p.phase}"
  let calls := (unformedCalls c states).map fun (p, g) => s!"{g} at {p.pos}"
  s!"no edge at {points}; calls unformed {calls}"

private def runLine (what text : String) : String :=
  match treeOf text with
  | none => s!"{what}: no tree"
  | some tree => s!"{what}: {stopText tree}; {(problems what text).take 1}; {lacks params (readSource tree) (symOf tree) srcDerives}"

private def atomics : List (String × String) :=
  ["break", "give", "return"].map (fun k => (k, FirstCaseProbe.leavingProgram k)) ++
    [("continue", FirstCaseCorners.continueFromAtomic)]

private def atomicLine (what text : String) : String :=
  let prm := FirstCaseCorners.releasing [("main", binderName "cell" [0])]
  match FirstCaseCorners.sourceOf text with
  | none => s!"{what}: no source"
  | some src =>
    let c := Kernel.srcCode prm (stateParamsOf prm src) src
    s!"atomic left by {what}: {FirstCaseCorners.shown (FirstCaseCorners.runText text prm)}; {lacks prm src c firstCaseDerives}; edges {c.arrivals.map fun (k, _) => (k.1.pos, k.1.phase, k.2.pos, k.2.phase)}"

#eval show IO Unit from do
  let lines := runs.map (fun (w, t) => runLine w t) ++ atomics.map fun (w, t) => atomicLine w t
  throw (IO.userError ("\n".intercalate lines))

end LeavingProbe
