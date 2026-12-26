import Fixtures.CallForms
import Fixtures.SourceStates

/-! Which calls of three small programs the symbolic code has no edge for. -/

namespace ProbeCallEdges

open Kernel Kernel.Prelude FirstCaseCorners Fixture CallForms

private def ex (code : String) := s!"  return std::process::exit_status(code: {code});"
private def body (ls : List String) : List String :=
  ["fn main() -> status: std::process::ExitStatus pure waits {"] ++ ls ++ ["}"]

private def library := textOf (body ["  let w = slots_new::<u8, 1>();", "  let x = 5_u8;",
  "  place_back(window: &w, value: x);", ex "7_u8"])
private def host := textOf (body ["  let x = 1_u8;", "  let y = 2_u8;",
  "  let (a, b, c) = std::probe::triple(left: &x, n: 6_u8, into: &y);", ex "a"])
private def listed := textOf (["fn f(x: u8) -> r: u8 pure {", "  return x;", "}", "",
  "fn both(a: u8, b: u8) -> (p: u8, q: u8) pure {", "  return f(x: a), b;", "}", ""] ++
  body ["  let (p, q) = both(a: 3_u8, b: 4_u8);", ex "p"])
private def bound := textOf (["fn f(x: u8) -> r: u8 pure {", "  return x;", "}", "",
  "fn both(a: u8, b: u8) -> (p: u8, q: u8) pure {", "  let c = f(x: a);", "  return c, b;", "}", ""] ++
  body ["  let (p, q) = both(a: 3_u8, b: 4_u8);", ex "p"])

private def report (what text : String) (picks : List Pick) (code : Int) (out : List Owned := []) : String :=
  match treeOf text with
  | none => s!"{what}: no tree"
  | some tree =>
    match link text picks with
    | none => s!"{what}: no link"
    | some l =>
      let d : TypeDecls := {}
      let sp := sourceParams l.src (fnInfos tree l.src d) d
      -- Every function with no source body is given a declaration, so that a
      -- missing edge is not one of a missing declaration.
      let dec := fun (ps : List (String × Whitefoot.Ty)) (r : Whitefoot.Ty) =>
        ({ params := ps.map (·.1), contract := { params := ps.map (·.1), result := "result", requires := [], ensures := [] },
           resultTy := r, ctx := { params := ps, results := [("result", r)] } } : DeclaredFn (sourceStateSettingOf d))
      let given : List (String × DeclaredFn (sourceStateSettingOf d)) := [
        ("place_back", dec [("window", .named ["&", "u8"]), ("value", .int .u8)] .unit),
        ("slots_new", dec [] (.named ["Slots", "u8"])),
        ("std::probe::triple",
          dec [("left", .named ["&", "u8"]), ("n", .int .u8), ("into", .named ["&", "u8"])] (.int .u8))]
      let declared := fun n => (given.lookup n).orElse fun _ => sp.declared n
      let sp := { sp with declared := declared }
      let c := Kernel.srcCode l.prm sp l.src
      let states := Kernel.statesOf c srcDerives
      let env := answering ((out.zipIdx.map fun (v, i) => (([], i), v)))
      let ran := match Kernel.run ((link text picks [] env).getD l).code env 4000 with
        | .ended h _ => s!"ended {statusOf h == some code}"
        | .stopped s _ => s!"stopped {reprStr s}"
        | .outOfFuel _ => "out of fuel"
      let inst := l.src.fns.flatMap fun f => (fnPositions f).flatMap fun p =>
        ((stmtAt f.body p).toList.flatMap fun s => (s.stmt.own.filter (·.prod == "call")).map fun e =>
          s!"{f.name}{p}:declaredCall={(declaredCall? l.prm sp l.src e).isSome}")
      s!"{what}: run {ran}; {inst}; missing {(missingCalls l.prm sp l.src c).map fun (p, g) => (p.fn, p.pos, g)}; " ++
      s!"no way on {(incompleteFlow l.prm l.src c states).map fun p => (p.fn, p.pos, p.phase)}"

private def slotsTy : Ty := Ty.prelude "Slots" [.int 8 false] [.lit 1]
private def codeV (n : Int) : Owned := .int 8 false n

#eval show IO Unit from throw (.userError ("\n".intercalate [
  report "library" library [("slots_new", [.int 8 false], [.lit 1]), ("place_back", [slotsTy, .int 8 false], [])] 7 [statusV 7],
  report "host" host [] 1 [.agg false 0 (Parts.ofList ([1, 2, 4].map (some ∘ codeV))), statusV 1],
  report "listed" listed [] 3 [statusV 3],
  report "bound" bound [] 3 [statusV 3]]))

end ProbeCallEdges
