import Whitefoot.DescribeProof.Expressions.ExchangeEquations
import Fixtures.ExchangeDescriptor

namespace Kernel.Review2416Descriptors
open ReadProgram ReadProgram.Fixtures DescriptorTests

-- Test one descriptor beside an ordinary element in both positions.
-- The whole segment has no exchange acts. Its machine walk still
-- distinguishes a present segment from a stop at the index.
private def mixed (first : Bool) (ix : Nat) : Option (List String × Bool × String) := do
  let lhs := if first then "&s^[i]" else "&other"
  let rhs := if first then "&other" else "&s^[i]"
  let p := bundle ("fn inspect(s: &Segments<u64>, i: u64, other: u64) -> result: unit writes(s) {\n" ++
    "  swap(first: " ++ lhs ++ ", second: " ++ rhs ++ ");\n  return unit;\n}\n\n" ++
    "fn main() -> result: unit pure {\n  return unit;\n}\n")
  let b := builtOf given p
  let o := outerOf b
  let f ← b.source.fns.find? fun f => f.name != "main"
  let (pos,e) ← (typedExprs f).find? fun x => (String.join (x.2.tokens.map (·.text))).startsWith "swap("
  let prm := rowInputs b o (selectedOf b)
  let I := chapterInput b o prm
  let sp := stateParams b o prm I
  let rd := DescribeProof.RootTypes.scopeReads prm sp b.source f pos
  let acts := exprActs prm sp b.source rd I.chapterSetting.truth 32 "v" e
  let row : Row Unit := withExpr prm b.source ([],0) rd.names 32 e fun _ => .finish (.goto ())
  return (typingRefusals p, acts.isSome, match execRow {} row ((store segs ix).setRoot (binding "other").root (some (.owned (u64V 8)))) [] with
    | .ok .. => "done"
    | .stuck why => why)

#guard [true,false].all fun first =>
  mixed first 0 == some (["TYPE-5"],false,"the exchange takes two references") &&
  mixed first 3 == some (["TYPE-5"],false,"a run past the elements of the run it is taken of")

private def passed (a b : String) : Option (List String × Bool × Bool × Bool) := do
  let p := bundle ("fn inspect(x: &KeySet, y: &KeySet) -> result: unit writes(x), writes(y) {\n" ++
    "  swap(first: " ++ a ++ ", second: " ++ b ++ ");\n  return unit;\n}\n\n" ++
    "fn main() -> result: unit pure {\n  return unit;\n}\n")
  let ctx := builtOf given p
  let o := outerOf ctx
  let f ← ctx.source.fns.find? fun f => f.name != "main"
  let (pos,e) ← (typedExprs f).find? fun x => (String.join (x.2.tokens.map (·.text))).startsWith "swap("
  let [.node "call" ck] := e.kids | none
  let [(_,l),(_,r)] := callArgs ck | none
  let prm := rowInputs ctx o (selectedOf ctx)
  let I := chapterInput ctx o prm
  let sp := stateParams ctx o prm I
  let _ : DecidableEq I.chapterSetting.Ty := inferInstanceAs (DecidableEq MT)
  return (typingRefusals p, (exchangedTy sp f pos l).isSome, (exchangedTy sp f pos r).isSome,
    fixesB (passedEquations prm sp ctx.source f ++ exchangeEquations prm sp ctx.source f))

#guard ["x","&x^"].all fun x => ["y","&y^"].all fun y => passed x y == some ([],true,true,true)
end Kernel.Review2416Descriptors
