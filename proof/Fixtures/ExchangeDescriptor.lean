import Fixtures.DescriptorPrograms

namespace Kernel.ExchangeDescriptor

open ReadProgram ReadProgram.Fixtures DescriptorPrograms DescriptorTests

-- A final segment index has the syntax of an ordinary subscript.
-- Compare the two walks used by the exchange operand proof.
private def compare (kind : String) (i : Nat) : Option (List Bool) := do
  let b := builtOf given (sample kind "&s^[i]")
  let o := outerOf b
  let f ← b.source.fns.find? fun f => f.name != "main"
  let (pos,e) ← (typedExprs f).find? fun x => (borrowedOutright x.2).isSome
  let [.node "atom" [.node "borrow_expr" [op,p]]] := e.kids | none
  let a := Tree.node "atom" [.node "borrow_expr" [op,p]]
  let prm := rowInputs b o (selectedOf b)
  let sp := stateParams b o prm (chapterInput b o prm)
  let rd := DescribeProof.RootTypes.scopeReads prm sp b.source f pos
  let s := store (if kind == "Segments" then segs else DescriptorTests.paged) i
  let save : Held → Row Unit := fun h => .write (binding "r") h (.finish (.goto ()))
  let test := fun (r : Row Unit) => match execRow {} r s [] with
    | .ok st _ _ => match st.get? (binding "r") with
      | some (.range ..) => [true,false,false]
      | some (.ref ..) => [false,true,false]
      | _ => []
    | .stuck why => [false,false,stuckOwner why == some .operations]
  return [(runBorrow? p).isNone,(entriesBorrow? rd.key p).isNone,(rd.measure p).isNone,
    (placeActs rd "op" 32 p).isSome,(descriptorBorrow? (prm.storage b.source) p).isSome] ++
    test (withAtom prm b.source ([],0) rd.names 32 a save) ++
    test (withPlace prm b.source ([],0) rd.names 31 p fun q => save q.borrowed)

-- The first five tests identify the old borrow branch and the descriptor.
-- Each triple records a range, a single reference or an operation stop.
#guard compare "Segments" 0 == some [true,true,true,true,true, true,false,false, false,false,false]
#guard compare "Segments" 3 == some [true,true,true,true,true, false,false,true, false,false,false]
#guard compare "Paged" 0 == some [true,true,true,true,false, false,true,false, false,true,false]

-- The call uses the same owner twice. The bounds stop precedes
-- the check that both exchange arguments are single references.
private def swapProbe (kind : String) (i : Nat) : Option (Bool × Bool × Bool × String) := do
  let program := bundle ("fn inspect(s: &" ++ kind ++ "<u64>, i: u64) -> result: unit writes(s) {\n" ++
    "  swap(first: &s^[i], second: &s^[i]);\n  return unit;\n}\n\n" ++
    "fn main() -> result: unit pure {\n  return unit;\n}\n")
  let b := builtOf given program
  let o := outerOf b
  let f ← b.source.fns.find? fun f => f.name != "main"
  let (pos,e) ← (typedExprs f).find? fun pair => (String.join (pair.2.tokens.map (·.text))).startsWith "swap("
  let prm := rowInputs b o (selectedOf b)
  let I := chapterInput b o prm
  let sp := stateParams b o prm I
  let rd := DescribeProof.RootTypes.scopeReads prm sp b.source f pos
  let s := store (if kind == "Segments" then segs else DescriptorTests.paged) i
  let acts := exprActs prm sp b.source rd I.chapterSetting.truth 32 "swap" e
  let formsRange := acts.any fun x => x.1.any fun a => match a with | .formRange .. => true | _ => false
  let row : Row Unit := withExpr prm b.source ([],0) rd.names 32 e fun _ => .finish (.goto ())
  return (acts.isSome, formsRange, (typingRefusals program).isEmpty, match execRow {} row s [] with
    | .ok .. => "finished"
    | .stuck why => why)

-- The booleans record whether the exchange has acts, whether one of
-- them forms a range, and the chapter six verdict.
-- These segment calls are rejected before any run of accepted code.
#guard swapProbe "Segments" 0 == some (false, false, false, "the exchange takes two references")
#guard swapProbe "Segments" 3 == some (false, false, false, "a run past the elements of the run it is taken of")
#guard swapProbe "Paged" 0 == some (true, false, true, "finished")

end Kernel.ExchangeDescriptor
