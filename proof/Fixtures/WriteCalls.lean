import Whitefoot.CallProof.WriteCalls

/-! # Argument occurrences and declared effects [EFF-5] -/

namespace WriteCalls

open Kernel Kernel.CallProof

example (p : CodePath) :
    (byValueEffects [.byValue false (some p) [] "a", .byValue true (some p) [] "b"])[1]? =
      some { arg := 1, declared := none, access := ⟨true, p⟩ } := rfl

example {args : List CallArg} {i : Nat} {p : CodePath} {offsets : List CodePath} {value : String}
    (atArg : args[i]? = some (.byValue true (some p) offsets value)) :
    ∃ h, (byValueEffects args)[h]? = some { arg := i, declared := none, access := ⟨true, p⟩ } :=
  ⟨_, byValueWrite_at atArg⟩

example {c : MemberCtx} {p : SPos} {entry : Bool} {fn : String} {args : List (String × Tree)}
    {d : Tree} {i : Nat} {e : EffectEntry}
    (decl : c.src.fnDecl? fn = some d) (selected : (rowEntries d)[i]? = some e)
    (writes : e.writes = true) (below : e.below = true) :
    (c.calleeRow p entry fn args)[((rowEntries d).take i |>.flatMap
      (entryAccesses c p entry fn args)).length]? = some { use := .write, place := none } :=
  belowWrite_at decl selected writes below

example {c : MemberCtx} {p : SPos} {entry : Bool} {kids : List Tree}
    {fn : String} {g : SourceFn} {i fuel : Nat} {a : FootAccess SitePlace}
    (resolve : resolveCall c.prm c.src (.node "call" kids) = .function fn)
    (source : c.src.fn? fn = some g)
    (effect : (c.calleeRow p entry fn (namedArgs g kids))[i]? = some a) :
    (c.treeAccesses p (fuel+1) entry (.node "call" kids))[(ownCallEntries kids).length + i]? = some a :=
  callTree_at resolve source effect

end WriteCalls
