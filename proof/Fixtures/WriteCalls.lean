import Whitefoot.CallProof.WriteCalls

/-! # Argument occurrences and declared effects [EFF-5] -/

namespace WriteCalls

open Kernel Kernel.CallProof

example (p : CodePath) :
    (byValueEffects [.byValue false (some p) [] "a", .byValue true (some p) [] "b"])[1]? =
      some { arg := 1, declared := none, access := ⟨true, p⟩ } := rfl

example {args : List CallArg} {i : Nat} {p : CodePath} {offsets : List CodePath} {value : String}
    (atArg : args[i]? = some (.byValue true (some p) offsets value)) :
    ∃ h : Nat, (byValueEffects args)[h]? =
      some ({ arg := i, declared := none, access := ⟨true, p⟩ } : CallEffect) :=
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

-- The declaration number and operand position determine the view ordinal.
example {c : MemberCtx} {p : SPos} {kids : List Tree} {semi : Tok} {fn : String}
    {before after : List SPos} {d : LinkedDecl} {name : String} {r : RowRegion}
    {i j h : Nat} {arg : Tree} {q : Option ResolvedPlace} {label : Option String}
    {mode : PassMode} {ty : Ty}
    (positions : c.member.positions c.f = before ++ p :: after)
    (stmt : c.stmt? p = some (.node "expr_stmt" [.node "call" kids, .leaf semi]))
    (resolve : resolveCall c.prm c.src (.node "call" kids) = .external fn)
    (inst : c.linkedAt? (.node "call" kids) = some d)
    (decl : d.effects[i]? = some (true, name, r))
    (names : ((linkedArgs d (.node "call" kids)).map (·.1)).Nodup)
    (param : d.params[j]? = some (name, mode, ty))
    (actual : (callArgs kids)[j]? = some (label, arg))
    (operand : (c.referredPlaces p true arg)[h]? = some q) :
    ∃ u, c.view.accesses[linkedIndex c p before kids d i h]? = some u ∧
      u.place = (regionAccess c p .write (q.bind (c.selectedRegion r))).place ∧
      u.own = (regionAccess c p .write (q.bind (c.selectedRegion r))).own ∧
      u.defines = false ∧ u.use.writes = true :=
  linkedView_at positions stmt resolve inst decl names param actual operand

example {c : MemberCtx} {p : SPos} {fn : String} {d : Tree} {e : EffectEntry} {i : Nat}
    {kids : List Tree} {semi : Tok} {before after : List SPos} {g : SourceFn}
    {param : String} {arg : Tree} {label : Option String} {j h : Nat}
    {q : Option ResolvedPlace}
    (positions : c.member.positions c.f = before ++ p :: after)
    (stmt : c.stmt? p = some (.node "expr_stmt" [.node "call" kids, .leaf semi]))
    (resolve : resolveCall c.prm c.src (.node "call" kids) = .function fn)
    (source : c.src.fn? fn = some g) (decl : c.src.fnDecl? fn = some d)
    (selected : (rowEntries d)[i]? = some e) (writes : e.writes = true)
    (whole : e.below = false)
    (names : ((namedArgs g kids).map (·.1)).Nodup)
    (formal : g.params[j]? = some param) (actual : (callArgs kids)[j]? = some (label, arg))
    (name : label.getD param = e.param)
    (operand : (c.referredPlaces p true arg)[h]? = some q) :
    let a := callTarget c p fn (namedArgs g kids) e q
    ∃ u, c.view.accesses[functionIndex c p before kids fn g d i h]? = some u ∧
      u.place = a.place ∧ u.own = a.own ∧ u.defines = false ∧ u.use.writes = true :=
  functionView_at positions stmt resolve source decl selected writes whole names formal actual name operand

end WriteCalls

namespace WriteCalls
open Kernel Kernel.CallProof

example {c : MemberCtx} {p : SPos} {before after : List SPos} {stmt : Tree}
    {how : WriteManner} {q : Option ResolvedPlace}
    (positions : c.member.positions c.f = before ++ p :: after)
    (lookup : c.stmt? p = some stmt) (route : WriteSyntax c p stmt how q) :
    ∃ i u, c.view.accesses[(before.flatMap c.statementAccesses).length + i]? = some u ∧
      u.place = (regionAccess c p .write q).place ∧ u.own = (regionAccess c p .write q).own ∧
      u.defines = false ∧ u.use.writes = true :=
  route.in_view positions lookup

end WriteCalls
