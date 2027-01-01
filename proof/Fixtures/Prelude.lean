import Whitefoot.Prelude.Boundary
import Whitefoot.Calls
import Whitefoot.Constants
import Whitefoot.OpMeaning
import Fixtures.States

/-! # PRE-1 through L13, L3, L6 and L7 -/

namespace PreludeProbe
open Kernel

private def u8 := Ty.int 8 false
private def slots := Ty.prelude "Slots" [u8] [.lit 2]

/-- Of the types, `footprint` reads the invariants they carry; the prelude's
types carry none. -/
local instance : TypeSys Ty where
  rangeReferent t := t matches .run ..
  intRange _ := none
  variants _ := none
  resultParts _ := none
  step _ _ := none
  invariantReads _ _ _ := []

#guard Prelude.functions.length == 47
#guard Prelude.functions.all fun f => f.block.isSome
#guard (Prelude.readFunctions ["fn f() -> result: unit pure; extra"]).isNone
#guard (Prelude.readFunctions ["fn f() -> result: unit pure;", "fn f() -> result: unit pure;"]).isNone
#guard (Prelude.constructor? "Open").any (·.owner == "DecisionState")
#guard (Prelude.constructor? "Some").any fun c =>
  c.owner == "Option" && c.variant.fields.map (·.name) == ["value"]
#guard (Prelude.constructor? "True").any (·.tag == 1)
#guard (Prelude.constructor? "False").any (·.tag == 0)

-- CONST-2 constructs the same variant as an expression. REL-1 tests
-- the value held, even where PRE-1 lists True before False.
private def boolConst (name : String) :=
  (evalCV (Inventory.of []) [] (.construct Ty.bool (some name) [] []) Ty.bool).toOption

#guard boolConst "True" == some (.bool true)
#guard boolConst "False" == some (.bool false)

private def flagIs (b : Bool) (name : String) :=
  let inv := Inventory.of []
  let frame := factFrame inv [] Layouts.machine [("flag", .bool b, Ty.bool)]
  evalRel (factSetting inv [] Layouts.machine) frame (.isV (.name "flag") false name)

#guard flagIs true "True" == some true && flagIs true "False" == some false
#guard flagIs false "True" == some false && flagIs false "False" == some true

#guard Prelude.preorder.contains ["box_segments_filled", "k"]
#guard !(Prelude.moduleNames.any (·.1 == "inner"))

-- The filled equality requires value equality at the instance [REL-3].
-- Length and segment size promises remain active for either element.
private def fillPosts (op : String) (cs : List CArg) (t : Ty) (count : Nat) : Bool :=
  (Prelude.specializationOf op [t] cs).any fun s =>
    s.contract.ensures.length == count && s.fn.boundary.ensures.length == count &&
      s.contract.ensures.any (fun e => match e.body with
        | .range c => c.name == "filled"
        | _ => false) == (t == u8)

#guard fillPosts "array_filled" [.lit 2] (.float 64) 1
#guard fillPosts "box_array_filled" [] (.float 64) 1
#guard fillPosts "box_segments_filled" [] (.float 64) 2
#guard fillPosts "array_filled" [.lit 2] u8 2
#guard fillPosts "box_array_filled" [] u8 2
#guard fillPosts "box_segments_filled" [] u8 3

#guard (Prelude.instanceOf "box_segments_filled" [u8]).any fun fn =>
  let b := fn.boundary
  b.supplied && !fn.host && fn.body.isNone &&
  b.params.map (·.mode) == [.rangeRef, .owned] &&
  b.results == [Ty.prelude "Box" [Ty.prelude "Segments" [u8]]] &&
  b.row == [{ cat := .reads, root := "lengths", steps := [] }] &&
  match b.ensures[2]?.map RelClause.stated with
  | some (.range c) =>
    c.name == "filled" && c.binders.map (·.var) == ["d", "k"] && c.concl.length == 1
  | _ => false
#guard (Prelude.instanceOf "slots_new" [u8]).isNone
#guard (Prelude.instanceOf "slots_new" [u8] [.lit 2]).any (·.boundary.results == [slots])
#guard (Prelude.instanceOf "array_filled" [Ty.prelude "Shared" [u8]] [.lit 2]).isNone
#guard (Prelude.direct "clear" [slots] []).any fun fn =>
  let b := fn.boundary
  b.row == [{ cat := .writes, root := "window", steps := [.part .filled] },
    { cat := .writes, root := "window", steps := [.measure "len"] }] &&
  match b.ensures[1]?.map RelClause.stated with
  | some (.rel (.cmp .eq (.measure (.deref (.name "window")) "cap")
      (.measure (.deref (.entry (.name "window"))) "cap"))) => true
  | _ => false
#guard (Prelude.direct "clear" [slots] [slots, u8]).isNone
#guard (Prelude.direct "free_empty" [Ty.prelude "Box" [Ty.prelude "Slots" [u8]]] []).isSome
#guard (Prelude.direct "clear" [u8] []).isNone
#guard (Prelude.instanceOf "swap" [slots]).isSome
#guard (Prelude.direct "swap" [slots, slots] []).isSome
#guard (Prelude.direct "swap" [slots, u8] []).isNone
#guard (Prelude.instanceOf "key_set_read_key" []).any fun f =>
  let args := [CallArg.ref [⟨.binding "ks", []⟩], .byValue false none [] "i", .ref [⟨.binding "dst", []⟩]]
  let b := f.boundary
  (b.substRow args).map (·.access.path.root) == [.binding "ks", .binding "dst"] &&
  (footprint b args).map (·.access.path.root) == [.binding "ks"] &&
  match b.requires.map RelClause.stated with
  | [.rel (.cmp .lt (.name "index") (.measure (.deref (.name "keys")) "len"))] => true
  | _ => false

-- FN-2 substitutes the capacity into both sides of the boundary. The
-- caller may have a completely unrelated constant named n.
#guard (Prelude.instanceOf "slots_into_array" [u8] [.lit 2]).any fun f =>
  match f.boundary.requires.map RelClause.stated, f.boundary.ensures.map RelClause.stated with
  | [.rel (.cmp .eq (.measure (.name "values") "len") (.lit 64 false 2))],
    [.rel (.cmp .eq (.measure (.name "result") "len") (.lit 64 false 2))] => true
  | _, _ => false

-- OP-14 reads the box content. The box itself has no length.
#guard (Prelude.direct "free_empty" [Ty.prelude "Box" [Ty.prelude "Slots" [u8]]] []).any fun f =>
  match f.boundary.requires.map RelClause.stated with
  | [.rel (.cmp .eq (.measure (.field (.name "window") "inner") "len") (.lit 64 false 0))] => true
  | _ => false

-- The read of len through the parameter and a write to that measure
-- must use the same path vocabulary for EFF-5.
#guard (Prelude.instanceOf "key_set_read_key" []).any fun f =>
  let args := [CallArg.ref [⟨.binding "ks", []⟩], .byValue false none [] "i", .ref [⟨.binding "dst", []⟩]]
  (footprint f.boundary args).map (·.access.path.steps) == [[.measure "len"]]

#guard (Prelude.instanceOf "clear" [slots, u8]).isSome
#guard (Prelude.instanceOf "clear" [slots, Ty.u64]).isNone
#guard (Prelude.instanceOf "free_empty" [u8]).isNone

-- The grammar initially gives a field spelling. Resolution above is
-- what distinguishes the measure from an ordinary field.
#guard ((Prelude.function? "clear").bind Prelude.Function.block).any fun b =>
  match b.ensures[1]?.map Ensures.body with
  | some (.rel (.cmp .eq (.field (.deref (.name "window")) "cap")
      (.field (.deref (.entry (.name "window"))) "cap"))) => true
  | _ => false

#guard ((Prelude.function? "key_set_read_key").bind Prelude.Function.block).any fun b =>
  match b.requires with
  | [.rel (.cmp .lt (.name "index") (.field (.deref (.name "keys")) "len"))] => true
  | _ => false

#guard (Prelude.specializationOf "place_back" [slots, u8]).bind Prelude.Specialization.writes ==
  some [("window", { path := [], selection := .measure "len" }),
        ("window", { path := [], selection := .window "next" })]

-- REL-6 gives the same requirement at a call and at a binding with
-- renamed parameters. The fixture's values has length three.
private def requiresFull (cap : Nat) : Option Bool := do
  let app ← Prelude.specializationOf "slots_into_array" [Ty.u64] [.lit cap]
  let [.holds .requirement 0 (.rel r) none] := owedAtCall app.contract [.name "values"] | none
  let formal : Contract := { params := ["items"], result := "out", requires := [], ensures := [] }
  let ([.holds .requirement 0 (.rel (.cmp .eq (.measure (.name "items") "len") (.lit 64 false n))) none], []) :=
    bindingOwed formal app.contract | none
  guard (n == Int.ofNat cap)
  guard (owedAtExit app.contract ⟨none⟩ app.fn.boundary.supplied (fun _ => none)).isEmpty
  evalRel RelProbe.setting RelProbe.fr r

#guard requiresFull 3 == some true
#guard requiresFull 2 == some false

-- Feed L8 the instantiated declaration. Both the length and the
-- quantified postcondition must survive the call. Each can fail alone.
private def arrayType : MT → Option RelProbe.T
  | .owned (.int 64 false) => some RelProbe.u64
  | .owned (.named (.prelude "Array") [.int 64 false] [.lit 2] []) => some (.arr RelProbe.u64)
  | _ => none

private def fillFacts (contents : List Int) : Option (List Bool) := do
  let app ← Prelude.specializationOf "array_filled" [Ty.u64] [.op "+" (.lit 1) (.lit 1)]
  let decl ← app.declared StateProbe.stSetting arrayType
  let info : CallInfo StateProbe.stSetting :=
    { callee := app.fn.name, contract := decl.contract, values := [("value", "seed")],
      result := "filledArray", resultTy := decl.resultTy, ctx := decl.ctx, site := "fill" }
  let before := ({} : StateProbe.St).addValue "seed" .own RelProbe.u64
  guard (info.formedIn before && info.ctx.supplied)
  let after := callContinuation StateProbe.stSetting before info
  let frame := { RelProbe.fr with roots := [
    RelProbe.entryOf "seed" RelProbe.u64 (.owned (RelProbe.u 7)),
    RelProbe.entryOf "filledArray" (.arr RelProbe.u64) (.owned (RelProbe.arrV contents))] }
  return (after.facts.filter (·.source == .call)).map fun f =>
    decideStated RelProbe.setting frame f.stated

#guard fillFacts [7, 7] == some [true, true]
#guard fillFacts [7] == some [false, true]
#guard fillFacts [7, 8] == some [true, false]

-- A close gives what the state's type carries, where the result holds Some
-- and nowhere else, and another supplied function's result gives nothing. `insn`
-- stands for the option of a `Pair`, whose invariant is `lo <= hi`.
private def closedVariants : RelProbe.T → Option (List String)
  | .insn => some ["None", "Some"]
  | t => RelProbe.tVariants t

private def closedField : RelProbe.T → String → String → Option (Nat × RelProbe.T)
  | .insn, "Some", "value" => some (0, .pair)
  | _, _, _ => none

private def closing : StateSetting :=
  { StateProbe.stSetting with
    toRelSetting := { RelProbe.setting with
      variants := closedVariants
      payloadField := closedField }
    carriedClause := fun _ => ("it", .rel (.cmp .le (.field (.name "it") "lo") (.field (.name "it") "hi"))) }

private def closedType : MT → Option RelProbe.T
  | .owned t => if t == Ty.option Ty.u64 then some .insn else some RelProbe.u64
  | _ => none

/-- For each fact the close adds, its route and whether it holds of a result. -/
private def closeFacts (returned : Owned) : Option (List (Option (String × String) × Bool)) := do
  let app ← Prelude.specializationOf "shared_close" [Ty.u64]
  let decl ← app.declared closing closedType
  let info : CallInfo closing :=
    { callee := app.fn.name, contract := decl.contract, values := [("shared", "handle")],
      result := "closed", resultTy := decl.resultTy, ctx := decl.ctx, site := "close" }
  let before := ({} : State closing).addValue "handle" .own RelProbe.u64
  guard (info.formedIn before && info.ctx.supplied && info.carriedPosts.isEmpty)
  let after := callContinuation closing before info
  let frame : RelFrame closing.toRelSetting :=
    { now := RelProbe.atPoint, entry := RelProbe.atEntry, history := ([] : List Root),
      roots := [{ name := "closed", root := RelProbe.rootOf "closed", ty := RelProbe.T.insn, held := .owned returned }] }
  return (after.facts.filter (·.source == .call)).map fun f =>
    (f.route, decideStated closing.toRelSetting frame f.stated)

private def someOf (v : Owned) : Owned := .agg false 1 (Parts.ofList [some v])

#guard closeFacts (someOf (RelProbe.pairV 1 2 0)) == some [(some ("closed", "Some"), true)]
#guard closeFacts (someOf (RelProbe.pairV 2 1 0)) == some [(some ("closed", "Some"), false)]
#guard ((Prelude.specializationOf "array_filled" [Ty.u64] [.lit 2]).bind
  (·.declared closing closedType)).any (·.contract.ensures.all (·.route.isNone))

end PreludeProbe
