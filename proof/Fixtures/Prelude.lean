import Whitefoot.Prelude.Boundary
import Whitefoot.Calls
import Whitefoot.Constants
import Whitefoot.OpMeaning

/-! # PRE-1 through L13, L3, L6 and L7 -/

namespace PreludeProbe
open Kernel

private def u8 := Ty.int 8 false
private def slots := Ty.prelude "Slots" [u8] [.lit 2]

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
  let frame := factFrame inv [] .canonical Layouts.machine [("flag", .bool b, Ty.bool)]
  evalRel (factSetting inv [] .canonical Layouts.machine) frame (.isV (.name "flag") false name)

#guard flagIs true "True" == some true && flagIs true "False" == some false
#guard flagIs false "True" == some false && flagIs false "False" == some true

#guard Prelude.preorder.contains ["box_segments_filled", "k"]
#guard !(Prelude.moduleNames.any (·.1 == "inner"))

#guard (Prelude.instanceOf "box_segments_filled" [u8]).any fun fn =>
  let b := fn.boundary
  b.supplied && !fn.host && fn.body.isNone &&
  b.params.map (·.mode) == [.rangeRef, .owned] &&
  b.results == [Ty.prelude "Box" [Ty.prelude "Segments" [u8]]] &&
  b.row == [⟨.reads, "lengths", []⟩] &&
  match b.ensures[2]?.map RelClause.stated with
  | some (.range c) =>
    c.name == "filled" && c.binders.map (·.var) == ["d", "k"] && c.concl.length == 1
  | _ => false
#guard (Prelude.instanceOf "slots_new" [u8]).isNone
#guard (Prelude.instanceOf "slots_new" [u8] [.lit 2]).any (·.boundary.results == [slots])
#guard (Prelude.instanceOf "array_filled" [Ty.prelude "Shared" [u8]] [.lit 2]).isNone
#guard (Prelude.direct "clear" [slots] []).any fun fn =>
  let b := fn.boundary
  b.row == [⟨.writes, "window", [.part .filled]⟩, ⟨.writes, "window", [.measure "len"]⟩] &&
  match b.ensures[1]?.map RelClause.stated with
  | some (.rel (.cmp .eq (.field (.deref (.name "window")) "cap")
      (.field (.deref (.entry (.name "window"))) "cap"))) => true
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
  | [.rel (.cmp .lt (.name "index") (.field (.deref (.name "keys")) "len"))] => true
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

end PreludeProbe
