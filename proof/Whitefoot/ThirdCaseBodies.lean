module

public import Whitefoot.ThirdCaseChecks
public import Whitefoot.CellTypes

/-! Chapter 7 and chapter 9 read the same calls and control flow. Node
numbers are local to a function. The supplied functions have signatures
only in these views. Their execution is given by the linked definitions. -/

@[expose] public section


namespace Kernel
namespace HeapCase

def built := binderName "built" [0]
def lower := hiddenName "lower" [1]
def upper := hiddenName "upper" [1]
def index := binderName "at" [1, 0]
def more := hiddenName "more" [1]
def sumName := binderName "sum" [3]
def status := hiddenName "ret0" [4]

def whole (x : String) : RPlace Ty := ⟨.binding x, []⟩
def inner (x : String) : RPlace Ty := ⟨.binding x, [.field 0]⟩
def lengthRead : ClauseRead Ty := { place := ⟨.binding built, [.field 0, .measure Layout.len]⟩ }
def useName (x : String) : Leaf Ty := .use (whole x) .bare

def mainBody (late : Bool) : Body Ty where
  locals := [(built, box, .own), (lower, Ty.u64, .own), (upper, Ty.u64, .own), (index, Ty.u64, .own),
    (more, Ty.bool, .own), (sumName, u8, .own), (status, exitStatusTy, .own)]
  results := [exitStatusTy]
  nodes := [
    { evs := [.call 2 [.own (.lit (.int 64 false 4))] [] [built] false], succ := [1] },
    { evs := [.init lower (.leaf (.lit (.int 64 false 0))), .init upper (.leaf (.lit (.int 64 false 4))),
        .init index (.leaf (useName lower)), .init more (.op Ty.bool [useName index, useName upper])], succ := [2] },
    { evs := [.branch (whole more)], reads := [lengthRead], counted := some index, succ := [3, 6] },
    { evs := [.call 3 [.ref (inner built), .own (.lit (.int 8 false 3))]
        [lengthRead.place, inner built] [] false], succ := [4] },
    { evs := [.assign (whole index) (.op Ty.u64 [useName index])], succ := [5] },
    { evs := [.assign (whole more) (.op Ty.bool [useName index, useName upper])], back := some 2 },
    { evs := [.scopeExit [[lower, upper, index, more]]], succ := [7] },
    { reads := [lengthRead], succ := [8] },
    { evs := [.call 1 [.own (.use (whole built) .move)] [] [sumName] false], succ := [9] },
    { evs := (if late then [.read ⟨.binding built, [.field 0, .index slots 0]⟩] else []) ++
        [.call 4 [.own (useName sumName)] [] [status] false], succ := [10] },
    { evs := [.scopeExit [[built, sumName]]], succ := [11] },
    { evs := [.ret [.leaf (.use (whole status) .move)] none] }]

def bytesRead := ["a", "b", "c", "d"]
def byteName (i : Nat) := binderName ((bytesRead ++ ["ab", "cd", "all"]).getD i "") [i]

def plus (i j k : Nat) : Node Ty :=
  { evs := [.init (byteName i) (.op u8 [useName (byteName j), useName (byteName k)])], succ := [i+1] }

def totalBody : Body Ty where
  params := [("run", box, .own)]
  locals := (List.range 7).map fun i => (byteName i, u8, .own)
  results := [u8]
  nodes := (List.range 4).map (fun i =>
      { evs := [.init (byteName i) (.leaf (.use ⟨.binding "run", [.field 0, .index slots (.at i)]⟩ .bare))],
        succ := [i+1] }) ++
    [plus 4 0 1, plus 5 2 3, plus 6 4 5,
     { evs := [.scopeExit [(List.range 6).map byteName, ["run"]]], succ := [8] },
     { evs := [.ret [.leaf (useName (byteName 6))] none] }]

/-- Chapter 7 cuts the append slot at the window, keeping the length
measure. The call records these same paths after substitution. -/
def bodies (late := false) : OwnProgram Ty := [
  mainBody late, totalBody,
  { params := [("capacity", Ty.u64, .own)], results := [box] },
  { params := [("window", slots, .ref), ("value", u8, .own)], results := [.unit],
    row := [⟨.writes, ⟨"window", [.measure Layout.len]⟩⟩, ⟨.writes, ⟨"window", []⟩⟩] },
  { params := [("code", u8, .own)], results := [exitStatusTy], host := some ⟨exitFn.name, false⟩ }]

/-- There is no pair of reference arguments to separate, and no held
reference across a write. No ownership query is granted a fact. -/
def answers : Nat → Nat → Query Ty → Bool := fun _ _ _ => false

def asView (b : Body Ty) (view : Nat → NodeView Ty) : BodyView Ty :=
  let n := b.nodes.length
  { nodes := (List.range n).map view, statements := List.range n, entry := 0,
    normalExit := n, returnSink := n+1, vertices := n+2,
    succ := fun i => match b.nodes[i]? with
      | some node => if node.evs.any (fun e => match e with | .ret .. => true | _ => false)
          then [n+1] else node.succ ++ node.back.toList
      | none => [],
    contributes := fun _ => [] }

def mainView : BodyView Ty :=
  asView (mainBody false) fun
    | 0 => .call { callee := "box_slots_new#0", args := [.byValue false none [] "4_u64"] } 1
    | 3 => .call {
        callee := "place_back#1",
        args := [.ref [⟨.binding built, [.field "inner"]⟩], .byValue false none [] "3_u8"] } 0
    | 8 => .call { callee := "total", args := [.byValue true (some ⟨.binding built, []⟩) [] built] } 1
    | 9 => .call { callee := exitFn.name, args := [.byValue false (some ⟨.binding sumName, []⟩) [] sumName] } 1
    | 11 => .ret [(.owned, exitStatusTy)]
    | _ => .other

def functions : Option (Prog Ty RelClause) := do
  let (_, contract, _) ← written thirdCaseSource "total"
  let instances ← apps.mapM fun a => do
    let app ← spec? a.id
    return { app.fn with name := a.id }
  let mainFn : Fn Ty RelClause :=
    { name := "main", body := some mainView,
      boundary := { params := [], results := [exitStatusTy], row := [], waits := false, supplied := false,
                    requires := [], ensures := [] } }
  let total : Fn Ty RelClause :=
    { name := "total", body := some (asView totalBody fun i => if i == 8 then .ret [(.owned, u8)] else .other),
      boundary := {
        params := [⟨"run", .owned, box⟩], results := [u8], row := [], waits := false, supplied := false,
        requires := contract.requires.map fun s => { requirement := true, stated := s, closed := ["run"] },
        ensures := [] } }
  return [mainFn, total] ++ instances ++ [exitFn]

def overlap : OverlapAt Ty :=
  { tc := cells, pr := fun _ => false, opened := [],
    resolve := fun p => match p.steps with
      | [] => some (.path ⟨p.root, []⟩)
      | [.part k] => some (.path ⟨p.root, [.part slots k]⟩)
      | [.measure "len"] => some (.path ⟨p.root, [.measure Layout.len]⟩)
      | [.measure "cap"] => some (.path ⟨p.root, [.measure Layout.cap]⟩)
      | [.field "inner"] => some (.path ⟨p.root, [.field 0]⟩)
      | [.field "inner", .part k] => some (.path ⟨p.root, [.field 0, .part slots k]⟩)
      | [.field "inner", .measure "len"] => some (.path ⟨p.root, [.field 0, .measure Layout.len]⟩)
      | [.field "inner", .measure "cap"] => some (.path ⟨p.root, [.field 0, .measure Layout.cap]⟩)
      | _ => none }

end HeapCase
open HeapCase
local instance : DecidableEq Ty := Ty.decEq

def ThirdCaseOwnership : Prop := accepted cells answers (bodies false) = true

def ThirdCaseCalls : Prop :=
  letI := L3.typeSys inv (fun _ _ _ => [])
  ∃ prog, functions = some prog ∧ Accepted prog (fun _ _ => overlap)

end Kernel
