import Whitefoot.DescribeProof.EntryArguments
import Whitefoot.DescribeProof.SuppliedOccurrence
import Fixtures.CallEntry
import Fixtures.CalleeNames
import Fixtures.SuppliedCallConditions
import Fixtures.BoundAppend
import Fixtures.AppendReading
import Whitefoot.SuppliedRows

/-! # A supplied declaration has a row even when it has no nodes. -/

namespace ComparedCalls.BoundAppend

open Kernel Probe.Calls

private def projection : List RowEntry :=
  [⟨.writes, ⟨"destination", []⟩⟩, ⟨.writes, ⟨"destination", [.measure Layout.len]⟩⟩,
   ⟨.writes, ⟨"source", []⟩⟩, ⟨.writes, ⟨"source", [.measure Layout.len]⟩⟩]

private def declarationRows (xs : List RowEntry) : Bool :=
  let b : Body FTy := { params := appendBoundary.bodyParams, results := appendBoundary.results, row := xs }
  let fs : Prog FTy Clause := [{ name := "append", boundary := appendBoundary, body := none }]
  let vm : ViewMap := ⟨fun _ => "append", fun _ i => i⟩
  suppliedRowsAgree [b] fs call.states vm (fun _ => call.states "main" 0)

#guard declarationRows projection
-- Dropping destination.free still leaves destination among the written parameters.
#guard !declarationRows projection.tail

#guard !declarationRows (⟨.reads, ⟨"destination", []⟩⟩ :: projection.tail)

-- Missing callee bodies produce no substituted row, even on an update.
#guard !eventRowPresent ([] : OwnProgram FTy) (.call 0 [] [] [] false)
#guard !eventRowPresent ([] : OwnProgram FTy) (.update (wholeOf "v") 0 [] [])
#guard eventRowPresent ([{}] : OwnProgram FTy) (.update (wholeOf "v") 0 [] [])

-- OP-12 puts the copied target first. EFF-5 substitutes the second
-- parameter's write with the first explicit argument, never the target.
private def updateWrites (present : Bool) (target : String) (writes : List String) : Bool :=
  let sig := bnd [valP "old", refP "out"] [ent .writes "out" []] false [] [.u64]
  let site : CallSite := { callee := "change", args := [
    .byValue false (some (loc "x")) [] "x", .ref [loc "w"]] }
  let view : BodyView FTy :=
    { nodes := [.call site 1], statements := [0], entry := 0, normalExit := 1, returnSink := 2,
      vertices := 3, succ := fun _ => [], contributes := fun _ => [] }
  let fs : Prog FTy Clause := [
    { name := "main", boundary := bnd [] [], body := some view },
    { name := "change", boundary := { sig with supplied := true }, body := none }]
  let ev : Ev FTy := .update (wholeOf target) 1 [.ref (wholeOf "w")] (writes.map wholeOf)
  let caller : Body FTy :=
    { nodes := [{ evs := [ev] }]
      locals := [("x", .u64, .own), ("y", .u64, .own), ("w", .record, .own)] }
  let callee : Body FTy :=
    { params := sig.bodyParams, results := sig.results
      row := [⟨.writes, ⟨"out", []⟩⟩] }
  let bs := if present then [caller, callee] else [caller]
  let vm : ViewMap := ⟨fun i => if i == 0 then "main" else "change", fun _ j => j⟩
  let tc := (call.states "main" 0).tc
  let st : AState FTy := { live := ["x", "y", "w"] }
  suppliedEvent tc bs fs call.states vm 0 (fun _ _ => false) 0 st

#guard updateWrites true "x" ["w"]
#guard !updateWrites true "y" ["w"]
#guard !updateWrites true "x" []
#guard !updateWrites true "x" ["w", "x"]
#guard !updateWrites false "x" ["w"]

/-- Both arguments deliberately name the same place. Only the first
parameter may justify a write by the first parameter of the actual.
Test the ownership projection independently of the alias check. -/
private def projectedWrite (param : String) (steps : List RowStep) (update : Bool) : Bool :=
  let binding : RPlace FTy := wholeOf "w"
  let args := [Arg.ref binding, Arg.ref binding]
  let event := if update then Ev.update (wholeOf "x") 2 args [binding]
    else Ev.call 2 args [binding] [] false
  let caller : Body FTy := { nodes := [{ evs := [event], formalRow := some 1 }] }
  let params := fun a b => (bnd ((if update then [valP "old"] else []) ++ [refP a, refP b]) []).bodyParams
  let formal : Body FTy := { params := params "left" "right", row := [⟨.writes, ⟨param, []⟩⟩] }
  let actual : Body FTy := { params := params "p" "q", row := [⟨.writes, ⟨"p", steps⟩⟩] }
  writesFromRows [caller, formal, actual]

#guard projectedWrite "left" [.field 0] false
#guard projectedWrite "left" [.field 0] true
#guard !projectedWrite "right" [] false
#guard !projectedWrite "right" [] true

end ComparedCalls.BoundAppend

namespace SuppliedRowsFixture

open Kernel Kernel.Prelude Fixture CallForms CallFormsTesting SuppliedCallStates

private def byte : Ty := .int 8 false
private def slots2 := Ty.prelude "Slots" [byte] [.lit 2]

local instance : DecidableEq Ty := Ty.decEq

local instance : TypeSys Ty := L3.typeSys (Inventory.of []) (fun _ _ _ => [])

open SuppliedCallConditions StateProof.SuppliedComparison
open ComparedCalls (frame argumentsApart_of)
open ComparedCalls.BoundAppend (layoutCheck layout_sound evidence transferred)

private def formalOf (b : Boundary Ty RelClause) : Boundary Ty RelClause :=
  let len := fun x => Term.measure (.deref (.name x)) "len"
  let old := fun x => Term.measure (.deref (.entry (.name x))) "len"
  { b with
    params := [⟨"to", .ref, slots2⟩, ⟨"from", .ref, slots1⟩]
    row := [⟨.writes, "to", [], false⟩, ⟨.writes, "from", [], false⟩]
    requires := [{ requirement := true, stated := .rel (.cmp .le (len "from")
      (.sub (.measure (.deref (.name "to")) "cap") (len "to"))) }]
    ensures := [{ requirement := false, stated := .rel (.cmp .eq (len "to") (.add (old "to") (old "from"))) }] }

/-- Check the observed components before applying the general transfer.
The only pairwise layout tests here concern a single argument. -/
private def certified (p : SuppliedCallStates.Prog) (input : Machine Nat) (site : CallSite)
    (actual formal : Boundary Ty RelClause) (args : List (String × Held)) (sig : EntrySig p.setting)
    (s : Store) (roots : List (RootEntry p.setting.toRelSetting)) :
    Option (PLift (CallViewsAgree sig.fn sig MT.owned actual ∧
      comparedApart p.setting sig s roots = true)) :=
  let r := callerAt p
  if hd : windowDeclaration p sig actual then
    if hj : judged r input site formal args then
      if ha : agrees actual formal site.args then
        if hi : (comparisonParts p.setting sig s roots).any
            (fun parts => parts.all fun a => parts.all (layoutCheck a)) then
          if he : (comparisonParts p.setting sig s roots).any (evidence r input actual formal site) then
            some ⟨(windowDeclaration_sound hd).1,
              transferred (argumentsApart_of (r := r) (m := input) (s := site) (b := formal) (args := args) hj)
                ha (layout_sound hi) he⟩
          else none
        else none
      else none
    else none
  else none

private def callerBody (site : CallSite) : BodyView Ty :=
  { nodes := [.call site 1], statements := [0], entry := 0, normalExit := 1, returnSink := 2,
    vertices := 3, succ := fun _ => [], contributes := fun _ => [] }

private def staticCall (p : SuppliedCallStates.Prog) (prm : RowParams) (pt : SourcePt)
    (offset : Nat) (path : List String) (starts : Bool) (operands : List Held)
    (args : List (String × Held)) (after : Store) (act : ActId) (site : CallSite) (formal : Boundary Ty RelClause)
    (callee : Body Ty) (event : Ev Ty) (locals : List (String × Ty × BindMode))
    (target : CallTarget) (entry : SourcePt) (sig : EntrySig p.setting)
    (actual : Boundary Ty RelClause) (projection : Body Ty) (wrongHandle : Option ObjId := none) : Bool :=
  let results : List Ty := [.named (.host "std::process::ExitStatus") [] [] []]
  let direct := site.callee == target.name
  let prm := { prm with formal := fun caller pos =>
    if !direct && caller == "main" && pos == offset then some { name := "@+m+a+i+n... formal 0" } else none }
  let formalName := (prm.formal pt.fn offset).map (·.name)
  let caller : Body Ty :=
    { locals, results, nodes := [{ evs := [event], formalRow := if direct then none else some 1 }] }
  let names : ViewMap := ⟨fun i => if i == 0 then "main" else if i == 1 then site.callee else target.name,
    fun _ j => j⟩
  let main := { formal with params := [], results, waits := site.starts, row := [], requires := [], ensures := [], supplied := false }
  let front : Kernel.Prog Ty RelClause := [
    { name := "main", boundary := main, body := some (callerBody site) },
    { name := site.callee, boundary := formal, body := none }]
  let fs := if direct then front else front ++ [{ name := target.name, boundary := actual, body := none }]
  let bs := if direct then [caller, callee] else [caller, callee, projection]
  let states := (callerAt p).states
  let selectAt := fun candidate (program : Kernel.Prog Ty RelClause) params d values =>
    suppliedAt (σ := p.setting) p.input.cells bs program states names (fun _ => viewFor p)
      0 0 (fun _ _ => false) { live := locals.map Prod.fst } candidate params pt offset
      (fun x => if x == target.name then d else none) entry starts values args after act
  let select := fun program params d => selectAt site program params d operands
  let boundary := fun program => suppliedSelection (σ := p.setting) program site formalName
    (prm.target pt.fn offset) (fun x => if x == target.name then some sig else none) entry
  -- A declaration under the written spelling is not the formal of this
  -- instance, even if it has the same boundary and the same implementation.
  let spelling := String.intercalate "::" path
  let other := { site with callee := spelling }
  let extra : Kernel.Prog Ty RelClause := { name := spelling, boundary := formal, body := none } :: fs
  select fs prm (some sig) && boundary fs &&
    (direct || !suppliedSelection (σ := p.setting) extra other formalName
      (prm.target pt.fn offset) (fun x => if x == target.name then some sig else none) entry) &&
    !suppliedSelection (σ := p.setting) fs (site.withTarget "main") formalName
      (prm.target pt.fn offset) (fun x => if x == target.name then some sig else none) entry &&
    (wrongHandle.all fun bad => !selectAt site fs prm (some sig) [.owned (.handle bad)]) &&
    !installedArgs target operands args {} act &&
    !boundary (fs.filter (·.name != target.name)) &&
    !boundary (fs.filter (·.name != site.callee)) &&
    !selectAt { site with args := [] } fs prm (some sig) operands &&
    !selectAt site fs prm (some sig) [] &&
    (direct || !select fs { prm with formal := fun caller pos => prm.formal caller (pos + 1) } (some sig)) &&
    !select fs { prm with target := fun _ _ => none } (some sig) &&
    !select fs prm none &&
    !select (fs.filter (·.name != target.name)) prm (some sig) &&
    !select (fs.filter (·.name != site.callee)) prm (some sig)

private def appendBody (b : Boundary Ty RelClause) : Body Ty :=
  { params := b.bodyParams, results := b.results
    row := [⟨.writes, ⟨"destination", []⟩⟩, ⟨.writes, ⟨"destination", [.measure Layout.len]⟩⟩,
      ⟨.writes, ⟨"source", []⟩⟩, ⟨.writes, ⟨"source", [.measure Layout.len]⟩⟩] }

/-- The token lookup, arguments, caller store and entered roots all come
from the transition that pushes append. The fixture supplies the binding. -/
private def inspect (direct member : Bool) : Option Bool := do
  let p := CallEntry.program direct member
  let l ← p.linked
  let main ← l.src.fn? "main"
  let name := if direct then "append" else if member then "ops" else "join"
  let tok ← (Tree.tokensList main.body).find? (·.text == name)
  let target ← l.prm.target main.name tok.start
  let .supplied entry := target.kind | none
  guard (target.name == "append#4" && (CalleeNames.layoutOf l).entry target.name == some entry)
  let actual := (← p.spec? target.name).fn.boundary
  let sig := (← p.declared l.src target.name).sig target.name
  let (m, g, args, dests, resume, evaluated) ← (FirstCaseCorners.picked l.code p.env 200 (Machine.start l.code)).findSome? fun m => do
    let g ← (readyOf m).lookup []
    let st ← m.strand? []
    let .ok evaluated _ (.call (.enter 4) args dests resume) :=
      execRow st.reach (Code.rowAt l.code g.point g.act) m.store [] | none
    some (m, g, args, dests, resume, evaluated)
  let next ← stepBy l.code p.env m []
  let st ← next.strand? []
  let [f, waiting] := st.frames | none
  guard (pointOf f.point == entry && f.point == .enter 4 && waiting.act == g.act && waiting.point == resume &&
    f.dests == dests && f.act != g.act && g.act == frame.act && (pointOf g.point).pos == [4])
  let x := binderName "a" [0]
  let y := binderName "b" [1]
  let d := hiddenName "result" [4]
  let a := Place.binding g.act x
  let b := Place.binding g.act y
  let .ok ordinary := passArgs target.params [.ref a, .ref b] | none
  guard (args == boundArgs target.referenceParams ordinary && dests == [Place.binding g.act d] &&
    args.all fun (n,h) => next.store.root? (.binding f.act n) == some h)
  let arrival := arrivalRead p.setting ValidityDigest.ofTrace referentBinding none [] (frameOf f) (machineOf next)
  let roots := (entryFrame p.setting sig arrival).roots
  guard (roots.map (fun e => (e.name, e.held)) == ordinary)
  let formal := if direct then actual else formalOf actual
  let body := if direct then appendBody actual else
    { params := formal.bodyParams, results := formal.results,
      row := [⟨.writes, ⟨"to", []⟩⟩, ⟨.writes, ⟨"from", []⟩⟩] }
  let site : CallSite := { callee := if direct then target.name else "@+m+a+i+n... formal 0", args := [
    .ref [⟨.binding x, []⟩], .ref [⟨.binding y, []⟩]] }
  let site := site.withTarget target.name
  let whole : List (RPlace Ty) := [wholeOf x, wholeOf y]
  let expanded := whole ++ [⟨.binding x, [.measure Layout.len]⟩, ⟨.binding y, [.measure Layout.len]⟩]
  let path := if member then [name, "join"] else [name]
  let check := fun ws => staticCall p l.prm (pointOf g.point) tok.start path false
    [.ref a, .ref b] args next.store f.act site formal body
    (.call (if direct then 1 else 2) [.ref (wholeOf x), .ref (wholeOf y)] ws [d] false)
    [(x, slots2, .own), (y, slots1, .own), (d, .unit, .own)] target entry sig actual (appendBody actual)
  guard (check (if direct then expanded else whole) && !check (if direct then whole else expanded) &&
    !check [wholeOf x])
  let wrong := { actual with row := ⟨.writes, "destination", [.part .filled], false⟩ :: actual.row.tail }
  let o := viewFor p
  guard (o.sameRow wrong.row (appendBody actual).row && !windowDeclaration p sig wrong &&
    !windowDeclaration p sig { actual with requires := [] })
  let ps ← comparisonParts p.setting sig arrival.entry roots
  guard (ps.any (·.contractRead) && [a.below (Layout.slotPath 1), a.below [Layout.len],
    b.below (Layout.slotPath 0), b.below [Layout.len]].all fun q => ps.any fun z => z.writes && z.place == q)
  let input : Machine Nat := { store := m.store }
  let aliased := { site with args := [.ref [⟨.binding x, []⟩], .ref [⟨.binding x, []⟩]] }
  guard (!judged (callerAt p) input aliased formal args)
  guard (certified p input site actual formal args sig arrival.entry roots).isSome
  return (checkedEntry p input site actual formal direct args sig evaluated arrival).isSome

#guard inspect false false == some true
#guard inspect false true == some true
#guard inspect true false == some true

/-- An empty comparison cannot distinguish two handles. Check the value
against the starter's binding and the child created by that step. -/
private def started : Option Bool := do
  let p ← forms.find? (·.what == "a started close")
  let l ← p.linked
  let main ← l.src.fn? "main"
  let tok ← (Tree.tokensList main.body).find? (·.text == "shared_close")
  let target ← l.prm.target main.name tok.start
  let (m, g, args) ← (FirstCaseCorners.picked l.code p.env 200 (Machine.start l.code)).findSome? fun m => do
    let g ← (readyOf m).lookup []
    let st ← m.strand? []
    let .ok _ _ (.start (.enter 1) args ..) :=
      execRow st.reach (Code.rowAt l.code g.point g.act) m.store [] | none
    some (m, g, args)
  let next ← stepBy l.code p.env m []
  let (sid, child) ← (readyOf next).find? fun (s, f) => !s.isEmpty && f.point == .enter 1
  let h := binderName "h" [0]
  let r := binderName "r" [1]
  let some (.owned (.handle obj)) := m.store.get? (.binding g.act h) | none
  let event : Ev Ty := .start 1 [.use (wholeOf h) .move] (some r)
  let a := arrivalRead p.setting ValidityDigest.ofTrace referentBinding none sid (frameOf child) (machineOf next)
  let check := fun (selected : Option CallTarget) (decl : Option (DeclaredFn p.setting)) (value : ObjId) => Id.run do
    let some t := selected | return false
    let .supplied entry := t.kind | return false
    let some d := decl | return false
    let some app := p.spec? t.name | return false
    let b := app.fn.boundary
    let site : CallSite := { callee := t.name, starts := true, args := [.byValue true (some ⟨.binding h, []⟩) [] h] }
    let body : Body Ty := { params := b.bodyParams, results := b.results }
    let sig := d.sig t.name
    let roots := (entryFrame p.setting sig a).roots
    let .ok passed := passArgs t.params [.owned (.handle value)] | return false
    return staticCall p l.prm (pointOf g.point) tok.start ["shared_close"] true
      [.owned (.handle value)] args next.store child.act site b body event
      [(h, shared byte, .own), (r, optional byte, .own)] t entry sig b body (some (obj.1, obj.2 + 1)) &&
      t.name == "shared_close#1" && entry == pointOf child.point &&
      (CalleeNames.layoutOf l).entry t.name == some entry && args == passed &&
      (roots.map fun e => (e.name, e.held)) == passed &&
      sig.params.all (fun q => !q.2.2) && comparedApart p.setting sig a.entry roots &&
      (event.calledRow [body, body]).isNone
  let decl := p.declared l.src target.name
  return check (some target) decl obj && !check none decl obj && !check (some target) none obj &&
    !check (some target) decl (obj.1, obj.2 + 1)

#guard started == some true

#print axioms Kernel.entryArgumentsApartWith
#print axioms Kernel.DescribeProof.EntryArguments.Incoming.apart
#print axioms Kernel.DescribeProof.EntryArguments.Incoming.started
#print axioms Kernel.DescribeProof.EntryArguments.Incoming.writes
#print axioms Kernel.DescribeProof.EntryArguments.Incoming.installed
#print axioms Kernel.DescribeProof.EntryArguments.read_installed

end SuppliedRowsFixture
