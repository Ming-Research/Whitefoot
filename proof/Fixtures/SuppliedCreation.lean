import Whitefoot.CreationTypes
import Whitefoot.OwnProofs.SuppliedCreation
import Whitefoot.TypeProof.Storage
import Whitefoot.OwnProofs.MemberMachines
import Whitefoot.OwnProofs.MemberFacts
import Whitefoot.OwnProofs.MemberRelation

/-!
# A linked cell from the call through the release of its word

Use the prelude's selected declaration and supplied row. Both the row
judgment and the taken step are witnessed, before extending the prefix
through the caller's cleanup.
-/

namespace CellCreation
open Kernel Kernel.Prelude Kernel.SuppliedCreation

local instance : DecidableEq Ty := Ty.decEq

private abbrev Pt := CallPoint Nat
private abbrev M := Machine Pt
private def env : Env := {}
private def cells := { L3.actualCells (Inventory.of []) L3.segmentsLengths with
  entryOrder := env.inputs.maps.releases }
private def cell := Ty.prelude "DecisionCell" []

private def app : Application := { id := "decision_cell_new#0", name := "decision_cell_new", types := [] }

private def source (ds : List (Definition Pt)) (i : Nat) (a : ActId) : Row Pt :=
  match ds, i with
  | [d], 0 => d.invoke [] (Place.binding a "cell") (.source 1)
  | _, 1 => .finish (.scopeExit ["cell"] [(Place.binding a "cell", releaseWalk cells cell)] (.source 2))
  | _, _ => .finish (.ret [.unit])

private def points : NodeMap Pt Ty where
  node | .source i => some (0, i) | _ => none
  supplied
    | .enter 0 => some ⟨1, 0, true, some ("decision_cell_new", content)⟩
    | .resume 0 => some ⟨1, 0, false, none⟩
    | _ => none

/-- The equality supplied by the linker includes the selected contract.
Use the original name for the operation and the instance name for the table. -/
example {c : LinkedCode Nat} {i id : Nat} {sel : Specialization}
    {instanceName : String} {param : BoundaryParam Ty} {kind : ObjKind}
    {mapping : NodeMap Pt Ty}
    (params : sel.fn.boundary.params = [param])
    (name : sel.fn.name = kind.creatorName)
    (op : objectOp sel.fn.name (releaseWalk cells param.type) =
      some (.create kind (releaseWalk cells param.type)))
    (table : c.definitions[i]? = some { objectDefinition cells { sel.fn with name := instanceName }
      param (.create kind (releaseWalk cells param.type)) (.enter i) (.resume i)
      with selected := some sel })
    (absent : mapping.node (.enter i) = none)
    (mark : mapping.supplied (.enter i) = some ⟨id, i, true, some (sel.fn.name, param.type)⟩) :
    ObjectEntry c cells mapping (.enter i) :=
  ⟨i, id, sel, instanceName, param, kind, rfl, absent, params, name, op, table, mark⟩

/-- Lift the two controls obtained from this creation, without a
successful machine step or a source node at either point. -/
example {c : LinkedCode Nat} {mapping : NodeMap Pt Ty} {p next : Pt}
    {reach : StrandReach} {act : ActId} {store out : Store} {events : List RowEvent}
    {kind : ObjKind} {walk : Owned → List ObjId} {value : Owned} {dest : Place}
    (link : ObjectEntry c cells mapping p)
    (ran : execRow reach (Code.rowAt c p act) store [] =
      .ok out events (.create kind walk value dest next)) :
    CreationFlow (InOrder.Program.mk c) (InOrder.Point.own p) (InOrder.Point.own next) kind walk :=
  InOrder.creation_flow (link.flow ran)

local instance : PointReading Pt := .own _

private def reading (c : LinkedCode Nat) : Realized (LinkedCode Nat) Pt Ty :=
  ⟨c, env, cells, fun _ _ _ => false, [], points, fun _ _ _ => 0⟩

/-- This part of the simulation uses the linked row and the ownership
mark, independently of the existence of a source statement. -/
private theorem cellTurn {c : LinkedCode Nat} {m : M} {st : Strand Pt} {f : Frame Pt}
    (link : SuppliedCreation.Entry c cells f.point) (mapped : Mapped points f.point) :
    InOrder.SuppliedTurn (reading c) m st f := by
  obtain ⟨_, _, _, absent, marked⟩ := mapped
  refine ⟨absent, ⟨_, marked⟩, rfl, ?_⟩
  intro store events ctl ran
  obtain ⟨_, _, first⟩ := SuppliedCreation.entryRow (f := f) link st.reach m.store
  change execRow st.reach (Code.rowAt c f.point f.act) m.store [] = _ at ran
  rw [first] at ran
  cases ran
  exact ⟨.inl trivial, fun _ _ _ eq => by cases eq⟩

/-- Check the row actually executed, before asking whether its step
succeeds. A constructor reads its own activation above any caller. -/
example {c : LinkedCode Nat} {f : Frame Pt} {rest : List (Frame Pt)}
    {reach : StrandReach} {store out : Store} {events : List RowEvent} {ctl : Control Pt}
    (entry : SuppliedCreation.Entry c cells f.point)
    (ran : execRow reach (Code.rowAt c f.point f.act) store [] = .ok out events ctl) :
    InOrder.SingleControl points f rest ctl := by
  obtain ⟨_, _, first⟩ := SuppliedCreation.entryRow (f := f) entry reach store
  rw [first] at ran
  cases ran
  exact InOrder.SingleControl.of_supplied rfl (.inl trivial) (fun _ _ _ eq => by cases eq)

/-- An empty overlap has no member entries either. It must not take the
single-step route used by the supplied constructor. -/
example (f : Frame Pt) (rest : List (Frame Pt)) (p : Pt) :
    (Control.overlap [] [] p).memberEntries = [] ∧
    ¬ InOrder.SingleControl points f rest (.overlap [] [] p) :=
  ⟨rfl, fun bad => bad⟩

private theorem entryMapped : Mapped points (.enter 0) := ⟨0, 1, rfl, rfl, rfl⟩

/-- The linked entry cannot supply the source node previously required
by ActualCreationFacts. Its own two rows give the creation site. -/
example : ¬ ∃ fn j, points.node (.enter 0) = some (fn, j) := by
  rintro ⟨_, _, h⟩
  cases h

private theorem cellSite {c : LinkedCode Nat} {f : Frame Pt} (pt : f.point = .enter 0)
    (entry : SuppliedCreation.Entry c cells (.enter 0)) :
    ActualCreationSite c points [] f .word (releaseWalk cells content)
      (resultPlace f.act) (.resume 0) content := by
  unfold ActualCreationSite
  rw [pt]
  exact ⟨entryMapped.lookup, .inr ⟨0, rfl, rfl, entry.flow⟩⟩

example {c : LinkedCode Nat} {f : Frame Pt} (pt : f.point = .enter 0)
    (entry : SuppliedCreation.Entry c cells (.enter 0)) :
    ActualCreationSite (InOrder.Program.mk c) (InOrder.nodes points) [] (InOrder.own f)
      .word (releaseWalk cells content) (resultPlace f.act) (.own (.resume 0)) content :=
  (cellSite pt entry).own

example {c : LinkedCode Nat} {f : Frame Pt} (pt : f.point = .enter 0) :
    ¬ ActualCreationSite c points [] f .word (releaseWalk cells content)
      (resultPlace f.act) (.enter 0) content := by
  rintro ⟨_, source | ⟨_, _, _, flow⟩⟩
  · exact source (by rw [pt]; rfl)
  · exact flow.distinct pt

private theorem wrongIndex : ¬ Mapped points (.enter 1) := by
  rintro ⟨_, _, _, _, mark⟩
  cases mark

private theorem wrongPhase : ¬ Mapped points (.resume 0) := by
  rintro ⟨_, _, phase, _⟩
  cases phase

private def extend (c : LinkedCode Nat) (o : ObjId) :
    Nat → { m : M // Created c env cells m o ∧ CreatedAs c env [] points m o content } → Option { m : M // Created c env cells m o ∧ CreatedAs c env [] points m o content }
  | 0, m => some m
  | k + 1, m =>
    match step : stepBy c env m.val [] with
    | none => none
    | some next => extend c o k ⟨next, m.property.1.later (src := .strand []) step,
        m.property.2.later (src := .strand []) step⟩

private def matchesCreation (m : M) (origin : StrandId) (prior : Nat) (act : ActId) (ty : Ty) :=
  let key := (origin, prior)
  ty == content && (m.counts origin).creations == prior + 1 &&
    (m.obj? key).any (fun ob => ob.kind == .word && ob.live && ob.handles == 1) &&
    m.store.get? (resultPlace act) == some (.owned (.handle key)) &&
    m.store.get? ⟨.word key, []⟩ == some (.owned initial) &&
    holdsFitExcept cells m.store ty ⟨.word key, []⟩ []

/-- A duplicate declaration index can hide a wrong instance or phase. -/
private def resumeOK (map : NodeMap Pt Ty) (entry next : Pt) : Bool :=
  match entry, next with
  | .enter i, .resume j => i == j && map.creationResume i entry next
  | _, _ => false

private def badResume (i : Nat) (first : Bool) : NodeMap Pt Ty :=
  { points with supplied := fun p => match p with
    | .resume 0 => some ⟨1, i, first, none⟩
    | _ => points.supplied p }

#guard !resumeOK (badResume 1 false) (.enter 0) (.resume 0)
#guard !resumeOK (badResume 0 true) (.enter 0) (.resume 0)
#guard !resumeOK points (.enter 0) (.enter 0)

/-- Removing the private result stops the return at its first consume.
The projected check still sees the attempted access before it fails. -/
private def missingResult (c : LinkedCode Nat) (n : M) (st : Strand Pt) (f : Frame Pt) : Bool :=
  let s := n.store.setRoot (resultPlace f.act).root none
  let r := Code.rowAt c f.point f.act
  let lifted := InOrder.row (InOrder.control f.point none) r
  let check := fun (expected : Place) (a : Attempt) (claim : Option Held) (now : Store) (es : List RowEvent) =>
    match a with
    | .access op none => op.kind == .consume && op.place == expected && claim.isNone &&
        (now.get? expected).isNone && es.isEmpty
    | _ => false
  match execRow st.reach r s [], execRow st.reach lifted s [] with
  | .stuck why, .stuck other =>
    why == other && InOrder.checkAttempts st.reach (check (resultPlace f.act)) r s [] &&
      InOrder.checkAttempts st.reach (check (resultPlace f.act)) lifted s [] &&
      !InOrder.checkAttempts st.reach (check (Place.binding f.act "cell")) lifted s []
  | _, _ => false

/-- Keep the same result count and change just the identity. Both
machines must take the current value. A reference cannot be returned. -/
private def replacedResult (c : LinkedCode Nat) (n : M) (st : Strand Pt) (f : Frame Pt) (o : ObjId) : Bool :=
  let other : ObjId := (o.1, o.2 + 1)
  let dest := resultPlace f.act
  let changed := n.store.setRoot dest.root (some (.owned (.handle other)))
  let bad := n.store.setRoot dest.root (some (.ref dest))
  let r := Code.rowAt c f.point f.act
  let lifted := InOrder.row (InOrder.control f.point none) r
  match execRow st.reach r changed [], execRow st.reach lifted changed [],
      execRow st.reach r bad [], execRow st.reach lifted bad [] with
  | .ok u _ (.ret [.handle x]), .ok v _ (.ret [.handle y]), .stuck _, .stuck _ =>
    x == other && y == other && x != o && (u.get? dest).isNone && (v.get? dest).isNone
  | _, _, _, _ => false

/-- On the private return the new handle leaves the store. The
projected control must carry that very handle, not just the right count. -/
private def returnsHandle (c : LinkedCode Nat) (n : M) (st : Strand Pt) (f : Frame Pt) (o : ObjId) : Bool :=
  match execRow st.reach (Code.rowAt c f.point f.act) n.store [] with
  | .ok out events ctl =>
    let moved := (InOrder.control f.point none ctl).carriedHandles
    let consumed := match RowEvent.accesses events with
      | [a] => a.kind == .consume && a.place == resultPlace f.act
      | _ => false
    consumed && storeHandles n.store == [o] && (storeHandles out).isEmpty &&
      moved == [o] && moved == ctl.carriedHandles && moved != [(o.1, o.2 + 1)]
  | .stuck _ => false

/-- This trace has no launches or empty member returns. Each step
therefore has the same number in the projected execution. -/
private def clock : InOrder.Numbering where
  number _ i := i
  recover _ i := i
  start _ := rfl
  back _ _ := rfl

private def delivered {C Q : Type} [Code C Q] (code : C) (m : Machine Q)
    (returning caller : ActId) (o : ObjId) : Bool := Id.run do
  let dest := Place.binding caller "cell"
  let some st := m.strand? [] | return false
  let [f, g] := st.frames | return false
  if f.act != returning || g.act != caller || f.dests != [dest] then return false
  if m.store.get? (resultPlace returning) != some (.owned (.handle o)) then return false
  let some n := stepBy code env m [] | return false
  let some resumed := n.strand? [] | return false
  let [top] := resumed.frames | return false
  return top.act == caller && n.store.get? dest == some (.owned (.handle o)) &&
    (n.store.get? (resultPlace returning)).isNone && storeHandles n.store == [o]

private def bothDeliver (c : LinkedCode Nat) (n : M) (a : ActId) (o : ObjId) : Bool := Id.run do
  let some st := n.strand? [] | return false
  let [_, caller] := st.frames | return false
  let projected := InOrder.project clock points n
  let lifted := InOrder.Program.mk c
  return delivered c n a caller.act o && delivered lifted projected a caller.act o &&
    !delivered c n a a o && !delivered lifted projected a caller.act (o.1, o.2 + 1)

private def observe (c : LinkedCode Nat) (m : M) (st : Strand Pt) (f : Frame Pt)
    (link : SuppliedCreation.Entry c cells f.point) (mapped : Mapped points f.point)
    (running : RunningFrame c env m [] st f) : Bool :=
  match ran : execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
  | .ok _ _ (.create _ w _ _ next) =>
    match step : stepBy c env m [] with
    | some n =>
      let o := (f.origin, (m.counts f.origin).creations)
      have eq : w = releaseWalk cells content := (SuppliedCreation.row link ran).2.2.2.1
      have made := taken link running step
      have typed := SuppliedCreation.createdAs (prog := []) link mapped running step (.refl _)
      let birth : { u : M // Created c env cells u o ∧ u.walks = m.walks ++ [(o, w)] ∧
          InOrder.SuppliedTurn (reading c) m st f } :=
        ⟨n, made.1, (by rw [eq]; exact made.2.2.1), cellTurn link mapped⟩
      let check := fun (origin : StrandId) (count : Nat) => matchesCreation n origin count f.act
      match extend c o 5 ⟨birth.val, birth.property.1, typed.1⟩ with
      | some last =>
        bothDeliver c n f.act o && resumeOK points f.point next &&
        (InOrder.nodes points).creationResume 0 (.own f.point) (.own next) &&
        (n.strand? []).any (fun st' => st'.frames.head?.any fun top =>
          top.point == next && top.act == f.act && top.dests == f.dests &&
          returnsHandle c n st' top o && replacedResult c n st' top o &&
          missingResult c n st' top) &&
        (InOrder.nodes points).creationType [] (.own f.point) .word == some content &&
        (InOrder.nodes points).creationType [] (.own f.point) .shared == none &&
        (InOrder.nodes points).creationType [] (.own (.resume 0)) .word == none &&
        (InOrder.nodes points).creationType [] (.returning f.point f.act []) .word == none &&
        check o.1 o.2 content && !check (1 :: o.1) o.2 content && !check o.1 (o.2 + 1) content &&
        !check o.1 o.2 cell && (last.val.obj? o).any (fun ob => !ob.live && ob.ended == 1) &&
        last.val.store.get? ⟨.word o, []⟩ == none
      | none => false
    | none => false
  | _ => false

private def trial (c : LinkedCode Nat) (entry : SuppliedCreation.Entry c cells (.enter 0)) : Bool :=
  match start : stepBy c env (Machine.start c) [] with
  | none => false
  | some m =>
    match live : m.ended, found : m.strand? [] with
    | none, some st =>
      match pending : st.pending, mode : st.mode, frames : st.frames with
      | [], .run, f :: rest =>
        if pt : f.point = .enter 0 then
          observe c m st f (pt.symm ▸ entry) (pt.symm ▸ entryMapped)
            ⟨.step _ _ _ (.strand []) start (.refl _), live, found, pending, mode, rest, frames⟩
        else false
      | _, _, _ => false
    | _, _ => false

private def linkedTrial : Bool :=
  match built : LinkedCode.ofInstances (Inventory.of []) env.inputs 0 [app] source,
      spec : specializationOf app.name app.types app.consts (Inventory.of []) with
  | some c, some selected =>
    match found : c.definitions[0]?, empty : selected.fn.boundary.params with
    | some _, [] =>
      if op : selected.fn.name = "decision_cell_new" then
        trial c (SuppliedCreation.linked built found rfl spec op empty)
      else false
    | _, _ => false
  | _, _ => false

#guard fitsTy cells content initial && !fitsTy cells cell initial
#guard linkedTrial

#print axioms Kernel.ActualCreationSite.own
#print axioms Kernel.SuppliedCreation.Classified.site
#print axioms Kernel.SuppliedCreation.Classified.facts
#print axioms Kernel.SuppliedCreation.Classified.resumeRow
#print axioms Kernel.SuppliedCreation.consume_result
#print axioms Kernel.InOrder.takeResult_row
#print axioms Kernel.InOrder.creation_return
#print axioms Kernel.SuppliedCreation.Classified.contents

/-- The initial cell contains no handle. In contrast, an object
argument that is itself a handle must occur at its declared type. -/
example (H : List (ObjId × ObjKind × Ty)) :
    HandleTypes.GoodHeld cells H content (.owned initial) :=
  SuppliedCreation.initial_handed

#guard typedHandles cells cell (.handle ([], 0)) == [(([], 0), .word, content)]

example {H : List (ObjId × ObjKind × Ty)} {o : ObjId} {u : ObjKind × Ty}
    (typed : (o, u) ∈ typedHandles cells cell (.handle o)) (missing : (o, u) ∉ H) :
    ¬ HandleTypes.GoodHeld cells H cell (.owned (.handle o)) :=
  fun good => missing (good o u typed)

#print axioms Kernel.SuppliedCreation.ObjectEntry.handed
#print axioms Kernel.SuppliedCreation.ObjectEntry.fits
#print axioms Kernel.SuppliedCreation.ObjectEntry.flow
#print axioms Kernel.CreationFlow.at_source
#print axioms Kernel.creationResume_waiting
#print axioms Kernel.InOrder.creation_resume
#print axioms Kernel.InOrder.creation_flow
#print axioms Kernel.InOrder.Faces.function_at
#print axioms Kernel.InOrder.Ordered.supplied_step
#print axioms Kernel.InOrder.SuppliedTurn.of_confined
#print axioms Kernel.InOrder.rows_of_turns
#print axioms Kernel.InOrder.ordered_of_turns
#print axioms Kernel.InOrder.Ordered.supplied_row
#print axioms Kernel.InOrder.Ordered.supplied_handles
#print axioms Kernel.InOrder.Ordered.supplied_attempts
#print axioms Kernel.InOrder.Ordered.supplied_result

end CellCreation
