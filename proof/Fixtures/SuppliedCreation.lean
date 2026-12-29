import Whitefoot.OwnProofs.SuppliedCreation
import Whitefoot.TypeProof.Storage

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

private def code (d : Definition Pt) : LinkedCode Nat :=
  let named := { d with fn := { d.fn with name := "decision_cell_new#0" } }
  { start := 0, definitions := [named]
    source := fun i a => match i with
      | 0 => named.invoke [] (Place.binding a "cell") (.source 1)
      | 1 => .finish (.scopeExit ["cell"] [(Place.binding a "cell", releaseWalk cells cell)] (.source 2))
      | _ => .finish (.ret [.unit]) }

private def extend (c : LinkedCode Nat) (o : ObjId) :
    Nat → { m : M // Created c env cells m o } → Option { m : M // Created c env cells m o }
  | 0, m => some m
  | k + 1, m =>
    match step : stepBy c env m.val [] with
    | none => none
    | some next => extend c o k ⟨next, m.property.later (src := .strand []) step⟩

private def matchesCreation (m : M) (origin : StrandId) (prior : Nat) (act : ActId) (ty : Ty) :=
  let key := (origin, prior)
  ty == content && (m.counts origin).creations == prior + 1 &&
    (m.obj? key).any (fun ob => ob.kind == .word && ob.live && ob.handles == 1) &&
    m.store.get? (resultPlace act) == some (.owned (.handle key)) &&
    m.store.get? ⟨.word key, []⟩ == some (.owned initial) &&
    holdsFitExcept cells m.store ty ⟨.word key, []⟩ []

private def observe (c : LinkedCode Nat) (m : M) (st : Strand Pt) (f : Frame Pt)
    (link : SuppliedCreation.Entry c cells f.point) (running : RunningFrame c env m [] st f) : Bool :=
  match ran : execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
  | .ok _ _ (.create _ w _ _ _) =>
    match step : stepBy c env m [] with
    | some n =>
      let o := (f.origin, (m.counts f.origin).creations)
      have eq : w = releaseWalk cells content := (SuppliedCreation.row link ran).2.2.2.1
      have made := taken link running step
      let birth : { u : M // Created c env cells u o ∧ u.walks = m.walks ++ [(o, w)] } :=
        ⟨n, made.1, by rw [eq]; exact made.2.2.1⟩
      let check := fun (origin : StrandId) (count : Nat) => matchesCreation n origin count f.act
      match extend c o 5 ⟨birth.val, birth.property.1⟩ with
      | some last =>
        check o.1 o.2 content && !check (1 :: o.1) o.2 content && !check o.1 (o.2 + 1) content &&
        !check o.1 o.2 cell && (last.val.obj? o).any (fun ob => !ob.live && ob.ended == 1) &&
        last.val.store.get? ⟨.word o, []⟩ == none
      | none => false
    | none => false
  | _ => false

private def trial (fn : Fn Ty RelClause) : Bool :=
  if op : fn.name = "decision_cell_new" then
    match supplied : supplyNamed cells env.inputs fn (.enter 0 : Pt) (.resume 0) with
    | none => false
    | some d =>
      let c := code d
      match start : stepBy c env (Machine.start c) [] with
      | none => false
      | some m =>
        match live : m.ended, found : m.strand? [] with
        | none, some st =>
          match pending : st.pending, mode : st.mode, frames : st.frames with
          | [], .run, f :: rest =>
            if pt : f.point = .enter 0 then
              observe c m st f ⟨0, env.inputs, fn, d, "decision_cell_new#0", pt, op, supplied, rfl⟩
                ⟨.step _ _ _ (.strand []) start (.refl _), live, found, pending, mode, rest, frames⟩
            else false
          | _, _, _ => false
        | _, _ => false
  else false

#guard (Prelude.instanceOf "decision_cell_new" []).any trial

end CellCreation
