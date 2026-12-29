import Fixtures.CalleeNames
import Fixtures.SuppliedCallTesting
import Whitefoot.OwnProofs.SuppliedWaiting

/-!
# Waiting across linked library steps

A write through the window changes its contents but leaves the saved
references pointing at it. A pending close needs a typed receiver even
though the frame at the continuation has no source node.
-/

namespace SuppliedWaiting

open Kernel Kernel.Prelude Fixture CallForms SuppliedCallStates

private def windowEdit (p : Prog) (holder : Option String) : Bool :=
  p.linked.any fun l => (p.run l).any fun m => m.strands.any fun st =>
    match st.frames with
    | [f, g] =>
      let q := Place.binding g.act (binderName "w" [0])
      let slot := q.below (Layout.slotPath 0)
      let len := q.below [Layout.len]
      f.point == suppliedPt 1 && f.dests.length == 1 && g.point.fn == "main" &&
        match rowOf l m st.id f with
        | some (.ok out es (.ret [.unit])) =>
          let kept := fun (d : Place) =>
            (m.store.get? d).any fun h => h.targets == some [q] && out.get? d == some h
          ((RowEvent.accesses es).filter (·.writes)).map (·.place) == [slot, len] &&
          m.store.get? len == some (.owned (.int 64 false 0)) &&
          out.get? len == some (.owned (.int 64 false 1)) && out.get? slot == some (.owned (codeV 7)) &&
          kept (Place.binding f.act "window") && kept (Place.binding f.act (entryName "window")) &&
          holder.all fun x => kept (Place.binding g.act x)
        | _ => false
    | _ => false

#guard windowEdit (placing 1) none
#guard windowEdit SuppliedCallTesting.byVariable (some (binderName "r" [1]))

private def closeReceiver (p : Prog) : Option (Bool × Bool) := do
  let l ← p.linked
  (p.run l).findSome? fun m => m.strands.findSome? fun st =>
    match st.frames, st.pending, st.resultTo with
    | [f], [.endOfLife o (some r)], some _ =>
      if (CalleeNames.layoutOf l).supplied f.point == some "shared_close#1" &&
          r == resultPlace f.act && m.store.get? r == some (.owned (.agg false 0 .nil)) &&
          m.store.get? ⟨.state o, []⟩ == some (.owned (codeV 5)) then
        let fits := fun (u : Machine SourcePt) => Kernel.SuppliedWaiting.receiverFit p.input.cells (.int 8 false) u st
        let wrong := m.store.setRoot (.state o) (some (.owned .unit))
        some (fits m, fits { m with store := wrong })
      else none
    | _, _, _ => none

private def receiverAnswers := (forms.find? (·.what == "a started close")).bind closeReceiver

#guard receiverAnswers.map Prod.fst == some true
#guard receiverAnswers.map Prod.snd == some false

end SuppliedWaiting
