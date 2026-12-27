import Whitefoot.DescribeProof.Forms.Carrying
import Whitefoot.DescribeProof.Forms.Returning.ExitNames
import Whitefoot.DescribeProof.Forms.Returning.Later
import Whitefoot.DescribeProof.Forms.Returning.Successor
import Whitefoot.StateProof.Identities

/-!
# The slots a return writes agree at the next row (#2124)

Use the valuation before the releases on this very edge to read the
packed result. The consumptions keep each occupied part, and the leaves
at the end of the edge keep the name and its content.
-/

namespace Kernel.FormsProof

open DescribeProof DescribeProof.Formed

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
  {st0 : State (R.setting src)} {inputs held out : SValuation → Prop} {t u : Store} {events : List RowEvent}
  {c : Control SourcePt} {pos : SPos} {done made rest : List (Act (R.setting src))}
  {a b : ArrivalAt (R.setting src)} {e : SymEdge (R.setting src)}

theorem Here.written_slots (h : Here R src m prior s f strand fn s0 st0 inputs)
    (reads : R.Reads src) (laws : StateLaws (R.setting src)) (stands : stmtAt fn.body pos = some s0)
    {hs : List Held} (count : hs.length = fn.results.length)
    (writes : SlotWrites f.readAct (((List.range fn.results.length).zip hs).map fun q =>
      (hiddenName s!"ret{q.1}" pos, q.2)) u t)
    (value : ∀ x, statementExit (R.params src) (R.stateParams src) (R.source src) fn pos
        (RootTypes.rowStmt fn pos s0) = some x →
      ∀ v, held v → CoversUnder (R.setting src) (st0.applyAll done) a v →
        ReturnContents (evalAll (R.setting src) v (st0.applyAll done)) ((st0.applyAll done).canon x.value) hs)
    (taken : ActsTaken (R.setting src) (st0.applyAll done) rest a b held out)
    (split_ : made = done ++ rest) (formed : st0.actsFormed made = true)
    (plain : e.dst.caller = none) (name : e.dst.fn = fn.name) (same : e.dst.pos = pos)
    (to_ : ReturnTarget e.dst.phase)
    (store : ∀ r v, (storeAfterReleases t c).root? r = some v → t.root? r = some v)
    {own extra roots aside : List String}
    (going : Going R src m prior s f st0 inputs strand.reach e t events c made own extra roots aside b out) :
    ∀ v, out v → CoversUnder (R.setting src) (st0.applyAll made) b v →
      slotsAgree (R.setting src) (st0.applyAll e.acts) v { b with store := storeAfterReleases t c } f.readAct
        (hiddenSlots (R.params src) (R.source src) (R.symbolic src) (Code.rowAt (R.code src) e.dst f.act) e.dst
          f.readAct) = true := by
  intro w hw covers
  have found : (R.source src).fn? e.dst.fn = some fn := by rw [name]; exact found_fn reads h.mem
  apply returned_agree found (ReturnTarget.late to_)
  · rw [h.own]
    exact return_begins reads plain found h.mem (s0 := s0) (by rw [same]; exact stands) to_ f.act
  intro y mem named at_ i lt v got
  rw [same] at got
  obtain ⟨x, exit, eq⟩ := exit_name reads h.mem stands mem (named.trans name) (at_.trans same)
  rw [split_, actsFormed_append, Bool.and_eq_true] at formed
  have wf := (StateProof.Identities.acts_ok laws _ _ h.wellFormed formed.1).2
  rw [split_, State.applyAll_append] at covers
  have kept := slot_kept laws taken wf formed.2 (x := x.value)
    (part := if fn.results.length = 1 then none else some (i, fn.results.length)) (h := v)
    (fun u hu covered => (value x exit u hu covered).filled writes count i lt v (store _ v got)) w hw covers
  have leaves : AllLeave ((extra ++ roots).map (Act.leave (σ := R.setting src))) := by
    intro act mem
    obtain ⟨r, _, rfl⟩ := List.mem_map.1 mem
    exact ⟨r, rfl⟩
  rw [eq]
  refine saved_content (fun z hz => ?_) kept
  rw [going.acts, State.applyAll_append, leaves_content leaves, split_, State.applyAll_append]
  exact hz

end Kernel.FormsProof
