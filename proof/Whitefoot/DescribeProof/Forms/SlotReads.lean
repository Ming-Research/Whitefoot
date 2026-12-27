import Whitefoot.CoverCheck
import Whitefoot.DescribeProof.Forms.SetOrigin

/-!
# Reading a hidden slot (#2124)

An occupied slot agrees with the node its row names. For a call or
an assignment at phase 1, the producing edge also gives the node a
value of its type. A slot for part of a packed return only supplies
that part, without a claim about the type of the whole.
-/

namespace Kernel.FormsProof

open DescribeProof

/-- The first read or consumption of a call's result identifies its whole
value by the name assigned on the first row. -/
theorem result_slot_listed {σ : StateSetting} {prm : RowParams} {source : Source} {c : SrcCode σ}
    {row : Row SourcePt} {pt : SourcePt} {act : ActId} {copy : Bool} {k : Held → Row SourcePt}
    (take : row = takeOne (Place.binding act (hiddenName "result" pt.pos)) (some copy) k) :
    (hiddenName "result" pt.pos, s!"{pt.pos}.0 result", none) ∈ hiddenSlots prm source c row pt act := by
  unfold hiddenSlots
  dsimp only
  refine List.mem_append_left _ (List.mem_append_left _ ?_)
  cases copy <;> simp [take, takeOne]

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId}
  {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree} {st0 : State (R.setting src)}
  {inputs : SValuation → Prop}

/-- Every occupied slot has the content its symbolic name records, under every
valuation of the run. A slot can hold the whole value or one part of it. -/
theorem Here.slot_content (h : Here R src m prior s f strand fn s0 st0 inputs)
    {slot x : String} {part : Option (Nat × Nat)}
    (mem : (slot, x, part) ∈ hiddenSlots (R.params src) (R.source src) (R.symbolic src)
      (Code.rowAt (R.code src) f.point f.act) f.point f.readAct)
    {value : Held} (got : (R.reading src m prior s f).store.get? (Place.binding f.readAct slot) = some value)
    (v : SValuation) (hold : inputs v) (covers : CoversUnder (R.setting src) st0 (R.reading src m prior s f) v) :
    slotContent (evalAll (R.setting src) v st0) (st0.canon x) part = some value := by
  have agree := h.slots st0 h.state v hold covers
  unfold slotsAgree at agree
  have one := List.all_eq_true.1 agree _ mem
  dsimp only at one
  rw [got] at one
  exact (sameHeld_eq one).symm

/-- For a whole value, the type of the recorded content suffices to type
the slot. One valuation admitted at this point witnesses the comparison. -/
theorem Here.slot_typed (h : Here R src m prior s f strand fn s0 st0 inputs)
    {slot x : String}
    (mem : (slot, x, none) ∈ hiddenSlots (R.params src) (R.source src) (R.symbolic src)
      (Code.rowAt (R.code src) f.point f.act) f.point f.readAct)
    (typed : ∀ v, inputs v → CoversUnder (R.setting src) st0 (R.reading src m prior s f) v → ValueTyped st0 v x)
    {ty : (R.setting src).Ty} (type : st0.tyOf (st0.canon x) = some ty)
    {value : Held} (got : (R.reading src m prior s f).store.get? (Place.binding f.readAct slot) = some value) :
    typedHeld (R.setting src) value ty = true := by
  obtain ⟨v, hold, covers⟩ := h.admits
  exact typed v hold covers value ty (h.slot_content mem got v hold covers) type

/-- The result consumed by a match, a propagation or an assignment.
The edge fixes the type for all inputs. Slot agreement fixes the content
for those inputs under which the state covers this arrival. -/
theorem Here.result_slot (h : Here R src m prior s f strand fn s0 st0 inputs)
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (one : f.point.phase = 1)
    (kind : RootTypes.Taking (RootTypes.rowStmt fn f.point.pos s0) ∨
      (s0.stmt.prod = "set_stmt" ∧
        updateOf (R.params src) (R.source src) (RootTypes.rowStmt fn f.point.pos s0) = none))
    (mem : (hiddenName "result" f.point.pos, RootTypes.takenName f.point.pos, none) ∈
      hiddenSlots (R.params src) (R.source src) (R.symbolic src) (Code.rowAt (R.code src) f.point f.act)
        f.point f.readAct)
    {value : Held} (got : (R.reading src m prior s f).store.get?
      (Place.binding f.readAct (hiddenName "result" f.point.pos)) = some value)
    (v : SValuation) (hold : inputs v) (covers : CoversUnder (R.setting src) st0 (R.reading src m prior s f) v) :
    contentIn (evalAll (R.setting src) v st0) (st0.canon (RootTypes.takenName f.point.pos)) = some value ∧
      ValueTyped st0 v (RootTypes.takenName f.point.pos) := by
  have source : SlotValue st0 inputs (RootTypes.takenName f.point.pos) := by
    rcases kind with taking | ⟨assigned, update⟩
    · exact h.taken_value accepts reads laws one taking
    · exact h.set_value accepts reads laws one assigned update
  obtain ⟨_, _, typed⟩ := source v hold
  exact ⟨h.slot_content mem got v hold covers, typed⟩

end Kernel.FormsProof
