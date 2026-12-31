module

public import Whitefoot.CoverCheck
public import Whitefoot.DescribeProof.Forms.SetOrigin

/-!
# Reading a hidden slot (#2124)

An occupied slot agrees with the node its row names. For a call or
an assignment at phase 1, the producing edge also gives the node a
value of its type. A slot for part of a packed return only supplies
that part, without a claim about the type of the whole.
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof

/-- The first read or consumption of a call's result identifies its whole
value by the name assigned on the first row. -/
theorem result_slot_listed {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {source : Source} {c : SrcCode σ}
    {row : Row SourcePt} {pt : SourcePt} {act : ActId} {copy : Bool} {k : Held → Row SourcePt}
    (take : row = takeOne (Place.binding act (hiddenName "result" pt.pos)) (some copy) k) :
    (hiddenName "result" pt.pos, s!"{pt.pos}.0 result", none) ∈ hiddenSlots prm sp source c row pt act := by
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
    {slot x : String} {part : Option Nat}
    (mem : (slot, x, part) ∈ hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src)
      (Code.rowAt (R.code src) f.point f.act) f.point f.readAct)
    {value : Held} (got : (R.reading src m prior s f).store.get? (Place.binding f.readAct slot) = some value)
    (v : SValuation) (hold : inputs v) (covers : CoversUnder (R.setting src) st0 (R.reading src m prior s f) v) :
    (match part with
      | none => contentIn (evalAll (R.setting src) v st0) (st0.canon x)
      | some i => (contentValue (evalAll (R.setting src) v st0) (st0.canon x)).bind fun w =>
          ((partsOf w)[i]?.join).map Held.owned) = some value := by
  have agree := h.slots st0 h.state v hold covers
  unfold slotsAgree at agree
  have one := List.all_eq_true.1 agree _ mem
  dsimp only at one
  rw [got] at one
  cases part <;> exact (sameHeld_eq one).symm

/-- For a whole value, the type of the recorded content suffices to type
the slot. One valuation admitted at this point witnesses the comparison. -/
theorem Here.slot_typed (h : Here R src m prior s f strand fn s0 st0 inputs)
    {slot x : String}
    (mem : (slot, x, none) ∈ hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src)
      (Code.rowAt (R.code src) f.point f.act) f.point f.readAct)
    (typed : ∀ v, inputs v → CoversUnder (R.setting src) st0 (R.reading src m prior s f) v → ValueTyped st0 v x)
    {ty : (R.setting src).Ty} (type : st0.tyOf (st0.canon x) = some ty)
    {value : Held} (got : (R.reading src m prior s f).store.get? (Place.binding f.readAct slot) = some value) :
    typedHeld (R.setting src) value ty = true := by
  obtain ⟨v, hold, covers⟩ := h.admits
  exact typed v hold covers value ty (h.slot_content mem got v hold covers) type

/-- Phase 1 has neither a pending return nor any earlier element of
a result list. The read or consumption that starts the row therefore
determines the only possible slot. -/
private theorem result_names {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {source : Source} {c : SrcCode σ}
    {row : Row SourcePt} {pt : SourcePt} {act : ActId} {slot x : String}
    (one : pt.phase = 1) (mem : (slot, x, none) ∈ hiddenSlots prm sp source c row pt act) :
    slot = hiddenName "result" pt.pos ∧ x = RootTypes.takenName pt.pos := by
  unfold hiddenSlots at mem
  dsimp only at mem
  rcases List.mem_append.1 mem with mem | mem
  · rcases List.mem_append.1 mem with mem | mem
    · have name : s!"{pt.pos}.0 result" = RootTypes.takenName pt.pos := by
        change toString pt.pos ++ ".0 result" = (toString pt.pos ++ ".0 ") ++ "result"
        rw [String.append_assoc, show ".0 " ++ "result" = ".0 result" by decide]
      split at mem <;> first
        | (cases mem; done)
        | (split at mem
           · have eq := List.mem_singleton.1 mem
             exact ⟨(Prod.mk.inj eq).1, (Prod.mk.inj (Prod.mk.inj eq).2).1.trans name⟩
           · cases mem)
    · rw [one, ite_eq_right (by decide)] at mem
      cases mem
  · split at mem
    · split at mem
      · rw [one, ite_eq_right (by decide)] at mem
        simp at mem
      · cases mem
    · cases mem

/-- The whole value used by a match, a propagation or an assignment
at phase 1 has the type of the symbolic name supplied by its first row.
The statement is the one after any part move. An assignment that updates
in place has a different continuation. -/
theorem Here.slot_value_typed (h : Here R src m prior s f strand fn s0 st0 inputs)
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (one : f.point.phase = 1)
    (kind : RootTypes.Taking (RootTypes.rowStmt fn f.point.pos s0) ∨
      (s0.stmt.prod = "set_stmt" ∧
        updatedBy? (R.params src) (R.source src) fn.name (RootTypes.rowStmt fn f.point.pos s0) = none))
    {slot x : String}
    (mem : (slot, x, none) ∈ hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src)
      (Code.rowAt (R.code src) f.point f.act) f.point f.readAct)
    {value : Held} (got : (R.reading src m prior s f).store.get? (Place.binding f.readAct slot) = some value)
    (v : SValuation) (hold : inputs v) (covers : CoversUnder (R.setting src) st0 (R.reading src m prior s f) v) :
    ValueTyped st0 v x := by
  obtain ⟨_, rfl⟩ := result_names one mem
  have source : SlotValue st0 inputs (RootTypes.takenName f.point.pos) := by
    rcases kind with taking | ⟨assigned, update⟩
    · intro u hu
      obtain ⟨value, _, facts⟩ := h.taken_value accepts reads laws one taking u hu
      exact ⟨value, trivial, facts⟩
    · exact h.set_value accepts reads laws one assigned update
  obtain ⟨_, _, _, typed⟩ := source v hold
  have content : contentIn (evalAll (R.setting src) v st0)
      (st0.canon (RootTypes.takenName f.point.pos)) = some value := h.slot_content mem got v hold covers
  intro actual ty found type
  cases content.symm.trans found
  exact typed _ ty content type

/-- A call that feeds a match or propagation supplied an owned result.
Its content survives the acts on the continuation and the reads of measures. -/
theorem Here.taken_owned (h : Here R src m prior s f strand fn s0 st0 inputs)
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (one : f.point.phase = 1) (taking : RootTypes.Taking (RootTypes.rowStmt fn f.point.pos s0))
    {slot x : String}
    (mem : (slot, x, none) ∈ hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src)
      (Code.rowAt (R.code src) f.point f.act) f.point f.readAct)
    {value : Held} (got : (R.reading src m prior s f).store.get? (Place.binding f.readAct slot) = some value) :
    value.targets = none := by
  obtain ⟨_, rfl⟩ := result_names one mem
  obtain ⟨v, hold, covers⟩ := h.admits
  obtain ⟨actual, owned, content, _⟩ := h.taken_value accepts reads laws one taking v hold
  have same : some actual = some value := content.symm.trans (h.slot_content mem got v hold covers)
  exact Option.some.inj same ▸ owned

end Kernel.FormsProof
