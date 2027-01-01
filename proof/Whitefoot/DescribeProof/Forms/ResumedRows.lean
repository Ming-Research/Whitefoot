module

public import Whitefoot.DescribeProof.Forms.ConditionOrigin
public import Whitefoot.DescribeProof.Forms.Hidden
public import Whitefoot.DescribeProof.Forms.Resumed
public import Whitefoot.DescribeProof.Forms.RootsApart
public import Whitefoot.DescribeProof.Forms.SecondStatement
public import Whitefoot.DescribeProof.Forms.Simple
public import Whitefoot.DescribeProof.Forms.SlotReads
public import Whitefoot.DescribeProof.Forms.Slots

/-!
# The row a statement is resumed at (part L8, #2122)

A statement goes on at its phase 1 once a call it entered has returned, or once
its first row has made an object. The row there is that of the statement the
source writes, or of the one it became by moving a part (`Here.resumed_read`).
Those with nothing left to write jump to the statement that follows
(`resumed_jumps`).
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open DescribeProof DescribeProof.Formed

section Resumed

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
  {st0 : State (R.setting src)} {inputs held : SValuation → Prop} {a : ArrivalAt (R.setting src)} {pt : SourcePt}
  {pi : PosInfo} {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree} {acc : List RowEvent}

/-- The row and the edges a statement has at its phase 1 are those of the
statement its row evaluated last. -/
theorem Here.resumed_read (h : Here R src m prior s f strand fn s0 st0 inputs) (one : f.point.phase = 1)
    (other : s0.stmt.prod ≠ "return_stmt") :
    ∃ pi rd fuel written, pi.stmt = RootTypes.rowStmt fn f.point.pos s0 ∧
      ReadAt (R.params src) (R.stateParams src) (R.source src) fn f.point s0 pi rd fuel written := by
  have listed : listStage? (R.params src) (R.source src) f.point.fn s0.stmt f.point.phase = none := by
    rw [one]
    exact unstaged_one
  cases moved : partMove? (scopeAt fn f.point.pos) s0.stmt with
  | none =>
    obtain ⟨pi, is, read⟩ := statement_row_exact (sp := R.stateParams src) h.caller h.fn_ h.stands listed moved
    exact ⟨pi, _, _, _, is.trans (RootTypes.rowStmt_none moved).symm, read⟩
  | some pm =>
    obtain ⟨pi, rd, fuel, written, is, read⟩ := moved_row_exact (pm := pm) (sp := R.stateParams src) h.caller h.fn_ h.stands
      listed (by simp [statementMove?, stagedList?, other, moved]) (by rw [one]; decide) (by rw [one]; decide)
    exact ⟨pi, rd, fuel, written, is.trans (RootTypes.rowStmt_some moved).symm, read⟩

/-- A delivery to no initializer has no edge, and neither has one of no
expression, which the grammar does not write. -/
theorem resumed_jumps (row : AtRow R src env entryStart m prior s f st0 strand fn pt pi rd fuel written)
    (one : pt.phase = 1)
    (kind : pi.stmt.prod = "expr_stmt" ∨
      (pi.stmt.prod = "give_stmt" ∧ ∃ e, pi.stmt.kids.find? (·.prod == "expr") = some e) ∨
      (pi.stmt.prod = "let_stmt" ∧ valueForm? pi.stmt = none ∧ propagated? pi.stmt = none ∧
        ((formOf pi.stmt = none ∧ ∃ rhs, pi.stmt.kids.find? (·.prod == "ordinary_let_rhs") = some rhs) ∨
          (∃ k, formOf pi.stmt = some (k, "tuple")) ∧
            ((pi.stmt.kids.find? (·.prod == "call")).bind fun c =>
              instanceOf? (R.params src) (R.source src) pt.fn none (.node "expr" [c])) = none)) ∨
      (pi.stmt.prod = "set_stmt" ∧ ((updateOf (R.params src) (R.source src) pi.stmt).isSome = true ∨
        (targetUpdateOf? (R.params src) (R.source src) pt.fn pi.stmt).isSome = true)))
    (begun : Begun R src m prior s f st0 inputs strand fn pt pi acc a held) :
    Takes R src m prior s f st0 inputs strand fn pt pi rd fuel a.store acc := by
  obtain ⟨name, pos, phase, caller⟩ := pt
  obtain rfl : phase = 1 := one
  rcases kind with kind | ⟨kind, e, expr⟩ | ⟨kind, value, passes, forms⟩ | ⟨kind, update⟩
  · exact expr_after_takes row kind begun
  · cases init : enclosingInit fn.body pos with
    | none =>
      have test : testKind? pi.stmt = none := by simp [testKind?, valueForm?, kind]
      refine absurd ?_ row.some_
      simp only [stmtEdges, early1, test, kind, init, Option.getD_none, Option.bind_none, ↓reduceIte]
      rfl
    | some q => exact give_after_takes row kind (.inl rfl) init expr begun
  · rcases forms with ⟨form, rhs, right⟩ | ⟨⟨k, form⟩, source⟩
    · exact let_after_takes row kind form value passes right begun
    · exact list_after_takes row kind form value passes source begun
  · exact update_after_takes row kind update begun

end Resumed

/-! ## The slot the row takes the result from -/

section Slot

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
  {st0 : State (R.setting src)} {inputs : SValuation → Prop}

/-- The name the acts give a call's result, as an edge writes it. -/
theorem taken_name (pos : SPos) : s!"{pos}.0 {"result"}" = RootTypes.takenName pos := by
  change toString pos ++ ".0 " ++ "result" = (toString pos ++ ".0 ") ++ "result"
  rfl

theorem slot_name (pos : SPos) : s!"{pos}.0 result" = RootTypes.takenName pos := by
  change toString pos ++ ".0 result" = (toString pos ++ ".0 ") ++ "result"
  rw [String.append_assoc, show ".0 " ++ "result" = ".0 result" by decide]

/-- No reference the trace holds, or the row makes, selects a place of a name
the construct table keeps. -/
theorem slot_free (premises : DescribePremises w permits src env entryStart received) (plain : m.Plain) {x : String}
    (reserved : ¬ OpenName x) : SlotFree R src m f strand x :=
  ⟨reserved, reserved_unreferred plain reserved, fun _ _ _ path =>
    open_apart (prefix_plain (SiteCode.rowAt_plain premises.contexts.names f.point f.act) plain.store path).2.2 reserved⟩

/-- A row that begins by taking the result has the slot listed, under the name
the acts give the result. -/
theorem Here.slot_listed (_h : Here R src m prior s f strand fn s0 st0 inputs) {copy : Bool} {k : Held → Row SourcePt}
    (row : Code.rowAt (R.code src) f.point f.act =
      takeOne (Place.binding f.readAct (hiddenName "result" f.point.pos)) (some copy) k) :
    (hiddenName "result" f.point.pos, RootTypes.takenName f.point.pos, none) ∈
      hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src)
        (Code.rowAt (R.code src) f.point f.act) f.point f.readAct := by
  have mem := result_slot_listed (sp := R.stateParams src) (pt := f.point) (prm := R.params src)
    (source := R.source src) (c := R.symbolic src) row
  rw [slot_name] at mem
  exact mem

/-- What the run gives the result is what the slot holds. -/
theorem Here.slot_owned (h : Here R src m prior s f strand fn s0 st0 inputs)
    (value : SlotValueWith (fun value => value.targets = none) st0 inputs (RootTypes.takenName f.point.pos))
    {slot : String}
    (mem : (slot, RootTypes.takenName f.point.pos, none) ∈ hiddenSlots (R.params src) (R.stateParams src)
      (R.source src) (R.symbolic src) (Code.rowAt (R.code src) f.point f.act) f.point f.readAct)
    {found : Held} (got : (R.reading src m prior s f).store.get? (Place.binding f.readAct slot) = some found) :
    found.targets = none := by
  obtain ⟨v, hold, covers⟩ := h.admits
  obtain ⟨actual, owned, content, _⟩ := value v hold
  have same : some actual = some found := content.symm.trans (h.slot_content mem got v hold covers)
  exact Option.some.inj same ▸ owned

theorem Here.point_one (h : Here R src m prior s f strand fn s0 st0 inputs) (one : f.point.phase = 1) :
    f.point = ⟨fn.name, f.point.pos, 1, none⟩ :=
  RootTypes.source_same h.named rfl one h.caller

/-- A conditional whose condition a call returned goes on by the edge of its
branch. -/
theorem Here.resumed_test (h : Here R src m prior s f strand fn s0 st0 inputs)
    (premises : DescribePremises w permits src env entryStart received) (plain : m.Plain)
    {pi : PosInfo} {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree}
    (source : Code.rowAt (R.code src) f.point f.act =
      sourceRowOf (R.params src) (R.source src) posInfo f.point f.act)
    (read : ReadAt (R.params src) (R.stateParams src) (R.source src) fn f.point s0 pi rd fuel written)
    (is : pi.stmt = RootTypes.rowStmt fn f.point.pos s0) (one : f.point.phase = 1)
    (row : AtRow R src env entryStart m prior s f st0 strand fn f.point pi rd fuel written)
    (kind : (pi.stmt.prod = "if_stmt" ∨ pi.stmt.prod = "value_if") ∨ (pi.stmt.prod = "let_stmt" ∧ formOf pi.stmt = none ∧
      ∃ v, valueForm? pi.stmt = some v ∧ v.prod = "value_if")) :
    Takes R src m prior s f st0 inputs strand fn f.point pi rd fuel (R.reading src m prior s f).store [] := by
  have begun := h.begun premises.validity source read
  have actual := source.trans (read.row f.act)
  have test : testKind? (RootTypes.rowStmt fn f.point.pos s0) = some "if_stmt" := by
    rw [← is]
    rcases kind with kind | ⟨kind, _, v, form, prod⟩
    · rcases kind with kind | kind <;> simp [testKind?, valueForm?, kind]
    · simp [testKind?, form, prod]
  have type := h.condition_type premises.accepts premises.reads premises.laws one test
  have value := h.condition_value premises.accepts premises.reads premises.laws one test
  have free := slot_free (f := f) (strand := strand) premises plain (x := hiddenName "result" f.point.pos)
    (hidden_reserved (w := "#result") (by decide +kernel) (by decide +kernel) f.point.pos)
  have unnamed : ∀ r ∈ st0.roots, r.1 ≠ hiddenName "result" f.point.pos := fun r there =>
    (slots_apart h premises.accepts premises.reads premises.laws r there).2 f.point.pos
  have point := h.point_one one
  -- The row starts with the slot, whatever it does with the value.
  have steps : ∃ copy k, stmtRow (fun q _ => q) (R.params src) (R.source src) posInfo f.point f.readAct fn pi =
      takeOne (Place.binding f.readAct (hiddenName "result" f.point.pos)) copy k := by
    rw [point]
    rcases kind with kind | ⟨kind, bound, v, form, prod⟩
    · rcases kind with kind | kind
      all_goals
        refine ⟨?_, ?_, ?_⟩
        rotate_left 2
        · simp only [stmtRow, early1, kind, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
          rfl
    · refine ⟨?_, ?_, ?_⟩
      rotate_left 2
      · simp only [stmtRow, early1, kind, bound, form, prod, Nat.reduceBEq, BEq.rfl, Bool.false_eq_true, ↓reduceIte]
        rfl
  obtain ⟨copy, k, steps⟩ := steps
  cases copy with
  | none =>
    unfold Takes
    rw [steps]
    exact does_outside fun owner => absurd owner (by decide +kernel)
  | some copy =>
    have mem := h.slot_listed (copy := copy) (k := k) (by rw [actual, ← h.own]; exact steps)
    have owned := fun found got => h.slot_owned value mem (found := found) got
    have content := fun found got => h.slot_content mem (value := found) got
    have stands := h.stands
    rcases kind with kind | ⟨kind, bound, v, form, prod⟩
    · have kind0 : s0.stmt.prod = "if_stmt" ∨ s0.stmt.prod = "value_if" := by rw [← RootTypes.rowStmt_prod fn f.point.pos s0, ← is]; exact kind
      rw [point] at row begun ⊢
      exact if_after_takes row kind stands kind0 type free owned unnamed content begun
    · have formed0 : (valueForm? s0.stmt).isSome = true := by
        obtain ⟨pm, back⟩ := tested_back premises.reads h.mem h.stands (by rw [test]; rfl)
        rw [← is] at back
        rw [RootTypes.value_back back kind, form]
        rfl
      rw [point] at row begun ⊢
      exact value_if_after_takes row kind bound form prod stands formed0 type free owned unnamed content begun

end Slot

end FormsProof

end Kernel
