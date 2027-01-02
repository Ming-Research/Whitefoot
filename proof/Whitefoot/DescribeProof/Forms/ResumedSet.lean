module

public import Whitefoot.DescribeProof.Forms.ListTypes
public import Whitefoot.DescribeProof.Forms.ResumedRows
public import Whitefoot.DescribeProof.Forms.SetAfter
public import Whitefoot.DescribeProof.Forms.SetHistory
public import Whitefoot.DescribeProof.Forms.SetResult

/-!
# An assignment resumed on its value (part L8, #2122)

At its phase 1 an assignment takes the value its right side gave out of the
slot, finds its target and writes there. The slot holds no reference: a call
returns an owned value, and an operation on an object wrote its handle there
(`Here.set_owned`). The value has the target's type [TYPE-5]
(`Here.target_fits`), so the row goes on by its edge (`Here.resumed_set`).
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof DescribeProof.RootTypes
open DescribeProof.Formed (live_edge early1)

section Resumed

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
  {st0 : State (R.setting src)} {inputs : SValuation → Prop}

/-- The statement the row evaluates at phase 1 of an assignment, by the reads of
the row. -/
theorem Here.set_read (h : Here R src m prior s f strand fn s0 st0 inputs) (reads : R.Reads src)
    (one : f.point.phase = 1) (kind : s0.stmt.prod = "set_stmt") {t : Tree} {rd : ActReads (R.setting src)}
    {fuel : Nat} {written : Tree → Tree}
    (mem : (t, rd, fuel, f.point.pos, written) ∈
      rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point) :
    ∃ pm p e, SetRead (R.stateParams src) fn f.point.pos s0 t rd written pm p e ∧
      ∀ k, written k = pm.written k := by
  unfold rowReads at mem
  rw [h.stands] at mem
  dsimp only at mem
  rcases List.mem_append.1 mem with mem | mem
  · rcases List.mem_cons.1 mem with same | mem
    · simp only [Prod.mk.injEq] at same
      obtain ⟨rfl, rfl, _, _, rfl⟩ := same
      obtain ⟨p, e, S⟩ := set_source (prm := R.params src) (sp := R.stateParams src) (src := R.source src)
        (fn := fn) (pos := f.point.pos) (grown_at reads h.mem h.stands) kind
      exact ⟨noMove, p, e, S, fun k => (written_none (m := noMove) rfl k).symm⟩
    · obtain ⟨pm, held, same⟩ := List.mem_map.1 mem
      simp only [Prod.mk.injEq] at same
      obtain ⟨rfl, rfl, _, _, rfl⟩ := same
      rw [SPt.of_plain h.caller] at held
      have held : pm ∈ heldMoves (R.params src) (R.source src) fn f.point.pos f.point.phase := held
      rw [unstaged_held h.stands (by rw [one]; exact unstaged_one)] at held
      obtain ⟨p, e, S⟩ := set_second reads h.mem h.stands kind (statementMove_some (Option.mem_toList.1 held))
      have index : saveIndex (R.params src) (R.source src) fn f.point.pos (SPt.of f.point).phase = none := by
        rw [SPt.of_plain h.caller]
        simp [saveIndex, h.stands, one, unstaged_one]
      rw [index]
      exact ⟨pm, p, e, S, fun _ => rfl⟩
  · rw [ite_eq_right (by simp [kind])] at mem
    cases mem

/-- What the acts of the target write has the target's type. -/
theorem Here.target_fits (h : Here R src m prior s f strand fn s0 st0 inputs) (accepts : R.Accepts src)
    (reads : R.Reads src) (laws : StateLaws (R.setting src)) (one : f.point.phase = 1)
    (kind : s0.stmt.prod = "set_stmt")
    (update : updatedBy? (R.params src) (R.source src) fn.name (RootTypes.rowStmt fn f.point.pos s0) = none)
    {t p e : Tree} {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree} {pm : PartMove}
    (S : SetRead (R.stateParams src) fn f.point.pos s0 t rd written pm p e) :
    TargetFits st0 rd fuel f.point.pos p := by
  intro tag ws writes formed before act last
  rw [taken_name] at writes
  obtain ⟨_, _, here⟩ := h.listed accepts reads
  obtain ⟨rootTy, pageTy, map⟩ := RootTypes.map_read reads h.mem
  obtain ⟨wf, typed⟩ := (RootTypes.coded R src accepts reads laws h.mem).rows f.point h.named st0 h.state h.caller
  have whole := unguarded (grown_at reads h.mem h.stands) (.inl (by rw [kind]; decide))
  have live : Listed.erased true s0.stmt.prod = false := by rw [kind]; decide
  have place : p.prod = "place" := found_prod S.target0
  have there := kid_place here h.stands whole (List.mem_of_find?_eq_some S.target0) live place
  have fit : Each Fit p := ((typed_fit reads h.mem _ there).kid (k := .node "atom" [p]) List.mem_cons_self).kid
    List.mem_cons_self
  unfold targetActs at writes
  obtain ⟨⟨as, q⟩, found, rest⟩ := Option.bind_eq_some_iff.1 writes
  dsimp only at rest
  obtain ⟨act', gives, rest⟩ := Option.bind_eq_some_iff.1 rest
  cases rest
  obtain ⟨rfl, same⟩ := List.append_inj' last rfl
  cases same
  -- No slot of a held value is left at phase 1.
  have noSlots : RootTypes.slotsAt (R.params src) (R.source src) fn f.point.pos f.point.phase = [] := by
    have stage : listStage? (R.params src) (R.source src) fn.name s0.stmt f.point.phase = none := by
      rw [one]
      exact unstaged_one
    unfold RootTypes.slotsAt
    refine ite_eq_right ?_
    unfold RootTypes.hasSlots
    rw [unstaged_leaving h.stands stage, h.stands, Option.bind_some, stage, one]
    decide
  have rooted : Rooted rd (nameTy (R.stateParams src) fn f.point.pos pm rootTy) st0 := by
    refine rooted_by none (words reads h.mem) here (roots_typed reads h.mem map.toMapGiven wf typed) S.atoms
      (fun _ free => nameTy_scope free) (fun x a held ver ty hv ht => ?_) S.names S.refers
    exfalso
    have want := typed _ ty (rootTyOf_some hv ht)
    obtain ⟨m', hm, _⟩ := RootTypes.Want.current reads h.mem S.numbered (StateProof.mem_of_lookup _ held) (index := none) (.inl rfl) want
    rw [noSlots] at hm
    cases hm
  have base := S.place_typed (prm := R.params src) (src := R.source src) fit
    (written_place reads laws h.mem map (scope_walks (prm := R.params src) (sp := R.stateParams src)
      (src := R.source src) (f := fn) (pos := f.point.pos)).types (written_none rfl) rfl place there)
  refine RootTypes.target_written laws found gives wf formed rooted base fun ty has => ?_
  exact (keeps_acts laws wf (formed_append formed).1).value (h.set_type accepts reads laws one kind update S.expr0
    (target_passed here h.stands reads.types h.mem kind S.target0 S.expr0 ty has))

/-- What the slot holds at phase 1 of an assignment refers to nothing. -/
theorem Here.set_owned (h : Here R src m prior s f strand fn s0 st0 inputs)
    (premises : DescribePremises w permits src env entryStart received) (covered : RunsCovered)
    (free : RaceFreeRuns (R.started src entryStart received) env)
    (so : DescribedSoFar (R := R) src env entryStart received m prior) (one : f.point.phase = 1)
    (kind : s0.stmt.prod = "set_stmt")
    (update : updateOf (R.params src) (R.source src) (RootTypes.rowStmt fn f.point.pos s0) = none)
    (updated : targetUpdateOf? (R.params src) (R.source src) fn.name (RootTypes.rowStmt fn f.point.pos s0) = none)
    (mem : (hiddenName "result" f.point.pos, RootTypes.takenName f.point.pos, none) ∈
      hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src)
        (Code.rowAt (R.code src) f.point f.act) f.point f.readAct) {found : Held}
    (got : (R.reading src m prior s f).store.get? (Place.binding f.readAct (hiddenName "result" f.point.pos)) =
      some found) : found.targets = none := by
  have accepts := premises.accepts
  have reads := premises.reads
  have laws := premises.laws
  have none_ : updatedBy? (R.params src) (R.source src) fn.name (RootTypes.rowStmt fn f.point.pos s0) = none := by
    unfold updatedBy?
    rw [update, updated]
    rfl
  have edges := fun e he dst => h.assigned_edges (e := e) one kind none_ he dst
  obtain ⟨e, he, dst⟩ := h.some_edge accepts reads laws (by omega) (evalPhase fn f.point.pos) fun e he dst => by
    obtain ⟨pos, first, _, _, passed, _⟩ := edges e he dst
    exact ⟨pos, first, passed⟩
  obtain ⟨_, _, _, _, _, c, right, made⟩ := edges e he dst
  rcases made with ⟨dc, _, declared, _⟩ | ⟨_, object, _⟩
  · refine h.slot_owned (h.result_value (B := fun value => value.targets = none) accepts reads laws one
      (fun _ => rfl) fun e he dst => ?_) mem got
    obtain ⟨pos, first, _, _, passed, c', right', ⟨_, k, _, called, name, _⟩ | ⟨undeclared, _⟩⟩ := edges e he dst
    · exact ⟨pos, first, passed, .inl ⟨k, called, name⟩⟩
    · obtain rfl := Option.some.inj (right.symm.trans right')
      rw [declared] at undeclared
      cases undeclared
  · obtain ⟨⟨op, as⟩, object⟩ := Option.isSome_iff_exists.1 object
    obtain ⟨o, holds⟩ := SetSlot.handle_held premises covered free h.fn_ one h.stands kind update
      (by rw [h.named]; exact updated) right (ListStage.object_only object fn.name).1 object prior m f so h.ready rfl
    have got : m.store.get? (Place.binding f.readAct (hiddenName "result" f.point.pos)) = some found := got
    rw [holds] at got
    rw [← Option.some.inj got]
    rfl

/-- An assignment whose right side gave a value goes on by its edge. -/
theorem Here.resumed_set (h : Here R src m prior s f strand fn s0 st0 inputs)
    (premises : DescribePremises w permits src env entryStart received) (covered : RunsCovered)
    (free : RaceFreeRuns (R.started src entryStart received) env)
    (so : DescribedSoFar (R := R) src env entryStart received m prior) (plain : m.Plain)
    {pi : PosInfo} {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree}
    (source : Code.rowAt (R.code src) f.point f.act =
      sourceRowOf (R.params src) (R.source src) posInfo f.point f.act)
    (read : ReadAt (R.params src) (R.stateParams src) (R.source src) fn f.point s0 pi rd fuel written)
    (is : pi.stmt = RootTypes.rowStmt fn f.point.pos s0) (one : f.point.phase = 1)
    (row : AtRow R src env entryStart m prior s f st0 strand fn f.point pi rd fuel written)
    (kind : pi.stmt.prod = "set_stmt") (update : updateOf (R.params src) (R.source src) pi.stmt = none)
    (updated : targetUpdateOf? (R.params src) (R.source src) fn.name pi.stmt = none) :
    Takes R src m prior s f st0 inputs strand fn f.point pi rd fuel (R.reading src m prior s f).store [] := by
  have begun := h.begun premises.validity source read
  have actual := source.trans (read.row f.act)
  have kind0 : s0.stmt.prod = "set_stmt" := by rw [← RootTypes.rowStmt_prod fn f.point.pos s0, ← is]; exact kind
  have none_ : updatedBy? (R.params src) (R.source src) fn.name (RootTypes.rowStmt fn f.point.pos s0) = none := by
    rw [← is]
    unfold updatedBy?
    rw [update, updated]
    rfl
  obtain ⟨pm, p, e, S, restore⟩ := h.set_read premises.reads one kind0 read.reads
  have place : p.prod = "place" := found_prod S.target
  have here := (h.listed premises.accepts premises.reads).2.2
  have there := kid_place here h.stands
    (unguarded (grown_at premises.reads h.mem h.stands) (.inl (by rw [kind0]; decide)))
    (List.mem_of_find?_eq_some S.target0) (by rw [kind0]; decide) place
  have walked := S.walked there
  have origin : RowOrigin R src f fn rd f.point.pos written p := by
    have fit : Each Fit p := ((typed_fit premises.reads h.mem _ there).kid
      (k := .node "atom" [p]) List.mem_cons_self).kid List.mem_cons_self
    exact fun k below _ => .inl ((restore k).trans (written_fit S.numbered k (fit.below below)))
  have fits := h.target_fits premises.accepts premises.reads premises.laws one kind0 none_ (fuel := fuel) S
  have apart := slots_apart h premises.accepts premises.reads premises.laws
  have slotFree := slot_free (f := f) (strand := strand) premises plain (x := hiddenName "result" f.point.pos)
    (hidden_reserved (w := "#result") (by decide +kernel) (by decide +kernel) f.point.pos)
  have point := h.point_one one
  -- The row starts with the slot, whatever it does with the value.
  have steps : ∃ copy k, stmtRow (fun q _ => q) (R.params src) (R.source src) posInfo f.point f.readAct fn pi =
      takeOne (Place.binding f.readAct (hiddenName "result" f.point.pos)) copy k := by
    rw [point]
    refine ⟨?_, ?_, ?_⟩
    rotate_left 2
    · simp only [stmtRow, early1, kind, update, updated, BEq.rfl, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      rfl
  obtain ⟨copy, k, steps⟩ := steps
  cases copy with
  | none =>
    unfold Takes
    rw [steps]
    exact does_outside fun owner => absurd owner (by decide +kernel)
  | some copy =>
    have mem := h.slot_listed (copy := copy) (k := k) (by rw [actual, ← h.own]; exact steps)
    have owned := fun found got => h.set_owned premises covered free so one kind0 (by rw [← is]; exact update)
      (by rw [← is]; exact updated) mem (found := found) got
    have slot := fun found got v hold covers => And.intro (h.slot_content mem (value := found) got v hold covers)
      (h.slot_value_typed premises.accepts premises.reads premises.laws one (.inr ⟨kind0, none_⟩) mem got v hold covers)
    rw [point] at row begun ⊢
    exact set_after_takes row kind S.target origin walked place update updated (spare_of premises.static plain)
      (fun r there => (apart r there).1) fits slotFree owned (fun r there => (apart r there).2 f.point.pos)
      (fun found got v hold covers => by rw [taken_name]; exact slot found got v hold covers) begun

end Resumed

end Kernel.FormsProof
