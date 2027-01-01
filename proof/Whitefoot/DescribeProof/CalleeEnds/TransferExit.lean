module

public import Whitefoot.DescribeProof.CalleeEnds.FinalStep
public import Whitefoot.DescribeProof.EntryCalls
public import Whitefoot.DescribeProof.EntryRows
public import Whitefoot.DescribeProof.Forms.Carrying

/-!
# The end the code records after a transfer's call (part L8) [CALL-6]

The edge of a self transfer ends the activation. Its call continues at a point
whose only way on is to an end of the function, and after it only roots leave
(`transfer_exit`). What the call returns is the value that end names
(`transfer_forwards`). `transfer_row` gives both where the row ran.
-/

@[expose] public section


namespace Kernel.DescribeProof.CalleeEnds

open FormsProof CallEdges
open _root_.Kernel.DescribeProof.Formed (exitEdges AllLeave)

variable {R : Reader} {src : SourceProgram} {f : SourceFn} {e : SymEdge (R.setting src)}
  {c : SymCall (R.setting src)} {ex : SymExit} {ty : (R.setting src).Ty}

theorem transfer_exit (reads : R.Reads src) (hf : f ∈ (R.source src).fns)
    (he : e ∈ exitEdges (R.params src) (R.stateParams src) (R.source src) f) (exit : e.exit = some ex)
    (called : e.call = some c) :
    ∃ x ∈ (R.symbolic src).exits, x.point.fn = f.name ∧ (⟨x.value, x.info⟩ : SymExit) = ex ∧
      SymCode.into (R.symbolic src) e.callPoint = .continuation (SPt.of e.src) e.acts c.info [] ∧
      SymCode.into (R.symbolic src) x.point = .step e.callPoint c.after := by
  obtain ⟨settled, sig, entry, table, _⟩ := Formed.part_built R src reads f hf
  obtain ⟨settled', exits⟩ := Formed.part_exits R src f
  obtain ⟨_, fn, _⟩ := Formed.edge_at _ _ _ _ (Formed.exit_edge he).1
  obtain ⟨rows, x, made, rowsEq, point, out⟩ : ∃ rows x, e.exitPoints = some (rows, x) ∧
      rows = [(e.callPoint, .continuation (SPt.of e.src) e.acts c.info []), (x.point, .step e.callPoint c.after)] ∧
      x.point.fn = e.src.fn ∧ (⟨x.value, x.info⟩ : SymExit) = ex := by
    unfold SymEdge.exitPoints
    rw [exit, called]
    exact ⟨_, _, rfl, rfl, rfl, rfl⟩
  have listed : ∀ item ∈ rows, SymCode.into (R.symbolic src) item.1 = item.2 := by
    intro item mem
    refine Formed.into_entry (Formed.table_nodup R src reads) ?_
    rw [Formed.symbolic_table]
    refine List.mem_flatMap.2 ⟨f, hf, ?_⟩
    rw [table, Formed.buildFn_table _ _ _ _ _ entry]
    exact List.mem_append_right _ (List.mem_flatMap.2 ⟨(rows, x), List.mem_filterMap.2 ⟨e, he, made⟩, mem⟩)
  refine ⟨x, ?_, point.trans fn, out, listed _ (by rw [rowsEq]; exact List.mem_cons_self),
    listed _ (by rw [rowsEq]; exact List.mem_cons_of_mem _ List.mem_cons_self)⟩
  rw [Formed.symbolic_exits]
  refine List.mem_flatMap.2 ⟨f, hf, ?_⟩
  rw [exits]
  unfold buildFn
  rw [entry]
  exact List.mem_map.2 ⟨(rows, x), List.mem_filterMap.2 ⟨e, he, made⟩, rfl⟩

theorem transfer_forwards (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (hf : f ∈ (R.source src).fns) (he : e ∈ exitEdges (R.params src) (R.stateParams src) (R.source src) f)
    (exit : e.exit = some ex) (called : e.call = some c) (leaves : AllLeave c.after) {s0 s : Tree}
    (stands : stmtAt f.body e.src.pos = some s0) (rowed : TransferRow f e.src s0 s)
    (result : ((R.stateParams src).declared f.name).map (·.resultTy) = some ty) : Forwards ex ty c.info := by
  obtain ⟨st, state⟩ := reached_state accepts reads hf (pt := e.src)
    (List.contains_iff_mem.1 (List.mem_filter.1 he).2)
  obtain ⟨mem, ending⟩ := Formed.exit_edge he
  have row := (Formed.edge_at _ _ _ _ mem).1
  have phase : e.src.phase = 0 ∨ e.src.phase = 11 ∨ e.src.phase = 16 := by
    rcases rowed with ⟨⟨at_, _⟩ | ⟨at_, _⟩ | ⟨at_, _⟩, other⟩ | ⟨at_, _⟩
    · exact .inl at_
    · exact .inr (.inl at_)
    · exact absurd at_ other
    · exact .inr (.inr at_)
  have delivers := (edge_delivery (prior := fun _ => True) accepts reads laws hf (.inr he) state stands
    (row_exit stands e row ex exit) result (fun h => by rw [h] at exit; cases exit) (.inl ending)).2
    fun done_ => by
      unfold FinishingAt RootTypes.Finishing at done_
      omega
  rw [called] at delivers
  rcases delivers with forward | ⟨k, fs, made, _⟩
  · exact forward
  · obtain ⟨root, eq⟩ := leaves _ made
    cases eq

/-- A row that transfers has a continuation for its call, whose only way on is to
an end of its function that names what the call returns. -/
theorem transfer_row (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    {p : SourcePt} (caller : p.caller = none) {st : State (R.setting src)}
    (state : R.stateAt src (SPt.of p) = some st) {act : ActId} {reach : StrandReach} {store store' : Store}
    {events : List RowEvent} {entry : SourcePt} {args : List (String × Held)}
    {rel : List (Place × (Owned → List ObjId))}
    (ran : execRow reach (Code.rowAt (R.code src) p act) store [] = .ok store' events (.tail entry args rel)) :
    ∃ f ∈ (R.source src).fns, p.fn = f.name ∧ ∃ q before info post, ∃ x ∈ (R.symbolic src).exits,
      x.point.fn = f.name ∧ SymCode.into (R.symbolic src) q = .continuation (SPt.of p) before info [] ∧
      SymCode.into (R.symbolic src) x.point = .step q post ∧ AllLeave post ∧ Formed.Rootless before ∧
      ∀ ty, ((R.stateParams src).declared f.name).map (·.resultTy) = some ty →
        Forwards (⟨x.value, x.info⟩ : SymExit) ty info := by
  obtain ⟨f, hf, named, s0, stands, fired⟩ := EntryCalls.row_fired accepts reads caller state
    (EntryRows.source_begins (ph := 0) caller (by exact fun no => no) ran)
  obtain ⟨_, s, e, rowed, joins, kind, at_, transfers⟩ := fired
  obtain ⟨ck, kids, _, resolved⟩ := id transfers
  obtain ⟨ck0, own, same⟩ := EntryCalls.rowCall_own rowed.rewritten.carries at_ kids
  have alike : resolveCall (R.params src) (R.source src) (.node "call" ck0) =
      resolveCall (R.params src) (R.source src) (.node "call" ck) := by
    simp only [resolveCall, Tree.kids, same.2]
  obtain ⟨p', before, info, listed, fn', pos', -⟩ := EntryCalls.owed_of_written accepts.complete.2.1 hf stands own
    (.inl ⟨_, alike.trans resolved⟩)
  obtain ⟨_, _, _, ⟨dc, _, given⟩, ed, he, src_, acts, c, called, infoEq, leaves⟩ :=
    EntryCalls.transfer_edge reads caller hf named stands rowed kind at_ transfers listed fn' pos' (.inr joins)
  obtain ⟨ex, exit⟩ := Option.isSome_iff_exists.1 (Formed.exit_edge he).2
  obtain ⟨x, hx, fn, names, into, step⟩ := transfer_exit reads hf he exit called
  subst src_
  refine ⟨f, hf, named, ed.callPoint, before, info, c.after, x, hx, fn, ?_, step, leaves, given.rootless, ?_⟩
  · rw [acts, infoEq]
    exact into
  · intro ty result
    rw [names, infoEq]
    exact transfer_forwards accepts reads laws hf he exit called leaves stands rowed result

end Kernel.DescribeProof.CalleeEnds
