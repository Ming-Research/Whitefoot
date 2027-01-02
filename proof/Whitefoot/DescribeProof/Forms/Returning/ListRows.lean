module

public import Whitefoot.DescribeProof.Forms.Returning.ListOrigin
public import Whitefoot.DescribeProof.Forms.Returning.Ordinary
public import Whitefoot.DescribeProof.Forms.Returning.Occupied
public import Whitefoot.DescribeProof.Forms.Returning.Stored

/-!
# Returning multiple values in one row or from saved slots (#2124)

The field equations come from the original expressions. At phase 17 the
row uses only the count of expressions, since earlier rows saved the values.
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof DescribeProof.RootTypes

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
  {st0 : State (R.setting src)} {inputs : SValuation → Prop}

theorem Here.several_step (h : Here R src m prior s f strand fn s0 st0 inputs)
    (premises : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (m :: prior))
    (expressions : ExpressionsTake R src env start m prior) (writes : WritesTake R src env start m prior)
    {pi : PosInfo} {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree}
    (read : ReadAt (R.params src) (R.stateParams src) (R.source src) fn f.point s0 pi rd fuel written)
    (statement : RootTypes.rowStmt fn f.point.pos s0 = pi.stmt)
    (phase : f.point.phase = 0) (first : rd = actReads (R.params src) (R.stateParams src) (R.source src) fn f.point)
    (kind : pi.stmt.prod = "return_stmt") {es : List Tree} (listed : pi.stmt.kids.filter (·.prod == "expr") = es)
    (many : es.length ≠ 1) (values : ∀ e ∈ s0.stmt.kids.filter (·.prod == "expr"), borrowedOutright e = none)
    (jumps : PlainJump R src m f strand) : ReturningStep R src m prior s f strand fn st0 inputs := by
  have original := read.kind.symm.trans kind
  have owned := h.stored_results premises free (newest_reached ex)
  obtain ⟨same, eq⟩ := read.whole phase
  have exprs : s0.stmt.kids.filter (·.prod == "expr") = es := by rw [← same, listed]
  refine h.returning_statement premises free ex expressions writes read (.inl statement) phase (.inl rfl)
    (.inl original) jumps fun _ ret row begun => several_takes ret row kind listed
      (fun e is => many (by rw [is]; rfl)) ?_ (fun _ _ => by rw [eq]; exact .plain) (fun e mem => values e (by rw [exprs]; exact mem)) ?_ owned begun
  · intro e mem
    rw [eq, id_eq]
    exact h.return_typed premises.accepts premises.reads original (by rw [exprs]; exact mem)
  · intro count d decl
    rw [first]
    exact return_fields premises.reads.types premises.reads.places h.mem
      (h.listed premises.accepts premises.reads).2.2 h.stands original exprs many count decl

private theorem return_count (reads : R.Reads src) (hf : fn ∈ (R.source src).fns)
    {pos : SPos} (hs : stmtAt fn.body pos = some s0) (kind : s0.stmt.prod = "return_stmt") :
    ((RootTypes.rowStmt fn pos s0).kids.filter (·.prod == "expr")).length =
      (s0.stmt.kids.filter (·.prod == "expr")).length := by
  cases moves : partMove? (scopeAt fn pos) s0.stmt with
  | none => rw [rowStmt_none moves]
  | some m =>
    have root := root_of (stmt_derived reads hf hs)
    obtain ⟨_, es, stmt, _, all⟩ := partMove_restored moves fun e he => row_written root he
    rw [rowStmt_some moves, stmt, SourceStarts.return_refill kind]
    exact SourceStarts.refill_count (is := (·.prod == "expr")) s0.stmt.kids es fun e he => by
      simpa using all e he

theorem Here.listed_step (h : Here R src m prior s f strand fn s0 st0 inputs)
    (premises : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (now : R.Described src env start (m :: prior))
    (expressions : ExpressionsTake R src env start m prior) (writes : WritesTake R src env start m prior)
    {pi : PosInfo} {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree}
    (read : ReadAt (R.params src) (R.stateParams src) (R.source src) fn f.point s0 pi rd fuel written)
    (statement : RootTypes.rowStmt fn f.point.pos s0 = pi.stmt ∨
      f.point.phase = 17 ∧ (stagedList? (R.params src) (R.source src) fn.name s0.stmt).isSome = true ∧ pi.stmt = s0.stmt)
    (phase : f.point.phase = 17)
    {es : List Tree} (exprs : s0.stmt.kids.filter (·.prod == "expr") = es)
    (arrivals : ListStage.ListArrivals R src env start received fn f.point.pos es s)
    (jumps : PlainJump R src m f strand) : ReturningStep R src m prior s f strand fn st0 inputs := by
  have ex := so.execution
  have occupied := ListStage.occupied_of_arrivals premises free arrivals so now h.ready h.named rfl h.caller
  rw [phase] at occupied
  simp only [ListStage.count, ↓reduceIte] at occupied
  obtain ⟨original, count⟩ := h.packing_return premises.accepts premises.reads premises.laws phase
  have kind := read.kind.trans original
  rw [exprs] at count
  have many : es.length ≠ 1 := by omega
  have same : (pi.stmt.kids.filter (·.prod == "expr")).length = es.length := by
    rcases statement with eq | ⟨_, _, eq⟩
    · rw [← eq, return_count premises.reads h.mem h.stands original, exprs]
    · rw [eq, exprs]
  have plain := reached_plain premises free (newest_reached ex)
  have owned := h.stored_results premises free (newest_reached ex)
  refine h.returning_statement premises free ex expressions writes read statement phase (.inr (.inr rfl))
    (.inl original) jumps fun _ ret row begun => listed_takes ret row kind rfl
      (fun e is => many (by rw [← same, is]; rfl)) ?_
      (fun i => return_slot_free premises plain (list_reserved i)) (h.list_off premises)
      (fun _ _ at_ _ got => h.list_content phase original at_ got) owned ?_ begun
  · rw [same]
    simp [listNames, h.stands, exprs, listedValues]
  · intro ws len count got ty decl
    exact h.list_packed premises.accepts premises.reads original exprs many occupied
      (len.trans same) count got decl

end Kernel.FormsProof
