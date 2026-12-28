import Whitefoot.DescribeProof.Forms.ObjectStatements
import Whitefoot.DescribeProof.Forms.SharingHead
import Whitefoot.DescribeProof.Forms.SharingJumps
import Whitefoot.DescribeProof.Forms.StartGoes

/-!
# The source expression behind a sharing row (part L8, #2123)

A return of several expressions on one row needs ordinary evaluation acts
for every expression. Neither making a handle nor launching a call has such
acts. A list with a separate row per expression goes through `SharingHead.listed`.
-/

namespace Kernel.FormsProof

open DescribeProof DescribeProof.Formed

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source}
  {fn : SourceFn} {pt : SourcePt} {s0 e : Tree} {pi : PosInfo} {rd : ActReads σ} {fuel : Nat}
  {written : Tree → Tree} {gone : List String}

private theorem sharing_single {name : String} {pos : SPos} {t : Tree}
    (kind : t.prod = "return_stmt") (mem : e ∈ rowExprs t)
    (makes : (∃ op args, objectOf prm src e = some (op, args)) ∨
      ∃ callee args, spawnOf prm src e = some (callee, args))
    (edge : stmtEdges prm sp src fn { fn := name, pos, phase := 0 } t rd fuel ≠ []) :
    t.kids.filter (·.prod == "expr") = [e] := by
  have absent : ∀ tag, exprActs prm sp src rd σ.truth fuel tag e = none := by
    intro tag
    rcases makes with ⟨op, args, made⟩ | ⟨callee, args, spawn⟩
    · exact object_no_value made σ.truth tag
    · obtain ⟨ck, _, kids, _, resolved, _⟩ := start_call spawn
      simp only [exprActs, kids, resolved]
  have test : testKind? t = none := by simp [testKind?, valueForm?, kind]
  rw [SourceStarts.return_rows kind] at mem
  cases es : t.kids.filter (·.prod == "expr") with
  | nil => rw [es] at mem; cases mem
  | cons x xs =>
    rw [es] at mem
    cases xs with
    | nil => rw [List.mem_singleton.1 mem]
    | cons y ys =>
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 mem
      have pair : (e, i) ∈ (x :: y :: ys).zipIdx := List.mk_mem_zipIdx_iff_getElem?.2 hi
      exfalso
      apply edge
      simp only [stmtEdges, early0, test, Option.getD_none, kind, es, ↓reduceIte]
      split
      · next parts eq =>
        obtain ⟨v, value⟩ := mapM_some _ _ _ eq _ pair
        simp only [absent, reduceCtorEq] at value
      · rfl

/-- A second row may change all the arguments. The original return still
has just one expression because replacing operands preserves the list length. -/
theorem OpenAt.sharing_kids (row : OpenAt prm sp src fn pt s0 pi rd fuel written gone)
    (grown : Grown s0.stmt) (form : s0.stmt.prod = "let_stmt" → formOf s0.stmt = none)
    (mem : e ∈ rowExprs pi.stmt) (makes : (∃ op args, objectOf prm src e = some (op, args)) ∨
      ∃ callee args, spawnOf prm src e = some (callee, args))
    (edge : stmtEdges prm sp src fn { fn := pt.fn, pos := pt.pos, phase := 0 } pi.stmt rd fuel ≠ []) :
    ∃ original, RowKids original s0.stmt := by
  have single := fun ret => sharing_single ret mem makes edge
  rcases row.either with ⟨_, _, _, same, _⟩ | ⟨mv, _, moved, _, _, same, _⟩
  · rw [same] at mem single
    exact ⟨e, row_kids grown form mem single⟩
  · by_cases ret : s0.stmt.prod = "return_stmt"
    · have one := single (row.kind.trans ret)
      rw [same] at one
      obtain ⟨original, _, back, _⟩ := SourceStarts.moved_return moved ret one
      refine ⟨original, row_kids grown form ?_ (fun _ => back)⟩
      rw [SourceStarts.return_rows ret, back]
      exact List.mem_singleton.2 rfl
    · obtain ⟨original, inside⟩ := List.exists_mem_of_ne_nil _ (SourceStarts.moved_rows moved)
      exact ⟨original, row_kids grown form inside (fun eq => absurd eq ret)⟩

/-- Both kinds of call use the same written argument positions, including
when a first row moved parts of the arguments to temporary bindings. -/
theorem sharing_expression {R : Reader} {source : SourceProgram} {env : Env} {start : EntryStart}
    {received : start.Formed} {w : Witness R} {permits : HostPermits} {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt}
    {st0 : State (R.setting source)} {inputs : SValuation → Prop} {reads : ActReads (R.setting source)}
    (h : DescribePremises w permits source env start received)
    (free : RaceFreeRuns (R.started source start received) env)
    (so : DescribedSoFar (R := R) source env start received m prior)
    (others : OthersKeep R source env m prior) (expressions : ExpressionsTake R source env start m prior)
    (writes : WritesTake R source env start m prior)
    (H : Here R source m prior s f strand fn s0 st0 inputs)
    (row : OpenAt (R.params source) (R.stateParams source) (R.source source) fn f.point s0 pi reads fuel written gone)
    (mem : e ∈ rowExprs pi.stmt)
    (makes : (∃ op args, objectOf (R.params source) (R.source source) e = some (op, args)) ∨
      ∃ callee args, spawnOf (R.params source) (R.source source) e = some (callee, args))
    (form : s0.stmt.prod = "let_stmt" → formOf s0.stmt = none)
    (delivers : DeliveriesStay fn f.point.pos) : SharingRow R source env m prior s f strand := by
  have edge := row.some_ (H.listed h.accepts h.reads).1
  rw [opening_at H] at edge
  obtain ⟨original, kids⟩ := row.sharing_kids (grown_at h.reads H.mem H.stands) form mem makes edge
  rcases makes with ⟨op, args, made⟩ | ⟨callee, args, spawn⟩
  · have reach := newest_reached so.execution
    exact object_goes h H row kids mem made delivers (machine_plain h free reach) free reach others expressions writes
  · exact start_goes h H row kids mem spawn free so.execution others expressions writes

end Kernel.FormsProof
