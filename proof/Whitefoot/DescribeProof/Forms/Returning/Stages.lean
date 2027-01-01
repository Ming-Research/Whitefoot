module

public import Whitefoot.DescribeProof.Forms.ListStages
public import Whitefoot.DescribeProof.Forms.PartMoves
public import Whitefoot.DescribeProof.Forms.Returning.Lists
public import Whitefoot.DescribeProof.Forms.Returning.Successor

/-!
# The first row of a returned list (part L8, #2124)

A return whose result list holds a call or makes a handle evaluates each of its
expressions in a row of its own [GRAM-13]. The first, where it moves no part and
is itself no call and no handle, is of the returning group: its row evaluates the
expression and writes the value into the slot `#list0`, which no act names, and
the edge has the evaluation's acts. The next row reads that value under
the name the evaluation gave it (`stage_opens`).
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open DescribeProof DescribeProof.Formed

/-- An expression with acts of its own calls no function of the source. -/
theorem no_call {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {rd : ActReads σ}
    {truth : σ.Ty} {fuel : Nat} {tag : String} {e : Tree} {r : List (Act σ) × String}
    (gives : exprActs prm sp src rd truth fuel tag e = some r) : callOf prm src e = none := by
  unfold callOf
  split
  · rename_i ck kids
    split
    · rfl
    · split
      · rename_i callee resolved
        exfalso
        unfold exprActs at gives
        exact absurd gives (by simp [kids, resolved])
      · rfl
  · rfl

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
  {st0 : State (R.setting src)} {inputs : SValuation → Prop}

/-- **The first row of a returned list whose first expression is evaluated where
it stands.** No reference selects a place of its slot (`apart`), and the state
has no root of that name (`off`). -/
theorem stage_opens (h : Here R src m prior s f strand fn s0 st0 inputs) {w : Witness R} {permits : HostPermits}
    (premises : DescribePremises w permits src env entryStart received)
    (expressions : ExpressionsTake R src env entryStart m prior)
    {es : List Tree} {e : Tree} (first : f.point.phase = 0)
    (stage : listStage? (R.params src) (R.source src) f.point.fn s0.stmt f.point.phase = some (es, 0, false))
    (at_ : es[0]? = some e) (whole : partMove? (scopeAt fn f.point.pos) (.node "return_stmt" [e]) = none)
    (object : objectOf (R.params src) (R.source src) e = none) (inside : (f.point.pos, e) ∈ typedExprs fn)
    (ordinary : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name e = none)
    (value : borrowedOutright e = none)
    (apart : ReturnSlotsUnselected m strand.reach (Code.rowAt (R.code src) f.point f.act) f.readAct [s!"#list{0}"])
    (off : ¬ HasRoot st0 s!"#list{0}") (jumps : PlainJump R src m f strand) :
    Does strand.reach
      (WentWithSlots R src m prior s f st0 inputs strand.reach
        (symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point))
      (R.SiteReached src) (Code.rowAt (R.code src) f.point f.act) m.store [] := by
  rcases h.source_or_blocked (by rw [first]; decide) jumps with ⟨role, row⟩ | blocked
  rotate_left
  · exact blocked _ _
  obtain ⟨pi, info, stmt, scope, fuels, _⟩ := position_info h.stands
  obtain ⟨some_, coded, _⟩ := h.listed premises.accepts premises.reads
  obtain ⟨is, from_⟩ := stage_phase stage
  have stages : symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point =
      listEdges (R.params src) (R.stateParams src) (R.source src) fn f.point
        (actReads (R.params src) (R.stateParams src) (R.source src) fn f.point) (s0.stmt.tokens.length * 4 + 8) es 0
        false := by
    unfold symEdgesOf
    simp only [h.stands, ← h.named, stage]
    rfl
  have names : (actReads (R.params src) (R.stateParams src) (R.source src) fn f.point).names =
      scopeAt fn f.point.pos := rfl
  cases gives : exprActs (R.params src) (R.stateParams src) (R.source src)
      (actReads (R.params src) (R.stateParams src) (R.source src) fn f.point) (R.setting src).truth
      (s0.stmt.tokens.length * 4 + 8) s!"{f.point.pos}.{f.point.phase} {"value"}" e with
  | none =>
    refine absurd ?_ some_
    rw [stages]
    unfold listEdges
    simp only [at_, names, listedItem, whole, ordinary, object, gives]
  | some found =>
    obtain ⟨acts, x⟩ := found
    have after : afterListed es.length 0 = 17 ∨ leavePhase 0 ≤ afterListed es.length 0 := by
      unfold afterListed
      split <;> decide
    have edges : symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point =
        [{ src := f.point, k := 0, dst := { f.point with phase := afterListed es.length 0 }, passed := [], acts }] := by
      rw [stages]
      unfold listEdges
      simp only [at_, names, listedItem, whole, ordinary, object, gives, List.append_nil]
      exact stage_edge h.caller h.stands info (by rw [stmt]; exact is)
        (by rw [stmt]; exact statement_grown premises.reads h.mem h.stands) from_ after []
    have holds : Code.rowAt (R.code src) f.point f.act =
        withExpr (R.params src) (R.source src) f.readAct (scopeAt fn f.point.pos) (s0.stmt.tokens.length * 4 + 8) e
          fun v => .write (Place.binding f.readAct s!"#list{0}") v
            (.finish (.goto { f.point with phase := afterListed es.length 0 })) := by
      rw [row, ← h.own]
      unfold sourceRowOf sourceRowWith
      simp only [h.caller, h.fn_, info, stmt, stage]
      unfold listRow
      simp only [at_, scope, fuels, listedItem, whole, no_call gives, no_instance gives f.point.fn none, object]
      exact congrArg (fun c => withExpr (Q := SourcePt) (R.params src) (R.source src) f.readAct (scopeAt fn f.point.pos)
        (s0.stmt.tokens.length * 4 + 8) e fun v => .write (Place.binding f.readAct s!"#list{0}") v
          (.finish (.goto { fn := f.point.fn, pos := f.point.pos, phase := afterListed es.length 0, caller := c })))
        h.caller
    have rootless : Rootless acts := expr_rootless gives
    have edge : OnEdge R src f st0 acts := by
      obtain ⟨acts', begins, _, there⟩ := coded _ (by rw [edges]; exact List.mem_singleton.2 rfl)
      obtain ⟨after, same⟩ := begins.2 rfl
      rw [same] at there
      exact ⟨after, there⟩
    have formed : st0.actsFormed acts = true := by
      obtain ⟨after, there⟩ := edge
      have all := h.formed _ there
      rw [actsFormed_append, Bool.and_eq_true] at all
      exact all.1
    have reads : (s0.stmt, actReads (R.params src) (R.stateParams src) (R.source src) fn f.point,
        s0.stmt.tokens.length * 4 + 8, f.point.pos, id) ∈
          rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point := by
      unfold rowReads
      rw [h.stands]
      exact List.mem_append_left _ List.mem_cons_self
    have stood := Stood.start (m := m) (prior := prior) (s := s) (f := f) (st0 := st0) (strand := strand)
      premises.validity
    rw [holds] at stood
    rw [edges, holds]
    refine does_expr (a := R.reading src m prior s f) (done := []) expressions role h.ready h.at_ h.fn_ reads inside .plain gives
      h.along edge stood (fun borrow => absurd value borrow) ?_
    intro v b out acc along _ stood value
    refine does_slots (s := s) h.reach_plain apart [(s!"#list{0}", v)]
      (next := .finish (.goto { f.point with phase := afterListed es.length 0 }))
      (fun p mem => by rw [List.mem_singleton.1 mem]; exact List.mem_singleton.2 rfl) stood.path
      fun t more _ beside written same => ?_
    have absent : ∀ r ∈ (st0.applyAll acts).roots, r.1 ≠ s!"#list{0}" := fun r mem is =>
      listed_off rootless off ⟨r, mem, is⟩
    have valid : ValidAs m s f.readAct (acc ++ more) (st0.applyAll acts) b := by
      intro r mem
      refine (stood.valid r mem).trans (same (.binding f.readAct r.1) ?_).symm
      intro x inside is
      exact absent r mem ((Root.binding.inj is).2.trans (List.mem_singleton.1 inside))
    have left : RowLeaves m s f.readAct (acc ++ more) t (st0.applyAll acts) b [] [s!"#list{0}"] [] :=
      ⟨by rw [List.append_nil]; exact valid, beside, fun x mem => .inr (by
        rw [List.mem_singleton.1 mem]
        exact ⟨list_reserved 0, absent⟩), fun _ _ no => by cases no⟩
    refine does_finish ⟨_, List.mem_singleton.2 rfl, rfl, rfl, opens_none rootless.within.unopened, h.caller, acts, [], [], [],
      [s!"#list{0}"], b, out, {
        acts := ⟨[], (List.append_nil _).symm, .refl _⟩
        early := fun _ mem => (rootless.within.leaves mem).elim
        leaves := fun _ root _ eq => (rootless.within.leaves (root := root) (by rw [eq]; simp)).elim
        extras := fun _ h => by cases h
        bound := fun _ mem => by cases mem
        leads := .inl ⟨.inl rfl, rfl⟩
        hidden := fun _ mem => by cases mem
        along
        places := fun r => (acts_keep premises.laws along.taken h.wellFormed formed along.admits).2.2 r
          (unplaced rootless r)
        left }, ?_⟩
    intro u admitted covers
    have put : t.get? (listSlot f.readAct 0) = some v := by
      apply written s!"#list{0}" v
      · intro p mem _
        rw [List.mem_singleton.1 mem]
      · exact .inl List.mem_cons_self
    have name : (listedValues (R.params src) (R.stateParams src) (R.source src) fn.name f.point.pos (scopeAt fn f.point.pos) es)[0]? =
        some x := by
      rw [ListStage.listed_name _ _ _ _ _ _ at_, expr_named gives, first]
      simp [listedItem, ListedItem.produces, whole, ordinary, object]
    refine ListStage.after (b := { b with store := t }) (next := st0.applyAll acts)
      (v := u) (ph := afterListed es.length 0) h premises.reads stage after ?_
    rw [ListStage.finished_count (List.getElem?_eq_some_iff.mp at_).1]
    exact ListStage.Recorded.finish (fun _ lt => absurd lt (Nat.not_lt_zero _)) name put
      (value u admitted covers).1

end FormsProof

end Kernel
