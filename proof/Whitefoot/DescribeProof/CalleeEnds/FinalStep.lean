module

public import Whitefoot.DescribeProof.CalleeEnds.Following

/-!
# The final transfer of an activation (part L8, #2189)

The exit table records an ordinary step, either from the statement
itself or from the continuation of a call made on its final row.
-/

@[expose] public section


namespace Kernel.DescribeProof.CalleeEnds

open FormsProof

variable {R : Reader} {src : SourceProgram} {f : SourceFn} {p q : SPt}
  {prior : SValuation → Prop} {ex : SymExit} {ty : (R.setting src).Ty}
  {x : ExitPoint (R.setting src)}

theorem exit_table (reads : R.Reads src) (hf : f ∈ (R.source src).fns)
    (hx : x ∈ (R.symbolic src).exits) (fn : x.point.fn = f.name) :
    ∃ e ∈ Formed.exitEdges (R.params src) (R.stateParams src) (R.source src) f,
      ∃ table, e.exitPoints = some (table, x) := by
  rw [Formed.symbolic_exits] at hx
  obtain ⟨g, hg, hx⟩ := List.mem_flatMap.1 hx
  obtain ⟨settled, eq⟩ := Formed.part_exits R src g
  rw [eq] at hx
  obtain ⟨sig, entry, _⟩ := reads.entry g hg
  obtain ⟨e, he, atFn, _⟩ := exits_at entry hx
  obtain ⟨_, gfn, _⟩ := Formed.edge_at _ _ _ g (Formed.exit_edge he).1
  obtain rfl : g = f := Formed.same_of_nodup_map reads.functionKeys g hg f hf
    (gfn.symm.trans (atFn.symm.trans fn))
  unfold buildFn at hx
  rw [entry] at hx
  obtain ⟨⟨table, y⟩, mem, rfl⟩ := List.mem_map.1 hx
  obtain ⟨edge, member, made⟩ := List.mem_filterMap.1 mem
  exact ⟨edge, member, table, made⟩

theorem traced_final_step (covered : StepStaysCovered) (accepts : R.Accepts src) (reads : R.Reads src)
    (laws : StateLaws (R.setting src)) (sound : DerivesSound (R.setting src) (R.derives src))
    (hf : f ∈ (R.source src).fns) (result : ((R.stateParams src).declared f.name).map (·.resultTy) = some ty)
    {strand : StrandId} {act : ActId} {ms : List (Machine SourcePt)} {a : ArrivalAt (R.setting src)}
    (trace : R.Traced src strand act ms q a prior) {acts : List (Act (R.setting src))}
    (rule : SymCode.into (R.symbolic src) q = .step p acts)
    (supply : ∀ v st, Following R src f ex ty p v → stateAt (R.symbolic src) (R.derives src) p = some st →
      Supplies st v ex ty acts) {T : State (R.setting src)}
    (state : stateAt (R.symbolic src) (R.derives src) q = some T) : ExitValue T prior ex ty := by
  induction trace with
  | entry _ _ _ _ into _ _ _ => cases rule.symm.trans into
  | along ms y z a b before after prev step run _ =>
    obtain ⟨settled, sig, entry, _, P, _⟩ := RootTypes.part_placed R src accepts reads laws hf
    obtain ⟨u, v, hu, _, cov, _⟩ := covered _ _ _ _ _ _ laws sound accepts.headers P.formed run
    have same := Option.some.inj (hu.symm.trans state)
    subst u
    have recvs : Receives (fun x xs => x = p ∧ xs = acts) (SymCode.into (R.symbolic src) z) := by
      rw [rule]
      exact ⟨rfl, rfl⟩
    obtain ⟨xs, st, next, out, at_, taken, goes⟩ := arriving_of_step step
    refine arriving_value laws P.formed P.wf recvs at_ taken goes state ⟨v, cov⟩ ?_
    rintro ⟨rfl, rfl⟩
    exact supply _ _ (following_trace covered accepts reads laws sound hf result prev) at_
  | returned _ _ _ _ _ _ _ _ _ _ _ back _ _ =>
    cases back with
    | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ into => cases rule.symm.trans into
  | later _ _ _ _ _ _ ih => exact ih rule state
  | settles _ _ _ _ _ _ _ _ _ _ _ ih => exact ih rule state

theorem final_step (covered : StepStaysCovered) (accepts : R.Accepts src) (reads : R.Reads src)
    (laws : StateLaws (R.setting src)) (sound : DerivesSound (R.setting src) (R.derives src))
    (hf : f ∈ (R.source src).fns) (result : ((R.stateParams src).declared f.name).map (·.resultTy) = some ty)
    {strand : StrandId} {m atEnd : Machine SourcePt} {ms : List (Machine SourcePt)}
    {frame : Frame SourcePt} {rs : List Owned} {a : ArrivalAt (R.setting src)}
    (trace : R.ExitTrace src m ms strand frame rs atEnd q a prior) {acts : List (Act (R.setting src))}
    (rule : SymCode.into (R.symbolic src) q = .step p acts)
    (supply : ∀ v st, Following R src f ex ty p v → stateAt (R.symbolic src) (R.derives src) p = some st →
      Supplies st v ex ty acts) {T : State (R.setting src)}
    (state : stateAt (R.symbolic src) (R.derives src) q = some T) : ExitValue T prior ex ty := by
  rcases trace with trace | direct
  · exact traced_final_step covered accepts reads laws sound hf result trace rule supply state
  obtain ⟨_, _, _, _, _, _, _, _, point, _, _, _, _, _, _, _, _, prev, _, _, _, _, _, back,
    suffix, st, into, at_, taken⟩ := direct
  cases rule.symm.trans into
  have run : R.Run src q a prior :=
    SymRun.step _ _ _ _ _ _ _ _ into at_ (return_run (traced_run prev) back) taken
  obtain ⟨settled, sig, entry, _, P, _⟩ := RootTypes.part_placed R src accepts reads laws hf
  obtain ⟨u, v, hu, _, cov, _⟩ := covered _ _ _ _ _ _ laws sound accepts.headers P.formed run
  have same := Option.some.inj (hu.symm.trans state)
  subst u
  have recvs : Receives (fun x xs => x = p ∧ xs = acts) (SymCode.into (R.symbolic src) q) := by
    rw [into]
    exact ⟨rfl, rfl⟩
  refine arriving_value laws P.formed P.wf recvs at_ taken (.step into) state ⟨v, cov⟩ ?_
  intro _
  exact supply _ _ (following_return accepts reads laws hf
    (following_trace covered accepts reads laws sound hf result prev) back) at_

/-- The declaration fixes the type, and the traced rows supply both
the typed value and the variant recorded at this particular exit. -/
theorem traced_exit_value (covered : StepStaysCovered) (accepts : R.Accepts src) (reads : R.Reads src)
    (laws : StateLaws (R.setting src)) (sound : DerivesSound (R.setting src) (R.derives src))
    (hf : f ∈ (R.source src).fns) (result : ((R.stateParams src).declared f.name).map (·.resultTy) = some ty)
    (hx : x ∈ (R.symbolic src).exits) (fn : x.point.fn = f.name)
    {strand : StrandId} {m atEnd : Machine SourcePt} {ms : List (Machine SourcePt)}
    {frame : Frame SourcePt} {rs : List Owned} {a : ArrivalAt (R.setting src)}
    (trace : R.ExitTrace src m ms strand frame rs atEnd x.point a prior) {T : State (R.setting src)}
    (state : stateAt (R.symbolic src) (R.derives src) x.point = some T) :
    ExitValue T prior ⟨x.value, x.info⟩ ty := by
  obtain ⟨e, he, table, made⟩ := exit_table reads hf hx fn
  obtain ⟨settled, sig, entry, _, P, _⟩ := RootTypes.part_placed R src accepts reads laws hf
  have listed : ∀ item ∈ table, SymCode.into (R.symbolic src) item.1 = item.2 := by
    intro item mem
    apply P.into item
    rw [Formed.buildFn_table _ _ _ _ _ entry]
    exact List.mem_append_right _ (List.mem_flatMap.2 ⟨(table, x), List.mem_filterMap.2 ⟨e, he, made⟩, mem⟩)
  obtain ⟨mem, ending⟩ := Formed.exit_edge he
  obtain ⟨row, named, caller, _⟩ := Formed.edge_at _ _ _ _ mem
  obtain ⟨s, stands⟩ : ∃ s, stmtAt f.body e.src.pos = some s := by
    cases h : stmtAt f.body e.src.pos with
    | none => simp [symEdgesOf, h] at row
    | some s => exact ⟨s, rfl⟩
  unfold SymEdge.exitPoints at made
  obtain ⟨out, exit, eq⟩ := Option.map_eq_some_iff.1 made
  have record := row_exit stands e row out exit
  have give : ∀ v st, ReadyValue R src f out ty (SPt.of e.src) v →
      stateAt (R.symbolic src) (R.derives src) (SPt.of e.src) = some st →
      Delivers st v out ty e.acts e.call := by
    intro v st ready at_
    exact (edge_delivery (prior := v) accepts reads laws hf (.inr he) at_ stands record result
      (fun h => by rw [h] at exit; cases exit) (.inl ending)).2
        (fun done_ => ready _ _ rfl named caller stands done_ record st at_)
  cases called : e.call with
  | none =>
    rw [called] at eq give
    cases eq
    exact final_step covered accepts reads laws sound hf result trace (listed _ List.mem_cons_self)
      (fun v st ih at_ => give v st ih.1 at_) state
  | some call =>
    rw [called] at eq give
    cases eq
    refine final_step covered accepts reads laws sound hf result trace
      (listed _ (List.mem_cons_of_mem _ List.mem_cons_self)) ?_ state
    intro v st ih at_
    refine ih.2 _ _ _ _ _ (listed _ List.mem_cons_self) ?_ _ at_
    intro u ready
    obtain ⟨base, atBase⟩ := reached_state accepts reads hf (pt := e.src)
      (List.contains_iff_mem.1 (List.mem_filter.1 he).2)
    rcases give u base ready atBase with forward | failed
    · exact .inl forward
    · exact .inr (.inr failed)

end Kernel.DescribeProof.CalleeEnds
