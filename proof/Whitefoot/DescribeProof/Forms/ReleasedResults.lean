module

public import Whitefoot.DescribeProof.Forms.ResumedRows

/-!
# The release of a call statement's results (part L8, #2122)

A call written as a statement of its own keeps its results in bindings the
construct table names. The statement's last row releases them and ends those
bindings with the edge to the next statement (`Here.results_released`). The
state has no root of such a binding (`results_apart`), so the edge has no act
for it, and the row owes the releases of no owner the state has.
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof DescribeProof.Formed

/-! ## The names of the results -/

section Names

open DescribeProof.RootTypes

theorem result_chars (i : Nat) : ("#" ++ s!"result{i}").toList =
    '#' :: 'r' :: (['e', 's', 'u', 'l', 't'] ++ (toString i).toList) := by
  show ("#" ++ ("result" ++ toString i)).toList = _
  rw [String.toList_append, String.toList_append, show "#".toList = ['#'] by decide,
    show "result".toList = ['r', 'e', 's', 'u', 'l', 't'] by decide] <;> rfl

theorem machine_heads : ∀ w ∈ machineWords, w.toList.head? = some '%' := by decide +kernel

theorem capture_seconds : ∀ w ∈ captureWords, w.toList[1]? ≠ some 'r' := by decide +kernel

/-- No root a state has is the binding of a call statement's result. -/
theorem result_apart {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
    {bound : List (String × Owned)} {f : SourceFn} (reads : StateReading src prm sp bound) (hf : f ∈ src.fns) {r : String}
    (known : Slot r ∨ Kinds f r) (i : Nat) (pos : SPos) : r ≠ hiddenName s!"result{i}" pos := by
  have word : ∀ {x : String} {q : SPos}, x ≠ "#" ++ s!"result{i}" → binderName x q ≠ hiddenName s!"result{i}" pos :=
    fun ne e => ne (binder_name e)
  rcases known with ⟨n, q, rfl⟩ | bind | ⟨y, _, rfl⟩ | ⟨w, hw, q, rfl⟩ | ⟨k, rfl⟩
  · refine word fun e => ?_
    have e := congrArg String.toList e
    rw [held_chars, result_chars] at e
    exact absurd (congrArg (fun l => l[1]?) e) (by simp)
  · rcases binding_root reads hf bind with param | ⟨x, q, rfl, kind⟩
    · exact param_binder reads hf param _ _
    · refine word fun e => ?_
      rcases kind with free | capture
      · exact free.1 (by rw [e, result_chars]; rfl)
      · exact capture_seconds x capture (by rw [e, result_chars]; rfl)
  · exact fun e => binder_no_referent _ _ _ e.symm
  · refine word fun e => ?_
    have head := machine_heads w hw
    rw [e, result_chars] at head
    exact absurd head (by simp)
  · exact constant_no_hidden _ _ _

theorem result_reserved (i : Nat) (pos : SPos) : ¬ OpenName (hiddenName s!"result{i}" pos) := by
  refine hidden_reserved (w := "#result") (by decide +kernel) ?_ pos
  rw [result_chars, show "#result".toList = ['#', 'r', 'e', 's', 'u', 'l', 't'] by decide +kernel]
  exact ⟨(toString i).toList, rfl⟩

theorem results_apart {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
    {st0 : State (R.setting src)} {inputs : SValuation → Prop} (h : Here R src m prior s f strand fn s0 st0 inputs)
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src)) (i : Nat) (pos : SPos) :
    ∀ y ∈ st0.roots, y.1 ≠ hiddenName s!"result{i}" pos := by
  intro r mem
  obtain ⟨wf, typed⟩ := (coded R src accepts reads laws h.mem).rows f.point h.named st0 h.state h.caller
  obtain ⟨ver, found⟩ := Option.isSome_iff_exists.1 (ExitProof.lookup_isSome_of_mem (b := r.2) mem)
  obtain ⟨ty, there⟩ := StateProof.Writes.version_typed wf found
  have want := typed r.1 ty (rootTyOf_some found there)
  refine result_apart reads h.mem ?_ i pos
  by_cases slot : Slot r.1
  · exact .inl slot
  · exact .inr (want.kind slot)

end Names

/-! ## The row -/

section Row

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
  {st0 : State (R.setting src)} {inputs held : SValuation → Prop} {a : ArrivalAt (R.setting src)} {pt : SourcePt}
  {pi : PosInfo} {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree} {acc : List RowEvent}

/-- A row that releases bindings of its own, which are no roots of the state,
and ends them with its edge. -/
theorem releasing_goes (row : AtPoint R src m s f st0 strand fn pt pi rd fuel) {target : Option Arrival}
    {names : List String} {walks : List (Owned → List ObjId)}
    (own : ∀ x ∈ names, ¬ OpenName x ∧ ∀ y ∈ st0.roots, y.1 ≠ x)
    (begun : Begun R src m prior s f st0 inputs strand fn pt pi acc a held) :
    Does strand.reach (Went R src m prior s f st0 inputs strand.reach (mkEdge fn pt [] 0 target [] none []))
      (R.SiteReached src)
      (edge (fun q _ => q) (R.params src) posInfo fn f.readAct pt.pos pt.phase [] target
        ((names.map (Place.binding f.readAct)).zip walks) names) a.store acc := by
  unfold edge
  cases h : target.map (throughCompletion fn.body pt.pos pt.phase) with
  | none => exact does_outside fun owner => absurd owner normalExit_apart
  | some q =>
    obtain ⟨⟨pos, phase⟩, passed⟩ := q
    obtain ⟨gone, goneEq⟩ : ∃ gone, leavingRootsBy posInfo fn pt.pos pt.phase pos phase [] = gone := ⟨_, rfl⟩
    obtain ⟨e, he⟩ : ∃ e : SymEdge (R.setting src), e =
      { src := pt, k := 0, dst := { fn := pt.fn, pos, phase }, passed,
        acts := [] ++ (leavingRootsBy posInfo fn pt.pos pt.phase pos phase []).map Act.leave, owns := [] } := ⟨_, rfl⟩
    have mem : e ∈ mkEdge fn pt [] 0 target [] none [] := by
      unfold mkEdge
      rw [h]
      exact List.mem_singleton.2 he
    have acts : e.acts = [] ++ (([] : List String) ++ gone).map Act.leave := by
      subst goneEq
      subst he
      rfl
    have owed : ∀ rel, (∀ x ∈ rel, ∃ n ∈ names ++ gone, x.1 = Place.binding f.readAct n) →
        owedConsumes strand.reach (endedIn (st0.applyAll e.acts) f.readAct
          ((names ++ gone).map (Root.binding f.readAct))) ([] ++ rel) = owedConsumes strand.reach [] [] := by
      intro rel ofGone
      refine owed_first strand.reach (fun _ mem => by cases mem) fun x mem => ?_
      obtain ⟨n, hn, eq⟩ := ofGone x mem
      refine ⟨n, hn, by rw [eq]; rfl, fun y hy => ?_⟩
      rw [acts] at hy
      obtain ⟨before, off⟩ := left_roots hy
      rcases List.mem_append.1 hn with hn | hn
      · exact (own n hn).2 y before
      · exact fun same => off (List.mem_append_right _ (same ▸ hn))
    have went : ∀ c, Leads names gone { fn := fn.name, pos, phase } c →
        leftOwed strand.reach (st0.applyAll e.acts) f.readAct c = owedConsumes strand.reach [] [] →
        Went R src m prior s f st0 inputs strand.reach (mkEdge fn pt [] 0 target [] none []) a.store acc c := by
      intro c leads same
      refine ⟨e, mem, by rw [he], by rw [he], DescribeProof.Formed.within_nil.opens acts, [], names, [], gone, [], a,
        held, {
        acts := ⟨_, acts, .refl _⟩
        early := fun _ mem => by cases mem
        leaves := fun pre _ _ eq => by cases pre <;> cases eq
        bound := fun root mem => (row.bindings pos phase root (by rw [goneEq]; exact mem)).1
        extras := fun _ mem => by cases mem
        leads := ?_
        hidden := fun x mem => .inl (own x mem)
        along := begun.along
        places := fun r => by rw [begun.along.begins]
        left := by rw [same]; exact .same begun.stood.valid [] }⟩
      rw [he]
      show Leads _ _ { fn := pt.fn, pos, phase } c
      rw [row.named]
      exact leads
    dsimp only
    rw [goneEq]
    split
    · rename_i none_ quiet
      exact does_finish (went _ (.inl ⟨.inl rfl, none_⟩) rfl)
    · refine does_finish (went _ (.inr ⟨_, rfl⟩) ?_)
      refine owed _ fun x mem => ?_
      rcases List.mem_append.1 mem with mem | mem
      · obtain ⟨n, hn, eq⟩ := List.mem_map.1 (List.of_mem_zip mem).1
        exact ⟨n, List.mem_append_left _ hn, eq.symm⟩
      · obtain ⟨n, hn, eq⟩ := row.released _ _ x mem
        exact ⟨n, List.mem_append_right _ hn, eq⟩

/-- The last row of a call statement whose results it releases. -/
theorem results_take {name : String} {pos : SPos} {caller : Option SiteCaller}
    (row : AtRow R src env entryStart m prior s f st0 strand fn ⟨name, pos, 3, caller⟩ pi rd fuel written)
    (kind : pi.stmt.prod = "expr_stmt") (own : ∀ i : Nat, ∀ y ∈ st0.roots, y.1 ≠ hiddenName s!"result{i}" pos)
    (begun : Begun R src m prior s f st0 inputs strand fn ⟨name, pos, 3, caller⟩ pi acc a held) :
    Takes R src m prior s f st0 inputs strand fn ⟨name, pos, 3, caller⟩ pi rd fuel a.store acc := by
  have early3 : (leavePhase 0 ≤ 3) = False := eq_false (by decide)
  have test : testKind? pi.stmt = none := by simp [testKind?, valueForm?, kind]
  have next : pi.next = followingWith fn.body pos := row.next
  have edges : stmtEdges (R.params src) (R.stateParams src) (R.source src) fn ⟨name, pos, 3, caller⟩ pi.stmt rd
      fuel = mkEdge fn ⟨name, pos, 3, caller⟩ [] 0
        ((followingWith fn.body pos).map (stmtContinuation posInfo fn pos)) [] none [] := by
    simp only [stmtEdges, early3, test, kind, Option.getD_none, ↓reduceIte]
  unfold Takes
  rw [edges]
  simp only [stmtRow, early3, kind, next, ↓reduceIte]
  split
  · split
    · split
      · exact does_outside fun owner => absurd owner (by decide +kernel)
      · refine releasing_goes row.toAtPoint (fun x mem => ?_) begun
        obtain ⟨i, _, rfl⟩ := List.mem_map.1 mem
        exact ⟨result_reserved i pos, own i⟩
    · exact does_outside fun owner => absurd owner (by decide +kernel)
  · exact does_outside fun owner => absurd owner (by decide +kernel)

/-- **The row that releases a call statement's results goes on by an edge of its
point**, from the statement the source writes and from the one it became by
moving a part. -/
theorem Here.results_released (h : Here R src m prior s f strand fn s0 st0 inputs)
    (premises : DescribePremises w permits src env entryStart received)
    (expressions : ExpressionsTake R src env entryStart m prior) (writes : WritesTake R src env entryStart m prior)
    (source : Code.rowAt (R.code src) f.point f.act =
      sourceRowOf (R.params src) (R.source src) posInfo f.point f.act) (third : f.point.phase = 3)
    (kind : s0.stmt.prod = "expr_stmt") :
    Does strand.reach
      (Went R src m prior s f st0 inputs strand.reach
        (symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point))
      (R.SiteReached src) (Code.rowAt (R.code src) f.point f.act) m.store [] := by
  have listed : listStage? (R.params src) (R.source src) f.point.fn s0.stmt f.point.phase = none := by
    simp [listStage?, kind]
  obtain ⟨pi, rd, fuel, written, read⟩ : ∃ pi rd fuel written,
      ReadAt (R.params src) (R.stateParams src) (R.source src) fn f.point s0 pi rd fuel written := by
    cases moved : partMove? (scopeAt fn f.point.pos) s0.stmt with
    | none =>
      obtain ⟨pi, _, read⟩ := statement_row_exact (sp := R.stateParams src) h.caller h.fn_ h.stands listed moved
      exact ⟨pi, _, _, _, read⟩
    | some pm =>
      obtain ⟨pi, rd, fuel, written, _, read⟩ := moved_row_exact (sp := R.stateParams src) h.caller h.fn_ h.stands
        listed moved (by rw [third]; decide) (by rw [third]; decide)
      exact ⟨pi, rd, fuel, written, read⟩
  have row := h.atRow (h.after_start (by omega)) premises.static expressions writes read
  have begun := h.begun premises.validity source read
  have point : f.point = ⟨fn.name, f.point.pos, 3, none⟩ := RootTypes.source_same h.named rfl third h.caller
  rw [point] at row begun
  have takes := results_take row (read.kind.trans kind)
    (fun i => results_apart h premises.accepts premises.reads premises.laws i f.point.pos) begun
  rw [← point] at takes
  rw [source, read.row, read.edges, ← h.own]
  exact takes

end Row

end Kernel.FormsProof
