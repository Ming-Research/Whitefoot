module

import all Init.Data.Repr
public import Whitefoot.DescribeProof.Forms.ObjectGoes
public import Whitefoot.DescribeProof.Forms.RootsApart

/-!
# The first object of a returned list (part L8, #2123)

The slot for the first result is separate from all named roots at the
return statement. Its key has no position suffix and starts with a
character no parameter can use.
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof DescribeProof.RootTypes

theorem first_slot_reserved : ¬ OpenName "#list0" := by decide +kernel

private theorem first_key (name : String) (pos : SPos) : binderName name pos ≠ "#list0" := by
  intro eq
  have mem : '@' ∈ (binderName name pos).toList := by
    rw [binder_chars]
    exact List.mem_append_right _ List.mem_cons_self
  rw [eq] at mem
  exact absurd mem (by decide +kernel)

theorem first_slot_apart {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
    {st0 : State (R.setting src)} {inputs : SValuation → Prop} (h : Here R src m prior s f strand fn s0 st0 inputs)
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src)) :
    ∀ r ∈ st0.roots, r.1 ≠ "#list0" := by
  intro r mem
  obtain ⟨wf, typed⟩ := (coded R src accepts reads laws h.mem).rows f.point h.named st0 h.state h.caller
  obtain ⟨ver, found⟩ := Option.isSome_iff_exists.1 (ExitProof.lookup_isSome_of_mem (b := r.2) mem)
  obtain ⟨ty, there⟩ := StateProof.Writes.version_typed wf found
  have want := typed r.1 ty (rootTyOf_some found there)
  by_cases slot : Slot r.1
  · obtain ⟨_, _, eq⟩ := slot
    rw [eq]
    exact first_key _ _
  rcases want.kind slot with bind | ⟨y, _, eq⟩ | ⟨_, _, _, eq⟩ | ⟨k, eq⟩
  · rcases binding_root reads h.mem bind with param | ⟨_, _, eq, _⟩
    · intro same
      apply param_char reads h.mem param (c := '#') (by decide)
      rw [same]
      decide +kernel
    · rw [eq]
      exact first_key _ _
  · have mem : '^' ∈ (referentName y).toList := by
      rw [referentName, String.toList_append]
      exact List.mem_append_right _ (by decide +kernel)
    intro same
    rw [← eq, same] at mem
    exact absurd mem (by decide +kernel)
  · rw [eq]
    exact first_key _ _
  · rw [eq]
    intro same
    have mark := referentBinding_constant k
    rw [same] at mark
    exact absurd mark (by rw [show referentBinding "#list0" = none by decide +kernel]; exact nofun)

open DescribeProof.Formed DescribeProof.FirstReads

variable {prm : RowParams} {source : Source} {fn : SourceFn} {s0 e : Tree} {rest args : List Tree}
  {op : ObjectOp} {name : String} {pos : SPos}

private theorem list_second (stage : listStage? prm source name s0.stmt 0 = some (e :: rest, 0, false)) :
    s0.stmt.prod = "return_stmt" ∧ s0.stmt.kids.filter (·.prod == "expr") = e :: rest ∧
    afterListed (e :: rest).length 0 = 22 ∧
    listStage? prm source name s0.stmt 22 = some (e :: rest, 1, false) := by
  unfold listStage? at stage ⊢
  dsimp only at stage ⊢
  split at stage
  · next ret =>
    split at stage
    · next many =>
      simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq, and_true] at stage
      have len := of_decide_eq_true (Bool.and_eq_true_iff.1 many).1
      refine ⟨eq_of_beq ret, stage, ?_, ?_⟩
      · rw [stage] at len
        unfold afterListed
        rw [ite_eq_left (by omega)]
      · rw [ite_eq_left ret, ite_eq_left many, stage]
        rfl
    · cases stage
  · cases stage

private theorem list_quiet (stands : stmtAt fn.body pos = some s0) (kind : s0.stmt.prod = "return_stmt") :
    leavingRootsBy posInfo fn pos 0 pos 22 [] = [] := by
  have value : valueForm? s0.stmt = none := by simp [valueForm?, kind]
  unfold leavingRootsBy
  refine List.filter_eq_nil_iff.2 fun b mem => ?_
  simp [pointScopeBy, posInfo, stands, leavePhase, value, kind] at mem ⊢
  exact fun _ => mem

private theorem list_slots {R : Reader} {src : SourceProgram} (reads : R.Reads src)
    (fn_ : (R.source src).fn? name = some fn) (stands : stmtAt fn.body pos = some s0)
    (stage : listStage? (R.params src) (R.source src) name s0.stmt 0 = some (e :: rest, 0, false))
    (whole : partMove? (scopeAt fn pos) (.node "return_stmt" [e]) = none)
    (object : objectOf (R.params src) (R.source src) e = some (op, args)) (act : ActId) :
    ∀ y ∈ hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src)
      (Code.rowAt (R.code src) { fn := name, pos, phase := 22 } act)
      { fn := name, pos, phase := 22 } act, y = ("#list0", s!"{pos}.{0} {"object"}", none) := by
  obtain ⟨kind, es, _, second⟩ := list_second stage
  let pt : SourcePt := { fn := name, pos, phase := 22 }
  have first : Begins (fun r => r ≠ .binding act (hiddenName "result" pos))
      (sourceRowOf (R.params src) (R.source src) posInfo pt act) := by
    obtain ⟨pi, info, stmt, scope, _⟩ := position_info (pt := pt) stands
    have listed : listStage? (R.params src) (R.source src) pt.fn pi.stmt pt.phase =
        some (e :: rest, 1, false) := by rw [stmt]; exact second
    have named : (R.source src).fn? pt.fn = some fn := fn_
    simp only [sourceRowOf, sourceRowWith, show pt.caller = none from rfl, named, info, listed]
    refine begins_list ?_ (by intro eq; cases eq)
    rw [scope]
    refine ⟨?_, fun _ h => nomatch h⟩
    intro y r found same
    cases same
    have own := reads_unhashed reads (List.mem_of_find?_eq_some fn_)
    exact hidden_hashed "result" pos ((SourceNames.scopeAt own pos).lookup found)
  have begins := row_begins (d := pt) reads rfl (show 22 ≠ 2 by decide) (show 22 ≠ runLeavePhase by decide)
    (show 22 ≠ loopLaunchPhase by decide) first
  change Begins (fun r => r ≠ .binding act (hiddenName "result" pos))
    (Code.rowAt (R.code src) { fn := name, pos, phase := 22 } act) at begins
  revert begins
  generalize Code.rowAt (R.code src) { fn := name, pos, phase := 22 } act = row
  intro begins y mem
  unfold hiddenSlots at mem
  dsimp only at mem
  rcases List.mem_append.1 mem with early | held
  · rcases List.mem_append.1 early with read | returned
    · have empty : ∀ p : Place, p.root ≠ .binding act (hiddenName "result" pos) →
          y ∉ (if p = Place.binding act (hiddenName "result" pos) then
            [(hiddenName "result" pos, s!"{pos}.0 result", (none : Option (Nat × Nat)))] else []) := by
        intro p ne
        rw [ite_eq_right (fun eq => ne (congrArg Place.root eq))]
        exact List.not_mem_nil
      cases row <;> first | exact absurd read List.not_mem_nil | exact absurd read (empty _ begins)
    · simp at returned
  · have noCall := (object_alone (sp := R.stateParams src) fn.name object).2.1
    simp [fn_, stands, kind, es, listedValues, List.zipIdx_cons, whole, noCall, object] at held
    exact held

private theorem list_object_edges {σ : StateSetting} {sp : SourceStateParams σ} {pt : SourcePt}
    (named : pt.fn = fn.name) (stands : stmtAt fn.body pt.pos = some s0) (first : pt.phase = 0)
    (stage : listStage? prm source pt.fn s0.stmt 0 = some (e :: rest, 0, false))
    (whole : partMove? (scopeAt fn pt.pos) (.node "return_stmt" [e]) = none)
    (object : objectOf prm source e = some (op, args)) :
    symEdgesOf prm sp source fn pt =
      objectEdges prm source fn pt (actReads prm sp source fn pt) (s0.stmt.tokens.length * 4 + 8)
        (some ((pt.pos, 22), [])) e s!"{pt.pos}.{pt.phase} {"object"}" "#list0" [] := by
  have later := (list_second stage).2.2.1
  have listed : listStage? prm source fn.name s0.stmt pt.phase = some (e :: rest, 0, false) := by
    rw [← named, first]
    exact stage
  unfold symEdgesOf
  rw [stands]
  dsimp only
  rw [listed]
  have noCall := (object_alone (sp := sp) fn.name object).2.1
  simp only [listEdges, List.getElem?_cons_zero, whole, objectEdges, actReads, object, noCall, later, List.append_nil]
  cases args with
  | nil => rfl
  | cons a as => cases as <;> rfl

private theorem list_object_row {σ : StateSetting} (sp : SourceStateParams σ)
    {pt : SourcePt} {pi : PosInfo} {a : Tree} {act : ActId}
    (caller : pt.caller = none) (fn_ : source.fn? pt.fn = some fn) (info : posInfo fn pt.pos = some pi)
    (first : pt.phase = 0) (stmt : pi.stmt = s0.stmt) (scope : pi.scope = scopeAt fn pt.pos)
    (stage : listStage? prm source pt.fn s0.stmt 0 = some (e :: rest, 0, false))
    (whole : partMove? (scopeAt fn pt.pos) (.node "return_stmt" [e]) = none)
    (object : objectOf prm source e = some (op, [a])) :
    sourceRowOf prm source posInfo pt act =
      withAtom prm source act (scopeAt fn pt.pos) pi.fuel a fun h =>
        op.apply h (Place.binding act "#list0") { fn := pt.fn, pos := pt.pos, phase := 22 } := by
  have later := (list_second stage).2.2.1
  have listed : listStage? prm source pt.fn pi.stmt pt.phase = some (e :: rest, 0, false) := by
    rw [stmt, first]
    exact stage
  obtain ⟨call, _, _, target, _⟩ := object_alone (sp := sp) fn.name object
  simp only [sourceRowOf, sourceRowWith, caller, fn_, info, listed, listRow, List.getElem?_cons_zero, scope, whole,
    call, target, object, later, listSlot]
  rfl

/-- The first handle is kept in its own result slot as execution goes on
to the second expression. The return itself comes after all the expressions. -/
theorem sharing_list {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
    {received : start.Formed} {w : Witness R} {permits : HostPermits} {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt}
    {st0 : State (R.setting src)} {inputs : SValuation → Prop}
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (others : OthersKeep R src env m prior) (expressions : ExpressionsTake R src env start m prior)
    (writes : WritesTake R src env start m prior)
    (H : Here R src m prior s f strand fn s0 st0 inputs) (first : f.point.phase = 0)
    (stage : listStage? (R.params src) (R.source src) f.point.fn s0.stmt 0 = some (e :: rest, 0, false))
    (whole : partMove? (scopeAt fn f.point.pos) (.node "return_stmt" [e]) = none)
    (object : objectOf (R.params src) (R.source src) e = some (op, args)) :
    SharingRow R src env m prior s f strand := by
  have reach := newest_reached so.execution
  by_cases ordinary : (R.code src).preparationNames f.point = none
  case neg =>
    obtain ⟨names, role⟩ := Option.ne_none_iff_exists'.mp ordinary
    exact sharing_prepares h free reach H (H.preparing names role).2
  rcases H.shape with row | ⟨_, prep⟩ | ⟨header, _⟩
  rotate_left
  · exact sharing_prepares h free reach H prep
  · omega
  obtain ⟨pi, info, stmt, scope, fuels, _⟩ := position_info (pt := f.point) H.stands
  obtain ⟨some_, _, here⟩ := H.listed h.accepts h.reads
  have edges := list_object_edges (sp := R.stateParams src) H.named H.stands first stage whole object
  rw [edges] at some_
  obtain ⟨a, acts, x, ty, q, rfl, gives, typed, there, made⟩ := objectEdges_some object some_
  obtain rfl := Option.some.inj there
  obtain ⟨kind, es, _, _⟩ := list_second stage
  have inside : e ∈ rowExprs s0.stmt := by
    rw [SourceStarts.return_rows kind, es]
    exact List.mem_cons_self
  obtain ⟨named, other⟩ := row_named inside
  obtain ⟨position, operands⟩ := object_argument h.reads H.mem here H.stands named other inside object
  obtain ⟨⟨ak, rfl⟩, argued⟩ := operands a List.mem_cons_self
  have handles := (h.reads.types.objects fn H.mem _ position op _ ty object typed).1
  let rd := actReads (R.params src) (R.stateParams src) (R.source src) fn f.point
  let key := s!"{f.point.pos}.{f.point.phase} {"object"}"
  have making : Making R src f strand fn pi rd (s0.stmt.tokens.length * 4 + 8) id ak op
      s!"{f.point.pos}.{f.point.phase} {"argument"}" x key acts ty (Place.binding f.readAct "#list0")
      ((f.point.pos, 22), []) [] [(key, "#list0")] [] := by
    refine ⟨ordinary, ?_, ?_, argued, .plain, gives, handle_typed h.laws handles, ?_, plain_nil,
      { own := fun _ mem => nomatch mem
        spends := fun _ mem => nomatch mem }⟩
    · rw [stmt, rowReads, H.stands]
      exact List.mem_cons_self
    · rw [row, ← H.own, list_object_row (R.stateParams src) H.caller H.fn_ info first stmt scope stage whole object,
        fuels]
      rfl
    · have quiet : leavingRootsBy posInfo fn f.point.pos f.point.phase f.point.pos 22 [] = [] := by
        rw [first]
        exact list_quiet H.stands kind
      have same : opening f.point = f.point := by
        unfold opening
        rw [← first]
      rw [edges, made, handle_edges (pt := f.point) (q := ((f.point.pos, 22), [])) (stays_here H.stands) quiet,
        same]
      simp [leaving, handleEdge, key]
  refine making.sharing h H expressions ?_
  intro t events c m1 st1 g ran step found on
  refine kept_goes h H making free reach (Arrivals.stores_within (h.runsAt free reach).toLandsAt so.execution)
    others expressions writes
    (machine_plain h.static (fun u source before step => h.contexts.places u m source before (free u before) step) reach)
    first_slot_reserved (first_slot_apart H h.accepts h.reads h.laws) ?_ ran step found on
  unfold key
  rw [H.own, first]
  exact list_slots h.reads H.fn_ H.stands stage whole object f.act

end Kernel.FormsProof
