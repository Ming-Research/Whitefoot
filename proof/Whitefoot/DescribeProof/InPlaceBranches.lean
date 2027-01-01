module

public import Whitefoot.DescribeProof.InPlaceTest
public import Whitefoot.DescribeProof.Forms.Landing
public import Whitefoot.DescribeProof.Forms.Opening

/-!
# The arrival after a conditional operation (#2192)

The walk selects the continuation before any argument valuation is
given. A deferred cleanup goes to a leaving phase of the test itself.
-/

@[expose] public section


namespace Kernel.DescribeProof.InPlaceCalls

open FormsProof Arrivals

variable {R : Reader} {src : SourceProgram} {m made : Machine SourcePt}
  {prior earlier : List (Machine SourcePt)} {s : StrandId} {f g : Frame SourcePt}
  {strand : Strand SourcePt} {store : Store} {events : List RowEvent} {ctl : Control SourcePt}

/-- The conclusion of the returning case, shared by the statement forms. -/
def OperationReturns (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt))
    (s : StrandId) (f : Frame SourcePt) (made : Machine SourcePt) (earlier : List (Machine SourcePt))
    (g : Frame SourcePt) (store : Store) (events : List RowEvent) (ctl : Control SourcePt) : Prop :=
  ctl.evaluatesArguments = true ∧ ∃ start before info after,
    SymCode.into (R.symbolic src) start = .continuation (SPt.of g.point) before info after ∧
    ∀ st inputs a1 args, ArgumentsAt R src made earlier s g start before info after st inputs a1 args →
      VersionsFollowStore (R.symbolic src) (R.derives src) (SPt.of g.point)
        (R.reading src made earlier s g) inputs →
      R.SlotsHold src g (R.reading src made earlier s g) inputs →
      ArgumentsGiven R src made s g st before info (R.reading src made earlier s g) inputs store events ctl a1 args →
      ∃ a2 params result atEnd,
        StoreKept R src (m :: prior) s made earlier g store events ctl (st.applyAll before) info a1 args a2 params result
          atEnd a2.history ∧
        GoesOn R src m prior s f start (st.applyAll before) info after a1 args a2 params result a2.history

open RootTypes in
/-- The type equation for a condition and the expression map refer to
the same call, whether directly in the statement or in a value form. -/
theorem test_type {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ}
    {source : Source} {bound : List (String × Owned)} (reads : StateReading source prm sp bound)
    {fn : SourceFn} (hf : fn ∈ source.fns) {pos : SPos} (here : pos ∈ fnPositions fn)
    {s0 cond : Tree} {dc : DeclaredCall σ} (stands : stmtAt fn.body pos = some s0)
    (form : (s0.stmt.prod = "if_stmt" ∨ (valueForm? s0.stmt).isSome = true) ∨ s0.stmt.prod = "value_if")
    (kind : testKind? s0.stmt = some "if_stmt")
    (expr : ((valueForm? s0.stmt).getD s0.stmt).kids.find? (·.prod == "expr") = some cond)
    (decl : declaredCall? prm sp source fn.name cond = some dc) : dc.decl.resultTy = σ.truth := by
  have expected := condition_typed here stands reads.types hf kind expr
  have root := root_of (stmt_derived reads hf stands)
  have prod := found_prod expr
  have mem : (pos, cond) ∈ typedExprs fn := by
    cases value : valueForm? s0.stmt with
    | none =>
      have direct : s0.stmt.prod = "if_stmt" ∨ s0.stmt.prod = "value_if" :=
        form.imp_left fun usual => usual.resolve_right (by simp [value])
      simp only [value, Option.getD_none] at expr
      have own := (Own.self (t := s0.stmt) (by rcases direct with is | is <;> rw [is] <;> decide)).kid root
        (List.mem_of_find?_eq_some expr) (by rw [prod]; decide)
      refine own_expr reads hf here stands ?_ ?_ own prod
      all_goals rcases direct with is | is <;> rw [is] <;> decide
    | some v =>
      obtain ⟨is, kid, right⟩ := value_right value
      simp only [value, Option.getD_some] at expr
      have own := (right_own root is kid right).kid root (List.mem_of_find?_eq_some expr) (by rw [prod]; decide)
      exact own_expr reads hf here stands (by rw [is]; decide) (by rw [is]; decide) own prod
  exact Option.some.inj ((ListCalls.declared_expr_type reads hf mem prod decl).symm.trans expected)

/-- An in-place operation takes the expression path in the machine row. -/
theorem operation_path {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ}
    {source : Source} {name : String} {cond : Tree} {dc : DeclaredCall σ}
    (decl : declaredCall? prm sp source name cond = some dc) (inside : dc.endsRow = false) :
    callOf prm source cond = none ∧ objectOf prm source cond = none ∧
      instanceOf? prm source name none cond = none := by
  rcases declared_cases decl with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ |
    ⟨ck, _, _, _, call, library, kids, plain, resolved, _, _⟩
  · cases inside
  · cases inside
  exact ⟨call, by simp [objectOf, kids, plain, resolved], library⟩

open _root_.Kernel.DescribeProof.Formed (early0) in
/-- Read the test's symbolic edges and executable row from the same
position. Both forms of conditional defer cleanup in the same way. -/
theorem test_row {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ}
    {source : Source} {fn : SourceFn} {pt : SourcePt} {s0 cond : Tree} {dc : DeclaredCall σ}
    (caller : pt.caller = none) (named : source.fn? pt.fn = some fn)
    (stands : stmtAt fn.body pt.pos = some s0) (phase : pt.phase = 0)
    (moved : partMove? (scopeAt fn pt.pos) s0.stmt = none)
    (form : (s0.stmt.prod = "if_stmt" ∨ s0.stmt.prod = "value_if") ∨
      (formOf s0.stmt = none ∧ ∃ v, valueForm? s0.stmt = some v ∧ v.prod = "value_if"))
    (expr : ((valueForm? s0.stmt).getD s0.stmt).kids.find? (·.prod == "expr") = some cond)
    (decl : declaredCall? prm sp source fn.name cond = some dc) (inside : dc.endsRow = false) (act : ActId) :
    ∃ rd fuel, symEdgesOf prm sp source fn pt = stmtEdges prm sp source fn pt s0.stmt rd fuel ∧
      statementRead prm source fn pt = some (s0.stmt, scopeAt fn pt.pos, fuel) ∧
      sourceRowOf prm source posInfo pt act =
        withExpr prm source act (scopeAt fn pt.pos) fuel cond
          (branchRow pt (testArm fn pt.pos s0.stmt 0) (testArm fn pt.pos s0.stmt 1)) := by
  have notReturn : s0.stmt.prod ≠ "return_stmt" := by
    rcases form with (is | is) | ⟨_, _, value, _⟩
    · simp [is]
    · simp [is]
    · simp [(RootTypes.value_right value).1]
  have listed : listStage? prm source pt.fn s0.stmt pt.phase = none := by simp [listStage?, notReturn]
  obtain ⟨pi, info, stmt, scope, fuels, next⟩ := position_info stands
  obtain ⟨_, read⟩ := statement_row (sp := sp) caller named stands listed moved
  have edges := read.edges
  rw [(read.whole phase).1] at edges
  refine ⟨_, _, edges, ?_, ?_⟩
  · simp [statementRead_plain info (fun two => absurd (phase.symm.trans two) (by decide)), stmt, scope, listed, moved, fuels]
  have same : fn.name = pt.fn := by simpa using List.find?_some named
  rw [same] at decl
  obtain ⟨call, object, library⟩ := operation_path decl inside
  unfold sourceRowOf sourceRowWith
  simp only [caller, named, info, stmt, scope, listed, moved]
  obtain ⟨name, pos, ph, site⟩ := pt
  obtain rfl : ph = 0 := phase
  rcases form with direct | ⟨bound, v, value, test⟩
  · have none_ : valueForm? s0.stmt = none := by rcases direct with is | is <;> simp [valueForm?, is]
    simp only [none_, Option.getD_none] at expr
    rcases direct with is | is <;>
      simp only [stmtRow, early0, stmt, is, expr, call, object, library, next, scope, fuels,
      BEq.rfl, Nat.reduceBEq, Bool.false_eq_true, List.append_nil, ↓reduceIte] <;> rfl
  · have is := (RootTypes.value_right value).1
    simp only [value, Option.getD_some] at expr
    simp only [stmtRow, early0, stmt, is, bound, value, test, expr, call, object, library, next, scope, fuels,
      BEq.rfl, Nat.reduceBEq, Bool.false_eq_true, List.append_nil, ↓reduceIte] <;> rfl

open RootTypes in
/-- A conditional reads its condition first. In a value conditional the
right side occupies the only position where propagation could occur. -/
theorem test_syntax {s cond : Tree} (root : RootTypes.Root s)
    (test : s.prod = "if_stmt" ∨ ∃ v, valueForm? s = some v ∧ v.prod = "value_if")
    (expr : ((valueForm? s).getD s).kids.find? (·.prod == "expr") = some cond) :
    propagated? s = none ∧ (rowExprs s).head? = some cond ∧
    (s.prod = "if_stmt" ∨ formOf s = none ∧ ∃ v, valueForm? s = some v ∧ v.prod = "value_if") := by
  rcases test with is | ⟨v, value, kind⟩
  · have plain : valueForm? s = none := by simp [valueForm?, is]
    simp only [plain, Option.getD_none] at expr
    refine ⟨?_, by simp [rowExprs, is, expr], .inl is⟩
    unfold propagated?
    cases found : s.kids.find? (·.prod == "propagate_let_rhs") with
    | none => rfl
    | some rhs =>
      obtain ⟨ks, rfl⟩ := node_of is (by decide)
      obtain ⟨cs, rfl⟩ := node_of (found_prod found) (by decide)
      obtain ⟨_, prod, shape⟩ := root.derived.self
      rw [DeliveryProof.rhs_of DeliveryProof.chk_if prod] at shape
      have mem : Tree.node "propagate_let_rhs" cs ∈ ks := List.mem_of_find?_eq_some found
      exact absurd (DeliveryProof.kid_ref shape mem) (by decide)
  · obtain ⟨is, mem, right⟩ := value_right value
    obtain ⟨k, x, o, shape, low⟩ := let_right root.derived.self is mem right
    have readable : x.readable = true := (root.derived.kid (k := .leaf x) (by rw [shape]; simp [Tree.kids])).self
    have paren : x.text ≠ "(" := fun eq => by
      have mark := readable_text paren_formed (by decide) readable eq
      rw [low] at mark
      cases mark
    simp only [value, Option.getD_some] at expr
    have leaf (t : Tok) : (Tree.leaf t).prod = "" := rfl
    have kids : s.kids = [.leaf k, .leaf x, .leaf o, v] := by rw [shape]; rfl
    refine ⟨?_, ?_, .inr ⟨?_, v, value, kind⟩⟩
    · simp [propagated?, kids, kind, leaf]
    · simp [rowExprs, is, kids, kind, letRights, leaf, expr]
    · rw [shape]
      simp [formOf, low, paren]

theorem test_returns_at {w : Witness R} {permits : HostPermits} {env : Env}
    {start : EntryStart} {received : start.Formed} (h : DescribePremises w permits src env start received)
    (covered : RunsCovered) (formed : AcceptedCodeFormed)
    (free : RaceFreeRuns (R.started src start received) env)
    (known : CodeKnown R src) (parts : ∀ p q, PartsFollow (R.symbolic src) (R.derives src) p q)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (reads : ReadsThere R src m prior)
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    (row : CallRow R src prior s f.readAct made earlier g strand store events ctl)
    {fn : SourceFn} {s0 cond : Tree}
    {dc : DeclaredCall (R.setting src)} {st : State (R.setting src)} {inputs : SValuation → Prop}
    (here : Here R src made earlier s g strand fn s0 st inputs)
    (phase : g.point.phase = 0)
    (test : (s0.stmt.prod = "if_stmt" ∨ s0.stmt.prod = "value_if") ∨
      formOf s0.stmt = none ∧ ∃ v, valueForm? s0.stmt = some v ∧ v.prod = "value_if")
    (passed : propagated? s0.stmt = none) (item : (rowExprs s0.stmt).head? = some cond)
    (expr : ((valueForm? s0.stmt).getD s0.stmt).kids.find? (·.prod == "expr") = some cond)
    (decl : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name cond = some dc)
    (inside : dc.endsRow = false)
    (moved : partMove? (scopeAt fn g.point.pos) s0.stmt = none)
    (ordinaryJump : ∀ q, ctl = .goto q → q.caller = none) :
    OperationReturns R src m prior s f made earlier g store events ctl := by
  have facts : ((s0.stmt.prod = "if_stmt" ∨ (valueForm? s0.stmt).isSome = true) ∨ s0.stmt.prod = "value_if") ∧
      testKind? s0.stmt = some "if_stmt" := by
    rcases test with (is | is) | ⟨_, v, value, is⟩
    · exact ⟨.inl (.inl is), by simp [testKind?, valueForm?, is]⟩
    · exact ⟨.inr is, by simp [testKind?, valueForm?, is]⟩
    · exact ⟨.inl (.inr (by rw [value]; rfl)), by simp [testKind?, value, is]⟩
  obtain ⟨form, kind⟩ := facts
  obtain ⟨_, depth, edges, read, shape⟩ := test_row here.caller here.fn_ here.stands phase moved test expr decl inside g.act
  have sourceRow := (here.row row.row ordinaryJump).resolve_right (by simp [phase])
  rw [← sourceRow] at shape
  have shape' : Code.rowAt (R.code src) g.point g.act = withExpr (R.params src) (R.source src) g.readAct
    (scopeAt fn g.point.pos) depth cond (branchRow g.point (testArm fn g.point.pos s0.stmt 0)
      (testArm fn g.point.pos s0.stmt 1)) := by rw [here.own]; exact shape
  have type := test_type h.reads here.mem (here.listed h.accepts h.reads).2.2 here.stands form kind expr decl
  obtain ⟨truth, q, target, rfl, selected⟩ := test_walk row here.fn_ read item shape'
  obtain ⟨e, live, source, dst, c, called, ty, ⟨site, branch⟩, into⟩ :=
    live_test h.accepts h.reads here phase edges form kind expr decl inside target
  have ordinary : s0.stmt.prod = "if_stmt" ∨ s0.stmt.prod = "value_if" ∨ s0.stmt.prod = "let_stmt" := by
    rcases test with (is | is) | ⟨_, _, value, _⟩
    · exact .inl is
    · exact .inr (.inl is)
    · exact .inr (.inr (RootTypes.value_right value).1)
  have closed : (R.symbolic src).opens (PointReading.statement g.point) = [] := by
    rw [(SourcePt.reading_plain here.caller).2.1]
    apply Opening.opens_away h.reads here.mem here.named
    intro atomic _
    simp only [Formed.prodAt, here.stands, Option.map_some, Option.some.injEq] at atomic
    rcases ordinary with eq | eq | eq <;> simp [eq] at atomic
  have landed : Landed fn g.point e := by
    rw [Landed, dst]
    refine ⟨rfl, rfl, ?_⟩
    cases truth
    · apply target_lands here.stands phase (established := []) (s := s0.stmt) (k := 1) (a := q)
      rw [phase]
      exact target
    · apply target_lands here.stands phase (established := []) (s := s0.stmt) (k := 0) (a := q)
      rw [phase]
      exact target
  have caller : ({ fn := g.point.fn, pos := q.1.1, phase := q.1.2 } : SourcePt).caller = g.point.caller :=
    here.caller.symm
  have frame := (ListCalls.goto_arrival h free so.execution ready arrives row caller).1
  have same : e.dst = f.point := by rw [frame]; exact dst
  have notReturn : s0.stmt.prod ≠ "return_stmt" := by
    rcases ordinary with eq | eq | eq <;> simp [eq]
  have empty := plain_slots h.reads here.mem here.fn_ here.stands
    (fun _ => ⟨notReturn, passed, moved⟩) landed f.act
  have plain := landed.2.1
  rw [same] at empty plain
  have own : f.readAct = f.act := (SourcePt.reading_plain plain).1 _
  refine ⟨rfl, _, _, _, _, into, ?_⟩
  intro state values a args at_ initial _ given
  exact operation_goes_on h covered formed free known parts so reads ready arrives row
    (fun _ _ _ _ eq => by cases eq) (fun _ _ eq => by cases eq) (fun _ _ _ _ _ _ eq => by cases eq)
    closed here.mem live source same called at_ initial given
    (receives_test h free so.execution ready arrives row caller at_ branch (ty.trans type) selected
      (by rw [own]; exact empty))

theorem test_returns {w : Witness R} {permits : HostPermits} {env : Env}
    {start : EntryStart} {received : start.Formed} (h : DescribePremises w permits src env start received)
    (covered : RunsCovered) (formed : AcceptedCodeFormed)
    (free : RaceFreeRuns (R.started src start received) env)
    (known : CodeKnown R src) (parts : ∀ p q, PartsFollow (R.symbolic src) (R.derives src) p q)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (reads : ReadsThere R src m prior)
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    (row : CallRow R src prior s f.readAct made earlier g strand store events ctl)
    {fn : SourceFn} {s0 cond : Tree}
    {dc : DeclaredCall (R.setting src)} {st : State (R.setting src)} {inputs : SValuation → Prop}
    (here : Here R src made earlier s g strand fn s0 st inputs)
    (phase : g.point.phase = 0)
    (syntax_ : s0.stmt.prod = "if_stmt" ∨ ∃ v, valueForm? s0.stmt = some v ∧ v.prod = "value_if")
    (expr : ((valueForm? s0.stmt).getD s0.stmt).kids.find? (·.prod == "expr") = some cond)
    (decl : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name cond = some dc)
    (inside : dc.endsRow = false)
    (moved : partMove? (scopeAt fn g.point.pos) s0.stmt = none)
    (ordinaryJump : ∀ q, ctl = .goto q → q.caller = none) :
    OperationReturns R src m prior s f made earlier g store events ctl := by
  obtain ⟨passed, item, test⟩ :=
    test_syntax (RootTypes.root_of (RootTypes.stmt_derived h.reads here.mem here.stands)) syntax_ expr
  exact test_returns_at h covered formed free known parts so reads ready arrives row here phase
    (test.imp_left Or.inl) passed item expr decl inside moved ordinaryJump

end Kernel.DescribeProof.InPlaceCalls
