import Whitefoot.DescribeProof.Forms.ObjectGoes
import Whitefoot.DescribeProof.Forms.RootsApart
import Whitefoot.DescribeProof.SiteResume

/-!
# Each statement whose own row makes an object (part L8, #2123)

The statements with an expression that makes an object or shares a handle are the
binding, the delivery, the assignment, the expression statement and the return:
a test or a propagation of such a call would have no edge (`object_no_value`). Each
is of one of the two forms, the one that binds the handle and the one that keeps it
(`object_shaped`), so each took its edge (`object_goes`).
-/

namespace Kernel

namespace FormsProof

open DescribeProof DescribeProof.Formed StateProof

section Shapes

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {e : Tree} {op : ObjectOp}
  {as : List Tree} {fn : SourceFn} {name : String} {pos : SPos} {pi : PosInfo} {rd : ActReads σ} {fuel : Nat}

/-- The value of a call that makes an object is no expression's. -/
theorem object_no_value (object : objectOf prm src e = some (op, as)) (truth : σ.Ty) (tag : String) :
    exprActs prm sp src rd truth fuel tag e = none := by
  unfold objectOf at object
  split at object
  · next ck kids =>
    split at object
    · cases object
    · split at object
      · next resolved =>
        unfold exprActs
        simp only [kids, resolved]
      · cases object
  · cases object

/-- Such an expression reads no place. -/
theorem object_dispatched (object : objectOf prm src e = some (op, as)) : dispatchedExpr e = e := by
  unfold objectOf at object
  split at object
  · next ck kids =>
    unfold dispatchedExpr scrutineeThrough?
    simp [kids]
  · cases object

/-- What a statement whose expression `e` makes an object is: it binds the handle at
the root of a binding, or keeps it in its hidden slot for the phase `phase`. -/
inductive Shaped (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (fn : SourceFn) (name : String)
    (pos : SPos) (pi : PosInfo) (rd : ActReads σ) (fuel : Nat) (e : Tree) (op : ObjectOp) : Prop
  | binds (at_ : SPos) (x : String) :
      pi.stmt.prod = "let_stmt" ∧ at_ = pos ∨
        pi.stmt.prod = "give_stmt" ∧ enclosingInit fn.body pos = some (at_, x) →
      Makes prm sp src fn { fn := name, pos, phase := 0 } pi rd fuel e op
        ((followingWith fn.body at_).map (stmtContinuation posInfo fn pos)) s!"{pos}.{0} {"object"}" (binderName x at_)
        [.declare x (binderName x at_) s!"{pos}.{0} {"object"}" s!"{pos}.{0} {"version"}"] →
      propagated? pi.stmt = none →
      (∀ act pi', pi'.stmt = pi.stmt →
        Unread (stmtRow (fun q _ => q) prm src posInfo { fn := name, pos, phase := 1 } act fn pi')) →
      Shaped prm sp src fn name pos pi rd fuel e op
  | keeps (phase : Nat) : phase = 1 ∨ phase = 15 ∧ pi.stmt.prod = "expr_stmt" →
      Makes prm sp src fn { fn := name, pos, phase := 0 } pi rd fuel e op (some ((pos, phase), []))
        s!"{pos}.0 {"result"}" (hiddenName "result" pos) [] →
      Shaped prm sp src fn name pos pi rd fuel e op

theorem object_shaped (grown : Grown pi.stmt) (next : pi.next = followingWith fn.body pos)
    (mem : e ∈ rowExprs pi.stmt) (object : objectOf prm src e = some (op, as))
    (single : pi.stmt.prod = "return_stmt" → pi.stmt.kids.filter (·.prod == "expr") = [e])
    (form : formOf pi.stmt = none)
    (some_ : stmtEdges prm sp src fn { fn := name, pos, phase := 0 } pi.stmt rd fuel ≠ []) :
    Shaped prm sp src fn name pos pi rd fuel e op := by
  obtain ⟨_, declared, _, _, _⟩ := object_alone (sp := sp) object
  have none_ := fun tag => object_no_value (sp := sp) (rd := rd) (fuel := fuel) object σ.truth tag
  by_cases ret : pi.stmt.prod = "return_stmt"
  · exact .keeps 1 (.inl rfl) (return_makes ret (single ret) object)
  by_cases bare : pi.stmt.prod = "expr_stmt"
  · obtain ⟨ks, eq⟩ := node_of_prod (by decide) bare
    obtain ⟨c, b, rfl⟩ := call_kids (grown _ _ eq)
    have kids : pi.stmt.kids = [.node "call" c, .leaf b] := by rw [eq]; rfl
    obtain rfl : e = .node "expr" [.node "call" c] := by simpa [rowExprs, bare, kids] using mem
    exact .keeps 15 (.inr ⟨rfl, bare⟩) (expr_makes bare kids object)
  by_cases sets : pi.stmt.prod = "set_stmt"
  · obtain ⟨ks, eq⟩ := node_of_prod (by decide) sets
    obtain ⟨x, p, y, e0, z, rfl⟩ := set_kids (grown _ _ eq)
    have kids : pi.stmt.kids = [.leaf x, .node "place" p, .leaf y, .node "expr" e0, .leaf z] := by rw [eq]; rfl
    have expr : pi.stmt.kids.find? (·.prod == "expr") = some (.node "expr" e0) := by simp [kids, Tree.prod]
    have target : pi.stmt.kids.find? (·.prod == "place") = some (.node "place" p) := by simp [kids, Tree.prod]
    obtain rfl : e = .node "expr" e0 := by simpa [rowExprs, sets, expr] using mem
    exact .keeps 1 (.inl rfl) (set_makes sets target expr object)
  by_cases gives : pi.stmt.prod = "give_stmt"
  · obtain ⟨ks, eq⟩ := node_of_prod (by decide) gives
    obtain ⟨x, e0, y, rfl⟩ := give_kids (grown _ _ eq)
    have kids : pi.stmt.kids = [.leaf x, .node "expr" e0, .leaf y] := by rw [eq]; rfl
    have expr : pi.stmt.kids.find? (·.prod == "expr") = some (.node "expr" e0) := by simp [kids, Tree.prod]
    obtain rfl : e = .node "expr" e0 := by simpa [rowExprs, gives, expr] using mem
    have test : testKind? pi.stmt = none := by simp [testKind?, valueForm?, gives]
    cases init : enclosingInit fn.body pos with
    | none =>
      refine absurd ?_ some_
      simp only [stmtEdges, early0, test, gives, init, Option.getD_none, ↓reduceIte]
    | some q =>
      refine .binds q.1 q.2 (.inr ⟨gives, init⟩) (give_makes gives init expr object)
        (by simp [propagated?, kids, Tree.prod]) fun act pi' same => ?_
      simp only [stmtRow, early1, same, gives, init, expr, BEq.rfl, Bool.true_or, ↓reduceIte]
      exact unread_edge
  by_cases lets : pi.stmt.prod = "let_stmt"
  · obtain ⟨ks, eq⟩ := node_of_prod (by decide) lets
    obtain ⟨x, y, z, v, cs, rfl, _, _, _, right⟩ := let_kids (grown _ _ eq) (by rw [← eq]; exact form)
    have kids : pi.stmt.kids = [.leaf x, .leaf y, .leaf z, .node v cs] := by rw [eq]; rfl
    have shapes : Shapes (.ref v) [.node v cs] :=
      grown.kid (by rw [kids]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        List.mem_cons_self))) _ _ rfl
    have inner : (Tree.node v cs).kids.find? (·.prod == "expr") = some e := by
      simp only [letRights, List.mem_cons, List.not_mem_nil, or_false] at right
      rw [eq] at mem
      rcases right with rfl | rfl | rfl | rfl <;> simpa [rowExprs, letRights, Tree.prod, Tree.kids] using mem
    simp only [letRights, List.mem_cons, List.not_mem_nil, or_false] at right
    rcases right with rfl | rfl | rfl | rfl
    · have noValue : valueForm? pi.stmt = none := by simp [valueForm?, kids, Tree.prod]
      have passed : propagated? pi.stmt = none := by simp [propagated?, kids, Tree.prod]
      refine .binds pos y.text (.inl ⟨lets, rfl⟩) (let_makes lets form noValue passed next kids
        (rhs := .node "ordinary_let_rhs" cs) (by simp [Tree.prod]) inner object) passed fun act pi' same => ?_
      have right : pi.stmt.kids.find? (·.prod == "ordinary_let_rhs") = some (.node "ordinary_let_rhs" cs) := by
        simp [kids, Tree.prod]
      simp only [stmtRow, early1, same, lets, form, noValue, right, BEq.rfl, ↓reduceIte]
      exact unread_edge
    · have noValue : valueForm? pi.stmt = none := by simp [valueForm?, kids, Tree.prod]
      have passed : propagated? pi.stmt = some e := by
        have found : pi.stmt.kids.find? (·.prod == "propagate_let_rhs") = some (.node "propagate_let_rhs" cs) := by
          simp [kids, Tree.prod]
        unfold propagated?
        rw [found, Option.bind_some]
        exact inner
      have test : testKind? pi.stmt = none := by simp [testKind?, noValue, lets]
      refine absurd ?_ some_
      simp only [stmtEdges, early0, test, lets, form, passed, declared, none_, Option.getD_none, Option.any_none,
        Bool.false_eq_true, ↓reduceIte]
    · have tests : valueForm? pi.stmt = some (.node "value_match" cs) := by
        rw [eq]
        simp [valueForm?, Tree.prod, Tree.kids]
      have test : testKind? pi.stmt = some "match_stmt" := by simp [testKind?, tests, Tree.prod]
      refine absurd ?_ some_
      simp only [stmtEdges, early0, test, tests, inner, declared, object_dispatched object, none_, Option.getD_some,
        ↓reduceIte]
    · have tests : valueForm? pi.stmt = some (.node "value_if" cs) := by
        rw [eq]
        simp [valueForm?, Tree.prod, Tree.kids]
      have test : testKind? pi.stmt = some "if_stmt" := by simp [testKind?, tests, Tree.prod]
      refine absurd ?_ some_
      simp only [stmtEdges, early0, test, tests, inner, declared, none_, Option.getD_some, ↓reduceIte]
  have noValue : valueForm? pi.stmt = none := by simp [valueForm?, lets]
  by_cases branches : pi.stmt.prod = "if_stmt"
  · have expr : pi.stmt.kids.find? (·.prod == "expr") = some e := by simpa [rowExprs, branches] using mem
    have test : testKind? pi.stmt = some "if_stmt" := by simp [testKind?, noValue, branches]
    refine absurd ?_ some_
    simp only [stmtEdges, early0, test, noValue, expr, declared, none_, Option.getD_some, Option.getD_none, ↓reduceIte]
  by_cases matches_ : pi.stmt.prod = "match_stmt"
  · have expr : pi.stmt.kids.find? (·.prod == "expr") = some e := by simpa [rowExprs, matches_] using mem
    have test : testKind? pi.stmt = some "match_stmt" := by simp [testKind?, noValue, matches_]
    refine absurd ?_ some_
    simp only [stmtEdges, early0, test, noValue, expr, declared, object_dispatched object, none_, Option.getD_some,
      Option.getD_none, ↓reduceIte]
  exfalso
  by_cases value : pi.stmt.prod = "value_if"
  · have test : testKind? pi.stmt = some "if_stmt" := by simp [testKind?, noValue, value]
    have expr : pi.stmt.kids.find? (·.prod == "expr") = some e := by simpa [rowExprs, value] using mem
    refine some_ ?_
    simp only [stmtEdges, early0, test, noValue, expr, declared, none_, Option.getD_some, Option.getD_none, ↓reduceIte]
  · unfold rowExprs at mem
    split at mem
    all_goals first
      | exact absurd mem List.not_mem_nil
      | (next is => first
          | exact ret is
          | exact sets is
          | exact gives is
          | exact branches is
          | exact matches_ is
          | exact value is
          | exact bare is
          | exact lets is)

/-- The release of an expression statement's handle leaves no scope. -/
theorem released_quiet {s0 : Tree} (stands : stmtAt fn.body pos = some s0) (kind : s0.stmt.prod = "expr_stmt") :
    leavingRootsBy posInfo fn pos 0 pos 15 [] = [] := by
  obtain ⟨i, info, stmt, here, header⟩ := SiteResume.call_scope stands kind
  have noValue : valueForm? i.stmt = none := by simp [valueForm?, stmt, kind]
  have plain : (i.stmt.prod == "give_stmt") = false := by simp [stmt, kind]
  unfold leavingRootsBy
  refine List.filter_eq_nil_iff.2 fun b mem => ?_
  simp [pointScopeBy, info, leavePhase, noValue, plain, here, header] at mem ⊢
  exact mem

end Shapes

section Statements

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {m m1 : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f g : Frame SourcePt} {st0 : State (R.setting src)} {inputs : SValuation → Prop}
  {strand st1 : Strand SourcePt} {fn : SourceFn} {s0 : Tree} {t : Store} {events : List RowEvent}
  {c : Control SourcePt} {e : Tree} {op : ObjectOp} {as : List Tree}

/-- A delivery whose continuation leaves no root leaves no atomic statement's
block. -/
def DeliveriesStay (fn : SourceFn) (pos : SPos) : Prop :=
  ∀ at_ x q, enclosingInit fn.body pos = some (at_, x) → followingWith fn.body at_ = some q →
    throughCompletion fn.body pos 0 (stmtContinuation posInfo fn pos q) = stmtContinuation posInfo fn pos q

/-- A statement whose first row makes an object or shares a handle took its
edge. -/
theorem object_goes {w : Witness R} {permits : HostPermits} (h : DescribePremises w permits src env entryStart received)
    (H : Here R src m prior s f strand fn s0 st0 inputs) (first : f.point.phase = 0)
    (listed : listStage? (R.params src) (R.source src) f.point.fn s0.stmt f.point.phase = none)
    (moved : partMove? (scopeAt fn f.point.pos) s0.stmt = none) (mem : e ∈ rowExprs s0.stmt)
    (object : objectOf (R.params src) (R.source src) e = some (op, as))
    (single : s0.stmt.prod = "return_stmt" → s0.stmt.kids.filter (·.prod == "expr") = [e])
    (form : formOf s0.stmt = none) (delivers : DeliveriesStay fn f.point.pos) (plain : m.Plain)
    (free : RaceFreeRuns (R.started src entryStart received) env)
    (reach : Reaches (R.started src entryStart received) env (Machine.start (R.started src entryStart received)) m)
    (others : OthersKeep R src env m prior) (expressions : ExpressionsTake R src env entryStart m prior)
    (writes : WritesTake R src env entryStart m prior)
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok t events c)
    (step : stepBy (R.started src entryStart received) env m s = some m1) (found : m1.strand? s = some st1)
    (on : st1.goesOn = some g) :
    (∀ names rel n, c ≠ .scopeExit names rel n) ∧ R.EdgeTaken src m prior s f g m1 st1 m1.view [] := by
  have source : Code.rowAt (R.code src) f.point f.act =
      sourceRowOf (R.params src) (R.source src) posInfo f.point f.act := by
    rcases H.row with row | row
    · exact row
    · rw [row] at ran
      cases ran
  obtain ⟨pi, read⟩ := statement_row (sp := R.stateParams src) H.caller H.fn_ H.stands listed moved
  have stmt : pi.stmt = s0.stmt := (read.whole first).1
  obtain ⟨some_, _, _⟩ := H.listed h.accepts h.reads
  rw [read.edges] at some_
  have at_ : f.point = { fn := f.point.fn, pos := f.point.pos, phase := 0 } := by
    rw [← first, ← H.caller]
  have shaped : Shaped (R.params src) (R.stateParams src) (R.source src) fn f.point.fn f.point.pos pi
      (actReads (R.params src) (R.stateParams src) (R.source src) fn f.point) (s0.stmt.tokens.length * 4 + 8) e op := by
    refine object_shaped (by rw [stmt]; exact grown_at h.reads H.mem H.stands) read.next
      (by rw [stmt]; exact mem) object (by rw [stmt]; exact single) (by rw [stmt]; exact form) ?_
    rw [← at_]
    exact some_
  have named : s0.stmt.prod ≠ "" := fun none_ => by simp [rowExprs, none_] at mem
  cases shaped with
  | binds at0 x kind makes passed jumps =>
    rw [← at_] at makes
    have kind : s0.stmt.prod = "let_stmt" ∧ at0 = f.point.pos ∨
        s0.stmt.prod = "give_stmt" ∧ enclosingInit fn.body f.point.pos = some (at0, x) := by
      rw [← stmt]
      exact kind
    have ret : s0.stmt.prod ≠ "return_stmt" := by
      rcases kind with ⟨kind, _⟩ | ⟨kind, _⟩ <;> rw [kind] <;> decide
    have other : s0.stmt.prod ∉ RootTypes.guardNames := by
      rcases kind with ⟨kind, _⟩ | ⟨kind, _⟩ <;> rw [kind] <;> decide
    have passed : propagated? s0.stmt = none := by rw [← stmt]; exact passed
    refine binding_goes h H first source read makes mem object named other ret passed moved ?_ ?_ free reach others
      expressions writes ran step found on
    · exact second_row H moved f.act fun pi' same _ => jumps f.act pi' (same.trans stmt.symm)
    · intro q next
      rcases kind with ⟨_, rfl⟩ | ⟨_, init⟩
      · exact SiteResume.continuation_stays H.stands next 0
      · exact delivers at0 x q init next
  | keeps phase late makes =>
    rw [← at_] at makes
    have other : s0.stmt.prod ∉ RootTypes.guardNames := fun guard => by
      simp only [RootTypes.guardNames, List.mem_cons, List.not_mem_nil, or_false] at guard
      rcases guard with guard | guard | guard <;> simp [rowExprs, guard] at mem
    refine keeping_goes h H first source read makes mem object named other (late.imp_right And.left) ?_ plain
      (slots_apart H h.accepts h.reads h.laws) free reach others expressions writes ran step found on
    rcases late with rfl | ⟨rfl, kind⟩
    · exact first_quiet
    · exact released_quiet H.stands (by rw [← stmt]; exact kind)

end Statements

end FormsProof

end Kernel
