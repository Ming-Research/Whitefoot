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

theorem object_shaped (next : pi.next = followingWith fn.body pos) (kids0 : RowKids e pi.stmt)
    (object : objectOf prm src e = some (op, as))
    (some_ : stmtEdges prm sp src fn { fn := name, pos, phase := 0 } pi.stmt rd fuel ≠ []) :
    Shaped prm sp src fn name pos pi rd fuel e op := by
  obtain ⟨_, declared, _, _, _⟩ := object_alone (sp := sp) object
  have none_ := fun tag => object_no_value (sp := sp) (rd := rd) (fuel := fuel) object σ.truth tag
  have prod := kids0.prod
  have form_ := kids0.form
  generalize eq : pi.stmt = stmt0 at kids0
  cases kids0 with
  | returns ks single =>
    have ret : pi.stmt.prod = "return_stmt" := by rw [eq]; rfl
    exact .keeps 1 (.inl rfl) (return_makes ret (by rw [eq]; exact single) object)
  | bare c b is =>
    subst is
    have bare : pi.stmt.prod = "expr_stmt" := by rw [eq]; rfl
    have kids : pi.stmt.kids = [c, .leaf b] := by rw [eq]; rfl
    exact .keeps 15 (.inr ⟨rfl, bare⟩) (expr_makes bare kids object)
  | sets x p y z =>
    obtain ⟨e0, rfl⟩ := node_of_prod (by decide) prod
    have sets : pi.stmt.prod = "set_stmt" := by rw [eq]; rfl
    have kids : pi.stmt.kids = [.leaf x, .node "place" p, .leaf y, .node "expr" e0, .leaf z] := by rw [eq]; rfl
    have expr : pi.stmt.kids.find? (·.prod == "expr") = some (.node "expr" e0) := by simp [kids, Tree.prod]
    have target : pi.stmt.kids.find? (·.prod == "place") = some (.node "place" p) := by simp [kids, Tree.prod]
    exact .keeps 1 (.inl rfl) (set_makes sets target expr object)
  | gives x y =>
    obtain ⟨e0, rfl⟩ := node_of_prod (by decide) prod
    have gives : pi.stmt.prod = "give_stmt" := by rw [eq]; rfl
    have kids : pi.stmt.kids = [.leaf x, .node "expr" e0, .leaf y] := by rw [eq]; rfl
    have expr : pi.stmt.kids.find? (·.prod == "expr") = some (.node "expr" e0) := by simp [kids, Tree.prod]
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
  | lets x y z v cs right inner _ =>
    have lets : pi.stmt.prod = "let_stmt" := by rw [eq]; rfl
    have form := form_ lets
    have kids : pi.stmt.kids = [.leaf x, .leaf y, .leaf z, .node v cs] := by rw [eq]; rfl
    have inner : (Tree.node v cs).kids.find? (·.prod == "expr") = some e := inner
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
  | tests p ks among found =>
    have kids : pi.stmt.kids = ks := by rw [eq]; rfl
    have expr : pi.stmt.kids.find? (·.prod == "expr") = some e := by rw [kids]; exact found
    have named : pi.stmt.prod = p := by rw [eq]; rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at among
    refine absurd ?_ some_
    rcases among with rfl | rfl | rfl
    · have noValue : valueForm? pi.stmt = none := by simp [valueForm?, named]
      have test : testKind? pi.stmt = some "if_stmt" := by simp [testKind?, noValue, named]
      simp only [stmtEdges, early0, test, noValue, expr, declared, none_, Option.getD_some, Option.getD_none,
        ↓reduceIte]
    · have noValue : valueForm? pi.stmt = none := by simp [valueForm?, named]
      have test : testKind? pi.stmt = some "match_stmt" := by simp [testKind?, noValue, named]
      simp only [stmtEdges, early0, test, noValue, expr, declared, object_dispatched object, none_, Option.getD_some,
        Option.getD_none, ↓reduceIte]
    · have noValue : valueForm? pi.stmt = none := by simp [valueForm?, named]
      have test : testKind? pi.stmt = some "if_stmt" := by simp [testKind?, noValue, named]
      simp only [stmtEdges, early0, test, noValue, expr, declared, none_, Option.getD_some, Option.getD_none,
        ↓reduceIte]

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
  {c : Control SourcePt} {e e' : Tree} {op : ObjectOp} {as : List Tree} {pi : PosInfo} {rd : ActReads (R.setting src)}
  {fuel : Nat} {written : Tree → Tree} {gone : List String}

/-- A delivery whose continuation leaves no root leaves no atomic statement's
block. -/
def DeliveriesStay (fn : SourceFn) (pos : SPos) : Prop :=
  ∀ at_ x q, enclosingInit fn.body pos = some (at_, x) → followingWith fn.body at_ = some q →
    throughCompletion fn.body pos 0 (stmtContinuation posInfo fn pos q) = stmtContinuation posInfo fn pos q

/-- A statement whose own row makes an object or shares a handle took its edge. -/
theorem object_goes {w : Witness R} {permits : HostPermits} (h : DescribePremises w permits src env entryStart received)
    (H : Here R src m prior s f strand fn s0 st0 inputs)
    (open_ : OpenAt (R.params src) (R.stateParams src) (R.source src) fn f.point s0 pi rd fuel written gone)
    (kids : RowKids e s0.stmt) (mem : e' ∈ rowExprs pi.stmt)
    (object : objectOf (R.params src) (R.source src) e' = some (op, as))
    (delivers : DeliveriesStay fn f.point.pos) (plain : m.Plain)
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
  have some_ := open_.some_ (H.listed h.accepts h.reads).1
  have at_ := opening_at H
  have shaped : Shaped (R.params src) (R.stateParams src) (R.source src) fn f.point.fn f.point.pos pi rd
      fuel e' op := by
    refine object_shaped open_.next (object_restated h H open_ kids mem object).1 object ?_
    rw [← at_]
    exact some_
  cases shaped with
  | binds at0 x kind makes passed jumps =>
    rw [← at_] at makes
    have ret : pi.stmt.prod ≠ "return_stmt" := by
      rcases kind with ⟨kind, _⟩ | ⟨kind, _⟩ <;> rw [kind] <;> decide
    refine binding_goes h H source open_ makes kids mem object ret passed (second_row H open_ f.act fun pi' same =>
      jumps f.act pi' same) (fun q next => ?_) free reach others expressions writes ran step found on
    rcases kind with ⟨_, rfl⟩ | ⟨_, init⟩
    · exact SiteResume.continuation_stays H.stands next 0
    · exact delivers at0 x q init next
  | keeps phase late makes =>
    rw [← at_] at makes
    refine keeping_goes h H source open_ makes kids mem object (late.imp_right And.left) ?_ plain
      (slots_apart H h.accepts h.reads h.laws) free reach others expressions writes ran step found on
    rcases late with rfl | ⟨rfl, kind⟩
    · exact first_quiet
    · exact released_quiet H.stands (by rw [← open_.kind]; exact kind)

end Statements

end FormsProof

end Kernel
