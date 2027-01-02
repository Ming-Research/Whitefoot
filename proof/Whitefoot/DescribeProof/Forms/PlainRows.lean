module

public import Whitefoot.DescribeProof.Forms.Landing
public import Whitefoot.DescribeProof.Forms.RowRead
public import Whitefoot.DescribeProof.RootTypes.Assigned
public import Whitefoot.DescribeProof.RootTypes.Proved
public import Whitefoot.DescribeProof.Forms.Writing

/-!
# The rows of the plain group go on by their edges (part L8, #2025)

`plain_takes` says that a row of the plain group, executed from the machine a
strand stands at, goes on by an edge of its point or reached an undefined site.
It finds which form the statement has (`opening_takes`, `onward_takes`) and
gives that form's lemma what the grammar and the reading say of its trees
(`Forms/PlainTrees.lean`).
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open DescribeProof DescribeProof.Formed

private theorem node_prod (p : String) (ks : List Tree) : (Tree.node p ks).prod = p := rfl

private theorem leaf_prod (t : Tok) : (Tree.leaf t).prod = "" := rfl

section First

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {fn : SourceFn}
  {pt : SourcePt} {s0 : Tree}

/-- At phase 0 a statement of the plain group returns no list by stages and takes
no part out of a binding. -/
theorem first_unlisted (fn_ : src.fn? pt.fn = some fn) (stands : stmtAt fn.body pt.pos = some s0)
    (group : pointGroup prm sp src pt = .plain) (first : pt.phase = 0) :
    listStage? prm src pt.fn s0.stmt pt.phase = none ∧ partMove? (scopeAt fn pt.pos) s0.stmt = none := by
  obtain ⟨pi, info, stmt, scope, _, _⟩ := position_info stands
  unfold pointGroup at group
  simp only [fn_, Option.bind_some, info, stmt, scope] at group
  cases listed : listStage? prm src pt.fn s0.stmt pt.phase with
  | some x =>
    exfalso
    obtain ⟨es, i, second⟩ := x
    simp only [listed] at group
    repeat' split at group
    all_goals cases group
  | none =>
    refine ⟨rfl, ?_⟩
    simp only [listed] at group
    cases moved : partMove? (scopeAt fn pt.pos) s0.stmt with
    | none => rfl
    | some m =>
      simp only [statementMove_at_zero first listed, moved] at group
      rw [ite_eq_left first] at group
      cases group

/-- At phase 0 a statement of the plain group is read as the source writes it. -/
theorem first_row (caller : pt.caller = none) (fn_ : src.fn? pt.fn = some fn) (stands : stmtAt fn.body pt.pos = some s0)
    (group : pointGroup prm sp src pt = .plain) (first : pt.phase = 0) :
    ∃ pi, ReadAt prm sp src fn pt s0 pi (actReads prm sp src fn pt) (s0.stmt.tokens.length * 4 + 8) id := by
  obtain ⟨listed, moved⟩ := first_unlisted fn_ stands group first
  exact statement_row caller fn_ stands listed moved

/-- It is neither a return, nor an atomic statement, nor a propagation. -/
theorem first_plain (caller : pt.caller = none) (fn_ : src.fn? pt.fn = some fn) (stands : stmtAt fn.body pt.pos = some s0)
    (group : pointGroup prm sp src pt = .plain) (first : pt.phase = 0) :
    s0.stmt.prod ≠ "return_stmt" ∧ s0.stmt.prod ≠ "atomic_stmt" ∧ propagated? s0.stmt = none := by
  obtain ⟨pi, read⟩ := first_row caller fn_ stands group first
  have opening : openingGroup prm sp src pt.fn pi.stmt = .plain := by
    rcases plain_phase (read.group.trans group) with late | eight | ⟨one, _⟩ | ⟨_, opening⟩
    · rw [first] at late
      exact absurd late (by decide)
    · rw [first] at eight
      cases eight
    · rw [first] at one
      cases one
    · exact opening
  rw [(read.whole first).1] at opening
  obtain ⟨_, passed, kinds⟩ := plain_opening opening
  refine ⟨fun is => ?_, fun is => ?_, passed⟩ <;>
  · rw [is] at kinds
    rcases kinds with kind | ⟨kind, _⟩
    · exact absurd kind (by decide)
    · exact absurd kind (by decide)

end First

section Rows

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
  {st0 : State (R.setting src)} {inputs held : SValuation → Prop} {a : ArrivalAt (R.setting src)} {pt : SourcePt}
  {pi : PosInfo} {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree} {acc : List RowEvent}

/-- No root of the state has the name of a slot of the machine's: the one that
keeps a displaced value, or that of a call's result. -/
def SlotsApart {σ : StateSetting} (st : State σ) : Prop :=
  ∀ r ∈ st.roots, r.1 ≠ displacedName ∧ ∀ pos, r.1 ≠ hiddenName "result" pos

/-- The row of a statement that evaluates its expressions with no call and binds
one name at most, by its form. It is the statement's own row at phase 0, or the
second row of one that moves a part, for which `r` gives the source's trees. -/
theorem opening_takes {pm : PartMove}
    (row : AtRow R src env entryStart m prior s f st0 strand fn pt pi rd fuel written)
    (bindings : BindingRows R src m f strand) (first : pt.phase = 0)
    (r : RowRead (R.stateParams src) fn f.point.pos s0 pm pi.stmt rd written) (grown : Grown s0.stmt)
    (here : f.point.pos ∈ fnPositions fn) (stands : stmtAt fn.body f.point.pos = some s0) (reads : R.Reads src)
    (mem : fn ∈ (R.source src).fns)
    (group : openingGroup (R.params src) (R.stateParams src) (R.source src) pt.fn pi.stmt = .plain)
    (spare : s0.stmt.prod = "set_stmt" → Spare R src m f strand) (unnamed : SlotsApart st0)
    (fits : s0.stmt.prod = "set_stmt" → ∀ p e, pi.stmt.kids.find? (·.prod == "place") = some p →
      pi.stmt.kids.find? (·.prod == "expr") = some e → AssignsTyped R src st0 rd fuel p e)
    (given : s0.stmt.prod = "set_stmt" → ∀ p e, pi.stmt.kids.find? (·.prod == "place") = some p →
      pi.stmt.kids.find? (·.prod == "expr") = some e → ∀ tag v ws, targetActs rd fuel tag v p = some ws →
      (rd.exprTy e).isSome = true)
    (begun : Begun R src m prior s f st0 inputs strand fn pt pi acc a held) :
    OpeningTakes R src m prior s f st0 inputs strand fn pt pi rd fuel a.store acc := by
  obtain ⟨name, pos, phase, caller⟩ := pt
  obtain rfl : phase = 0 := first
  have at_ : pos = f.point.pos := row.pos
  have stands' : stmtAt fn.body pos = some s0 := by rw [at_]; exact stands
  have stays : ∀ k, leavesAtomic fn.body pos pos (leavePhase k) = false := fun k => Formed.own_stays stands' _
  obtain ⟨calls, passed, kinds⟩ := plain_opening group
  rcases kinds with kind | ⟨kind, form, value⟩
  · apply opening_of_takes
    simp only [List.mem_cons, List.not_mem_nil, or_false] at kind
    rcases kind with kind | kind | kind | kind | kind | kind | kind | kind
    · exact loop_takes row kind begun
    · exact invariant_takes row kind begun
    · exact break_takes row kind (.inl rfl) begun
    · exact continue_takes row kind (.inl rfl) begun
    · have kind0 : s0.stmt.prod = "expr_stmt" := r.back.prod.symm.trans kind
      obtain ⟨ks, eq⟩ := node_of_prod (by decide) kind0
      obtain ⟨c, b, rfl⟩ := call_kids (grown _ _ eq)
      have kids0 : s0.stmt.kids = [.node "call" c, .leaf b] := by rw [eq]; rfl
      have whole := unguarded grown (.inl (by rw [kind0]; decide))
      obtain ⟨c', rest, kids, back⟩ := r.first kids0
      have isCall : c'.prod = "call" := by rw [← r.prod c', back] <;> rfl
      obtain ⟨call, declared, spawn, object, _, noStart⟩ := calls (.node "expr" [c']) (by simp [rowExprs, kind, kids])
      refine expr_takes row kind kids isCall ?_ call declared spawn object noStart begun
      rw [r.one, back]
      exact call_typed here stands whole (by rw [kids0]; exact List.mem_cons_self) (by rw [kind0]; decide) rfl
    · have kind0 : s0.stmt.prod = "give_stmt" := r.back.prod.symm.trans kind
      obtain ⟨ks, eq⟩ := node_of_prod (by decide) kind0
      obtain ⟨x, e, y, rfl⟩ := give_kids (grown _ _ eq)
      have expr0 : s0.stmt.kids.find? (·.prod == "expr") = some (.node "expr" e) := by
        rw [eq]
        simp [Tree.prod, Tree.kids]
      have whole := unguarded grown (.inl (by rw [kind0]; decide))
      obtain ⟨e', expr, back⟩ := r.found expr0
      obtain ⟨call, declared, _, object, _, _⟩ := calls e' (by simp [rowExprs, kind, expr])
      cases init : enclosingInit fn.body pos with
      | none =>
        have test : testKind? pi.stmt = none := by simp [testKind?, valueForm?, kind]
        refine absurd ?_ row.some_
        simp only [stmtEdges, early0, test, kind, init, Option.getD_none, ↓reduceIte]
      | some q =>
        refine give_takes row kind init expr ?_ ?_ call declared object bindings begun
        · rw [back]
          exact kid_typed here stands whole (List.mem_of_find?_eq_some expr0) (by rw [kind0]; decide) rfl
        · rw [r.exprs, back]
          exact delivered_given here stands reads mem kind0 (q := q.1) (x := q.2) (by rw [← at_]; exact init) expr0
    · have kind0 : s0.stmt.prod = "if_stmt" := r.back.prod.symm.trans kind
      obtain ⟨ks, eq⟩ := node_of_prod (by decide) kind0
      obtain ⟨x, e, rest, rfl⟩ := tested_kids (.inl rfl) (grown _ _ eq)
      have expr0 : s0.stmt.kids.find? (·.prod == "expr") = some (.node "expr" e) := by
        rw [eq]
        simp [Tree.prod, Tree.kids]
      have whole := unguarded grown (.inl (by rw [kind0]; decide))
      obtain ⟨e', expr, back⟩ := r.found expr0
      obtain ⟨call, declared, _, object, _, _⟩ := calls e' (by simp [rowExprs, kind, expr])
      have plain : valueForm? s0.stmt = none := by simp [valueForm?, kind0]
      have test : testKind? s0.stmt = some "if_stmt" := by simp [testKind?, plain, kind0]
      refine if_takes row (.inl kind) expr ?_ call declared object ?_ stays (test_quiet stands' (.inl kind0)) begun
      · rw [back]
        exact kid_typed here stands whole (List.mem_of_find?_eq_some expr0) (by rw [kind0]; decide) rfl
      · rw [r.exprs, back]
        exact condition_typed here stands reads.types mem test (by rw [plain]; exact expr0)
    · have kind0 : s0.stmt.prod = "set_stmt" := r.back.prod.symm.trans kind
      obtain ⟨ks, eq⟩ := node_of_prod (by decide) kind0
      obtain ⟨x, p, y, e, z, rfl⟩ := set_kids (grown _ _ eq)
      have expr0 : s0.stmt.kids.find? (·.prod == "expr") = some (.node "expr" e) := by
        rw [eq]
        simp [Tree.prod, Tree.kids]
      have target0 : s0.stmt.kids.find? (·.prod == "place") = some (.node "place" p) := by
        rw [eq]
        simp [Tree.prod, Tree.kids]
      have whole := unguarded grown (.inl (by rw [kind0]; decide))
      have live : Listed.erased true s0.stmt.prod = false := by rw [kind0]; decide
      obtain ⟨e', expr, back⟩ := r.found expr0
      obtain ⟨p', target, backTarget⟩ := r.found target0
      have isExpr : e'.prod = "expr" := by rw [← r.prod e', back] <;> rfl
      have isPlace : p'.prod = "place" := by rw [← r.prod p', backTarget] <;> rfl
      have inside0 : (f.point.pos, .node "expr" e) ∈ typedExprs fn :=
        kid_typed here stands whole (List.mem_of_find?_eq_some expr0) live rfl
      have inside : (f.point.pos, written e') ∈ typedExprs fn := by rw [back]; exact inside0
      have within : Walked fn f.point.pos written p' := by
        refine .inl ?_
        have fit : RootTypes.Each RootTypes.Fit (.node "place" p) :=
          ((RootTypes.stmt_derived reads mem stands).imp fun _ h => h.fit).kid (List.mem_of_find?_eq_some target0)
        rw [r.place p' (r.free (by rw [backTarget]; exact fit)), backTarget]
        exact kid_place here stands whole (List.mem_of_find?_eq_some target0) live rfl
      obtain ⟨call, declared, _, object, _, _⟩ := calls e' (by simp [rowExprs, kind, expr])
      have update : updateOf (R.params src) (R.source src) pi.stmt = none := by
        simp only [updateOf, expr, Option.bind_some, call]
      refine set_takes row kind target within isPlace expr inside (given kind0 _ _ target expr) update call declared
        object (spare kind0) (fun x there => (unnamed x there).1) (fits kind0 _ _ target expr) bindings ?_ begun
      intro direct ty tyEq
      rw [r.exprs, back] at tyEq
      cases borrow : borrowedOutright (.node "expr" e) with
      | none => exact (direct (r.outright reads mem isExpr inside (by rw [back]; exact borrow))).elim
      | some q =>
        obtain ⟨t, ref, _⟩ := reads.types.borrows fn mem _ inside0 q ty borrow tyEq
        exact ⟨t, ref⟩
  · have kind0 : s0.stmt.prod = "let_stmt" := r.back.prod.symm.trans kind
    have form0 : formOf s0.stmt = none := (RootTypes.form_back r.back kind).symm.trans form
    obtain ⟨ks, eq⟩ := node_of_prod (by decide) kind0
    obtain ⟨x, y, z, v, cs, rfl, _, _, _, right⟩ := let_kids (grown _ _ eq) (by rw [← eq]; exact form0)
    have kids0 : s0.stmt.kids = [.leaf x, .leaf y, .leaf z, .node v cs] := by rw [eq]; rfl
    obtain ⟨v', kids, backSide⟩ := r.binds kids0
    have side : v'.prod = v := by rw [← r.prod v', backSide] <;> rfl
    have there : Tree.node v cs ∈ s0.stmt.kids := by
      rw [kids0]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have shapes : Shapes (.ref v) [.node v cs] := grown.kid there _ _ rfl
    have whole := unguarded grown (.inr ⟨kind0, form0⟩)
    have live : Listed.erased true s0.stmt.prod = false := by rw [kind0]; decide
    simp only [letRights, List.mem_cons, List.not_mem_nil, or_false] at right
    rcases right with rfl | rfl | rfl | rfl
    · obtain ⟨e, u, rfl⟩ := right_kids shapes
      obtain ⟨_, e', expr, back⟩ := r.inner (q := "expr") (c := .node "expr" e) backSide (by decide) (by decide)
        (by simp [Tree.prod])
      have noValue : valueForm? pi.stmt = none := by simp [valueForm?, kids, side, leaf_prod]
      obtain ⟨call, declared, spawn, object, _, noStart⟩ := calls e'
        (by simp [rowExprs, kind, kids, letRights, side, leaf_prod, expr])
      refine let_takes row kind form noValue passed kids (rhs := v') (by simp [side, leaf_prod]) expr ?_ ?_
        call declared spawn object noStart bindings begun
      · rw [back]
        exact inner_typed here stands whole there live (by rw [kind0]; simp [Listed.nestedIn, Tree.prod])
          List.mem_cons_self (by simp [Listed.erased, Tree.prod]) rfl
      · obtain ⟨_, _, map⟩ := RootTypes.map_read reads mem
        obtain ⟨_, _, _, _, _, is, _⟩ := RootTypes.let_typed reads mem map.toMapGiven here stands kind0 kids0
          (rhs := .node "ordinary_let_rhs" [.node "expr" e, .leaf u]) (e := .node "expr" e)
          (by simp [kids0, Tree.prod]) (by simp [Tree.prod, Tree.kids])
        rw [r.exprs, back, is]
        rfl
    · obtain ⟨u, e, w, rfl⟩ := propagated_kids shapes
      obtain ⟨_, e', expr, _⟩ := r.inner (q := "expr") (c := .node "expr" e) backSide (by decide) (by decide)
        (by simp [Tree.prod])
      exact absurd passed (by simp [propagated?, kids, side, leaf_prod, expr])
    · have is := value v' (by simp [valueForm?, kind, kids, side, leaf_prod])
      rw [side] at is
      exact absurd is (by decide)
    · obtain ⟨u, e, rest, rfl⟩ := tested_kids (.inr rfl) shapes
      obtain ⟨_, e', expr, back⟩ := r.inner (q := "expr") (c := .node "expr" e) backSide (by decide) (by decide)
        (by simp [Tree.prod])
      have tests : valueForm? pi.stmt = some v' := by simp [valueForm?, kind, kids, side, leaf_prod]
      have tests0 : valueForm? s0.stmt = some (.node "value_if" (.leaf u :: .node "expr" e :: rest)) := by
        simp [valueForm?, kind0, kids0, node_prod, leaf_prod]
      obtain ⟨call, declared, _, object, _, _⟩ := calls e'
        (by simp [rowExprs, kind, kids, letRights, side, leaf_prod, expr])
      have test : testKind? s0.stmt = some "if_stmt" := by simp [testKind?, tests0, Tree.prod]
      apply opening_of_takes
      refine value_if_takes row kind form tests side expr ?_ call declared object ?_ stays
        (test_quiet stands' (.inr (by rw [tests0]; rfl))) begun
      · rw [back]
        exact inner_typed here stands whole there live (by rw [kind0]; simp [Listed.nestedIn, Tree.prod])
          (List.mem_cons_of_mem _ List.mem_cons_self) (by simp [Listed.erased, Tree.prod]) rfl
      · rw [r.exprs, back]
        exact condition_typed here stands reads.types mem test (by simp [tests0, Tree.prod, Tree.kids])

/-- A later phase of the plain group: a jump. -/
theorem onward_takes (row : AtRow R src env entryStart m prior s f st0 strand fn pt pi rd fuel written)
    (later : pt.phase ≠ 0)
    (group : stmtGroup (R.params src) (R.stateParams src) (R.source src) pt.fn pi.stmt pt.phase = .plain)
    (unnamed : SlotsApart st0) (begun : Begun R src m prior s f st0 inputs strand fn pt pi acc a held) :
    Takes R src m prior s f st0 inputs strand fn pt pi rd fuel a.store acc := by
  obtain ⟨name, pos, phase, caller⟩ := pt
  rcases plain_phase group with late | eight | ⟨one, kind⟩ | ⟨none_, _⟩
  · refine leaving_takes row late (fun x mem => ?_) begun
    have is : x = hiddenName "result" pos := by
      unfold takenNames at mem
      split at mem
      · split at mem
        · exact List.mem_singleton.1 mem
        · cases mem
      · cases mem
    rw [is]
    exact ⟨hidden_reserved (w := "#result") (by decide +kernel) (by decide +kernel) pos,
      fun y there => (unnamed y there).2 pos⟩
  · obtain rfl : phase = 8 := eight
    by_cases kind : pi.stmt.prod = "atomic_stmt"
    · exact atomic_after_takes row kind begun
    · exact absurd (other_eight kind) row.some_
  · obtain rfl : phase = 1 := one
    exact loop_empty_takes row kind begun
  · exact absurd none_ later

/-- An assignment's row writes a value of its target's type. -/
theorem assigns_typed (h : Here R src m prior s f strand fn s0 st0 inputs) (accepts : R.Accepts src) (reads : R.Reads src)
    (laws : StateLaws (R.setting src)) (kind : s0.stmt.prod = "set_stmt") {p e : Tree} (fuel : Nat)
    (target : s0.stmt.kids.find? (·.prod == "place") = some p) (expr : s0.stmt.kids.find? (·.prod == "expr") = some e) :
    AssignsTyped R src st0 (actReads (R.params src) (R.stateParams src) (R.source src) fn f.point) fuel p e := by
  intro tag tag' acts v ws gives writes formed before act last
  obtain ⟨_, _, here⟩ := h.listed accepts reads
  obtain ⟨rootTy, pageTy, map⟩ := RootTypes.map_read reads h.mem
  obtain ⟨wf, typed⟩ := (RootTypes.coded R src accepts reads laws h.mem).rows f.point h.named st0 h.state h.caller
  have whole := unguarded (grown_at reads h.mem h.stands) (.inl (by rw [kind]; decide))
  have live : Listed.erased true s0.stmt.prod = false := by rw [kind]; decide
  have place : p.prod = "place" := by simpa using List.find?_some target
  have value : e.prod = "expr" := by simpa using List.find?_some expr
  exact RootTypes.assigned_typed reads laws h.mem map here wf typed place
    (kid_place here h.stands whole (List.mem_of_find?_eq_some target) live place)
    (kid_typed here h.stands whole (List.mem_of_find?_eq_some expr) live value)
    (target_passed here h.stands reads.types h.mem kind target expr) gives writes formed last

/-- The reading gives the value of an assignment a type, where the acts of its target
find the place. -/
theorem assigns_given (h : Here R src m prior s f strand fn s0 st0 inputs) (accepts : R.Accepts src) (reads : R.Reads src)
    (kind : s0.stmt.prod = "set_stmt") {p e : Tree} (fuel : Nat)
    (target : s0.stmt.kids.find? (·.prod == "place") = some p) (expr : s0.stmt.kids.find? (·.prod == "expr") = some e) :
    ∀ tag v ws, targetActs (actReads (R.params src) (R.stateParams src) (R.source src) fn f.point) fuel tag v p = some ws →
      ((actReads (R.params src) (R.stateParams src) (R.source src) fn f.point).exprTy e).isSome = true := by
  intro tag v ws writes
  obtain ⟨_, _, here⟩ := h.listed accepts reads
  obtain ⟨rootTy, pageTy, map⟩ := RootTypes.map_read reads h.mem
  have whole := unguarded (grown_at reads h.mem h.stands) (.inl (by rw [kind]; decide))
  have live : Listed.erased true s0.stmt.prod = false := by rw [kind]; decide
  have place : p.prod = "place" := by simpa using List.find?_some target
  exact RootTypes.assigned_given reads h.mem map place
    (kid_place here h.stands whole (List.mem_of_find?_eq_some target) live place)
    (target_passed here h.stands reads.types h.mem kind target expr) writes

/-- A row of the plain group goes on by an edge of its point, or reached an
undefined site. -/
theorem plain_takes (h : Here R src m prior s f strand fn s0 st0 inputs)
    (ordinary : (R.code src).preparationNames f.point = none) {w : Witness R} {permits : HostPermits}
    (premises : StaticPremises w permits src env entryStart received)
    (bindings : BindingRows R src m f strand)
    (expressions : ExpressionsTake R src env entryStart m prior)
    (writes : WritesTake R src env entryStart m prior)
    (source : Code.rowAt (R.code src) f.point f.act =
      sourceRowOf (R.params src) (R.source src) posInfo f.point f.act)
    (group : pointGroup (R.params src) (R.stateParams src) (R.source src) f.point = .plain)
    (spare : s0.stmt.prod = "set_stmt" → Spare R src m f strand) (unnamed : SlotsApart st0) :
    Does strand.reach
      (Went R src m prior s f st0 inputs strand.reach
        (symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point))
      (R.SiteReached src) (Code.rowAt (R.code src) f.point f.act) m.store [] := by
  by_cases first : f.point.phase = 0
  · obtain ⟨pi, read⟩ := first_row (sp := R.stateParams src) h.caller h.fn_ h.stands group first
    have row := h.atRow ordinary premises.static expressions writes read
    have begun := h.begun premises.validity source read
    have opening : openingGroup (R.params src) (R.stateParams src) (R.source src) f.point.fn pi.stmt = .plain := by
      rcases plain_phase (read.group.trans group) with late | eight | ⟨one, _⟩ | ⟨_, opening⟩
      · rw [first] at late
        exact absurd late (by decide)
      · rw [first] at eight
        cases eight
      · rw [first] at one
        cases one
      · exact opening
    obtain ⟨_, _, here⟩ := h.listed premises.accepts premises.reads
    have stmt := (read.whole first).1
    have takes := opening_takes row bindings first (RowRead.own stmt rfl) (grown_at premises.reads h.mem h.stands) here
      h.stands premises.reads h.mem opening spare unnamed (fun kind p e target expr =>
        assigns_typed h premises.accepts premises.reads premises.laws kind _ (by rw [← stmt]; exact target)
          (by rw [← stmt]; exact expr))
      (fun kind p e target expr => assigns_given h premises.accepts premises.reads kind _
        (by rw [← stmt]; exact target) (by rw [← stmt]; exact expr)) begun
    rw [source, read.row, read.edges, ← h.own]
    obtain ⟨pi0, info, _, scope, _⟩ := position_info h.stands
    have empty : savedOperandEnds posInfo fn f.point.pos (scopeAt fn f.point.pos) = [] := by
      simp [savedOperandEnds, info, scope]
    exact ⟨fun t events c ok => (takes.1 t events c ok).resolve_right (fun bad => bad.1 empty), takes.2⟩
  · obtain ⟨pi, rd, fuel, written, read⟩ := plain_row (sp := R.stateParams src) h.caller h.fn_ h.stands group
    have takes := onward_takes (h.atRow ordinary premises.static expressions writes read) first (read.group.trans group) unnamed
      (h.begun premises.validity source read)
    rw [source, read.row, read.edges, ← h.own]
    exact takes

end Rows

end FormsProof

end Kernel
