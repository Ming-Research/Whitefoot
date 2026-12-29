import Whitefoot.DescribeProof.Forms.Landing
import Whitefoot.DescribeProof.RootTypes.Assigned
import Whitefoot.DescribeProof.RootTypes.Proved

/-!
# The rows of the plain group go on by their edges (part L8, #2025)

`plain_takes` says that a row of the plain group, executed from the machine a
strand stands at, goes on by an edge of its point or reached an undefined site.
It finds which form the statement has (`opening_takes`, `onward_takes`) and
gives that form's lemma what the grammar and the reading say of its trees
(`Forms/PlainTrees.lean`).
-/

namespace Kernel

namespace FormsProof

open DescribeProof DescribeProof.Formed

private theorem node_prod (p : String) (ks : List Tree) : (Tree.node p ks).prod = p := rfl

private theorem node_kids (p : String) (ks : List Tree) : (Tree.node p ks).kids = ks := rfl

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
      simp only [moved] at group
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

/-- Phase 0 of a statement of the plain group, by its form. -/
theorem opening_takes (row : AtRow R src env entryStart m prior s f st0 strand fn pt pi rd fuel id)
    (bindings : BindingRows R src m f strand) (first : pt.phase = 0)
    (stmt : pi.stmt = s0.stmt) (grown : Grown s0.stmt) (here : f.point.pos ∈ fnPositions fn)
    (stands : stmtAt fn.body f.point.pos = some s0) (reads : R.Reads src)
    (mem : fn ∈ (R.source src).fns) (typed : rd.exprTy = (R.stateParams src).exprTy fn f.point.pos)
    (group : openingGroup (R.params src) (R.stateParams src) (R.source src) pt.fn pi.stmt = .plain)
    (spare : s0.stmt.prod = "set_stmt" → Spare R src m f strand) (unnamed : SlotsApart st0)
    (fits : s0.stmt.prod = "set_stmt" → ∀ p e, pi.stmt.kids.find? (·.prod == "place") = some p →
      pi.stmt.kids.find? (·.prod == "expr") = some e → AssignsTyped R src st0 rd fuel p e)
    (given : s0.stmt.prod = "set_stmt" → ∀ p e, pi.stmt.kids.find? (·.prod == "place") = some p →
      pi.stmt.kids.find? (·.prod == "expr") = some e → ∀ tag v ws, targetActs rd fuel tag v p = some ws →
      (rd.exprTy e).isSome = true)
    (begun : Begun R src m prior s f st0 inputs strand fn pt pi acc a held) :
    Takes R src m prior s f st0 inputs strand fn pt pi rd fuel a.store acc := by
  obtain ⟨name, pos, phase, caller⟩ := pt
  obtain rfl : phase = 0 := first
  have at_ : pos = f.point.pos := row.pos
  have stands' : stmtAt fn.body pos = some s0 := by rw [at_]; exact stands
  have grown' : Grown pi.stmt := by rw [stmt]; exact grown
  have stays : ∀ k, leavesAtomic fn.body pos pos (leavePhase k) = false := fun k => Formed.own_stays stands' _
  obtain ⟨calls, passed, kinds⟩ := plain_opening group
  rcases kinds with kind | ⟨kind, form, value⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at kind
    rcases kind with kind | kind | kind | kind | kind | kind | kind | kind
    · exact loop_takes row kind begun
    · exact invariant_takes row kind begun
    · exact break_takes row kind (.inl rfl) begun
    · exact continue_takes row kind (.inl rfl) begun
    · obtain ⟨ks, eq⟩ := node_of_prod (by decide) kind
      obtain ⟨c, b, rfl⟩ := call_kids (grown' _ _ eq)
      have kids : pi.stmt.kids = [.node "call" c, .leaf b] := by rw [eq]; rfl
      have kind0 : s0.stmt.prod = "expr_stmt" := by rw [← stmt]; exact kind
      have whole := unguarded grown (.inl (by rw [kind0]; decide))
      obtain ⟨call, declared, spawn, object, _, noStart⟩ := calls (.node "expr" [.node "call" c]) (by simp [rowExprs, kind, kids])
      exact expr_takes row kind kids rfl (call_typed here stands whole (by rw [← stmt, kids]; exact List.mem_cons_self)
        (by rw [kind0]; decide) rfl) call declared spawn object noStart begun
    · obtain ⟨ks, eq⟩ := node_of_prod (by decide) kind
      obtain ⟨x, e, y, rfl⟩ := give_kids (grown' _ _ eq)
      have kids : pi.stmt.kids = [.leaf x, .node "expr" e, .leaf y] := by rw [eq]; rfl
      have kind0 : s0.stmt.prod = "give_stmt" := by rw [← stmt]; exact kind
      have whole := unguarded grown (.inl (by rw [kind0]; decide))
      have expr : pi.stmt.kids.find? (·.prod == "expr") = some (.node "expr" e) := by simp [kids, Tree.prod]
      obtain ⟨call, declared, _, object, _, _⟩ := calls (.node "expr" e) (by simp [rowExprs, kind, expr])
      cases init : enclosingInit fn.body pos with
      | none =>
        have test : testKind? pi.stmt = none := by simp [testKind?, valueForm?, kind]
        refine absurd ?_ row.some_
        simp only [stmtEdges, early0, test, kind, init, Option.getD_none, ↓reduceIte]
      | some q =>
        refine give_takes row kind init expr (kid_typed here stands whole
          (by rw [← stmt]; exact List.mem_of_find?_eq_some expr) (by rw [kind0]; decide) rfl) ?_ call declared object bindings begun
        rw [typed]
        exact delivered_given here stands reads mem kind0 (q := q.1) (x := q.2)
          (by rw [← at_]; exact init) (by rw [← stmt]; exact expr)
    · obtain ⟨ks, eq⟩ := node_of_prod (by decide) kind
      obtain ⟨x, e, rest, rfl⟩ := tested_kids (.inl rfl) (grown' _ _ eq)
      have kids : pi.stmt.kids = .leaf x :: .node "expr" e :: rest := by rw [eq]; rfl
      have kind0 : s0.stmt.prod = "if_stmt" := by rw [← stmt]; exact kind
      have whole := unguarded grown (.inl (by rw [kind0]; decide))
      have expr : pi.stmt.kids.find? (·.prod == "expr") = some (.node "expr" e) := by simp [kids, Tree.prod]
      obtain ⟨call, declared, _, object, _, _⟩ := calls (.node "expr" e) (by simp [rowExprs, kind, expr])
      have plain : valueForm? pi.stmt = none := by simp [valueForm?, kind]
      have test : testKind? s0.stmt = some "if_stmt" := by
        rw [← stmt]
        simp [testKind?, plain, kind]
      refine if_takes row kind expr (kid_typed here stands whole
        (by rw [← stmt]; exact List.mem_of_find?_eq_some expr) (by rw [kind0]; decide) rfl) call declared object ?_
        stays (test_quiet stands' (.inl kind0)) begun
      rw [typed]
      exact condition_typed here stands reads.types mem test (by rw [← stmt, plain]; exact expr)
    · obtain ⟨ks, eq⟩ := node_of_prod (by decide) kind
      obtain ⟨x, p, y, e, z, rfl⟩ := set_kids (grown' _ _ eq)
      have kids : pi.stmt.kids = [.leaf x, .node "place" p, .leaf y, .node "expr" e, .leaf z] := by rw [eq]; rfl
      have kind0 : s0.stmt.prod = "set_stmt" := by rw [← stmt]; exact kind
      have whole := unguarded grown (.inl (by rw [kind0]; decide))
      have expr : pi.stmt.kids.find? (·.prod == "expr") = some (.node "expr" e) := by simp [kids, Tree.prod]
      have target : pi.stmt.kids.find? (·.prod == "place") = some (.node "place" p) := by simp [kids, Tree.prod]
      obtain ⟨call, declared, _, object, _, _⟩ := calls (.node "expr" e) (by simp [rowExprs, kind, expr])
      have update : updateOf (R.params src) (R.source src) pi.stmt = none := by
        simp only [updateOf, expr, Option.bind_some, call]
      have live : Listed.erased true s0.stmt.prod = false := by rw [kind0]; decide
      refine set_takes row kind target (place_walked here stands whole
        (by rw [← stmt]; exact List.mem_of_find?_eq_some target) live rfl) rfl expr (kid_typed here stands whole
        (by rw [← stmt]; exact List.mem_of_find?_eq_some expr) live rfl) (given kind0 _ _ target expr) update call declared
        object (spare kind0)
        (fun r there => (unnamed r there).1) (fits kind0 _ _ target expr) bindings ?_ begun
      intro direct ty tyEq
      rw [typed] at tyEq
      cases borrow : borrowedOutright (.node "expr" e) with
      | none => exact (direct borrow).elim
      | some q =>
        obtain ⟨t, ref, _⟩ := reads.types.borrows fn mem _
          (kid_typed here stands whole (by rw [← stmt]; exact List.mem_of_find?_eq_some expr) live rfl)
          q ty borrow tyEq
        exact ⟨t, ref⟩
  · obtain ⟨ks, eq⟩ := node_of_prod (by decide) kind
    have one : formOf (.node "let_stmt" ks) = none := by rw [← eq]; exact form
    obtain ⟨x, y, z, v, cs, rfl, _, _, _, right⟩ := let_kids (grown' _ _ eq) one
    have kids : pi.stmt.kids = [.leaf x, .leaf y, .leaf z, .node v cs] := by rw [eq]; rfl
    have there : Tree.node v cs ∈ s0.stmt.kids := by
      rw [← stmt, kids]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have shapes : Shapes (.ref v) [.node v cs] := grown.kid there _ _ rfl
    have kind0 : s0.stmt.prod = "let_stmt" := by rw [← stmt]; exact kind
    have whole := unguarded grown (.inr ⟨kind0, by rw [← stmt]; exact form⟩)
    have live : Listed.erased true s0.stmt.prod = false := by rw [kind0]; decide
    simp only [letRights, List.mem_cons, List.not_mem_nil, or_false] at right
    rcases right with rfl | rfl | rfl | rfl
    · obtain ⟨e, u, rfl⟩ := right_kids shapes
      have noValue : valueForm? pi.stmt = none := by simp [valueForm?, kids, Tree.prod]
      obtain ⟨call, declared, spawn, object, _, noStart⟩ := calls (.node "expr" e)
        (by simp [rowExprs, kind, kids, letRights, node_prod, node_kids, leaf_prod])
      exact let_takes row kind form noValue passed kids (rhs := .node "ordinary_let_rhs" [.node "expr" e, .leaf u])
        (by simp [Tree.prod]) (by simp [Tree.prod, Tree.kids])
        (inner_typed here stands whole there live (by rw [kind0]; simp [Listed.nestedIn, Tree.prod])
          List.mem_cons_self (by simp [Listed.erased, Tree.prod]) rfl)
        (by
          have kids0 : s0.stmt.kids = .leaf x :: .leaf y :: [.leaf z, .node "ordinary_let_rhs" [.node "expr" e, .leaf u]] := by
            rw [← stmt]
            exact kids
          obtain ⟨_, _, map⟩ := RootTypes.map_read reads mem
          obtain ⟨_, _, _, _, _, is, _⟩ := RootTypes.let_typed reads mem map.toMapGiven here stands kind0 kids0
            (rhs := .node "ordinary_let_rhs" [.node "expr" e, .leaf u]) (e := .node "expr" e)
            (by simp [kids0, Tree.prod]) (by simp [Tree.prod, Tree.kids])
          rw [typed, is]
          rfl)
        call declared spawn object noStart bindings begun
    · obtain ⟨u, e, w, rfl⟩ := propagated_kids shapes
      exact absurd passed (by simp [propagated?, kids, node_prod, node_kids, leaf_prod])
    · have is := value (.node "value_match" cs) (by simp [valueForm?, kind, kids, node_prod, leaf_prod])
      exact absurd is (by simp [Tree.prod])
    · obtain ⟨u, e, rest, rfl⟩ := tested_kids (.inr rfl) shapes
      have tests : valueForm? pi.stmt = some (.node "value_if" (.leaf u :: .node "expr" e :: rest)) := by
        simp [valueForm?, kind, kids, node_prod, leaf_prod]
      have expr : (Tree.node "value_if" (.leaf u :: .node "expr" e :: rest)).kids.find? (·.prod == "expr") =
          some (.node "expr" e) := by simp [Tree.prod, Tree.kids]
      obtain ⟨call, declared, _, object, _, _⟩ := calls (.node "expr" e)
        (by simp [rowExprs, kind, kids, letRights, node_prod, node_kids, leaf_prod])
      have test : testKind? s0.stmt = some "if_stmt" := by
        rw [← stmt]
        simp [testKind?, tests, Tree.prod]
      refine value_if_takes row kind form tests rfl expr (inner_typed here stands whole there live
        (by rw [kind0]; simp [Listed.nestedIn, Tree.prod]) (List.mem_cons_of_mem _ List.mem_cons_self)
        (by simp [Listed.erased, Tree.prod]) rfl) call declared object ?_
        stays (test_quiet stands' (.inr (by rw [← stmt, tests]; rfl))) begun
      rw [typed]
      exact condition_typed here stands reads.types mem test (by rw [← stmt, tests]; exact expr)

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
theorem plain_takes (h : Here R src m prior s f strand fn s0 st0 inputs) {w : Witness R} {permits : HostPermits}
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
    have row := h.atRow premises.static expressions writes read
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
    have takes := opening_takes row bindings first stmt (grown_at premises.reads h.mem h.stands) here h.stands
      premises.reads h.mem rfl opening spare unnamed (fun kind p e target expr =>
        assigns_typed h premises.accepts premises.reads premises.laws kind _ (by rw [← stmt]; exact target)
          (by rw [← stmt]; exact expr))
      (fun kind p e target expr => assigns_given h premises.accepts premises.reads kind _
        (by rw [← stmt]; exact target) (by rw [← stmt]; exact expr)) begun
    rw [source, read.row, read.edges, ← h.own]
    exact takes
  · obtain ⟨pi, rd, fuel, written, read⟩ := plain_row (sp := R.stateParams src) h.caller h.fn_ h.stands group
    have takes := onward_takes (h.atRow premises.static expressions writes read) first (read.group.trans group) unnamed
      (h.begun premises.validity source read)
    rw [source, read.row, read.edges, ← h.own]
    exact takes

end Rows

end FormsProof

end Kernel
