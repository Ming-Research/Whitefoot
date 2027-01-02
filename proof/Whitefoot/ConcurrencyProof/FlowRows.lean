module

public import Whitefoot.ReferenceFlow
public import Whitefoot.ConcurrencyProof.CalleeEntries
public import Whitefoot.SourceStarts
public import Whitefoot.ConcurrencyProof.StepConditions

/-!
# A source's rows go on along the edges of its references' ways

The union [REF-1] gives a reference variable is carried along the edges of
`FnReads.flowEdges`. This file proves that the rows take no other: the row of
a source at a point goes on in its own activation only at points whose node one
of those edges leads to, and begins another activation only at a function's
first point (`sourceRow_flows`). It holds at every point, whether or not an
execution arrives there.

Nothing here formalizes a sentence of the specification: it is proof
machinery over the construct table's rows.
-/

@[expose] public section


namespace Kernel

open DescribeProof.Formed SourceStarts

/-- An edge leads from the node `n` of the function to the node of `q`, one of
the function's own points. -/
def FnReads.LeadsFrom (c : FnReads) (n : FlowNode) (q : SourcePt) : Prop :=
  q.caller = none ∧ q.fn = c.f.name ∧ c.node q.pos q.phase ∈ c.flowEdges n

/-- A point at which an activation begins: the first of a function of the
source, or one of no function of it. -/
def Source.Enters (src : Source) (e : SourcePt) : Prop :=
  e.caller = none ∧ ∀ g, src.fn? e.fn = some g → e = (entryWith g).1

namespace FlowRows

variable {c : FnReads} {prm : RowParams} {src : Source} {info : PosLookup} {act : ActId}
  {scope : List (String × String)} {fuel : Nat} {pt : SourcePt} {p : SPos} {k : Nat} {t s : Tree} {pi : PosInfo}
  {g : SourceFn} {n : FlowNode}

/-- What a control of a row at the node `n` leads to. -/
abbrev Flows (c : FnReads) (src : Source) (n : FlowNode) : Control SourcePt → Prop :=
  Control.LeadsTo (c.LeadsFrom n) src.Enters (fun _ => False)

/-! ## The edges of a node -/

theorem node_other {ph : Nat} (h : ph ≠ 0 ∧ ph ≠ 5 ∧ ph ≠ 6 ∧ ph ≠ 7 ∧ ph ≠ 8 ∧ ph ≠ 18 ∧ ph < 20) :
    c.node p ph = (p, 3) := by
  unfold FnReads.node flowPhase leavePhase
  repeat' split
  all_goals first
    | rfl
    | (exfalso; omega)

theorem node_plain {ph : Nat} (h : ph < 20) : c.node p ph = (p, flowPhase ph) := by
  unfold FnReads.node leavePhase
  split
  · exfalso
    omega
  · rfl

theorem node_leaves {ph : Nat} (h : 20 ≤ ph) : c.node p ph = (p, 3) ∨ c.node p ph = (p, ph) := by
  unfold FnReads.node leavePhase
  split
  · split
    · exact .inl rfl
    · exact .inr rfl
  · exfalso
    omega

theorem mem_nodes {as : List (Option Arrival)} {a : Arrival} (h : some a ∈ as) :
    c.node a.1.1 a.1.2 ∈ (as.filterMap id).map fun a => c.node a.1.1 a.1.2 :=
  List.mem_map.mpr ⟨a, List.mem_filterMap.mpr ⟨some a, h, rfl⟩, rfl⟩

/-- The edges of the rows are edges of the node. -/
theorem of_row {n m : FlowNode} (h : m ∈ c.rowEdges n) : m ∈ c.flowEdges n := List.mem_append_left _ h

theorem to_other (at' : stmtAt c.f.body p = some t) : (p, 3) ∈ c.flowEdges (p, k) := by
  refine of_row ?_
  simp only [FnReads.rowEdges, at']
  exact List.mem_cons_self

/-- The node of a statement that has begun and is at no join and no completion. -/
def Goes (t : Tree) (k : Nat) : Prop := k = 3 ∨ k = 4 ∨ k = 0 ∧ t.stmt.prod ≠ "for_stmt"

theorem Goes.small (h : Goes t k) : ¬ leavePhase 0 ≤ k ∧ k ≠ 1 ∧ k ≠ 2 ∧ ¬ (k = 0 ∧ t.stmt.prod = "for_stmt") := by
  unfold leavePhase
  rcases h with rfl | rfl | ⟨rfl, no⟩
  · exact ⟨by omega, by omega, by omega, fun h => by cases h.1⟩
  · exact ⟨by omega, by omega, by omega, fun h => by cases h.1⟩
  · exact ⟨by omega, by omega, by omega, fun h => no h.2⟩

theorem to_onward (at' : stmtAt c.f.body p = some t) (row : s ∈ rowStmts c.f p t.stmt) (goes : Goes t k) {a : Arrival}
    (h : some a ∈ onwardOf c.f p s) : c.node a.1.1 a.1.2 ∈ c.flowEdges (p, k) := by
  obtain ⟨small, one, two, no⟩ := goes.small
  refine of_row ?_
  simp only [FnReads.rowEdges, at', small, one, two, no, ↓reduceIte]
  exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (mem_nodes (List.mem_flatMap.mpr ⟨s, row, h⟩)))))

theorem to_leaving (at' : stmtAt c.f.body p = some t) (row : s ∈ rowStmts c.f p t.stmt) (goes : Goes t k)
    (tests : testsValue s = true) {i : Nat} (h : i < testEdges s) : (p, leavePhase i) ∈ c.flowEdges (p, k) := by
  obtain ⟨small, one, two, no⟩ := goes.small
  refine of_row ?_
  simp only [FnReads.rowEdges, at', small, one, two, no, ↓reduceIte]
  refine List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨s, row, ?_⟩))))
  rw [tests]
  exact List.mem_map.mpr ⟨i, List.mem_range.mpr h, rfl⟩

theorem to_after (at' : stmtAt c.f.body p = some t) {a : Arrival} (h : followingWith c.f.body p = some a) :
    c.node a.1.1 a.1.2 ∈ c.flowEdges (p, 4) := by
  have small : ¬ leavePhase 0 ≤ 4 := by unfold leavePhase; omega
  refine of_row ?_
  simp only [FnReads.rowEdges, at', small, Nat.reduceEqDiff, false_and, ↓reduceIte]
  exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _
    (mem_nodes (List.mem_singleton.mpr h.symm))))

theorem to_kept (at' : stmtAt c.f.body p = some t) (keeps : c.keepsReferences p = true) :
    (p, 0) ∈ c.flowEdges (p, 0) ∧ (p, 4) ∈ c.flowEdges (p, 0) := by
  have small : ¬ leavePhase 0 ≤ 0 := by unfold leavePhase; omega
  refine ⟨of_row ?_, of_row ?_⟩ <;>
    simp only [FnReads.rowEdges, at', small, keeps, Nat.reduceEqDiff, true_and, and_self, ↓reduceIte]
  · exact List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
  · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))

theorem to_test (at' : stmtAt c.f.body p = some t) (row : s ∈ rowStmts c.f p t.stmt) (h : leavePhase 0 ≤ k) {a : Arrival}
    (target : testEdge c.f.body p s (followingWith c.f.body p) (k - leavePhase 0) = some a) :
    c.node a.1.1 a.1.2 ∈ c.flowEdges (p, k) := by
  refine of_row ?_
  simp only [FnReads.rowEdges, at', h, ↓reduceIte]
  exact List.mem_cons_of_mem _ (mem_nodes (List.mem_map.mpr ⟨s, row, target⟩))

theorem to_joined (at' : stmtAt c.f.body p = some t) (row : s ∈ rowStmts c.f p t.stmt) {a : Arrival}
    (h : some a ∈ joinsOf c.f p s) : c.node a.1.1 a.1.2 ∈ c.flowEdges (p, 1) := by
  have small : ¬ leavePhase 0 ≤ 1 := by unfold leavePhase; omega
  refine of_row ?_
  simp only [FnReads.rowEdges, at', small, ↓reduceIte]
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_nodes (List.mem_flatMap.mpr ⟨s, row, h⟩)))

theorem to_joins (at' : stmtAt c.f.body p = some t) : (p, 1) ∈ c.flowEdges (p, 1) := by
  have small : ¬ leavePhase 0 ≤ 1 := by unfold leavePhase; omega
  refine of_row ?_
  simp only [FnReads.rowEdges, at', small, ↓reduceIte]
  exact List.mem_cons_of_mem _ List.mem_cons_self

theorem to_completed (at' : stmtAt c.f.body p = some t) :
    (p, 2) ∈ c.flowEdges (p, 2) ∧
      ∀ {a : Arrival}, followingWith c.f.body p = some a → c.node a.1.1 a.1.2 ∈ c.flowEdges (p, 2) := by
  have small : ¬ leavePhase 0 ≤ 2 := by unfold leavePhase; omega
  refine ⟨of_row ?_, fun h => of_row ?_⟩ <;>
    simp only [FnReads.rowEdges, at', small, Nat.reduceEqDiff, ↓reduceIte]
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_nodes (List.mem_singleton.mpr h.symm)))

/-! ## Where a statement goes on -/

theorem next_onward {x : String} (h : s.prod = x) (kind : x = "set_stmt" ∨ x = "expr_stmt" ∨ x = "invariant_stmt") :
    followingWith c.f.body p ∈ onwardOf c.f p s := by
  rcases kind with rfl | rfl | rfl <;> simp [onwardOf, testsValue, h]

theorem let_onward (h : s.prod = "let_stmt")
    (kind : (∃ y, formOf s = some (y, "tuple") ∨ formOf s = some (y, "destructure")) ∨ valueForm? s = none) :
    followingWith c.f.body p ∈ onwardOf c.f p s := by
  have no : testsValue s = false := by
    rcases kind with ⟨y, form | form⟩ | none_ <;> simp [testsValue, *]
  simp [onwardOf, h, no]

theorem enter_onward {x : String} (h : s.prod = x) (kind : x = "loop_stmt" ∨ x = "atomic_stmt") :
    enterWith c.f.body p 0 ∈ onwardOf c.f p s := by
  rcases kind with rfl | rfl <;> simp [onwardOf, h]

theorem give_onward (h : s.prod = "give_stmt") {q : SPos} {x : String} (init : enclosingInit c.f.body p = some (q, x)) :
    followingWith c.f.body q ∈ onwardOf c.f p s := by
  simp [onwardOf, h, init]

theorem break_onward (h : s.prod = "break_stmt") {q : SPos}
    (loop : enclosingLoop c.f.body p (labelOf s.kids) = some q) : followingWith c.f.body q ∈ onwardOf c.f p s := by
  simp [onwardOf, h, loop]

theorem counted_onward (h : s.prod = "continue_stmt") {q : SPos}
    (loop : enclosingLoop c.f.body p (labelOf s.kids) = some q)
    (kind : ((stmtAt c.f.body q).map (·.stmt.prod) == some "for_stmt") = true) :
    some ((q, 3), []) ∈ onwardOf c.f p s := by
  cases at' : stmtAt c.f.body q with
  | none => simp [at'] at kind
  | some x =>
    have kind : x.stmt.prod = "for_stmt" := by simpa [at'] using kind
    simp [onwardOf, h, loop, at', kind]

theorem again_onward (h : s.prod = "continue_stmt") {q : SPos}
    (loop : enclosingLoop c.f.body p (labelOf s.kids) = some q)
    (kind : ¬ ((stmtAt c.f.body q).map (·.stmt.prod) == some "for_stmt") = true) :
    enterWith c.f.body q 0 ∈ onwardOf c.f p s := by
  cases at' : stmtAt c.f.body q with
  | none => simp [onwardOf, h, loop, at']
  | some x =>
    have kind : x.stmt.prod ≠ "for_stmt" := by simpa [at'] using kind
    simp [onwardOf, h, loop, at', kind]

theorem tested_onward (tests : testsValue s = true) :
    onwardOf c.f p s = enterWith c.f.body p 0 ::
      (List.range (testEdges s)).map (testEdge c.f.body p s (followingWith c.f.body p)) := by
  have kind : s.prod = "value_if" ∨ s.prod = "if_stmt" ∨ s.prod = "match_stmt" ∨ s.prod = "for_stmt" ∨
      s.prod = "let_stmt" := by
    unfold testsValue at tests
    simp only [List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false, Bool.or_eq_true, decide_eq_true_eq,
      Bool.and_eq_true, beq_iff_eq] at tests
    rcases tests with (h | h | h | h) | ⟨⟨h, _⟩, _⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr h)))
  unfold onwardOf
  rcases kind with h | h | h | h | h <;> simp [h, tests]

theorem test_onward (tests : testsValue s = true) {i : Nat} (h : i < testEdges s) :
    testEdge c.f.body p s (followingWith c.f.body p) i ∈ onwardOf c.f p s := by
  rw [tested_onward tests]
  exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, List.mem_range.mpr h, rfl⟩)

theorem first_onward (tests : testsValue s = true) : enterWith c.f.body p 0 ∈ onwardOf c.f p s := by
  rw [tested_onward tests]
  exact List.mem_cons_self

theorem tests_stmt {x : String} (h : s.prod = x) (kind : x = "value_if" ∨ x = "if_stmt" ∨ x = "match_stmt" ∨ x = "for_stmt") :
    testsValue s = true := by
  rcases kind with rfl | rfl | rfl | rfl <;> simp [testsValue, h]

theorem tests_let (h : s.prod = "let_stmt") {v : Tree} (value : valueForm? s = some v)
    (tuple : ∀ y, formOf s = some (y, "tuple") → False) (parts : ∀ y, formOf s = some (y, "destructure") → False) :
    testsValue s = true := by
  have no : (formOf s).any (fun x => x.2 == "tuple" || x.2 == "destructure") = false := by
    cases form : formOf s with
    | none => rfl
    | some r =>
      obtain ⟨y, kind⟩ := r
      have one : kind ≠ "tuple" := fun eq => tuple y (by rw [form, eq])
      have two : kind ≠ "destructure" := fun eq => parts y (by rw [form, eq])
      simp [one, two]
  simp [testsValue, h, no, value]

theorem binary_stmt {x : String} (h : s.prod = x) (kind : x = "value_if" ∨ x = "if_stmt" ∨ x = "for_stmt") :
    2 ≤ testEdges s := by
  unfold testEdges
  rw [ite_eq_right (by rcases kind with rfl | rfl | rfl <;> simp [valueForm?, h])]
  exact Nat.le_max_left _ _

theorem binary_let (h : s.prod = "let_stmt") {v : Tree} (value : valueForm? s = some v)
    (cond : (v.prod == "value_if") = true) : 2 ≤ testEdges s := by
  unfold testEdges
  rw [ite_eq_right (by simp [h, value, eq_of_beq cond])]
  exact Nat.le_max_left _ _

theorem two_edges (binary : 2 ≤ testEdges s) {i : Nat} (h : i < 2) : i < testEdges s :=
  Nat.lt_of_lt_of_le h binary

theorem either_edge (binary : 2 ≤ testEdges s) {b : Prop} [Decidable b] : (if b then 0 else 1) < testEdges s :=
  two_edges binary (by split <;> omega)

/-- The arm a value selects is one of the arms. -/
theorem arm_edge {v : Owned} {i : Nat} (h : selectArm prm src (armsOf s) v = .ok i) : i < testEdges s := by
  have bound : (armsOf s).length ≤ testEdges s := by
    unfold testEdges
    split
    · exact Nat.le_refl _
    · exact Nat.le_max_right _ _
  refine Nat.lt_of_lt_of_le ?_ bound
  have low : ∀ {i a}, (i, a) ∈ (List.range (armsOf s).length).zip (armsOf s) → i < (armsOf s).length := fun h =>
    List.mem_range.mp (List.of_mem_zip h).1
  unfold selectArm at h
  dsimp only at h
  split at h
  · rename_i r found
    obtain ⟨⟨j, a⟩, mem, eq⟩ := List.exists_of_findSome?_eq_some found
    dsimp only at eq
    subst h
    repeat' split at eq
    all_goals first
      | (cases eq; done)
      | (cases eq; exact low mem)
  · split at h
    · rename_i found
      cases h
      exact low (List.mem_of_find?_eq_some found)
    · cases h

/-! ## Where an activation begins -/

theorem entry_enters (found : src.fn? g.name = some g) : src.Enters (entryWith g).1 := by
  obtain ⟨name, _, plain, _⟩ := OwedRows.entry_shape (g := g) (e := (entryWith g).1) (ps := (entryWith g).2) rfl
  refine ⟨plain, fun g' found' => ?_⟩
  rw [name, found] at found'
  cases found'
  rfl

theorem supplied_enters {t : CallTarget} (supplies : OwedRows.Supplies src t) {e : SourcePt}
    (kind : t.kind = .supplied e) : src.Enters e := by
  obtain ⟨plain, _, none_⟩ := supplies e kind
  refine ⟨plain, fun g found => ?_⟩
  rw [none_] at found
  cases found

/-! ## The rows' parts -/

theorem of_callRow (found : src.fn? g.name = some g) {as : List (String × Tree)} {dests : List Place}
    {resume : Option SourcePt} (hr : ∀ r, resume = some r → c.LeadsFrom n r) :
    RowFinishes (Flows c src n) (callRow (fun q _ => q) prm src act scope fuel g as dests resume) :=
  OwedRows.callRow_ends_at fun _ _ _ r entry eq =>
    ⟨hr r eq, by have := entry_enters found; rw [entry] at this; exact this⟩

theorem of_updateRow {u : UpdateCall} (found : src.fn? u.fn.name = some u.fn) {resume : Option SourcePt}
    (hr : ∀ r, resume = some r → c.LeadsFrom n r) :
    RowFinishes (Flows c src n) (updateRow (fun q _ => q) prm src act scope fuel u resume) := by
  unfold updateRow takeUpdated
  apply RowFinishes.of_withPlace
  intro q
  cases resume with
  | none =>
    dsimp only
    split
    · exact .consume _ _ fun _ => RowFinishes.of_withArgs fun _ => .outside _
    · exact .read _ _ fun _ => RowFinishes.of_withArgs fun _ => .outside _
  | some r =>
    dsimp only
    split
    · exact .consume _ _ fun _ => RowFinishes.of_withArgs fun _ => .finish _ ⟨hr r rfl, entry_enters found⟩
    · exact .read _ _ fun _ => RowFinishes.of_withArgs fun _ => .finish _ ⟨hr r rfl, entry_enters found⟩

theorem of_enterTarget {t : CallTarget} (supplies : OwedRows.Supplies src t) {hs : List Held} {dest : Place}
    {resume : Option SourcePt} (hr : ∀ r, resume = some r → c.LeadsFrom n r) :
    RowFinishes (Flows c src n) (enterTarget (fun q _ => q) t hs dest resume) := by
  unfold enterTarget
  refine RowFinishes.of_withPassed fun args => ?_
  cases resume with
  | none => exact .outside _
  | some r =>
    have back := hr r rfl
    cases kind : t.kind with
    | supplied entry => exact .finish _ ⟨back, supplied_enters supplies kind⟩
    | host fn writes ends =>
      dsimp only
      repeat' first
        | exact .outside _
        | exact .finish _ back
        | exact .finish _ trivial
        | split

theorem of_targetRow {t : CallTarget} (supplies : OwedRows.Supplies src t) {as : List Tree} {dest : Place}
    {resume : Option SourcePt} (hr : ∀ r, resume = some r → c.LeadsFrom n r) :
    RowFinishes (Flows c src n) (targetRow (fun q _ => q) prm src act scope fuel t as dest resume) :=
  RowFinishes.of_withAtoms fun _ => of_enterTarget supplies hr

theorem of_targetUpdateRow {u : TargetUpdate} (supplies : OwedRows.Supplies src u.target) {resume : Option SourcePt}
    (hr : ∀ r, resume = some r → c.LeadsFrom n r) :
    RowFinishes (Flows c src n) (targetUpdateRow (fun q _ => q) prm src act scope fuel u resume) := by
  unfold targetUpdateRow takeUpdated
  refine RowFinishes.of_withPlace fun q => ?_
  split
  · exact .consume _ _ fun _ => RowFinishes.of_withAtoms fun _ => of_enterTarget supplies hr
  · exact .read _ _ fun _ => RowFinishes.of_withAtoms fun _ => of_enterTarget supplies hr

theorem of_startTargetRow {t : CallTarget} (supplies : OwedRows.Supplies src t) {as : List Tree} {dest : Option Place}
    {resume : Option SourcePt} (hr : ∀ r, resume = some r → c.LeadsFrom n r) :
    RowFinishes (Flows c src n) (startTargetRow (fun q _ => q) prm src act scope fuel t as dest resume) := by
  unfold startTargetRow
  refine RowFinishes.of_withAtoms fun hs => RowFinishes.of_withPassed fun args => ?_
  split
  · exact .outside _
  · cases kind : t.kind with
    | supplied entry =>
      cases resume with
      | none => exact .outside _
      | some r => exact .finish _ ⟨hr r rfl, supplied_enters supplies kind⟩
    | host fn writes ends => cases resume <;> exact .outside _

theorem of_apply {op : ObjectOp} {h : Held} {dest : Place} {q : SourcePt} (hn : c.LeadsFrom n q) :
    RowFinishes (Flows c src n) (op.apply h dest q) := by
  unfold ObjectOp.apply
  repeat' first
    | exact .outside _
    | exact .finish _ hn
    | (apply RowFinishes.read; intro)
    | split

theorem of_edge {f : SourceFn} {est own : List String} {target : Option Arrival}
    {first : List (Place × (Owned → List ObjId))} {ph : Nat} (name : f.name = c.f.name)
    (other : (p, 3) ∈ c.flowEdges n)
    (h : ∀ a, target = some a → c.node a.1.1 a.1.2 ∈ c.flowEdges n) :
    RowFinishes (Flows c src n) (edge (fun q _ => q) prm info f act p ph est target first own) := by
  unfold edge
  cases target with
  | none => exact .outside _
  | some a =>
    have here : ∀ b, throughCompletion f.body p ph a = b → c.node b.1.1 b.1.2 ∈ c.flowEdges n := by
      intro b eq
      unfold throughCompletion at eq
      split at eq
      · subst eq
        rw [node_other (ph := 12) (by decide)]
        exact other
      · subst eq
        exact h _ rfl
    simp only [Option.map_some]
    generalize throughCompletion f.body p ph a = b at here
    obtain ⟨⟨q, x⟩, ps⟩ := b
    have here := here _ rfl
    dsimp only at here ⊢
    split
    · exact .finish _ ⟨rfl, name, here⟩
    · exact .finish _ ⟨rfl, name, here⟩

theorem map_next {A : Type} {q : A → SourcePt} {o : Option A} {r : SourcePt} (h : o.map q = some r)
    (hq : ∀ a, o = some a → c.LeadsFrom n (q a)) : c.LeadsFrom n r := by
  obtain ⟨a, eq, rfl⟩ := Option.map_eq_some_iff.1 h
  exact hq a eq

theorem some_next {q r : SourcePt} (h : some q = some r) (hq : c.LeadsFrom n q) : c.LeadsFrom n r := by
  cases h
  exact hq

/-! ## The row of a statement -/

/-- The row of the statement `pi.stmt` at `pt` is one of the statement `t` of
the function there, and `k` its node. -/
structure Stands (c : FnReads) (src : Source) (pt : SourcePt) (pi : PosInfo) (t : Tree) : Prop where
  fn : src.fn? pt.fn = some c.f
  plain : pt.caller = none
  at' : stmtAt c.f.body pt.pos = some t
  row : pi.stmt ∈ rowStmts c.f pt.pos t.stmt
  prod : pi.stmt.prod = t.stmt.prod
  next : pi.next = followingWith c.f.body pt.pos

namespace Stands

variable (C : Stands c src pt pi t)
include C

theorem name : c.f.name = pt.fn := by simpa using List.find?_some C.fn

theorem self : src.fn? c.f.name = some c.f := by
  rw [C.name]
  exact C.fn

theorem point {q : SPos} {ph : Nat} (h : c.node q ph ∈ c.flowEdges n) :
    c.LeadsFrom n { fn := pt.fn, pos := q, phase := ph } := ⟨rfl, C.name.symm, h⟩

theorem own {ph : Nat} (h : c.node pt.pos ph ∈ c.flowEdges n) : c.LeadsFrom n { pt with phase := ph } :=
  ⟨C.plain, C.name.symm, h⟩

/-- A phase of the statement's own once it has begun. -/
theorem other {ph : Nat} (h : ph ≠ 0 ∧ ph ≠ 5 ∧ ph ≠ 6 ∧ ph ≠ 7 ∧ ph ≠ 8 ∧ ph ≠ 18 ∧ ph < 20) :
    c.LeadsFrom (pt.pos, k) { pt with phase := ph } := C.own (by rw [node_other h]; exact to_other C.at')

theorem continues {a : Arrival} (h : c.node a.1.1 a.1.2 ∈ c.flowEdges (pt.pos, k)) :
    c.node (stmtContinuation info c.f pt.pos a).1.1 (stmtContinuation info c.f pt.pos a).1.2 ∈
      c.flowEdges (pt.pos, k) := by
  unfold stmtContinuation
  split
  · exact h
  · show c.node pt.pos 1 ∈ _
    rw [node_other (by decide)]
    exact to_other C.at'

end Stands

/-- The joins of the call a binding statement starts lead one to the next, and
on past the last. -/
theorem joinRow_flows (C : Stands c src pt pi t) (joins : pt.phase = 5 ∨ pt.phase = 6) :
    RowFinishes (Flows c src (pt.pos, 1)) (stmtRow (fun q _ => q) prm src info pt act c.f pi) := by
  have name := C.name
  have joined : ∀ {a}, some a ∈ joinsOf c.f pt.pos pi.stmt → c.node a.1.1 a.1.2 ∈ c.flowEdges (pt.pos, 1) :=
    to_joined C.at' C.row
  have here := to_joins (c := c) C.at'
  have past := to_other (c := c) (k := 1) C.at'
  have at_ := fun {q : SPos} {ph : Nat} => C.point (n := (pt.pos, 1)) (q := q) (ph := ph)
  obtain ⟨fn, pos, phase, caller⟩ := pt
  dsimp only at joins joined here past at_ name ⊢
  have plain : caller = none := C.plain
  subst plain
  cases start : spawnBinding? pi.stmt with
  | none =>
    rcases joins with rfl | rfl
    · simp only [stmtRow, start]
      exact .outside _
    · simp only [stmtRow, start]
      exact .outside _
  | some r =>
    obtain ⟨x, ck⟩ := r
    cases block : blockAt c.f.body pos.dropLast with
    | none =>
      rcases joins with rfl | rfl
      · simp only [stmtRow, start, block]
        exact .outside _
      · simp only [stmtRow, start, block]
        exact .outside _
    | some ss =>
      simp only [joinsOf, start, block] at joined
      rcases joins with rfl | rfl
      · simp only [stmtRow, start, block]
        refine .finish _ ?_
        show c.LeadsFrom _ _
        split
        · rename_i j more chain
          refine at_ (joined (a := ((pos.dropLast ++ [j], 5), [])) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, ?_, rfl⟩)))
          refine (List.dropWhile_sublist (fun i => i != pos.getLast?.getD 0)).subset ?_
          rw [chain]
          exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact at_ here
      · simp only [stmtRow, start, block]
        exact of_edge rfl past fun a eq => joined (List.mem_cons.mpr (.inl eq.symm))

/-- The end of an atomic statement leads to what follows the statement. -/
theorem completionRow_flows (C : Stands c src pt pi t) (ends : pt.phase = 7 ∨ pt.phase = 8) :
    RowFinishes (Flows c src (pt.pos, 2)) (stmtRow (fun q _ => q) prm src info pt act c.f pi) := by
  obtain ⟨own, after⟩ := to_completed (c := c) C.at'
  have past := to_other (c := c) (k := 2) C.at'
  have at_ := fun {q : SPos} {ph : Nat} => C.point (n := (pt.pos, 2)) (q := q) (ph := ph)
  have next_ := C.next
  have plain := C.plain
  obtain ⟨fn, pos, phase, caller⟩ := pt
  dsimp only at ends own after past at_ next_ plain ⊢
  subst plain
  rcases ends with rfl | rfl
  · simp only [stmtRow]
    exact .finish _ (at_ own)
  · simp only [stmtRow]
    exact of_edge rfl past fun a eq => after (next_.symm.trans eq)

local macro "flow_onward" : tactic => `(tactic| first
  | exact next_onward (by assumption) (by decide)
  | exact let_onward (by assumption) (.inr (by assumption))
  | exact let_onward (by assumption) (.inl ⟨_, .inl (by assumption)⟩)
  | exact let_onward (by assumption) (.inl ⟨_, .inr (by assumption)⟩)
  | exact enter_onward (by assumption) (by decide)
  | exact give_onward (by assumption) (by assumption)
  | exact break_onward (by assumption) (by assumption)
  | exact counted_onward (by assumption) (by assumption) (by assumption)
  | exact again_onward (by assumption) (by assumption) (by assumption))

local macro "flow_tests" : tactic => `(tactic| first
  | exact tests_stmt (by assumption) (by decide)
  | exact tests_let (by assumption) (by assumption) (by assumption) (by assumption))

local macro "flow_binary" : tactic => `(tactic| first
  | exact binary_stmt (by assumption) (by decide)
  | exact binary_let (by assumption) (by assumption) (by assumption))

local macro "flow_edges" : tactic => `(tactic| first
  | exact two_edges (by flow_binary) (by decide)
  | exact either_edge (by flow_binary)
  | exact arm_edge (by assumption))

set_option maxHeartbeats 800000 in
/-- The row of a statement at a phase that is no join and no completion. -/
theorem stmtRow_flows (texts : OwedRows.TargetEntries prm src) (C : Stands c src pt pi t)
    (joins : ¬ (pt.phase = 5 ∨ pt.phase = 6)) (ends : ¬ (pt.phase = 7 ∨ pt.phase = 8))
    (leaving : leavePhase 0 ≤ pt.phase → k = pt.phase)
    (node : ¬ leavePhase 0 ≤ pt.phase → k = 3 ∨ k = 4 ∨ k = 0 ∧ pt.phase = 0) :
    RowFinishes (Flows c src (pt.pos, k)) (stmtRow (fun q _ => q) prm src info pt act c.f pi) := by
  have five : pt.phase ≠ 5 := fun h => joins (.inl h)
  have six : pt.phase ≠ 6 := fun h => joins (.inr h)
  have seven : pt.phase ≠ 7 := fun h => ends (.inl h)
  have eight : pt.phase ≠ 8 := fun h => ends (.inr h)
  have past : (pt.pos, 3) ∈ c.flowEdges (pt.pos, k) := to_other C.at'
  have next_ := C.next
  simp only [stmtRow, routeReturn]
  refine RowFinishes.of_ite (fun big => ?_) (fun small => ?_)
  · refine of_edge rfl past fun a eq => ?_
    rw [next_] at eq
    rw [leaving big]
    exact to_test C.at' C.row big eq
  -- The edges.
  have stands := node small
  have plain_ : ∀ {x : String}, pi.stmt.prod = x → x ≠ "for_stmt" → Goes t k := by
    intro x same ne
    rcases stands with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨h.1, fun eq => ne (by rw [← same, C.prod, eq])⟩)
  have begun : ∀ {ph : Nat}, pt.phase = ph → ¬ (ph == 0) = true → Goes t k := by
    intro ph eq h
    rcases stands with h' | h' | h'
    · exact .inl h'
    · exact .inr (.inl h')
    · refine absurd ?_ h
      rw [← eq, h'.2]
      rfl
  have own : ∀ {ph : Nat}, (ph ≠ 0 ∧ ph ≠ 5 ∧ ph ≠ 6 ∧ ph ≠ 7 ∧ ph ≠ 8 ∧ ph ≠ 18 ∧ ph < 20) →
      c.LeadsFrom (pt.pos, k) { pt with phase := ph } := C.other
  have onto : ∀ {a X}, X ∈ onwardOf c.f pt.pos pi.stmt → Goes t k → X = some a →
      c.node a.1.1 a.1.2 ∈ c.flowEdges (pt.pos, k) := by
    intro a X mem goes eq
    rw [eq] at mem
    exact to_onward C.at' C.row goes mem
  have goes : ∀ {a X}, X ∈ onwardOf c.f pt.pos pi.stmt → Goes t k → X = some a →
      c.LeadsFrom (pt.pos, k) { fn := pt.fn, pos := a.1.1, phase := a.1.2 } := fun mem at_ eq =>
    C.point (onto mem at_ eq)
  have resumed : ∀ {a X}, X ∈ onwardOf c.f pt.pos pi.stmt → Goes t k → X = some a →
      c.LeadsFrom (pt.pos, k)
        { fn := pt.fn, pos := (stmtContinuation info c.f pt.pos a).1.1
          phase := (stmtContinuation info c.f pt.pos a).1.2 } := fun mem at_ eq =>
    C.point (C.continues (onto mem at_ eq))
  have jump : ∀ {X est own first}, X ∈ onwardOf c.f pt.pos pi.stmt → Goes t k → RowFinishes (Flows c src (pt.pos, k))
      (edge (fun q _ => q) prm info c.f act pt.pos pt.phase est X first own) := fun mem at_ =>
    of_edge rfl past fun _ eq => onto mem at_ eq
  have jumpResume : ∀ {X est own first}, X ∈ onwardOf c.f pt.pos pi.stmt → Goes t k →
      RowFinishes (Flows c src (pt.pos, k)) (edge (fun q _ => q) prm info c.f act pt.pos pt.phase est
        (X.map (stmtContinuation info c.f pt.pos)) first own) := by
    intro X est own first mem at_
    refine of_edge rfl past fun a eq => ?_
    obtain ⟨b, found, eq⟩ := Option.map_eq_some_iff.1 eq
    subst eq
    exact C.continues (onto mem at_ found)
  have jumpOwn : ∀ {ph est own first}, (ph ≠ 0 ∧ ph ≠ 5 ∧ ph ≠ 6 ∧ ph ≠ 7 ∧ ph ≠ 8 ∧ ph ≠ 18 ∧ ph < 20) →
      RowFinishes (Flows c src (pt.pos, k))
        (edge (fun q _ => q) prm info c.f act pt.pos pt.phase est (some ((pt.pos, ph), [])) first own) := by
    intro ph est own first h
    refine of_edge rfl past fun a eq => ?_
    cases eq
    rw [node_other h]
    exact past
  have ends_ : ∀ {b : Bool}, ((if b then 14 else 9) ≠ 0 ∧ (if b then 14 else 9) ≠ 5 ∧ (if b then 14 else 9) ≠ 6 ∧
      (if b then 14 else 9) ≠ 7 ∧ (if b then 14 else 9) ≠ 8 ∧ (if b then 14 else 9) ≠ 18 ∧
      (if b then 14 else 9) < 20) := by
    intro b
    cases b <;> decide
  have chosen : ∀ {est i q}, testTarget info c.f pt.pos pt.phase est pi.stmt i
      (testEdge c.f.body pt.pos pi.stmt pi.next i) = some q → testsValue pi.stmt = true → i < testEdges pi.stmt →
        Goes t k → c.LeadsFrom (pt.pos, k) { fn := pt.fn, pos := q.1.1, phase := q.1.2 } := by
    intro est i q h tests bound at_
    unfold testTarget at h
    obtain ⟨a, found, eq⟩ := Option.map_eq_some_iff.1 h
    rw [next_] at found
    have there := onto (test_onward tests bound) at_ found
    dsimp only at eq
    split at eq
    · subst eq
      refine C.point ?_
      unfold throughCompletion
      split
      · show c.node pt.pos 12 ∈ _
        rw [node_other (by decide)]
        exact past
      · exact there
    · subst eq
      refine C.point ?_
      show c.node pt.pos (leavePhase i) ∈ _
      rcases node_leaves (c := c) (p := pt.pos) (ph := leavePhase i) (by unfold leavePhase; omega) with eq | eq
      · rw [eq]
        exact past
      · rw [eq]
        exact to_leaving C.at' C.row at_ tests bound
  have transfers : src.Enters (entryWith c.f).1 := entry_enters C.self
  have entered : ∀ {g : SourceFn} {e ps}, src.fn? g.name = some g → entryWith g = (e, ps) → src.Enters e := by
    intro g e ps found eq
    have := entry_enters found
    rw [eq] at this
    exact this
  rw [next_]
  rw [next_] at chosen
  clear node leaving stands onto next_
  -- Each goal is a row, whose head says which of the facts above can close it.
  repeat' first
    | with_reducible exact .outside _
    | exact absurd (by assumption) five
    | exact absurd (by assumption) six
    | exact absurd (by assumption) seven
    | exact absurd (by assumption) eight
    | with_reducible apply RowFinishes.write
    | with_reducible apply RowFinishes.of_writeAll
    | (with_reducible apply RowFinishes.consume; intro)
    | (with_reducible apply RowFinishes.read; intro)
    | (with_reducible apply RowFinishes.of_withArgs; intro)
    | (with_reducible apply RowFinishes.of_withHandles; intro)
    | (with_reducible apply RowFinishes.of_withPlace; intro)
    | (with_reducible apply RowFinishes.of_withAtom; intro)
    | (with_reducible apply RowFinishes.of_withExpr; intro)
    | (with_reducible apply RowFinishes.of_withExprs; intro)
    | (with_reducible apply RowFinishes.of_takeHeld; intro)
    | (with_reducible apply RowFinishes.of_takeOne; intro)
    | (with_reducible apply RowFinishes.of_propagateCont <;> intro)
    | (with_reducible show RowFinishes _ (edge _ _ _ _ _ _ _ _ _ _ _)
       first
         | (with_reducible refine jumpOwn ?_
            first | decide | exact ends_)
         | exact jump (by flow_onward) (plain_ (by assumption) (by decide))
         | exact jumpResume (by flow_onward) (plain_ (by assumption) (by decide)))
    | (with_reducible show RowFinishes _ (callRow _ _ _ _ _ _ _ _ _ _)
       refine of_callRow (OwedRows.callOf_fn (by assumption)) fun _ eq => ?_
       first
         | exact some_next eq (own (by decide))
         | exact map_next eq fun _ _ => own (by decide)
         | exact map_next eq fun _ h => resumed (by flow_onward) (plain_ (by assumption) (by decide)) h)
    | (with_reducible show RowFinishes _ (targetRow _ _ _ _ _ _ _ _ _ _)
       refine of_targetRow (by first
         | exact OwedRows.TargetEntries.instance_supplies texts (by assumption)
         | exact OwedRows.TargetEntries.bound_supplies texts (by assumption)) fun _ eq => ?_
       first
         | exact some_next eq (own (by decide))
         | exact map_next eq fun _ h => resumed (by flow_onward) (plain_ (by assumption) (by decide)) h)
    | (with_reducible show RowFinishes _ (targetUpdateRow _ _ _ _ _ _ _ _)
       exact of_targetUpdateRow (OwedRows.TargetEntries.update_supplies texts (by assumption)) fun _ eq =>
         map_next eq fun _ h => resumed (by flow_onward) (plain_ (by assumption) (by decide)) h)
    | (with_reducible show RowFinishes _ (startTargetRow _ _ _ _ _ _ _ _ _ _)
       refine of_startTargetRow (OwedRows.TargetEntries.instance_supplies texts (by assumption)) fun _ eq => ?_
       first
         | exact map_next eq fun _ h => goes (by flow_onward) (plain_ (by assumption) (by decide)) h
         | exact map_next eq fun _ h => resumed (by flow_onward) (plain_ (by assumption) (by decide)) h)
    | (with_reducible show RowFinishes _ (tailRow _ _ _ _ _ _ _ _ _ _)
       exact RowFinishes.of_tailRow fun _ _ => transfers)
    | (with_reducible show RowFinishes _ (updateRow _ _ _ _ _ _ _ _)
       exact of_updateRow (OwedRows.updateOf_fn (by assumption)) fun _ eq =>
         map_next eq fun _ h => resumed (by flow_onward) (plain_ (by assumption) (by decide)) h)
    | (with_reducible show RowFinishes _ (ObjectOp.apply _ _ _ _)
       first
         | exact of_apply (own (by decide))
         | exact of_apply (some_next (by assumption) (own (by decide)))
         | exact of_apply (map_next (by assumption) fun _ h =>
             resumed (by flow_onward) (plain_ (by assumption) (by decide)) h))
    | (with_reducible refine .finish _ ?_
       first
         | exact own (by decide)
         | exact chosen (by assumption) (by flow_tests) (by flow_edges) (plain_ (by assumption) (by decide))
         | exact chosen (by assumption) (by flow_tests) (by flow_edges) (begun (by first | rfl | assumption) (by assumption))
         | exact goes (by flow_onward) (plain_ (by assumption) (by decide)) (by assumption)
         | exact trivial
         | exact ⟨map_next (by assumption) fun _ h => goes (by flow_onward) (plain_ (by assumption) (by decide)) h,
             entered (OwedRows.spawnOf_fn (by assumption)) (by first | assumption | rfl)⟩
         | exact ⟨map_next (by assumption) fun _ h => resumed (by flow_onward) (plain_ (by assumption) (by decide)) h,
             entered (OwedRows.spawnOf_fn (by assumption)) (by first | assumption | rfl)⟩)
    | dsimp only
    | split

/-! ## The row at a point of the source -/

theorem of_holdRow {m : PartMove} {second : Nat} (h : c.LeadsFrom n { pt with phase := second }) :
    RowFinishes (Flows c src n) (holdRow (fun q _ => q) prm src pt act pi m second) := by
  unfold holdRow
  split
  · exact .outside _
  · generalize m.held = held
    induction held with
    | nil =>
      simp only [holdAll]
      exact .finish _ h
    | cons entry _ ih =>
      obtain ⟨x, a⟩ := entry
      simp only [holdAll]
      exact RowFinishes.of_withAtom fun v => .write _ v _ ih

theorem of_listRow (texts : OwedRows.TargetEntries prm src) {es : List Tree} {i : Nat} {second : Bool}
    (h : ∀ ph, ph = 17 ∨ 20 ≤ ph → c.LeadsFrom n { pt with phase := ph }) :
    RowFinishes (Flows c src n) (listRow (fun q _ => q) prm src pt act pi es i second) := by
  have after : c.LeadsFrom n { pt with phase := afterListed es.length i } :=
    h _ (by unfold afterListed; split <;> omega)
  unfold listRow
  repeat' first
    | exact .outside _
    | (with_reducible show RowFinishes _ (callRow _ _ _ _ _ _ _ _ _ _)
       exact of_callRow (OwedRows.callOf_fn (by assumption)) fun _ eq => some_next eq after)
    | (with_reducible show RowFinishes _ (targetRow _ _ _ _ _ _ _ _ _ _)
       exact of_targetRow (OwedRows.TargetEntries.instance_supplies texts (by assumption)) fun _ eq => some_next eq after)
    | exact of_holdRow (h _ (.inr (by simp only [ListedItem.resume, listedItem]; omega)))
    | exact of_apply after
    | exact .write _ _ _ (.finish _ after)
    | (apply RowFinishes.of_withAtom; intro)
    | (apply RowFinishes.of_withExpr; intro)
    | dsimp only
    | split

/-- A result list has a stage at every phase from 20 where it has one. -/
theorem listStage_every {caller : String} {ph ph' : Nat} {r : List Tree × Nat × Bool}
    (h : listStage? prm src caller s ph = some r) (big : 20 ≤ ph') : (listStage? prm src caller s ph').isSome = true := by
  rw [listStage_eq] at h ⊢
  dsimp only at h ⊢
  split at h
  · rename_i ret
    split at h
    · rename_i lists
      simp only [ret, lists, ↓reduceIte]
      rw [ite_eq_right (by omega), ite_eq_left big]
      rfl
    · cases h
  · cases h

/-- The row of a source at a point goes on in its activation only where an edge
leads from the point's node, and begins another only at a function's first
point. -/
theorem sourceRow_flows_of_entries (texts : OwedRows.TargetEntries prm c.src) (stages : listStage? prm = listStage? c.prm) (fn : c.src.fn? pt.fn = some c.f) :
    RowFinishes (Flows c c.src (c.node pt.pos pt.phase)) (sourceRowWith (fun q _ => q) prm c.src posInfo pt act) := by
  cases plain : pt.caller with
  | some w =>
    simp only [sourceRowWith, plain]
    exact .outside _
  | none =>
  cases at' : stmtAt c.f.body pt.pos with
  | none =>
    have hi : posInfo c.f pt.pos = none := by simp [posInfo, at']
    simp only [sourceRowWith, plain, fn, hi]
    exact .outside _
  | some t =>
  obtain ⟨pi, hi, stmt, next_, scope⟩ : ∃ pi, posInfo c.f pt.pos = some pi ∧ pi.stmt = t.stmt ∧
      pi.next = followingWith c.f.body pt.pos ∧ pi.scope = scopeAt c.f pt.pos := by
    simp only [posInfo, at', Option.map_some]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  have here : Stands c c.src pt pi t :=
    ⟨fn, plain, at', by rw [stmt]; exact List.mem_cons_self, by rw [stmt], next_⟩
  cases stage : listStage? prm c.src pt.fn pi.stmt pt.phase with
  | some found =>
    obtain ⟨es, i, second⟩ := found
    simp only [sourceRowWith, plain, fn, hi, stage]
    have past : ∀ {ph : Nat}, 20 ≤ ph → c.node pt.pos ph = (pt.pos, 3) := by
      intro ph big
      have lists : ((stmtAt c.f.body pt.pos).any fun s => (listStage? c.prm c.src c.f.name s.stmt ph).isSome) = true := by
        rw [← stages, at', here.name]
        rw [stmt] at stage
        exact listStage_every stage big
      unfold FnReads.node
      rw [ite_eq_left (by unfold leavePhase; omega), ite_eq_left lists]
    have from_ : ∃ k, c.node pt.pos pt.phase = (pt.pos, k) := by
      unfold FnReads.node
      split
      · split <;> exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    obtain ⟨k, eq⟩ := from_
    rw [eq]
    refine of_listRow texts fun ph h => here.own ?_
    rcases h with rfl | big
    · rw [node_other (by decide)]
      exact to_other at'
    · rw [past big]
      exact to_other at'
  | none =>
  -- The statement's row at the phase `q.phase`, of the node of the point.
  have row : ∀ (q : SourcePt) (pj : PosInfo), q.fn = pt.fn → q.pos = pt.pos → q.caller = none →
      (q.phase = pt.phase ∨ q.phase = 0 ∧ pt.phase = afterPartMove) → pj.next = pi.next →
      pj.stmt ∈ rowStmts c.f pt.pos t.stmt → pj.stmt.prod = t.stmt.prod →
      RowFinishes (Flows c c.src (c.node pt.pos pt.phase)) (stmtRow (fun q _ => q) prm c.src posInfo q act c.f pj) := by
    intro q pj sameFn samePos plain' phase next' mem prod
    have there : Stands c c.src q pj t :=
      ⟨by rw [sameFn]; exact fn, plain', by rw [samePos]; exact at', by rw [samePos]; exact mem, prod,
        by rw [next', samePos]; exact next_⟩
    rw [← samePos]
    by_cases joins : q.phase = 5 ∨ q.phase = 6
    · have eq : c.node q.pos pt.phase = (q.pos, 1) := by
        have : pt.phase = 5 ∨ pt.phase = 6 := by
          rcases phase with eq | ⟨zero, _⟩
          · rwa [eq] at joins
          · omega
        rw [node_plain (by omega)]
        rcases this with eq | eq <;> rw [eq] <;> rfl
      rw [eq]
      exact joinRow_flows there joins
    by_cases ends : q.phase = 7 ∨ q.phase = 8
    · have eq : c.node q.pos pt.phase = (q.pos, 2) := by
        have : pt.phase = 7 ∨ pt.phase = 8 := by
          rcases phase with eq | ⟨zero, _⟩
          · rwa [eq] at ends
          · omega
        rw [node_plain (by omega)]
        rcases this with eq | eq <;> rw [eq] <;> rfl
      rw [eq]
      exact completionRow_flows there ends
    by_cases big : leavePhase 0 ≤ q.phase
    · have same : q.phase = pt.phase := by
        rcases phase with eq | ⟨zero, _⟩
        · exact eq
        · unfold leavePhase at big
          omega
      have eq : c.node q.pos pt.phase = (q.pos, q.phase) := by
        have none_ : ((stmtAt c.f.body q.pos).any fun s =>
            (listStage? c.prm c.src c.f.name s.stmt pt.phase).isSome) = false := by
          rw [← stages, samePos, at', here.name]
          rw [stmt] at stage
          simp [stage]
        unfold FnReads.node
        rw [ite_eq_left (by rw [← same]; exact big), none_, same]
        rfl
      rw [eq]
      exact stmtRow_flows texts there joins ends (fun _ => rfl) (fun no => absurd big no)
    · have small : q.phase < 20 := by
        unfold leavePhase at big
        omega
      have low : pt.phase < 20 := by
        rcases phase with eq | ⟨_, eq⟩
        · omega
        · rw [eq]
          decide
      have eq : c.node q.pos pt.phase = (q.pos, flowPhase pt.phase) := node_plain low
      rw [eq]
      refine stmtRow_flows texts there joins ends (fun yes => absurd yes big) (fun _ => ?_)
      unfold flowPhase
      rcases phase with eq | ⟨_, eq⟩
      · rw [← eq]
        repeat' split
        all_goals first
          | exact absurd (by assumption) joins
          | exact absurd (by assumption) ends
          | exact .inl rfl
          | exact .inr (.inl rfl)
          | exact .inr (.inr ⟨rfl, by assumption⟩)
      · rw [eq]
        exact .inl (by decide)
  cases moves : statementMove? prm c.src pt.fn pi.scope pi.stmt with
  | none =>
    simp only [sourceRowWith, plain, fn, hi, stage, moves]
    exact row pt pi rfl rfl plain (.inl rfl) rfl here.row here.prod
  | some m =>
    have carried : m.stmt ∈ rowStmts c.f pt.pos t.stmt := by
      have moves := statementMove_some moves
      rw [scope, stmt] at moves
      unfold rowStmts
      rw [moves]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    have prod : m.stmt.prod = t.stmt.prod :=
      SourceStarts.Carries.prod (scope := pi.scope) (.inr ⟨m, by rw [← stmt]; exact statementMove_some moves, rfl⟩)
    by_cases zero : pt.phase = 0
    · simp only [sourceRowWith, plain, fn, hi, stage, moves, ite_eq_left zero]
      rw [node_plain (by omega)]
      exact of_holdRow (here.other (by decide))
    · have second := row { pt with phase := if pt.phase = afterPartMove then 0 else pt.phase }
        { pi with stmt := m.stmt, scope := m.names pt.pos ++ pi.scope } rfl rfl plain (by
          by_cases after : pt.phase = afterPartMove
          · exact .inr ⟨ite_eq_left after, after⟩
          · exact .inl (ite_eq_right after)) rfl carried prod
      simp only [sourceRowWith, plain, fn, hi, stage, moves, ite_eq_right zero]
      simpa only [plain] using second

theorem sourceRow_flows (texts : ReaderTexts prm c.src) (stages : listStage? prm = listStage? c.prm) (fn : c.src.fn? pt.fn = some c.f) :
    RowFinishes (Flows c c.src (c.node pt.pos pt.phase)) (sourceRowWith (fun q _ => q) prm c.src posInfo pt act) :=
  sourceRow_flows_of_entries ⟨texts.supplied⟩ stages fn

end FlowRows

end Kernel
