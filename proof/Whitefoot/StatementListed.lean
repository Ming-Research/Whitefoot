module

public import Whitefoot.ExprRow
public import Whitefoot.SourceRowTells

/-!
# What the reading lists of the parts of a statement (GRAM-13, PAR-1)

The footprint of a statement lists each expression that its row evaluates
(`row_expr_listed`) and a write of each binding that it declares
(`declares_told`), or has a write with no place, which tells any access. A
return lists those of its expressions that come after its first call as read
after that call, so each expression has its own `entry`.
-/

@[expose] public section


namespace Kernel.RowRuns

open PlaceWalk CallProof
open FormedRows (Expression)

section Listed

variable {x : MemberCtx} {p : SPos} {entry : Bool} {L : List (FootAccess SitePlace)}

theorem child_listed {prod : String} {kids : List Tree} {k : Tree} (all : ListsAll x p entry L (.node prod kids))
    (mem : k ∈ evaluatedChildren x p prod kids) (same : isNested prod k = false) : ListsAll x p entry L k :=
  all.part (.child mem same .here)

theorem passed_listed {prod : String} {kids : List Tree} {k : Tree} (all : ListsAll x p entry L (.node prod kids))
    (passes : passesThrough prod = true) (mem : k ∈ kids) (same : isNested prod k = false) : ListsAll x p entry L k :=
  child_listed all (by unfold evaluatedChildren; rw [passes]; exact mem) same

/-- An expression's one child is all that is listed of it. -/
theorem wrapped_listed {c : Tree} (all : ListsAll x p entry L c) : ListsAll x p entry L (.node "expr" [c]) := by
  rcases all with any | ⟨m, sub⟩
  · exact .inl any
  refine .inr ⟨m + 1, fun u mem => ?_⟩
  unfold MemberCtx.treeAccesses at mem
  have form : formOf (.node "expr" [c]) = none := by
    have no : constructTable.any (·.form == "expr") = false := by decide +kernel
    simp [formOf, no]
  simp only [show isProofNode "expr" = false from rfl, form, String.reduceBEq, Bool.or_false, Bool.false_eq_true,
    ite_false, List.flatMap_cons, List.flatMap_nil, List.append_nil] at mem
  split at mem
  · cases mem
  · exact sub u mem

theorem return_listed {kids : List Tree} {e : Tree} (all : ListsAll x p entry L (.node "return_stmt" kids))
    (mem : e ∈ kids) (kind : e.prod = "expr") : ∃ entry, ListsAll x p entry L e := by
  rcases all with any | ⟨m, sub⟩
  · exact ⟨entry, .inl any⟩
  cases m with
  | zero => exact ⟨entry, .inl (.of_zero sub)⟩
  | succ m =>
    have same : isNested "return_stmt" e = false := by simp [isNested, kind]
    have form : formOf (.node "return_stmt" kids) = some ("return_stmt", "") := by
      have yes : constructTable.any (·.form == "return_stmt") = true := by decide +kernel
      simp [formOf, yes]
    unfold MemberCtx.treeAccesses at sub
    simp only [show isProofNode "return_stmt" = false from rfl, form, String.reduceBEq, Bool.or_false,
      Bool.false_eq_true, ite_false, ite_true] at sub
    generalize kids.findIdx (callsOut x.prm x.src) + 1 = cut at sub
    rw [← List.take_append_drop cut kids] at mem
    rcases List.mem_append.mp mem with mem | mem
    · refine ⟨entry, .inr ⟨m, fun u inside => sub u ?_⟩⟩
      refine List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨e, mem, ?_⟩))
      simpa only [same, Bool.false_eq_true, ite_false] using inside
    · refine ⟨false, .inr ⟨m, fun u inside => sub u ?_⟩⟩
      refine List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, mem, ?_⟩))
      simpa only [same, Bool.false_eq_true, ite_false] using inside

private theorem found_kind {ks : List Tree} {q : String} {k : Tree} (is : ks.find? (·.prod == q) = some k) :
    k ∈ ks ∧ k.prod = q :=
  ⟨List.mem_of_find?_eq_some is, eq_of_beq (List.find?_some (p := fun k : Tree => k.prod == q) is)⟩

private theorem not_statement {prod : String} {k : Tree} (kind : k.prod ∈ ["expr", "call", "ordinary_let_rhs",
    "propagate_let_rhs", "value_match"]) : isNested prod k = false := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at kind
  unfold isNested
  rcases kind with h | h | h | h | h <;> rw [h] <;> simp

/-- **Each expression that the row of a statement evaluates is listed**, before
the statement's first call or after it. -/
theorem row_expr_listed {s e : Tree} (kind : s.prod ∈ rowKinds) (all : ListsAll x p entry L s)
    (right : s.prod = "set_stmt" → ∀ e, s.kids.find? (·.prod == "expr") = some e → e ∈ s.kids.drop 2)
    (alone : ∀ c rest, s.prod = "expr_stmt" → s.kids = c :: rest → isNested "expr_stmt" c ≠ true)
    (at_ : RowExpr s e) : ∃ entry, ListsAll x p entry L e := by
  cases s with
  | leaf => simp [rowKinds, Tree.prod] at kind
  | node prod kids =>
  have down : ∀ {k : Tree} {q : String}, ListsAll x p entry L k → k.kids.find? (·.prod == "expr") = some e →
      k.prod = q → (∀ ks, evaluatedChildren x p q ks = ks) → ListsAll x p entry L e := by
    intro k q all is same whole
    obtain ⟨mem, name⟩ := found_kind is
    cases k with
    | leaf => cases mem
    | node r ks =>
      cases (same : r = q)
      exact child_listed all (by rw [show evaluatedChildren x p r ks = ks from whole ks]; exact mem)
        (not_statement (by simp [name]))
  cases at_ with
  | @own _ k named live is =>
    obtain ⟨mem, name⟩ := found_kind is
    have same : isNested prod e = false := not_statement (by simp [name])
    by_cases ret : prod = "return_stmt"
    · subst ret
      exact return_listed all mem name
    refine ⟨entry, child_listed all ?_ same⟩
    by_cases set : prod = "set_stmt"
    · have inside := right set e is
      subst set
      exact inside
    have whole : evaluatedChildren x p prod kids = kids := by
      have each : ∀ q ∈ rowKinds, q ≠ "return_stmt" → q ≠ "set_stmt" → q ≠ "invariant_stmt" →
          passesThrough q = true ∨ passesThrough q = false ∧ (q == "ordinary_let_rhs") = false ∧
            (q == "set_stmt") = false ∧ (q == "call") = false ∧ visitsHead q = true := by decide +kernel
      unfold evaluatedChildren
      rcases each prod kind ret set (fun is => live (named.symm.trans is)) with yes | ⟨a, b, c, d, f⟩
      · rw [yes]
        rfl
      · simp only [a, b, c, d, f, Bool.false_eq_true, ite_false, ite_true]
    rw [whole]
    exact mem
  | @value v _ form is =>
    unfold valueForm? at form
    split at form
    · rename_i let_
      have let_ : prod = "let_stmt" := eq_of_beq let_
      subst let_
      have mem := List.mem_of_find?_eq_some form
      have name := List.find?_some form
      simp only [Bool.or_eq_true, beq_iff_eq] at name
      have inner := passed_listed all (by decide +kernel) mem (by
        rcases name with h | h <;> simp [isNested, h])
      refine ⟨entry, ?_⟩
      rcases name with h | h
      · exact down inner is h fun ks => by
          simp [evaluatedChildren, show passesThrough "value_if" = false from by decide +kernel, visitsHead]
      · exact down inner is h fun ks => by
          simp [evaluatedChildren, show passesThrough "value_match" = false from by decide +kernel, visitsHead]
    · cases form
  | @right r _ let_ rhs is =>
    cases (let_ : prod = "let_stmt")
    obtain ⟨mem, name⟩ := found_kind rhs
    have inner := passed_listed all (by decide +kernel) mem (not_statement (by simp [name]))
    exact ⟨entry, down inner is name fun ks => by
      simp [evaluatedChildren, show passesThrough "ordinary_let_rhs" = false from by decide +kernel]⟩
  | @tried r _ let_ rhs is =>
    cases (let_ : prod = "let_stmt")
    obtain ⟨mem, name⟩ := found_kind rhs
    have inner := passed_listed all (by decide +kernel) mem (not_statement (by simp [name]))
    exact ⟨entry, down inner is name fun ks => by
      simp [evaluatedChildren, show passesThrough "propagate_let_rhs" = true from by decide +kernel]⟩
  | @call c let_ is =>
    cases (let_ : prod = "let_stmt")
    obtain ⟨mem, name⟩ := found_kind is
    exact ⟨entry, wrapped_listed (passed_listed all (by decide +kernel) mem (not_statement (by simp [name])))⟩
  | @alone c rest alone_ kids_ =>
    cases (alone_ : prod = "expr_stmt")
    have mem : c ∈ kids := by rw [show kids = c :: rest from kids_]; exact List.mem_cons_self
    cases same : isNested "expr_stmt" c with
    | false => exact ⟨entry, wrapped_listed (passed_listed all (by decide +kernel) mem same)⟩
    | true => exact (alone c rest rfl kids_ same).elim
  | listed return_ mem =>
    cases (return_ : prod = "return_stmt")
    obtain ⟨inside, name⟩ := List.mem_filter.mp mem
    exact return_listed all inside (eq_of_beq name)

/-! ## The bindings that a statement declares -/

theorem propagate_kind (ks : List Tree) :
    ownKinds .function (.node "propagate_let_rhs" ks) = some [.write] := by
  refine kind_row (form := "propagate_let_rhs") (alt := "") ?_ (by decide +kernel)
  have yes : constructTable.any (·.form == "propagate_let_rhs") = true := by decide +kernel
  simp [formOf, yes]

theorem ordinary_kind (ks : List Tree) : ownKinds .function (.node "ordinary_let_rhs" ks) = some [.write] := by
  refine kind_row (form := "ordinary_let_rhs") (alt := "") ?_ (by decide +kernel)
  have yes : constructTable.any (·.form == "ordinary_let_rhs") = true := by decide +kernel
  simp [formOf, yes]

/-- A node of its own row's write, which the reading gives no place. -/
theorem unplaced_any {prod : String} {kids : List Tree} {form : String × String} {ks : List AccessKind}
    (all : ListsAll x p entry L (.node prod kids)) (passes : passesThrough prod = true)
    (formed : formOf (.node prod kids) = some form) (kinds : ownKinds .function (.node prod kids) = some ks)
    (writes : AccessKind.write ∈ ks) : AnyWrite L := by
  rcases all with any | ⟨m, sub⟩
  · exact any
  cases m with
  | zero => exact .of_zero sub
  | succ m =>
    refine ⟨{ use := .write, place := none }, sub _ ?_, rfl, rfl, rfl⟩
    simp only [passesThrough, Bool.and_eq_true, Bool.not_eq_true'] at passes
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨proof, atom⟩, call⟩, set⟩, bound⟩, chosen⟩, matched⟩, valueIf⟩, ifs⟩, loop⟩, ret⟩ := passes
    unfold MemberCtx.treeAccesses
    simp only [proof, atom, call, set, bound, chosen, matched, valueIf, ifs, loop, ret, formed, kinds, kindsAt,
      Bool.or_false, Bool.false_eq_true, ite_false]
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, writes, List.mem_singleton_self _⟩)

/-- A result list, a destructuring and a propagation write bindings that the
reading gives no place. -/
theorem formed_any {kids : List Tree} {form : String × String} (all : ListsAll x p entry L (.node "let_stmt" kids))
    (formed : formOf (.node "let_stmt" kids) = some form) : AnyWrite L := by
  have which : form = ("let_stmt", "tuple") ∨ form = ("let_stmt", "destructure") := by
    unfold formOf at formed
    repeat' split at formed
    all_goals simp_all
  rcases which with rfl | rfl
  · exact unplaced_any all (by decide +kernel) formed (kind_row (ks := [.write]) formed (by decide +kernel)) (by simp)
  · exact unplaced_any all (by decide +kernel) formed (kind_row (ks := [.write, .write]) formed (by decide +kernel))
      (by simp)

/-- The list has the write of each binding that the statement at `q` declares,
or a write with no place. -/
def Declares (x : MemberCtx) (q : SPos) (L : List (FootAccess SitePlace)) : Prop :=
  AnyWrite L ∨ ∀ u ∈ x.declares q .write, u ∈ L

theorem ordinary_declares {kids : List Tree} (all : ListsAll x p entry L (.node "ordinary_let_rhs" kids)) :
    Declares x p L := by
  rcases all with any | ⟨m, sub⟩
  · exact .inl any
  cases m with
  | zero => exact .inl (.of_zero sub)
  | succ m =>
    refine .inr fun u mem => sub u ?_
    unfold MemberCtx.treeAccesses
    simp only [show isProofNode "ordinary_let_rhs" = false from rfl, String.reduceBEq, Bool.false_eq_true, ite_false,
      ite_true, ordinary_kind, kindsAt, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact List.mem_append_left _ mem

theorem value_declares {v : Tree} (kind : v.prod = "value_if" ∨ v.prod = "value_match")
    (all : ListsAll x p entry L v) : Declares x p L := by
  rcases all with any | ⟨m, sub⟩
  · exact .inl any
  cases m with
  | zero => exact .inl (.of_zero sub)
  | succ m =>
    refine .inr fun u mem => sub u ?_
    cases v with
    | leaf => simp [Tree.prod] at kind
    | node prod kids =>
      rcases kind with is | is
      · cases (is : prod = "value_if")
        unfold MemberCtx.treeAccesses
        simp only [show isProofNode "value_if" = false from rfl, String.reduceBEq, Bool.or_false, Bool.false_eq_true,
          ite_false, ite_true]
        exact List.mem_append_left _ mem
      · cases (is : prod = "value_match")
        unfold MemberCtx.treeAccesses
        simp only [show isProofNode "value_match" = false from rfl, String.reduceBEq, Bool.or_false,
          Bool.false_eq_true, ite_false, ite_true]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ mem))

/-- **A binding that a statement declares is told**: it is the member's own, or
its write is listed. -/
theorem Declares.told {W : Store → Prop} {N : Place → Place} {O : Place → Prop} {act : ActId}
    {now : String → Option TargetPlace} {q : SPos} {r : String} {a : Act} (h : Declares x q L)
    (mem : r ∈ declaredBy x.f q) (inner : x.inner.contains r = true → O (Place.binding act r))
    (is : a.place = Place.binding act r) : ToldBy W N O x p act now L a := by
  rcases h with any | listed
  · exact any.told a
  cases own : x.inner.contains r with
  | true => exact .own (is ▸ inner own)
  | false =>
    refine .declared r q (listed _ ?_) is
    unfold MemberCtx.declares
    split
    · rename_i none_
      rw [none_] at mem
      cases mem
    · refine List.mem_map.mpr ⟨r, mem, ?_⟩
      simp only [footUse, own, Bool.not_false, whole]

end Listed

#print axioms row_expr_listed
#print axioms formed_any
#print axioms Declares.told

end Kernel.RowRuns
