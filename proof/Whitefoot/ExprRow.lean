module

public import Whitefoot.AtomRow
public import Whitefoot.FormedRows.Expressions

/-!
# A row that evaluates an expression (GRAM-5, GRAM-13)

The row of an expression that enters no function evaluates its atoms in order,
and the exchange writes its two places besides, which the footprint gives no
place. So `atom_told` applies to each atom (`atom_in`), and every access of the
expression is told by what is listed of it (`expr_told`).
-/

@[expose] public section


namespace Kernel.RowRuns

open PlaceWalk CallProof
open FormedRows (AtomShape PlaceShape Expression)

theorem evaluated_trans {x : MemberCtx} {p : SPos} {a b c : Tree} {n m : Nat} (outer : Evaluated x p b n c)
    (inner : Evaluated x p a m b) : Evaluated x p a (m + n) c := by
  induction outer with
  | here => exact inner
  | child listed same _ ih => exact .child listed same ih

/-- Each place that an atom evaluated in the tree names is as the row takes it. -/
def PlainIn (x : MemberCtx) (p : SPos) (entry : Bool) (root : Tree) : Prop :=
  ∀ a n, Evaluated x p a n root → ∀ q, PlaceOf a q → PlaceShape q → Plain x.toFnReads p entry q

theorem PlainIn.part {x : MemberCtx} {p : SPos} {entry : Bool} {root part : Tree} {n : Nat}
    (h : PlainIn x p entry root) (path : Evaluated x p part n root) : PlainIn x p entry part :=
  fun a _ inner => h a _ (evaluated_trans path inner)

/-- The list has what the footprint lists of the tree, or a write with no place. -/
def ListsAll (x : MemberCtx) (p : SPos) (entry : Bool) (L : List (FootAccess SitePlace)) (root : Tree) : Prop :=
  AnyWrite L ∨ ∃ m, ∀ u ∈ x.treeAccesses p m entry root, u ∈ L

theorem ListsAll.part {x : MemberCtx} {p : SPos} {entry : Bool} {L : List (FootAccess SitePlace)} {root part : Tree}
    {n : Nat} (h : ListsAll x p entry L root) (path : Evaluated x p part n root) : ListsAll x p entry L part := by
  rcases h with any | ⟨m, sub⟩
  · exact .inl any
  · exact (below_listed path sub).imp_right fun h => ⟨_, h⟩

/-! ## The exchange -/

theorem exchange_kind {ck : List Tree} (tail : hasLeaf ck "musttail" = false) (start : hasLeaf ck "spawn" = false) :
    ownKinds .exchange (.node "call" ck) = some [.write, .write] := by
  have form : formOf (.node "call" ck) = some ("call", "") := by simp [formOf, tail, start]
  have callees : constructTable.all (fun r => !(r.form == "call" && r.alt == "") ||
      match r.selects with | .callee _ => true | _ => false) = true := by decide +kernel
  have all : rowsOf .exchange (.node "call" ck) = constructTable.filter fun r => r.form == "call" && r.alt == "" &&
      match r.selects with | .callee .exchange => true | _ => false := by
    unfold rowsOf
    rw [form]
    refine List.filter_congr fun r mem => ?_
    have one := List.all_eq_true.mp callees r mem
    cases is : (r.form == "call" && r.alt == "") with
    | false => rfl
    | true =>
      rw [is] at one
      cases sel : r.selects with
      | callee c =>
        simp only [Selects.holds, Tree.kids, tail, start, Bool.true_and, Bool.not_false, Bool.and_true]
        cases c <;> rfl
      | _ =>
        rw [sel] at one
        cases one
  have rows : (constructTable.filter fun r => r.form == "call" && r.alt == "" &&
      match r.selects with | .callee .exchange => true | _ => false).map
      (fun r => (r.footprint, r.own.filterMap TableAccess.footprint)) = [(.fromAccesses, [.write, .write])] := by
    decide +kernel
  unfold ownKinds
  rw [all]
  generalize (constructTable.filter fun r => r.form == "call" && r.alt == "" &&
    match r.selects with | .callee .exchange => true | _ => false) = found at rows
  cases found with
  | nil => cases rows
  | cons r rest =>
    cases rest with
    | cons => simp at rows
    | nil =>
      have one := (List.cons.inj rows).1
      have foot : r.footprint = .fromAccesses := congrArg (·.1) one
      have own : r.own.filterMap TableAccess.footprint = [.write, .write] := congrArg (·.2) one
      simp only [foot, own]

theorem exchange_any {x : MemberCtx} {p : SPos} {entry : Bool} {L : List (FootAccess SitePlace)} {ck : List Tree}
    (is : resolveCall x.prm x.src (.node "call" ck) = .exchange) (tail : hasLeaf ck "musttail" = false)
    (start : hasLeaf ck "spawn" = false) (all : ListsAll x p entry L (.node "call" ck)) : AnyWrite L := by
  rcases all with any | ⟨m, sub⟩
  · exact any
  cases m with
  | zero => exact .of_zero sub
  | succ m =>
    refine ⟨{ use := .write, place := none }, sub _ ?_, rfl, rfl, rfl⟩
    rw [MemberCtx.treeAccesses]
    simp only [show isProofNode "call" = false from rfl, show ("call" == "atom") = false from rfl,
      beq_self_eq_true, Bool.false_eq_true, ite_false, ite_true, is, calleeClass?, exchange_kind tail start]
    exact List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)

/-! ## The atoms of an expression -/

/-- An argument of a call of no function of the source is evaluated in it. -/
theorem argument_in {x : MemberCtx} {p : SPos} {ck : List Tree} {label : Option String} {a : Tree}
    (none_ : ∀ name, resolveCall x.prm x.src (.node "call" ck) ≠ .function name) (arg : (label, a) ∈ callArgs ck)
    (atom : a.prod = "atom") : ∃ n, Evaluated x p a n (.node "call" ck) := by
  obtain ⟨l, inside, same, n, _, below⟩ := argument_evaluated (x := x) (p := p) arg atom
  refine ⟨n + 1, .child ?_ same below⟩
  unfold evaluatedChildren
  simp only [show passesThrough "call" = false from by decide +kernel,
    show ("call" == "ordinary_let_rhs") = false from rfl, show ("call" == "set_stmt") = false from rfl,
    beq_self_eq_true, Bool.false_eq_true, ite_false, ite_true]
  split
  · rename_i name is
    exact (none_ name is).elim
  · exact inside

section Rows

variable {Q : Type} {I : Store → Prop} {N : Place → Place} {O : Place → Prop} {V : Held → Held} {x : MemberCtx}
  {p : SPos} {act : ActId} {now : String → Option TargetPlace} {L : List (FootAccess SitePlace)} {entry : Bool}
  {R : Row Q → Store → Prop} {s : Store}

/-- An atom that the tree evaluates. -/
theorem atom_in {root a : Tree} {n : Nat} (path : Evaluated x p a n root) (shape : AtomShape a)
    (given : Given I N x p act entry now) (plain : PlainIn x p entry root) (all : ListsAll x p entry L root) {fuel : Nat}
    {k : Held → Row Q} (next : ∀ h t, Follows I N V (ToldBy N O x p act now L) (k h) t R) :
    Follows I N V (ToldBy N O x p act now L) (withAtom x.prm x.src act (scopeAt x.f p) fuel a k) s R := by
  rcases all.part path with any | ⟨m, sub⟩
  · refine (all_reads (fun _ _ => any.told _) given.keep fuel).atom ⟨fun _ _ _ => .inl fun _ _ => any.told _, ?_⟩ next
    exact fun _ _ _ _ _ _ _ => .inl fun _ _ => any.told _
  · exact atom_told shape given (plain a n path) sub next

theorem atoms_in {root : Tree} (given : Given I N x p act entry now) (plain : PlainIn x p entry root)
    (all : ListsAll x p entry L root) {fuel : Nat} : ∀ {as : List Tree},
    (∀ a ∈ as, AtomShape a ∧ ∃ n, Evaluated x p a n root) → ∀ {s : Store} {k : List Held → Row Q},
    (∀ hs t, Follows I N V (ToldBy N O x p act now L) (k hs) t R) →
    Follows I N V (ToldBy N O x p act now L) (withAtoms x.prm x.src act (scopeAt x.f p) fuel as k) s R := by
  intro as
  induction as with
  | nil => exact fun _ _ _ next => next [] _
  | cons a as ih =>
    intro each s k next
    obtain ⟨shape, _, path⟩ := each a List.mem_cons_self
    rw [withAtoms]
    exact atom_in path shape given plain all fun _ _ =>
      ih (fun b mem => each b (List.mem_cons_of_mem _ mem)) fun _ _ => next _ _

theorem follows_result {P : Act → Prop} {r : Except String Owned} {k : Held → Row Q}
    (next : ∀ h, Follows I N V P (k h) s R) : Follows I N V P (fromResult r k) s R := by
  unfold fromResult
  split
  · exact next _
  · exact .stop

/-- **Every access of an expression that enters no function is told by what is
listed of it.** -/
theorem expr_told {size : Nat} {e : Tree} (shape : Expression size e) (given : Given I N x p act entry now)
    (plain : PlainIn x p entry e) (all : ListsAll x p entry L e)
    (marks : ∀ ck, e.kids = [.node "call" ck] → resolveCall x.prm x.src (.node "call" ck) = .exchange →
      hasLeaf ck "musttail" = false ∧ hasLeaf ck "spawn" = false)
    {fuel : Nat} {k : Held → Row Q}
    (next : ∀ h t, Follows (fun _ => True) N V (ToldBy N O x p act now L) (k h) t R) :
    Follows I N V (ToldBy N O x p act now L) (withExpr x.prm x.src act (scopeAt x.f p) fuel e k) s R := by
  have passes : passesThrough "expr" = true := by decide +kernel
  have next' : ∀ h t, Follows I N V (ToldBy N O x p act now L) (k h) t R := fun h t => (next h t).free
  have operate : ∀ {row : String} {targs : List String} {hs : List Held} {t : Store},
      Follows I N V (ToldBy N O x p act now L)
        (match ownedAll hs with
          | some vs => fromResult (x.prm.operation row targs vs) k
          | none => .outside "an operation on a reference") t R := by
    intro row targs hs t
    split
    · exact follows_result fun h => next' h t
    · exact .stop
  cases shape with
  | @atom ks ok =>
    simp only [withExpr, Tree.kids]
    exact atom_in (evaluated_kid passes List.mem_cons_self rfl .here) ok.shape given plain all next'
  | @infixOp a b op left right =>
    simp only [withExpr, Tree.kids]
    refine atoms_in given plain all (fun c mem => ?_) fun _ _ => operate
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨left.shape, _, evaluated_kid passes List.mem_cons_self (not_nested left.shape _) .here⟩
    · cases List.mem_singleton.mp mem
      have tail : Evaluated x p b 1 (.node "infix_tail" [op, b]) :=
        evaluated_kid (by decide +kernel) (by simp) (not_nested right.shape _) .here
      exact ⟨right.shape, _, evaluated_kid passes (by simp) rfl tail⟩
  | @truth row rest atoms =>
    simp only [withExpr, Tree.kids]
    refine atoms_in given plain all (fun c mem => ?_) fun _ _ => operate
    have shape := (atoms c mem).shape
    have args : Evaluated x p c 1 (.node "truth_apply" (row :: rest)) :=
      evaluated_kid (by decide +kernel) (List.mem_cons_of_mem _ (List.mem_filter.mp mem).1) (not_nested shape _) .here
    exact ⟨shape, _, evaluated_kid passes List.mem_cons_self rfl args⟩
  | @call ck call =>
    have whole : Evaluated x p (.node "call" ck) 1 (.node "expr" [.node "call" ck]) :=
      evaluated_kid passes List.mem_cons_self rfl .here
    have args : (∀ name, resolveCall x.prm x.src (.node "call" ck) ≠ .function name) →
        ∀ a ∈ (callArgs ck).map (·.2), AtomShape a ∧ ∃ n, Evaluated x p a n (.node "expr" [.node "call" ck]) := by
      intro none_ a mem
      have shape := (call.args a mem).shape
      obtain ⟨⟨label, _⟩, arg, rfl⟩ := List.mem_map.mp mem
      obtain ⟨n, path⟩ := argument_in (p := p) none_ arg (atom_node shape)
      exact ⟨shape, _, evaluated_trans whole path⟩
    simp only [withExpr, Tree.kids]
    split
    · rename_i is
      exact atoms_in given plain all (args fun _ no => by rw [is] at no; cases no) fun _ _ => operate
    · rename_i is
      refine atoms_in given plain all (args fun _ no => by rw [is] at no; cases no) fun _ _ => ?_
      dsimp only
      split
      · exact .stop
      · split
        · exact next' _ _
        · exact .stop
    · rename_i is
      obtain ⟨tail, start⟩ := marks ck rfl is
      have any := exchange_any is tail start (all.part whole)
      refine atoms_in given plain all (args fun _ no => by rw [is] at no; cases no) fun _ _ => ?_
      split
      · refine .free (.read (any.told _) fun _ _ => .read (any.told _) fun _ _ => ?_)
        exact .write (any.told _) (fun _ h _ => h) fun _ _ => .write (any.told _) (fun _ h _ => h) fun _ _ => next _ _
      · exact .stop
    · exact .stop
    · exact .stop
    · exact .stop
    · exact .stop

end Rows

#print axioms exchange_kind
#print axioms expr_told

end Kernel.RowRuns
