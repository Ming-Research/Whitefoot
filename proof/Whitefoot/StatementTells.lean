module

public import Whitefoot.StatementListed
public import Whitefoot.FormedRows.Bindings

/-!
# What a statement's footprint tells of its row (GRAM-13, PAR-1)

The row of a statement evaluates its expressions and places and accesses some
bindings for itself (`StmtTells`). Where the list has what the footprint lists
of the statement, it tells all of these (`stmt_tells`): an expression by what is
listed of its atoms, the target of an assignment by the write listed of it, a
match through a reference by the read that dispatching lists, and a binding that
the statement declares by its write. `StatementFormed` is what the grammar and
the reading of types owe of the statement.
-/

@[expose] public section


namespace Kernel.RowRuns

open PlaceWalk CallProof
open FormedRows (AtomShape PlaceShape Expression)

/-! ## What is listed of a place -/

/-- What the footprint lists of a place that is used so: an access for each place
that it may name, the variable it goes through and what its steps evaluate. -/
structure PlaceListed (x : MemberCtx) (p : SPos) (entry : Bool) (use : Use) (L : List (FootAccess SitePlace))
    (t : Tree) : Prop where
  some_ : ∀ r, some r ∈ x.placesAt p t entry → x.access p use r ∈ L
  none_ : none ∈ x.placesAt p t entry → { use := use, place := none } ∈ L
  through : ∀ u ∈ x.throughRead p t, u ∈ L
  below : ∃ m, ∀ u ∈ visits x p m entry t.kids, u ∈ L

section Places

variable {x : MemberCtx} {p : SPos} {entry : Bool} {L : List (FootAccess SitePlace)} {use : Use} {t : Tree}

theorem PlaceListed.of {m : Nat} (open_ : (use == .read && x.capturedLength p t) = false)
    (list : ∀ u ∈ x.placeAccess p entry use t, u ∈ L) (through : ∀ u ∈ x.throughRead p t, u ∈ L)
    (below : ∀ u ∈ visits x p m entry t.kids, u ∈ L) : PlaceListed x p entry use L t := by
  unfold MemberCtx.placeAccess at list
  simp only [open_, Bool.false_eq_true, ite_false] at list
  exact ⟨fun r mem => list _ (List.mem_flatMap.mpr ⟨some r, mem, List.mem_singleton_self _⟩),
    fun mem => list _ (List.mem_flatMap.mpr ⟨none, mem, List.mem_cons_self⟩), through, m, below⟩

theorem captured_measured (h : x.capturedLength p t = true) : (measured? x.prm x.src t).isSome = true := by
  unfold MemberCtx.capturedLength at h
  split at h
  · rename_i is
    rw [is]
    rfl
  · cases h

/-- What is listed of a place that an atom reads, or of one that it borrows and
whose tag is read besides, is listed of its read. -/
theorem read_listed {q : Tree} (place : PlaceShape q) (all : ListsAll x p entry L (.node "atom" [q]))
    (open_ : x.capturedLength p q = false) : AnyWrite L ∨ PlaceListed x p entry .read L q := by
  rcases all with any | ⟨m, sub⟩
  · exact .inl any
  cases m with
  | zero => exact .inl (.of_zero sub)
  | succ m =>
    cases place
    rw [atom_place] at sub
    refine .inr (.of (by rw [open_, Bool.and_false]) (m := m) (fun u mem => sub u (List.mem_append_left _ mem))
      (fun u mem => sub u (List.mem_append_right _ (List.mem_append_left _ mem))) fun u mem => sub u ?_)
    exact List.mem_append_right _ (List.mem_append_right _ mem)

theorem borrow_read {o q : Tree} (place : PlaceShape q)
    (all : ListsAll x p entry L (.node "atom" [.node "borrow_expr" [o, q]]))
    (tag : ∀ u ∈ x.placeAccess p entry .read q, u ∈ L) : ListsAll x p entry L (.node "atom" [q]) := by
  rcases all with any | ⟨m, sub⟩
  · exact .inl any
  cases m with
  | zero => exact .inl (.of_zero sub)
  | succ m =>
    refine .inr ⟨m + 1, fun u mem => ?_⟩
    rw [atom_borrow] at sub
    cases place
    rw [atom_place] at mem
    rcases List.mem_append.mp mem with mem | mem
    · exact tag u mem
    · exact sub u (List.mem_append_right _ mem)

end Places

section Tells

variable {Q : Type} {I : Store → Prop} {N : Place → Place} {O : Place → Prop} {V : Held → Held} {x : MemberCtx}
  {p : SPos} {act : ActId} {now : String → Option TargetPlace} {L : List (FootAccess SitePlace)} {entry : Bool}
  {fuel : Nat}

/-- **The selection of a place is told by what is listed of it**, and so is an
access there of the use that is listed. -/
theorem place_tells {t : Tree} {use : Use} {w : Bool} (place : PlaceShape t) (given : Given I N x p act entry now)
    (plain : Plain x.toFnReads p entry t) (list : AnyWrite L ∨ PlaceListed x p entry use L t)
    (kind : w = true → use.writes = true) :
    PlaceTells Q I N V (ToldBy I N O x p act now L) x.prm x.src act (scopeAt x.f p) fuel w t := by
  intro k s next
  rcases list with any | list
  · exact .every any.told
  by_cases any : AnyWrite L
  · exact .every any.told
  obtain ⟨m, below⟩ := list.below
  obtain ⟨target, at_, candidate⟩ := given.picks t
  cases read : x.readFrom p t target entry with
  | none =>
    rw [read] at candidate
    have mem := list.none_ candidate
    have quiet : ¬ use.writes = true := fun writes => any ⟨_, mem, rfl, rfl, writes⟩
    have open_ : AnyRead L := ⟨_, mem, rfl, rfl⟩
    refine (all_reads open_.told given.keep fuel).place (consumes_told place below) fun kp t => next kp t fun b u ok => ?_
    cases b with
    | false => exact open_.told _ _
    | true => exact (quiet (kind (ok rfl))).elim
  | some r =>
    rw [read] at candidate
    refine .given fun holds => .goes fun go => ?_
    obtain ⟨kp, ps, seen, told, selected⟩ := place_seen (O := O) (L := L) (now := now) read plain.agree
      (fun y b es keys thr got => given.unkeyed s holds _ _ _ y b es keys read thr got)
      (steps_told place below any) list.through go
    refine .seen seen told (next _ _ fun b u ok => ?_)
    exact .selected t target r entry use (fun is => kind (ok is)) at_ read s (.inr holds) selected (list.some_ r candidate)

theorem argument_kept {ck : List Tree} {label : Option String} {a : Tree} (arg : (label, a) ∈ callArgs ck)
    (atom : a.prod = "atom") (kept : x.passes p a = false) : ∃ n, Evaluated x p a n (.node "call" ck) := by
  by_cases fn : ∃ name, resolveCall x.prm x.src (.node "call" ck) = .function name
  · obtain ⟨name, is⟩ := fn
    have inside : ∀ k ∈ x.evaluatedKids p ck, k ∈ evaluatedChildren x p "call" ck := by
      intro k mem
      unfold evaluatedChildren
      simp only [show passesThrough "call" = false from by decide +kernel,
        show ("call" == "ordinary_let_rhs") = false from rfl, show ("call" == "set_stmt") = false from rfl,
        beq_self_eq_true, Bool.false_eq_true, ite_false, ite_true, is]
      exact mem
    unfold callArgs at arg
    split at arg
    · next as found =>
      obtain ⟨b, mem, eq⟩ := List.mem_map.mp arg
      cases eq
      have at_ : Tree.node "atom_list" as ∈ x.evaluatedKids p ck :=
        List.mem_map.mpr ⟨_, List.mem_of_find?_eq_some found, by simp⟩
      exact ⟨_, .child (inside _ at_) rfl
        (evaluated_kid (by decide +kernel) (List.mem_filter.mp mem).1 (atom_ordinary atom _) .here)⟩
    · next pr fs other found =>
      have which := List.find?_some found
      simp only [Tree.prod, Bool.or_eq_true, beq_iff_eq] at which
      rcases which with rfl | rfl
      · exact (other rfl).elim
      obtain ⟨field, mem, got⟩ := List.mem_filterMap.mp arg
      obtain ⟨mem, tag⟩ := List.mem_filter.mp mem
      have name := eq_of_beq tag
      split at got
      · next n c b kids =>
        cases got
        cases field with
        | leaf => cases kids
        | node prod fk =>
          cases (name : prod = "fieldinit")
          cases (kids : fk = _)
          have init : Evaluated x p a 1 (.node "fieldinit" [.leaf n, c, a]) :=
            evaluated_kid (by decide +kernel) (by simp) (atom_ordinary atom _) .here
          obtain ⟨gs, at_, held⟩ : ∃ gs, Tree.node "fieldinit_list" gs ∈ x.evaluatedKids p ck ∧
              Tree.node "fieldinit" [.leaf n, c, a] ∈ gs :=
            ⟨_, List.mem_map.mpr ⟨_, List.mem_of_find?_eq_some found, rfl⟩,
              List.mem_filter.mpr ⟨mem, by simp [kept]⟩⟩
          exact ⟨_, .child (inside _ at_) rfl (evaluated_kid (by decide +kernel) held rfl init)⟩
      · cases got
    · cases arg
  · exact argument_in (fun name is => fn ⟨name, is⟩) arg atom

theorem object_any {ck : List Tree} {op : ObjectOp} (is : resolveCall x.prm x.src (.node "call" ck) = .object op)
    (all : ListsAll x p entry L (.node "call" ck)) : AnyWrite L := by
  rcases all with any | ⟨m, sub⟩
  · exact any
  cases m with
  | zero => exact .of_zero sub
  | succ m =>
    refine ⟨unresolvedWrite, sub _ ?_, rfl, rfl, rfl⟩
    unfold MemberCtx.treeAccesses
    simp only [show isProofNode "call" = false from rfl, show ("call" == "atom") = false from rfl,
      beq_self_eq_true, Bool.false_eq_true, ite_false, ite_true, is, calleeClass?]
    exact List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)

theorem expression_kind {size : Nat} {e : Tree} (h : Expression size e) : e.prod = "expr" := by
  cases h <;> rfl

/-- **What an expression evaluates is told by what is listed of it**, and so is
each of its operands, where a call passes on none but those that are told apart. -/
theorem expr_tells {size : Nat} {e : Tree} (shape : Expression size e) (given : Given I N x p act entry now)
    (plain : PlainIn x p entry e) (all : ListsAll x p entry L e)
    (marks : ∀ ck, e.kids = [.node "call" ck] → resolveCall x.prm x.src (.node "call" ck) = .exchange →
      hasLeaf ck "musttail" = false ∧ hasLeaf ck "spawn" = false)
    (passed : ∀ ck, e.kids = [.node "call" ck] → ∀ a ∈ (callArgs ck).map (·.2), x.passes p a = true →
      AtomTells Q I N V (ToldBy I N O x p act now L) x.prm x.src act (scopeAt x.f p) fuel a) :
    ExprTells Q I N V (ToldBy I N O x p act now L) x.prm x.src act (scopeAt x.f p) fuel e := by
  have passes : passesThrough "expr" = true := by decide +kernel
  refine ⟨fun k s next => expr_told shape given plain all marks next, ?_, ?_⟩
  · have atom : ∀ {a : Tree} {n : Nat}, AtomShape a → Evaluated x p a n e →
        AtomTells Q I N V (ToldBy I N O x p act now L) x.prm x.src act (scopeAt x.f p) fuel a :=
      fun shape path _ _ next => atom_in path shape given plain all next
    intro a mem
    cases shape with
    | @atom ks ok =>
      cases List.mem_singleton.mp mem
      exact atom ok.shape (evaluated_kid passes List.mem_cons_self rfl .here)
    | @infixOp l r op left right =>
      have both : a = l ∨ a = r := by simpa [operandsOf, Tree.kids] using mem
      rcases both with rfl | rfl
      · exact atom left.shape (evaluated_kid passes List.mem_cons_self (not_nested left.shape _) .here)
      · exact atom right.shape (evaluated_kid passes (List.mem_cons_of_mem _ List.mem_cons_self) rfl
          (evaluated_kid (by decide +kernel) (List.mem_cons_of_mem _ List.mem_cons_self)
            (not_nested right.shape _) .here))
    | @truth row rest atoms =>
      have shape := (atoms a mem).shape
      exact atom shape (evaluated_kid passes List.mem_cons_self rfl
        (evaluated_kid (by decide +kernel) (List.mem_cons_of_mem _ (List.mem_filter.mp mem).1)
          (not_nested shape _) .here))
    | @call ck call =>
      have shape := (call.args a mem).shape
      cases yes : x.passes p a with
      | true => exact passed ck rfl a mem yes
      | false =>
        obtain ⟨⟨label, _⟩, arg, rfl⟩ := List.mem_map.mp mem
        obtain ⟨n, path⟩ := argument_kept (p := p) arg (atom_node shape) yes
        exact atom shape (evaluated_kid passes List.mem_cons_self rfl path)
  · intro r is
    unfold objectOf at is
    split at is
    · rename_i ck kids
      repeat' split at is
      · cases is
      · rename_i op found
        cases e with
        | leaf => cases kids
        | node prod ks =>
          cases (kids : ks = _)
          cases (expression_kind shape : prod = "expr")
          exact (object_any found (all.part (evaluated_kid passes List.mem_cons_self rfl .here))).told
      · cases is
    · cases is

/-! ## A match through a reference -/

theorem through_kinds {size : Nat} {e q : Tree} (shape : Expression size e) (found : scrutineeThrough? e = some q) :
    PlaceShape q ∧ (e = .node "expr" [.node "atom" [q]] ∨
      ∃ o, e = .node "expr" [.node "atom" [.node "borrow_expr" [.leaf o, q]]]) := by
  have place := (FormedRows.Expression.through_operand shape found).1
  refine ⟨place, ?_⟩
  cases shape with
  | atom ok =>
    cases ok.shape with
    | literal => cases found
    | move => cases found
    | borrow t _ place =>
      cases found
      exact .inr ⟨t, rfl⟩
    | read place =>
      obtain ⟨y, ss, steps⟩ := place
      change (if (Tree.node "place" (.node "pbase" [.leaf y] :: ss)).prod == "place" &&
          ss.any isReferentStep then some (Tree.node "place" (.node "pbase" [.leaf y] :: ss)) else none) = some q at found
      split at found
      · cases found
        exact .inl rfl
      · cases found
  | infixOp =>
    unfold scrutineeThrough? at found
    split at found
    · next _ _ kids => simp [Tree.kids] at kids
    · next _ _ kids => simp [Tree.kids] at kids
    · cases found
  | _ => cases found

theorem atom_children (ks : List Tree) : evaluatedChildren x p "atom" ks = [] := by
  unfold evaluatedChildren
  simp only [show passesThrough "atom" = false from by decide +kernel, show visitsHead "atom" = false from rfl,
    show ("atom" == "ordinary_let_rhs") = false from rfl, show ("atom" == "set_stmt") = false from rfl,
    show ("atom" == "call") = false from rfl, Bool.false_eq_true, ite_false]

/-- A read of one place asks nothing else of the reading of types. -/
theorem plain_read {q : Tree} (place : PlaceShape q) (plain : Plain x.toFnReads p entry q) :
    PlainIn x p entry (.node "expr" [.node "atom" [q]]) := by
  intro a n path z of shape
  have name : ∀ {z : Tree}, PlaceShape z → z.prod = "place" := by
    intro z h
    cases h
    rfl
  cases path with
  | here =>
    cases of with
    | moved kids | borrowed kids => simp [Tree.kids] at kids
    | read kids =>
      cases kids
      have no : ("atom" : String) = "place" := name shape
      exact absurd no (by decide +kernel)
  | child listed _ below =>
    have only : evaluatedChildren x p "expr" [.node "atom" [q]] = [.node "atom" [q]] := by
      unfold evaluatedChildren
      rw [show passesThrough "expr" = true from by decide +kernel]
      rfl
    rw [only] at listed
    cases List.mem_singleton.mp listed
    cases below with
    | here =>
      cases of with
      | moved kids => cases kids
      | borrowed kids =>
        cases kids
        have no : ("borrow_expr" : String) = "place" := name place
        exact absurd no (by decide +kernel)
      | read kids =>
        cases kids
        exact plain
    | child listed =>
      rw [atom_children] at listed
      cases listed

/-- **A match through a reference is told**: by what is listed of its
expression, and by the read of the tag where the expression only borrows. -/
theorem through_tells {size : Nat} {e q : Tree} (shape : Expression size e) (found : scrutineeThrough? e = some q)
    (given : Given I N x p act entry now) (plain : PlainIn x p entry e) (all : ListsAll x p entry L e)
    (tag : ∀ o q, e.kids = [.node "atom" [.node "borrow_expr" [o, q]]] →
      AnyWrite L ∨ ∀ u ∈ x.placeAccess p entry .read q, u ∈ L) :
    if (measured? x.prm x.src q).isSome
      then ExprTells Q I N V (ToldBy I N O x p act now L) x.prm x.src act (scopeAt x.f p) fuel (dispatchedExpr e)
      else PlaceTells Q I N V (ToldBy I N O x p act now L) x.prm x.src act (scopeAt x.f p) fuel false q := by
  have passes : passesThrough "expr" = true := by decide +kernel
  obtain ⟨place, form⟩ := through_kinds shape found
  have parts : ListsAll x p entry L (.node "atom" [q]) ∧ Plain x.toFnReads p entry q := by
    rcases form with rfl | ⟨o, rfl⟩
    · have path : Evaluated x p (.node "atom" [q]) 1 (.node "expr" [.node "atom" [q]]) :=
        evaluated_kid passes List.mem_cons_self rfl .here
      exact ⟨all.part path, plain _ _ path q (.read rfl) place⟩
    · have path : Evaluated x p (.node "atom" [.node "borrow_expr" [.leaf o, q]]) 1
          (.node "expr" [.node "atom" [.node "borrow_expr" [.leaf o, q]]]) :=
        evaluated_kid passes List.mem_cons_self rfl .here
      refine ⟨?_, plain _ _ path q (.borrowed rfl) place⟩
      rcases tag (.leaf o) q rfl with any | tag
      · exact .inl any
      · exact borrow_read place (all.part path) tag
  have is : dispatchedExpr e = .node "expr" [.node "atom" [q]] := by
    unfold dispatchedExpr
    rw [found]
  split
  · have shape' := FormedRows.Expression.dispatched shape
    rw [is] at shape' ⊢
    exact expr_tells shape' given (plain_read place parts.2) (wrapped_listed parts.1) (fun _ no => by simp [Tree.kids] at no)
      fun _ no => by simp [Tree.kids] at no
  · rename_i no
    exact place_tells place given parts.2
      (read_listed place parts.1 (Bool.eq_false_iff.mpr fun yes => no (captured_measured yes))) fun no => by cases no

end Tells

/-! ## What is listed of a statement's parts -/

section Statement

variable {x : MemberCtx} {p : SPos} {entry : Bool} {L : List (FootAccess SitePlace)} {s : Tree}

/-- The value form of a binding statement is listed with it. -/
theorem value_listed {v : Tree} (all : ListsAll x p entry L s) (form : valueForm? s = some v) :
    ListsAll x p entry L v ∧ (v.prod = "value_if" ∨ v.prod = "value_match") := by
  unfold valueForm? at form
  split at form
  · rename_i let_
    have mem := List.mem_of_find?_eq_some form
    have name := List.find?_some form
    simp only [Bool.or_eq_true, beq_iff_eq] at name
    cases s with
    | leaf => cases mem
    | node prod kids =>
      have let_ : prod = "let_stmt" := eq_of_beq let_
      subst let_
      exact ⟨passed_listed all (by decide +kernel) mem (by rcases name with h | h <;> simp [isNested, h]), name⟩
  · cases form

/-- What a match dispatches on is listed, and so is the read of its tag. -/
theorem match_listed {v e : Tree} (kind : v.prod = "match_stmt" ∨ v.prod = "value_match")
    (all : ListsAll x p entry L v) (is : v.kids.find? (·.prod == "expr") = some e) :
    ListsAll x p entry L e ∧ ∀ o q, e.kids = [.node "atom" [.node "borrow_expr" [o, q]]] →
      AnyWrite L ∨ ∀ u ∈ x.placeAccess p entry .read q, u ∈ L := by
  cases v with
  | leaf => cases is
  | node prod kids =>
    have name : e.prod = "expr" := eq_of_beq (List.find?_some (p := fun k : Tree => k.prod == "expr") is)
    have same : isNested prod e = false := by
      rcases kind with h | h <;> cases (h : prod = _) <;> simp [isNested, name]
    have whole : evaluatedChildren x p prod kids = kids := by
      rcases kind with h | h <;> cases (h : prod = _)
      · simp [evaluatedChildren, show passesThrough "match_stmt" = false from by decide +kernel, visitsHead]
      · simp [evaluatedChildren, show passesThrough "value_match" = false from by decide +kernel, visitsHead]
    refine ⟨child_listed all (by rw [whole]; exact List.mem_of_find?_eq_some is) same, fun o q form => ?_⟩
    rcases all with any | ⟨m, sub⟩
    · exact .inl any
    cases m with
    | zero => exact .inl (.of_zero sub)
    | succ m =>
      refine .inr fun u mem => sub u ?_
      have tag : u ∈ x.dispatchTag p entry kids := by
        unfold MemberCtx.dispatchTag
        rw [show kids.find? (·.prod == "expr") = some e from is]
        simp only [Option.map_some, form]
        exact mem
      rcases kind with h | h <;> cases (h : prod = _) <;> unfold MemberCtx.treeAccesses
      · simp only [show isProofNode "match_stmt" = false from rfl, String.reduceBEq, Bool.or_true, Bool.or_false,
          Bool.false_eq_true, ite_false, ite_true]
        exact List.mem_append_left _ (List.mem_append_right _ tag)
      · simp only [show isProofNode "value_match" = false from rfl, String.reduceBEq, Bool.or_false,
          Bool.false_eq_true, ite_false, ite_true]
        exact List.mem_append_left _ (List.mem_append_right _ tag)

theorem dispatched_listed {e : Tree} (all : ListsAll x p entry L s) (at_ : Dispatched s e) :
    ListsAll x p entry L e ∧ ∀ o q, e.kids = [.node "atom" [.node "borrow_expr" [o, q]]] →
      AnyWrite L ∨ ∀ u ∈ x.placeAccess p entry .read q, u ∈ L := by
  cases at_ with
  | stmt kind is => exact match_listed (.inl kind) all is
  | @value v form is other =>
    obtain ⟨inner, name⟩ := value_listed all form
    refine match_listed (.inr (name.resolve_left fun no => other ?_)) inner is
    rw [no]
    rfl

theorem set_kind (ks : List Tree) : ownKinds .function (.node "set_stmt" ks) = some [.write] := by
  have yes : constructTable.any (·.form == "set_stmt") = true := by decide +kernel
  have form : formOf (.node "set_stmt" ks) = some ("set_stmt", "") := by simp [formOf, yes]
  have updates : constructTable.all (fun r => !(r.form == "set_stmt" && r.alt == "") ||
      match r.selects with | .inPlaceUpdate _ => true | _ => false) = true := by decide +kernel
  have all : rowsOf .function (.node "set_stmt" ks) = constructTable.filter fun r => r.form == "set_stmt" &&
      r.alt == "" && match r.selects with | .inPlaceUpdate c => isInPlaceUpdate ks == c | _ => false := by
    unfold rowsOf
    rw [form]
    refine List.filter_congr fun r mem => ?_
    have one := List.all_eq_true.mp updates r mem
    cases is : (r.form == "set_stmt" && r.alt == "") with
    | false => rfl
    | true =>
      rw [is] at one
      cases sel : r.selects with
      | inPlaceUpdate c => rfl
      | _ =>
        rw [sel] at one
        cases one
  have rows : ∀ b : Bool, (constructTable.filter fun r => r.form == "set_stmt" && r.alt == "" &&
      match r.selects with | .inPlaceUpdate c => b == c | _ => false).map
      (fun r => (r.footprint, r.own.filterMap TableAccess.footprint)) = [(.fromAccesses, [.write])] := by
    decide +kernel
  have rows := rows (isInPlaceUpdate ks)
  unfold ownKinds
  rw [all]
  generalize (constructTable.filter fun r => r.form == "set_stmt" && r.alt == "" &&
    match r.selects with | .inPlaceUpdate c => isInPlaceUpdate ks == c | _ => false) = found at rows
  cases found with
  | nil => cases rows
  | cons r rest =>
    cases rest with
    | cons => simp at rows
    | nil =>
      have one := (List.cons.inj rows).1
      have foot : r.footprint = .fromAccesses := congrArg (·.1) one
      have own : r.own.filterMap TableAccess.footprint = [.write] := congrArg (·.2) one
      simp only [foot, own]

/-- The target of an assignment is listed as written, before its statement's
first call or after it. -/
theorem target_listed {o t : Tree} {rest : List Tree} (place : PlaceShape t)
    (all : ListsAll x p entry L (.node "set_stmt" (o :: t :: rest))) :
    ∃ before, AnyWrite L ∨ PlaceListed x p before .write L t := by
  refine ⟨entry && !callsOut x.prm x.src (.node "set_stmt" (o :: t :: rest)), ?_⟩
  rcases all with any | ⟨m, sub⟩
  · exact .inl any
  cases m with
  | zero => exact .inl (.of_zero sub)
  | succ m =>
    right
    unfold MemberCtx.treeAccesses at sub
    simp only [show isProofNode "set_stmt" = false from rfl, String.reduceBEq, Bool.false_eq_true, ite_false, ite_true,
      set_kind, kindsAt, List.flatMap_cons, List.flatMap_nil, List.append_nil, footUse] at sub
    refine .of (m := m) rfl (fun u mem => sub u (List.mem_append_left _ (List.mem_append_left _ mem)))
      (fun u mem => sub u (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ mem))))
      fun u mem => sub u (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ ?_)))
    obtain ⟨k, at_, mem⟩ := List.mem_flatMap.mp mem
    refine List.mem_flatMap.mpr ⟨k, at_, ?_⟩
    cases place with
    | base y ss steps =>
      have same : isNested "set_stmt" k = false ∧ isNested "atom" k = false := by
        rcases List.mem_cons.mp at_ with rfl | at_
        · exact ⟨by simp [isNested, Tree.prod], by simp [isNested, Tree.prod]⟩
        · exact ⟨(step_suffix (steps k at_) _).2, (step_suffix (steps k at_) _).2⟩
      rw [same.2] at mem
      rw [same.1]
      exact mem

theorem atomic_any {kids : List Tree} (all : ListsAll x p entry L (.node "atomic_stmt" kids)) : AnyRead L := by
  have some_ : AnyWrite L → AnyRead L := fun ⟨u, mem, no, out, _⟩ => ⟨u, mem, no, out⟩
  rcases all with any | ⟨m, sub⟩
  · exact some_ any
  cases m with
  | zero => exact some_ (.of_zero sub)
  | succ m =>
    have yes : constructTable.any (·.form == "atomic_stmt") = true := by decide +kernel
    have form : formOf (.node "atomic_stmt" kids) = some ("atomic_stmt", "") := by simp [formOf, yes]
    have kind : ownKinds .function (.node "atomic_stmt" kids) = some [.read] := kind_row form (by decide +kernel)
    refine ⟨{ use := .read, place := none }, sub _ ?_, rfl, rfl⟩
    unfold MemberCtx.treeAccesses
    simp only [show isProofNode "atomic_stmt" = false from rfl, String.reduceBEq, Bool.or_false, Bool.false_eq_true,
      ite_false, form, kind, kindsAt, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact List.mem_append_left _ (List.mem_singleton_self _)

/-- What a place evaluates is listed of it where it stands by itself. -/
theorem bare_listed {ts : List Tree} (place : PlaceShape (.node "place" ts)) (all : ListsAll x p entry L (.node "place" ts)) :
    AnyWrite L ∨ ∃ m, ∀ u ∈ visits x p m entry ts, u ∈ L := by
  rcases all with any | ⟨m, sub⟩
  · exact .inl any
  cases m with
  | zero => exact .inl (.of_zero sub)
  | succ m =>
    refine .inr ⟨m, fun u mem => ?_⟩
    obtain ⟨k, at_, mem⟩ := List.mem_flatMap.mp mem
    have same : isNested "place" k = false ∧ isNested "atom" k = false := by
      cases place with
      | base y ss steps =>
        rcases List.mem_cons.mp at_ with rfl | at_
        · exact ⟨by simp [isNested, Tree.prod], by simp [isNested, Tree.prod]⟩
        · exact ⟨(step_suffix (steps k at_) _).2, (step_suffix (steps k at_) _).2⟩
    rw [same.2] at mem
    exact sub u ((Evaluated.child (show k ∈ evaluatedChildren x p "place" ts by
      unfold evaluatedChildren
      rw [show passesThrough "place" = true from by decide +kernel]
      exact at_) same.1 .here).mem (n := m) mem)

/-- A binding statement lists the write of what it declares. -/
theorem let_declares {size : Nat} (kind : s.prod = "let_stmt") (ready : FormedRows.BindingReady size s)
    (all : ListsAll x p entry L s) : Declares x p L := by
  cases s with
  | leaf => simp [Tree.prod] at kind
  | node prod kids =>
    cases (kind : prod = "let_stmt")
    have inner : ∀ {q : String} {k : Tree}, kids.find? (·.prod == q) = some k → k.prod = q ∧
        (q = "ordinary_let_rhs" ∨ q = "propagate_let_rhs" → ListsAll x p entry L k) := by
      intro q k is
      have name : k.prod = q := eq_of_beq (List.find?_some (p := fun k : Tree => k.prod == q) is)
      exact ⟨name, fun which => passed_listed all (by decide +kernel) (List.mem_of_find?_eq_some is) (by
        rcases which with h | h <;> simp [isNested, name, h])⟩
    cases ready with
    | @ordinary rhs _ _ is =>
      obtain ⟨name, list⟩ := inner is
      cases rhs with
      | leaf => simp [Tree.prod] at name
      | node q ks =>
        cases (name : q = "ordinary_let_rhs")
        exact ordinary_declares (list (.inl rfl))
    | @propagate rhs _ _ _ is =>
      obtain ⟨name, list⟩ := inner is
      cases rhs with
      | leaf => simp [Tree.prod] at name
      | node q ks =>
        cases (name : q = "propagate_let_rhs")
        have yes : constructTable.any (·.form == "propagate_let_rhs") = true := by decide +kernel
        exact .inl (unplaced_any (form := ("propagate_let_rhs", "")) (list (.inr rfl)) (by decide +kernel)
          (by simp [formOf, yes]) (propagate_kind ks) (List.mem_singleton_self _))
    | value _ form =>
      obtain ⟨list, name⟩ := value_listed all form
      exact value_declares name list
    | tuple formed | destruct formed => exact .inl (formed_any all formed)

/-! ## A statement -/

/-- What the grammar and the reading of types owe of a statement whose
footprint is listed. -/
structure StatementFormed (x : MemberCtx) (p : SPos) (fuel : Nat) (s : Tree) : Prop where
  at_ : stmtAt x.f.body p = some s
  kind : s.prod ∈ rowKinds
  /-- Each expression has one of the forms, and its places are as the row takes
  them. -/
  expr : ∀ e, RowExpr s e → (∃ size, Expression size e) ∧ ∀ entry, PlainIn x p entry e
  dispatched : ∀ e, Dispatched s e → (∃ size, Expression size e) ∧ ∀ entry, PlainIn x p entry e
  /-- No exchange is marked. -/
  marks : ∀ e ck, RowExpr s e → e.kids = [.node "call" ck] →
    resolveCall x.prm x.src (.node "call" ck) = .exchange → hasLeaf ck "musttail" = false ∧ hasLeaf ck "spawn" = false
  alone : ∀ c rest, s.prod = "expr_stmt" → s.kids = c :: rest → isNested "expr_stmt" c ≠ true
  named : s.prod = "let_stmt" → formOf s = none → ∃ o t rest, s.kids = o :: .leaf t :: rest
  binding : s.prod = "let_stmt" → ∃ size, FormedRows.BindingReady size s
  target : s.prod = "set_stmt" → ∃ o t rest, s.kids = o :: t :: rest ∧ s.kids.find? (·.prod == "place") = some t ∧
    PlaceShape t ∧ (∀ entry, Plain x.toFnReads p entry t) ∧ ∀ e, s.kids.find? (·.prod == "expr") = some e → e ∈ rest
  bounds : s.prod = "for_stmt" → ∀ b, s.kids.find? (·.prod == "for_binding") = some b →
    ∀ a ∈ b.kids.filter (·.prod == "atom"), AtomShape a ∧ ∀ entry q, PlaceOf a q → PlaceShape q → Plain x.toFnReads p entry q
  handles : s.prod = "atomic_stmt" → ∀ t ∈ atomicTargets s, PlaceShape t.2 ∧ ∃ n, Evaluated x p t.2 n s

/-- What the row of a statement owes besides its own tree. -/
structure StatementGiven (Q : Type) (I : Store → Prop) (N : Place → Place) (O : Place → Prop) (V : Held → Held)
    (x : MemberCtx) (p : SPos) (act : ActId) (now : String → Option TargetPlace) (L : List (FootAccess SitePlace))
    (fuel : Nat) (caller : String) (s : Tree) : Prop where
  given : ∀ entry, Given I N x p act entry now
  kept : ∀ y, Kept s p y → O (Place.binding act y)
  inner : ∀ r, x.inner.contains r = true → O (Place.binding act r)
  /-- What a delivery writes is the member's own or listed. -/
  delivered : s.prod = "give_stmt" → ∀ q y, enclosingInit x.f.body p = some (q, y) →
    O (Place.binding act (binderName y q)) ∨ AnyWrite L ∨
      { x.access q .write (whole x.toFnReads (binderName y q)) with defines := true } ∈ L
  /-- An argument that passes a cell on is not listed. -/
  passed : ∀ e ck, RowExpr s e → e.kids = [.node "call" ck] → ∀ a ∈ (callArgs ck).map (·.2), x.passes p a = true →
    AtomTells Q I N V (ToldBy I N O x p act now L) x.prm x.src act (scopeAt x.f p) fuel a
  /-- An in-place update spells its target twice. -/
  respelled : ∀ u t, updateOf x.prm x.src s = some u → s.kids.find? (·.prod == "place") = some t →
    ∀ k : KeyedPlace → Row Q, withPlace x.prm x.src act (scopeAt x.f p) fuel u.place k =
      withPlace x.prm x.src act (scopeAt x.f p) fuel t k
  respelledOut : ∀ u t, targetUpdateOf? x.prm x.src caller s = some u → s.kids.find? (·.prod == "place") = some t →
    ∀ k : KeyedPlace → Row Q, withPlace x.prm x.src act (scopeAt x.f p) fuel u.place k =
      withPlace x.prm x.src act (scopeAt x.f p) fuel t k

theorem updated_target {kids : List Tree} (is : isInPlaceUpdate kids = true) :
    ∃ t, kids.find? (·.prod == "place") = some t := by
  unfold isInPlaceUpdate at is
  split at is
  · exact ⟨_, by assumption⟩
  · cases is

theorem update_written {prm : RowParams} {src : Source} {u : UpdateCall} (is : updateOf prm src s = some u) :
    isInPlaceUpdate s.kids = true := by
  unfold updateOf at is
  split at is
  · split at is
    · assumption
    · cases is
  · cases is

theorem external_written {prm : RowParams} {src : Source} {caller : String} {u : TargetUpdate}
    (is : targetUpdateOf? prm src caller s = some u) : isInPlaceUpdate s.kids = true := by
  unfold targetUpdateOf? at is
  split at is
  · split at is
    · assumption
    · cases is
  · cases is

end Statement

section Whole

variable {Q : Type} {I : Store → Prop} {N : Place → Place} {O : Place → Prop} {V : Held → Held} {x : MemberCtx}
  {p : SPos} {act : ActId} {now : String → Option TargetPlace} {L : List (FootAccess SitePlace)} {entry : Bool}
  {fuel : Nat} {caller : String} {s : Tree}

/-- A binding that the row accesses for itself is the member's own, or its write
is listed. -/
theorem touched_told (formed : StatementFormed x p fuel s) (more : StatementGiven Q I N O V x p act now L fuel caller s)
    (all : ListsAll x p entry L s) {y : String} (at_ : Touched x.f.body s p y) (b : Bool) (u : Store) :
    ToldBy I N O x p act now L ⟨b, Place.binding act y, u⟩ := by
  have declared : ∀ {z : String}, s.prod = "let_stmt" → z ∈ bindsAfter s →
      ToldBy I N O x p act now L ⟨b, Place.binding act (binderName z p), u⟩ := by
    intro z let_ mem
    obtain ⟨_, ready⟩ := formed.binding let_
    refine (let_declares let_ ready all).told ?_ (more.inner _) rfl
    unfold declaredBy
    rw [formed.at_]
    exact List.mem_map_of_mem mem
  have any : s.prod = "let_stmt" → (∃ z, formOf s = some z) → AnyWrite L := by
    rintro let_ ⟨z, form⟩
    cases s with
    | leaf => cases form
    | node prod kids =>
      cases (let_ : prod = "let_stmt")
      exact formed_any all form
  cases at_ with
  | kept is => exact .own (more.kept _ is)
  | after mem =>
    refine declared ?_ mem
    have same : s.stmt = s := by
      have kind := formed.kind
      unfold Tree.stmt
      split
      · simp [rowKinds, Tree.prod] at kind
      · rfl
    by_cases let_ : s.prod = "let_stmt"
    · exact let_
    · simp [bindsAfter, same, let_] at mem
  | binder let_ =>
    obtain ⟨_, ready⟩ := formed.binding let_
    cases form : formOf s with
    | some z => exact (any let_ ⟨z, form⟩).told _
    | none =>
      have same : s.stmt = s := by
        unfold Tree.stmt
        split
        · simp [Tree.prod] at let_
        · rfl
      obtain ⟨o, t, rest, kids⟩ := formed.named let_ form
      rw [kids]
      refine declared let_ (z := t.text) ?_
      unfold bindsAfter
      rw [same]
      simp [let_, form, kids]
  | field let_ form => exact (any let_ form).told _
  | given give is =>
    rcases more.delivered give _ _ is with own | any | listed
    · exact .own own
    · exact any.told _
    · exact .declared _ _ listed rfl

/-- **The row of a statement is told by the statement's footprint.** -/
theorem stmt_tells (formed : StatementFormed x p fuel s) (more : StatementGiven Q I N O V x p act now L fuel caller s)
    (all : ListsAll x p entry L s) :
    StmtTells Q I N V (ToldBy I N O x p act now L) x.prm x.src act x.f.body caller p (scopeAt x.f p) fuel s := by
  have exprs : ∀ e, RowExpr s e →
      ExprTells Q I N V (ToldBy I N O x p act now L) x.prm x.src act (scopeAt x.f p) fuel e := by
    intro e at_
    have right : s.prod = "set_stmt" → ∀ e, s.kids.find? (·.prod == "expr") = some e → e ∈ s.kids.drop 2 := by
      intro set e is
      obtain ⟨_, _, _, kids, _, _, _, inside⟩ := formed.target set
      rw [kids]
      exact inside e is
    obtain ⟨before, list⟩ := row_expr_listed formed.kind all right formed.alone at_
    obtain ⟨⟨_, shape⟩, plain⟩ := formed.expr e at_
    exact expr_tells shape (more.given before) (plain before) list (fun ck => formed.marks e ck at_)
      fun ck => more.passed e ck at_
  have target : s.prod = "set_stmt" → ∀ q, s.kids.find? (·.prod == "place") = some q →
      PlaceTells Q I N V (ToldBy I N O x p act now L) x.prm x.src act (scopeAt x.f p) fuel true q := by
    intro set q is
    obtain ⟨o, t, rest, kids, found, place, plain, _⟩ := formed.target set
    cases found.symm.trans is
    cases s with
    | leaf => simp [Tree.prod] at set
    | node prod ks =>
      cases (set : prod = "set_stmt")
      cases (kids : ks = _)
      obtain ⟨before, list⟩ := target_listed place all
      exact place_tells place (more.given before) (plain before) list fun _ => rfl
  refine
    { keep := (more.given entry).keep
      own := fun y at_ b u => touched_told formed more all at_ b u
      exprs := exprs
      through := fun e q at_ found => ?_
      target := target
      update := fun set u is => ?_
      external := fun set u is => ?_
      parts := fun let_ form q is => ?_
      bounds := fun for_ b found a mem => ?_
      handles := fun atomic t mem => ?_ }
  · obtain ⟨list, tag⟩ := dispatched_listed all at_
    obtain ⟨⟨_, shape⟩, plain⟩ := formed.dispatched e at_
    exact through_tells shape found (more.given entry) (plain entry) list tag
  · obtain ⟨t, found⟩ := updated_target (update_written is)
    intro k s' next
    rw [more.respelled u t is found]
    exact target set t found k s' next
  · obtain ⟨t, found⟩ := updated_target (external_written is)
    intro k s' next
    rw [more.respelledOut u t is found]
    exact target set t found k s' next
  · cases s with
    | leaf => cases is
    | node prod kids =>
      cases (let_ : prod = "let_stmt")
      obtain ⟨z, form⟩ := form
      exact fun _ _ _ => .every (formed_any all form).told
  · obtain ⟨shape, plain⟩ := formed.bounds for_ b found a mem
    obtain ⟨inside, name⟩ := List.mem_filter.mp mem
    have head := List.mem_of_find?_eq_some found
    have kind : b.prod = "for_binding" := eq_of_beq (List.find?_some (p := fun k : Tree => k.prod == "for_binding") found)
    cases s with
    | leaf => cases head
    | node prod kids =>
      cases (for_ : prod = "for_stmt")
      have list : ListsAll x p entry L b := child_listed all
        (by simpa [evaluatedChildren, show passesThrough "for_stmt" = false from by decide +kernel, visitsHead] using
          (show b ∈ kids from head))
        (by simp [isNested, kind])
      cases b with
      | leaf => cases inside
      | node q ks =>
        cases (kind : q = "for_binding")
        rcases passed_listed list (by decide +kernel) inside (not_nested shape _) with any | ⟨m, sub⟩
        · exact fun _ _ _ => .every any.told
        · exact fun _ _ next => atom_told shape (more.given entry) (plain entry) sub next
  · obtain ⟨place, n, path⟩ := formed.handles atomic t mem
    have list := all.part path
    cases s with
    | leaf => simp [Tree.prod] at atomic
    | node prod kids =>
      cases (atomic : prod = "atomic_stmt")
      have open_ := atomic_any all
      generalize t.2 = q at place list
      intro k s' next
      have read : ∀ kp u, Follows I N V (ToldBy I N O x p act now L) (k kp) u Ended := fun kp u =>
        next kp u fun b _ ok => by
          cases b with
          | false => exact open_.told _ _
          | true => cases ok rfl
      obtain ⟨y, ss, steps⟩ := place
      rcases bare_listed (.base y ss steps) list with any | ⟨m, below⟩
      · exact .every any.told
      · exact (all_reads open_.told (more.given entry).keep fuel).place (consumes_told (.base y ss steps) below) read

end Whole

#print axioms place_tells
#print axioms through_tells
#print axioms stmt_tells

end Kernel.RowRuns
