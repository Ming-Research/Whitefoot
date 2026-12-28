import Whitefoot.DescribeProof.PointEdges
import Whitefoot.DescribeProof.RootTypes.Trees

/-!
# The edge of a row's call (part L8, #1992)

A row of an accepted source that begins an activation evaluates one expression
of its statement (`sourceRow_fired`). The call that expression is stands in the
statement, so acceptance lists an owed call for it (`missingCalls`), which is
an edge's of the statement's point (`CallEdges.owed_edge`). An edge says so of
the one expression the row evaluates (`rowCall_same`), so the edge and the row
have one point and one callee, a function of the source, and the symbolic code
gives what the callee is given there (`row_begins`): at a continuation for a
call, and among its starts for a start. No edge makes the marked call of a
self-tail transfer, so acceptance leaves no row that ends in one
(`no_transfer`).
-/

namespace Kernel.DescribeProof.EntryCalls

open CallEdges SourceStarts
open RootTypes (Each letParts let_parts among among_prods few_kids one_among node_of found_prod stmt_derived)

/-! ## The expression a row evaluates -/

theorem _root_.Kernel.DescribeProof.RowStart.call {s e : Tree} (h : RowStart s e) : RowCall s e := by
  cases h with
  | bound kind form right expr => exact .bound kind form right expr
  | alone kind kids => exact .alone kind kids

/-- The expression a right side of a `let` statement gives the row. -/
def sideExpr (k : Tree) : Option Tree :=
  if k.prod = "call" then some (.node "expr" [k]) else k.kids.find? (·.prod == "expr")

/-- The expression the row of another statement evaluates. -/
def otherExpr (s : Tree) : Option Tree :=
  if s.prod = "expr_stmt" then s.kids.head?.map fun c => .node "expr" [c]
  else if s.prod = "return_stmt" then (s.kids.filter (·.prod == "expr")).head?
  else s.kids.find? (·.prod == "expr")

theorem value_side {s v : Tree} (form : valueForm? s = some v) :
    v ∈ s.kids ∧ (v.prod = "value_if" ∨ v.prod = "value_match") := by
  unfold valueForm? at form
  split at form
  · have is := List.find?_some (p := fun k : Tree => k.prod == "value_if" || k.prod == "value_match") form
    exact ⟨List.mem_of_find?_eq_some form, (Bool.or_eq_true_iff.1 is).imp eq_of_beq eq_of_beq⟩
  · cases form

theorem let_evaluates {s e : Tree} (kind : s.prod = "let_stmt") (h : RowCall s e) :
    ∃ k ∈ s.kids, letParts.contains k.prod = true ∧ sideExpr k = some e := by
  cases h with
  | @tuple c _ _ call =>
    have is := found_prod call
    exact ⟨c, List.mem_of_find?_eq_some call, by rw [is]; decide, by simp [sideExpr, is]⟩
  | @value v e _ form expr =>
    obtain ⟨mem, is⟩ := value_side form
    refine ⟨v, mem, ?_, ?_⟩
    · rcases is with is | is <;>
        · rw [is]
          decide
    · rcases is with is | is <;> simp [sideExpr, is, expr]
  | @bound rhs e _ _ right expr =>
    have is := found_prod right
    exact ⟨rhs, List.mem_of_find?_eq_some right, by rw [is]; decide, by simp [sideExpr, is, expr]⟩
  | @passed rhs e _ _ right expr =>
    have is := found_prod right
    exact ⟨rhs, List.mem_of_find?_eq_some right, by rw [is]; decide, by simp [sideExpr, is, expr]⟩
  | tested other => rcases other with other | other | other | other <;> simp [kind] at other
  | assigned other => simp [kind] at other
  | given other => simp [kind] at other
  | alone other => simp [kind] at other
  | returned other => simp [kind] at other

theorem other_evaluates {s e : Tree} (kind : s.prod ≠ "let_stmt") (h : RowCall s e) : otherExpr s = some e := by
  cases h with
  | tuple is => exact absurd is kind
  | value is => exact absurd is kind
  | bound is => exact absurd is kind
  | passed is => exact absurd is kind
  | tested is expr => rcases is with is | is | is | is <;> simp [otherExpr, is, expr]
  | assigned is expr => simp [otherExpr, is, expr]
  | given is expr => simp [otherExpr, is, expr]
  | alone is kids => simp [otherExpr, is, kids]
  | returned is exprs => simp [otherExpr, is, exprs]

/-- A statement's row evaluates one expression that can be a call. -/
theorem rowCall_same {s x y : Tree} (one : s.prod = "let_stmt" → (among letParts s.kids).length ≤ 1)
    (hx : RowCall s x) (hy : RowCall s y) : x = y := by
  by_cases kind : s.prod = "let_stmt"
  · obtain ⟨k, mem, side, is⟩ := let_evaluates kind hx
    obtain ⟨k', mem', side', is'⟩ := let_evaluates kind hy
    obtain rfl := one_among (one kind) mem mem' side side'
    exact Option.some.inj (is.symm.trans is')
  · exact Option.some.inj ((other_evaluates kind hx).symm.trans (other_evaluates kind hy))

/-- The call a row's expression is, is one the row's statement holds of its
own. -/
theorem rowCall_own {scope : List (String × String)} {s0 s e : Tree} {ck : List Tree}
    (carries : SourceStarts.Carries scope s0 s) (at_ : RowCall s e) (kids : e.kids = [.node "call" ck]) :
    ∃ ck0, Tree.node "call" ck0 ∈ s0.own ∧ SameCall ck ck0 := by
  have same := carries.prod.symm
  cases at_ with
  | tuple kind _ call =>
    obtain rfl := List.singleton_inj.1 kids
    exact tuple_call (same.trans kind) carries (List.mem_of_find?_eq_some call)
  | value kind form expr =>
    obtain ⟨mem, is⟩ := value_side form
    exact let_call (same.trans kind) carries mem (by rcases is with is | is <;> simp [is, letRights])
      (List.mem_of_find?_eq_some expr) (found_prod expr) kids
  | bound kind _ right expr =>
    exact let_call (same.trans kind) carries (List.mem_of_find?_eq_some right)
      (by simp [found_prod right, letRights]) (List.mem_of_find?_eq_some expr) (found_prod expr) kids
  | passed kind _ right expr =>
    exact let_call (same.trans kind) carries (List.mem_of_find?_eq_some right)
      (by simp [found_prod right, letRights]) (List.mem_of_find?_eq_some expr) (found_prod expr) kids
  | tested kind expr =>
    exact first_call (by rcases kind with is | is | is | is <;> simp [same.trans is, firstKinds]) carries expr kids
  | assigned kind expr => exact first_call (by simp [same.trans kind, firstKinds]) carries expr kids
  | given kind expr => exact first_call (by simp [same.trans kind, firstKinds]) carries expr kids
  | alone kind rest => exact alone_call (same.trans kind) carries rest kids
  | returned kind exprs => exact return_call (same.trans kind) carries exprs kids

/-! ## A result list's stage -/

theorem stage_facts {prm : RowParams} {src : Source} {caller : String} {s : Tree} {ph i : Nat} {es : List Tree}
    {second : Bool} (h : listStage? prm src caller s ph = some (es, i, second)) :
    s.prod = "return_stmt" ∧ es = s.kids.filter (·.prod == "expr") ∧ 2 ≤ es.length ∧
      listStage? prm src caller s 0 ≠ none := by
  unfold listStage? at h ⊢
  split at h
  · rename_i kind
    dsimp only at h
    split at h
    · rename_i many
      have both := Bool.and_eq_true_iff.1 many
      have given : es = s.kids.filter (·.prod == "expr") := by
        split at h
        · cases h
          rfl
        · split at h
          · cases h
            rfl
          · cases h
      refine ⟨eq_of_beq kind, given, by rw [given]; exact of_decide_eq_true both.1, ?_⟩
      rw [ite_eq_left kind]
      dsimp only
      rw [ite_eq_left many, ite_eq_left rfl]
      exact Option.some_ne_none _
    · cases h
  · cases h

/-- The call an expression of a result list is, is one the return holds of its
own. -/
theorem listed_own {scope : List (String × String)} {s e : Tree} {i : Nat} {second : Bool} {ck : List Tree}
    (h : listedExpr scope (s.kids.filter (·.prod == "expr")) i second = some e)
    (kids : e.kids = [.node "call" ck]) : ∃ ck0, Tree.node "call" ck0 ∈ s.own ∧ SameCall ck ck0 := by
  unfold listedExpr at h
  obtain ⟨e0, there, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨mem, kind⟩ := List.mem_filter.1 (List.mem_of_getElem? there)
  have kind : e0.prod = "expr" := by simpa using kind
  split at h
  · cases h
    exact ⟨ck, expr_own mem kind kids, rfl, rfl⟩
  · rename_i m moved
    split at h
    · have rows : rowExprs (.node "return_stmt" [e0]) = [e0] := by
        rw [return_rows rfl]
        show [e0].filter (·.prod == "expr") = [e0]
        simp [kind]
      obtain ⟨ops, stmt, from'⟩ := moved_shape moved rows
      have whole : (withOperands e0 ops).prod = "expr" := kind
      have again : rowExprs m.stmt = [withOperands e0 ops] := by
        rw [stmt, return_rows rfl, return_refill rfl]
        show (refill (·.prod == "expr") [e0] [withOperands e0 ops]).filter (·.prod == "expr") = [withOperands e0 ops]
        simp [refill, kind, whole]
      rw [again] at h
      have is : withOperands e0 ops = e := Option.some.inj h
      rw [← is] at kids
      obtain ⟨ck0, inner, alike⟩ := operands_call from' kids
      exact ⟨ck0, expr_own mem kind inner, alike⟩
    · cases h

/-! ## The row at a point -/

section Row

variable {prm : RowParams} {src : Source} {f : SourceFn} {p : SourcePt} {s0 : Tree}

/-- Where the row at the point `p` of the statement `s0` evaluates `e`: the
statement's first row, or a stage of its result list. -/
def Placed (prm : RowParams) (src : Source) (f : SourceFn) (p : SourcePt) (s0 e : Tree) : Prop :=
  (∃ s, Rowed f p s0 s ∧ RowCall s e) ∨
    ∃ es i second, listStage? prm src f.name s0.stmt p.phase = some (es, i, second) ∧
      listedExpr (scopeAt f p.pos) es i second = some e

/-- What a control that begins an activation, calls the host, transfers or joins a started
call says of the row at `p`. -/
def Fired (prm : RowParams) (src : Source) (f : SourceFn) (p : SourcePt) (s0 : Tree) : Control SourcePt → Prop
  | .call entry _ _ _ => ∃ e, Enters prm src false e entry ∧ Placed prm src f p s0 e
  | .start entry _ _ _ _ => ∃ e, Enters prm src true e entry ∧ Placed prm src f p s0 e
  | .host .. => ∃ e, (∀ entry, Enters prm src false e entry) ∧ Placed prm src f p s0 e
  | .tail .. => ∃ s e, Rowed f p s0 s ∧ s.prod = "return_stmt" ∧ RowCall s e ∧ Transfers prm src e
  | .joinOne .. => p.phase = 5
  | _ => True

theorem fired_called {s : Tree} {ph : Nat} (rowed : Rowed f p s0 s) (same : ph = 5 → p.phase = 5)
    (c : Control SourcePt) (h : Called prm src ph s c) : Fired prm src f p s0 c := by
  cases c with
  | call entry args dests resume =>
    obtain ⟨e, at_, enters⟩ := h
    exact ⟨e, enters, .inl ⟨s, rowed, at_⟩⟩
  | start entry args dest next walk =>
    obtain ⟨e, at_, enters⟩ := h
    exact ⟨e, enters, .inl ⟨s, rowed, at_.call⟩⟩
  | host fn args waits dest writes next =>
    obtain ⟨e, at_, enters⟩ := h
    exact ⟨e, enters, .inl ⟨s, rowed, at_⟩⟩
  | tail entry args rel =>
    obtain ⟨kind, e, at_, transfers⟩ := h
    exact ⟨s, e, rowed, kind, at_, transfers⟩
  | joinOne dest next => exact same h
  | _ => exact True.intro

theorem fired_quiet {ph : Nat} (same : ph = 5 → p.phase = 5) (c : Control SourcePt) (h : BeginsNone ph c) :
    Fired prm src f p s0 c := by
  cases c with
  | call entry args dests resume => exact h.elim
  | start entry args dest next walk => exact h.elim
  | host fn args waits dest writes next => exact h.elim
  | tail entry args rel => exact h.elim
  | joinOne dest next => exact same h
  | _ => exact True.intro

/-- The row a part move is carried out by is at a join's phase only where its
point is. -/
theorem moved_five {ph : Nat} (h : (if ph = afterPartMove then 0 else ph) = 5) : ph = 5 := by
  split at h
  · cases h
  · exact h

theorem later_eleven {k : String} : laterAt k afterPartMove ≠ true := by
  simp [laterAt, afterPartMove]

/-- The row at a point with an edge begins an activation only by an expression
it evaluates. -/
theorem sourceRow_fired {act : ActId} (caller : p.caller = none) (fn_ : src.fn? p.fn = some f) (named : p.fn = f.name)
    (stands : stmtAt f.body p.pos = some s0)
    (phase : listStage? prm src f.name s0.stmt p.phase = none → p.phase = 0 ∨ laterAt s0.stmt.prod p.phase = true ∨
      p.phase = afterPartMove ∧ (partMove? (scopeAt f p.pos) s0.stmt).isSome = true) :
    RowFinishes (Fired prm src f p s0) (sourceRowOf prm src posInfo p act) := by
  obtain ⟨pi, info, st, sc⟩ : ∃ pi, posInfo f p.pos = some pi ∧ pi.stmt = s0.stmt ∧ pi.scope = scopeAt f p.pos := by
    unfold posInfo
    rw [stands]
    exact ⟨_, rfl, rfl, rfl⟩
  unfold sourceRowOf sourceRowWith
  simp only [caller, fn_, info]
  cases stage : listStage? prm src p.fn pi.stmt p.phase with
  | some x =>
    obtain ⟨es, i, second⟩ := x
    dsimp only
    refine listRow_called.mono fun c h => ?_
    cases c with
    | call entry args dests resume =>
      obtain ⟨e, listed, enters⟩ := h
      rw [sc] at listed
      rw [st, named] at stage
      exact ⟨e, enters, .inr ⟨es, i, second, stage, listed⟩⟩
    | start entry args dest next walk => exact h.elim
    | host fn args waits dest writes next =>
      obtain ⟨e, listed, enters⟩ := h
      rw [sc] at listed
      rw [st, named] at stage
      exact ⟨e, enters, .inr ⟨es, i, second, stage, listed⟩⟩
    | joinOne dest next => exact h.elim
    | tail entry args rel => exact h.elim
    | _ => exact True.intro
  | none =>
    dsimp only
    rw [st, named] at stage
    have phase := phase stage
    cases moved : partMove? pi.scope pi.stmt with
    | none =>
      dsimp only
      have moved' := moved
      rw [sc, st] at moved'
      rcases phase with zero | later | ⟨_, moves⟩
      · exact stmtRow_called.mono (fired_called (.inl ⟨zero, moved', st⟩) id)
      · exact (stmtRow_quiet (by rw [st]; exact later)).mono (fired_quiet id)
      · rw [moved'] at moves
        cases moves
    | some m =>
      dsimp only
      have moved' := moved
      rw [sc, st] at moved'
      refine RowFinishes.of_ite (fun _ => (holdRow_quiet (ph := 0)).mono
        (fired_quiet fun no => by cases no)) fun notZero => ?_
      rcases phase with zero | later | ⟨eleven, _⟩
      · exact absurd zero notZero
      · have other : p.phase ≠ afterPartMove := fun h => later_eleven (h ▸ later)
        refine (stmtRow_quiet ?_).mono (fired_quiet moved_five)
        show laterAt m.stmt.prod (if p.phase = afterPartMove then 0 else p.phase) = true
        rw [ite_eq_right other, Formed.partMove_prod moved']
        exact later
      · exact stmtRow_called.mono (fired_called (.inr ⟨eleven, m, moved', rfl⟩) moved_five)

/-- What the row at a point evaluates, a call, stands in the statement. -/
theorem Placed.own {e : Tree} {ck : List Tree} (h : Placed prm src f p s0 e) (kids : e.kids = [.node "call" ck]) :
    ∃ ck0, Tree.node "call" ck0 ∈ s0.stmt.own ∧ SameCall ck ck0 := by
  rcases h with ⟨s, rowed, at_⟩ | ⟨es, i, second, stage, listed⟩
  · refine rowCall_own (scope := scopeAt f p.pos) ?_ at_ kids
    rcases rowed with ⟨_, _, rfl⟩ | ⟨_, m, moved, rfl⟩
    · exact .inl rfl
    · exact .inr ⟨m, moved, rfl⟩
  · obtain ⟨_, rfl, _⟩ := stage_facts stage
    exact listed_own listed kids

/-- The row of a `let` the grammar derives has at most one child its expression
is read from. -/
theorem rowed_side {s : Tree} (derived : Each RootTypes.Derived s0.stmt) (rowed : Rowed f p s0 s)
    (kind : s.prod = "let_stmt") : (among letParts s.kids).length ≤ 1 := by
  have carries : SourceStarts.Carries (scopeAt f p.pos) s0.stmt s := by
    rcases rowed with ⟨_, _, rfl⟩ | ⟨_, m, moved, rfl⟩
    · exact .inl rfl
    · exact .inr ⟨m, moved, rfl⟩
  have kind := carries.prod.symm.trans kind
  obtain ⟨ks, eq⟩ := node_of kind (by decide)
  have here := derived.self
  rw [eq] at here
  rw [among_prods, carries.sides kind, ← among_prods, eq]
  exact few_kids (by decide) let_parts here

end Row

/-! ## The call acceptance lists -/

theorem erased_all {α β : Type} [BEq α] [LawfulBEq α] {step : List α → β → List α} (key : β → α)
    (is : ∀ l o, step l o = l.erase (key o)) : ∀ (os : List β) (l : List α), os.foldl step l = [] →
      ∀ x ∈ l, ∃ o ∈ os, key o = x
  | [], l, h, x, hx => by
    have h : l = [] := h
    rw [h] at hx
    exact absurd hx List.not_mem_nil
  | o :: os, l, h, x, hx => by
    by_cases same : key o = x
    · exact ⟨o, List.mem_cons_self, same⟩
    · have h : os.foldl step (step l o) = [] := h
      rw [is] at h
      obtain ⟨o', mem, eq⟩ := erased_all key is os _ h x ((List.mem_erase_of_ne (Ne.symm same)).2 hx)
      exact ⟨o', List.mem_cons_of_mem _ mem, eq⟩

/-- A call that stands in a statement and enters a function has an owed call at
the statement, at the row that evaluates its arguments. -/
theorem owed_of_written {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {c : SrcCode σ}
    (complete : missingCalls prm sp src c = []) {f : SourceFn} (hf : f ∈ src.fns) {pos : SPos} {s : Tree}
    (stands : stmtAt f.body pos = some s) {ck : List Tree} (mem : Tree.node "call" ck ∈ s.stmt.own) {n : String}
    (named : resolveCall prm src (.node "call" ck) = .function n ∨
      resolveCall prm src (.node "call" ck) = .external n) :
    ∃ p before info, (p, before, info) ∈ c.owedCalls ∧ p.fn = f.name ∧ p.pos = pos ∧
      (p.phase = 0 ∨ p.phase = afterPartMove) := by
  unfold missingCalls at complete
  have written := erased_all (fun o : SPt × List (Act σ) × CallInfo σ =>
      (({ o.1 with phase := if o.1.phase == afterPartMove then 0 else o.1.phase } : SPt), o.2.2.callee))
    (fun _ _ => rfl) _ _ complete (({ fn := f.name, pos } : SPt), n) (by
      refine List.mem_flatMap.2 ⟨f, hf, List.mem_flatMap.2 ⟨pos, mem_bodyPositions stands, ?_⟩⟩
      simp only [stands]
      refine List.mem_filterMap.2 ⟨_, mem, ?_⟩
      rcases named with named | named <;> simp [named, Tree.prod])
  obtain ⟨⟨p, before, info⟩, listed, eq⟩ := written
  have eq := (Prod.mk.inj eq).1
  have fnEq : p.fn = f.name := congrArg SPt.fn eq
  have posEq : p.pos = pos := congrArg SPt.pos eq
  have phaseEq : (if p.phase == afterPartMove then 0 else p.phase) = 0 := congrArg SPt.phase eq
  refine ⟨p, before, info, listed, fnEq, posEq, ?_⟩
  split at phaseEq
  · exact .inr (eq_of_beq (by assumption))
  · exact .inl phaseEq

/-! ## The row and its edge -/

section Callee

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {marked : Bool} {e : Tree}
  {entry : SourcePt}

/-- An expression that calls a declared function as the rows enter it enters
that function. -/
theorem enters_declared (enters : Enters prm src marked e entry) {dc : DeclaredCall σ}
    (h : declaredCall? prm sp src e = some dc) :
    marked = false ∧ ∃ g ∈ src.fns, entry = entryOf g ∧ dc.callee = g.name := by
  obtain ⟨ck, n, kids, mark, resolved⟩ := enters
  unfold declaredCall? at h
  split at h
  · rename_i g as call
    obtain ⟨d, _, rfl⟩ := Option.map_eq_some_iff.1 h
    unfold callOf at call
    split at call
    · rename_i ck' kids'
      obtain rfl : ck = ck' := by
        rw [kids] at kids'
        simpa using kids'
      split at call
      · cases call
      · rename_i marks
        obtain ⟨_, plain⟩ : hasLeaf ck "musttail" = false ∧ hasLeaf ck "spawn" = false := by simpa using marks
        rcases resolved with ⟨callee, g', found, at_⟩ | callee
        · simp only [callee, found, Option.map_some, Option.some.injEq, Prod.mk.injEq] at call
          obtain rfl := call.1
          exact ⟨mark.symm.trans plain, g', List.mem_of_find?_eq_some found, at_, rfl⟩
        · simp [callee] at call
    · cases call
  · rename_i none_
    split at h
    · rename_i ck' kids'
      obtain rfl : ck = ck' := by
        rw [kids] at kids'
        simpa using kids'
      split at h
      · cases h
      · rename_i marks
        obtain ⟨tail, plain⟩ : hasLeaf ck "musttail" = false ∧ hasLeaf ck "spawn" = false := by simpa using marks
        rcases resolved with ⟨callee, g', found, _⟩ | callee
        · simp [callOf, kids, tail, plain, callee, found] at none_
        · simp [callee] at h
    · cases h

/-- A call an edge makes has no mark of a self-tail transfer. -/
theorem declared_unmarked {ck : List Tree} (kids : e.kids = [.node "call" ck]) {dc : DeclaredCall σ}
    (h : declaredCall? prm sp src e = some dc) : hasLeaf ck "musttail" = false := by
  unfold declaredCall? at h
  split at h
  · rename_i g as call
    unfold callOf at call
    split at call
    · rename_i ck' kids'
      obtain rfl : ck = ck' := by
        rw [kids] at kids'
        simpa using kids'
      split at call
      · cases call
      · rename_i marks
        exact (by simpa using marks : hasLeaf ck "musttail" = false ∧ hasLeaf ck "spawn" = false).1
    · cases call
  · split at h
    · rename_i ck' kids'
      obtain rfl : ck = ck' := by
        rw [kids] at kids'
        simpa using kids'
      split at h
      · cases h
      · rename_i marks
        exact (by simpa using marks : hasLeaf ck "musttail" = false ∧ hasLeaf ck "spawn" = false).1
    · cases h

/-- An expression that starts a function of the source enters that function. -/
theorem enters_spawned (enters : Enters prm src marked e entry) {g : SourceFn} {as : List (String × Tree)}
    (h : spawnOf prm src e = some (g, as)) : marked = true ∧ g ∈ src.fns ∧ entry = entryOf g := by
  obtain ⟨ck, n, kids, mark, resolved⟩ := enters
  obtain ⟨ck', call⟩ := spawnOf_marked h
  obtain ⟨kids', marks⟩ := spawnCall_shape call
  obtain rfl : ck = ck' := by
    rw [kids] at kids'
    simpa using kids'
  unfold spawnOf at h
  simp only [call] at h
  rcases resolved with ⟨callee, g', found, at_⟩ | callee
  · simp only [callee, found, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain rfl := h.1
    exact ⟨mark.symm.trans marks, List.mem_of_find?_eq_some found, at_⟩
  · simp [callee] at h

end Callee

theorem rowed_same {f : SourceFn} {p q : SourcePt} {s0 s s' : Tree} (pos : q.pos = p.pos) (h : Rowed f p s0 s)
    (h' : Rowed f q s0 s') : s' = s ∧ q.phase = p.phase := by
  unfold Rowed at h h'
  rw [pos] at h'
  rcases h with ⟨ph, none_, rfl⟩ | ⟨ph, m, some_, rfl⟩ <;> rcases h' with ⟨ph', none_', rfl⟩ | ⟨ph', m', some_', rfl⟩
  · exact ⟨rfl, ph'.trans ph.symm⟩
  · rw [none_] at some_'
    cases some_'
  · rw [some_] at none_'
    cases none_'
  · rw [some_] at some_'
    cases some_'
    exact ⟨rfl, ph'.trans ph.symm⟩

theorem point_ext : ∀ {p q : SourcePt}, p.fn = q.fn → p.pos = q.pos → p.phase = q.phase → p.caller = q.caller →
    p = q
  | ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, rfl, rfl, rfl, rfl => rfl

section Source

variable {R : Reader} {src : SourceProgram}

/-- What the symbolic code says at the point `p` of a row that begins an
activation, a started one where `marked`, at `entry`: the callee is a function
of the source and is given `info`, by the acts `before`. -/
def Gives (R : Reader) (src : SourceProgram) (p : SourcePt) (marked : Bool) (entry : SourcePt) : Prop :=
  ∃ g ∈ (R.source src).fns, entry = entryOf g ∧ ∃ before info, CallEdges.Given (R.stateParams src) before info ∧
    info.callee = g.name ∧ (SPt.of p, before, info) ∈ (R.symbolic src).owedCalls ∧
    (marked = false ∧ (∃ q after, SymCode.into (R.symbolic src) q = .continuation (SPt.of p) before info after) ∨
      marked = true ∧ (SPt.of p, before, info) ∈ (R.symbolic src).starts)

/-- Every owed call at this position belongs to the expression the row
evaluates. In particular the callee does not depend on which edge was listed. -/
theorem placed_listed (reads : R.Reads src) {p : SourcePt} (caller : p.caller = none)
    {f : SourceFn} (hf : f ∈ (R.source src).fns) (named : p.fn = f.name) {s0 : Tree}
    (stands : stmtAt f.body p.pos = some s0) {e : Tree}
    (placed : Placed (R.params src) (R.source src) f p s0 e)
    {p' : SPt} {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    (listed : (p', before, info) ∈ (R.symbolic src).owedCalls) (fn' : p'.fn = f.name) (pos' : p'.pos = p.pos) :
    p' = SPt.of p ∧ ∃ s, Rowed f p s0 s ∧
      ((∃ dc q after, SymCode.into (R.symbolic src) q = .continuation (SPt.of p) before info after ∧
          declaredCall? (R.params src) (R.stateParams src) (R.source src) e = some dc ∧
          GivenBy (R.stateParams src) dc before info) ∨
        ∃ g as, (SPt.of p, before, info) ∈ (R.symbolic src).starts ∧
          CallEdges.Given (R.stateParams src) before info ∧ RowStart s e ∧
          spawnOf (R.params src) (R.source src) e = some (g, as) ∧ info.callee = g.name) := by
  obtain ⟨f', hf', e', he', lies, kind⟩ := owed_edge reads listed
  obtain ⟨here, edgeFn, edgeCaller⟩ := edge_from he'
  rw [SPt.of_plain edgeCaller] at lies
  have fnEq : e'.src.fn = p.fn := by rw [named, ← fn', lies]
  have posEq : e'.src.pos = p.pos := by rw [← pos', lies]
  obtain rfl : f' = f := Formed.same_of_nodup_map reads.functionKeys f' hf' f hf
    (edgeFn.symm.trans (fnEq.trans named))
  have has : e'.call ≠ none ∨ e'.start ≠ none := by
    rcases kind with ⟨_, _, _, c, called, _⟩ | ⟨_, started⟩
    · exact .inl (by rw [called]; exact Option.some_ne_none _)
    · exact .inr (by rw [started]; exact Option.some_ne_none _)
  have stands' : stmtAt f'.body e'.src.pos = some s0 := by rw [posEq]; exact stands
  rcases symEdges_sited stands' here has with ⟨five, noStart⟩ | ⟨stage, s', rowed', x, sited, startEq, callEq, actsEq⟩
  · rcases kind with ⟨_, phase, _⟩ | ⟨_, started⟩
    · exact absurd (by rw [lies]; exact five) phase
    · rw [noStart] at started
      cases started
  -- The edge's own call or start, as the edges of the statement's row say it.
  have edgeCall : ∀ c, e'.call = some c → ∃ dc, Making (R.params src) (R.stateParams src) (R.source src) s' dc ∧
      GivenBy (R.stateParams src) dc e'.acts c.info := by
    intro c called
    rw [called] at callEq
    obtain ⟨c', called', infoEq⟩ := Option.map_eq_some_iff.1 callEq
    rcases sited.1 c' called' with five | ⟨_, dc, making, given⟩
    · cases five
    · rw [actsEq (by rw [called]; exact Option.some_ne_none _), infoEq] at given
      exact ⟨dc, making, given⟩
  rcases placed with ⟨s, rowed, at_⟩ | ⟨es, i, second, stageP, _⟩
  · obtain ⟨rfl, phaseSame⟩ := rowed_same posEq rowed rowed'
    have point : e'.src = p := point_ext fnEq posEq phaseSame (edgeCaller.trans caller.symm)
    have one := rowed_side (stmt_derived reads hf stands) rowed
    have whole : p' = SPt.of p := by rw [← point, SPt.of_plain edgeCaller]; exact lies
    rw [whole] at kind
    rcases kind with ⟨into, _, acts, c, called, given⟩ | ⟨starts, started⟩
    · obtain ⟨dc, ⟨y, aty, made⟩, givenBy⟩ := edgeCall c called
      obtain rfl := rowCall_same one aty at_
      rw [← acts, ← given] at givenBy
      obtain ⟨q, after, into⟩ := into
      exact ⟨whole, _, rowed, .inl ⟨dc, q, after, into, made, givenBy⟩⟩
    · obtain ⟨_, given, _, y, g, as, aty, spawned, callee⟩ := sited.2 before info (startEq.trans started)
      obtain rfl := rowCall_same one aty.call at_
      exact ⟨whole, _, rowed, .inr ⟨g, as, starts, given, aty, spawned, callee⟩⟩
  · obtain ⟨returns, rfl, many, zero⟩ := stage_facts stageP
    exfalso
    rcases rowed' with ⟨ph, _, _⟩ | ⟨_, m, moved, rfl⟩
    · rw [ph] at stage
      exact zero stage
    · have kindM : m.stmt.prod = "return_stmt" := (Formed.partMove_prod moved).trans returns
      have single : ∀ y, RowCall m.stmt y → False := by
        intro y aty
        have exprs : m.stmt.kids.filter (·.prod == "expr") = [y] := by
          cases aty with
          | returned _ exprs => exact exprs
          | tested other => rcases other with other | other | other | other <;> simp [kindM] at other
          | tuple other => simp [kindM] at other
          | value other => simp [kindM] at other
          | bound other => simp [kindM] at other
          | passed other => simp [kindM] at other
          | assigned other => simp [kindM] at other
          | given other => simp [kindM] at other
          | alone other => simp [kindM] at other
        obtain ⟨e0, _, only, _⟩ := moved_return moved returns exprs
        rw [only] at many
        exact absurd many (by simp)
      rcases kind with ⟨_, _, _, c, called, _⟩ | ⟨_, started⟩
      · obtain ⟨_, ⟨y, aty, _⟩, _⟩ := edgeCall c called
        exact single y aty
      · obtain ⟨_, _, _, y, _, _, aty, _⟩ := sited.2 before info (startEq.trans started)
        exact single y aty.call

/-- The call a row at the point `p` evaluates is one the symbolic code owes
there: the edge's call, which has no mark, or its start. -/
theorem placed_makes (accepts : R.Accepts src) (reads : R.Reads src) {p : SourcePt} (caller : p.caller = none)
    {f : SourceFn} (hf : f ∈ (R.source src).fns) (named : p.fn = f.name) {s0 : Tree}
    (stands : stmtAt f.body p.pos = some s0) {e : Tree} {ck : List Tree} {n : String}
    (kids : e.kids = [.node "call" ck])
    (resolved : resolveCall (R.params src) (R.source src) (.node "call" ck) = .function n ∨
      resolveCall (R.params src) (R.source src) (.node "call" ck) = .external n)
    (placed : Placed (R.params src) (R.source src) f p s0 e) :
    ∃ s, Rowed f p s0 s ∧ ∃ before info, (SPt.of p, before, info) ∈ (R.symbolic src).owedCalls ∧
      ((∃ dc q after, SymCode.into (R.symbolic src) q = .continuation (SPt.of p) before info after ∧
          declaredCall? (R.params src) (R.stateParams src) (R.source src) e = some dc ∧
          GivenBy (R.stateParams src) dc before info) ∨
        ∃ g as, (SPt.of p, before, info) ∈ (R.symbolic src).starts ∧
          CallEdges.Given (R.stateParams src) before info ∧ RowStart s e ∧
          spawnOf (R.params src) (R.source src) e = some (g, as) ∧ info.callee = g.name) := by
  obtain ⟨ck0, own, same⟩ := placed.own kids
  have alike : resolveCall (R.params src) (R.source src) (.node "call" ck0) =
      resolveCall (R.params src) (R.source src) (.node "call" ck) := by
    simp only [resolveCall, Tree.kids, same.2]
  obtain ⟨p', before, info, listed, fn', pos', -⟩ := owed_of_written (n := n) accepts.complete.2.1 hf stands own
    (by rw [alike]; exact resolved)
  obtain ⟨rfl, s, rowed, given⟩ := placed_listed reads caller hf named stands placed listed fn' pos'
  exact ⟨s, rowed, before, info, listed, given⟩

theorem placed_given (accepts : R.Accepts src) (reads : R.Reads src) {p : SourcePt} (caller : p.caller = none)
    {f : SourceFn} (hf : f ∈ (R.source src).fns) (named : p.fn = f.name) {s0 : Tree}
    (stands : stmtAt f.body p.pos = some s0) {marked : Bool} {e : Tree} {entry : SourcePt}
    (enters : Enters (R.params src) (R.source src) marked e entry)
    (placed : Placed (R.params src) (R.source src) f p s0 e) : Gives R src p marked entry := by
  obtain ⟨ck, n, kids, _, resolved⟩ := id enters
  obtain ⟨_, _, before, info, listed,
      ⟨dc, q, after, into, made, givenBy⟩ | ⟨g, _, starts, given, _, spawned, callee⟩⟩ :=
    placed_makes accepts reads caller hf named stands kids (resolved.imp (·.1) id) placed
  · obtain ⟨unmarked, g, hg, entered, callee⟩ := enters_declared enters made
    exact ⟨g, hg, entered, before, info, ⟨dc, givenBy⟩, givenBy.callee.trans callee, listed,
      .inl ⟨unmarked, q, after, into⟩⟩
  · obtain ⟨marked_, hg, entered⟩ := enters_spawned enters spawned
    exact ⟨g, hg, entered, before, info, given, callee, listed, .inr ⟨marked_, starts⟩⟩

/-- The particular symbolic call at a row that enters an activation
uses the declaration of the function entered. -/
theorem owed_enters (reads : R.Reads src) {p : SourcePt} (caller : p.caller = none)
    {f : SourceFn} (hf : f ∈ (R.source src).fns) (named : p.fn = f.name) {s0 : Tree}
    (stands : stmtAt f.body p.pos = some s0) {marked : Bool} {e : Tree} {entry : SourcePt}
    (enters : Enters (R.params src) (R.source src) marked e entry)
    (placed : Placed (R.params src) (R.source src) f p s0 e)
    {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    (listed : (SPt.of p, before, info) ∈ (R.symbolic src).owedCalls) :
    ∃ g ∈ (R.source src).fns, entry = entryOf g ∧ CallEdges.Given (R.stateParams src) before info ∧
      info.callee = g.name ∧
      ((marked = false ∧ ∃ q after, SymCode.into (R.symbolic src) q =
        .continuation (SPt.of p) before info after) ∨
       (marked = true ∧ (SPt.of p, before, info) ∈ (R.symbolic src).starts)) := by
  obtain ⟨_, _, _, ⟨dc, q, after, into, made, given⟩ | ⟨g, _, starts, given, _, spawned, callee⟩⟩ :=
    placed_listed reads caller hf named stands placed listed (by rw [SPt.of_plain caller]; exact named)
      (by rw [SPt.of_plain caller])
  · obtain ⟨plain, g, hg, entered, callee⟩ := enters_declared enters made
    exact ⟨g, hg, entered, ⟨dc, given⟩, given.callee.trans callee, .inl ⟨plain, q, after, into⟩⟩
  · obtain ⟨start, hg, entered⟩ := enters_spawned enters spawned
    exact ⟨g, hg, entered, given, callee, .inr ⟨start, starts⟩⟩

/-- No row of an accepted source transfers: acceptance lists an owed call for
each call a statement holds, and no edge makes a call that has the mark. -/
theorem no_transfer (accepts : R.Accepts src) (reads : R.Reads src) {p : SourcePt} (caller : p.caller = none)
    {f : SourceFn} (hf : f ∈ (R.source src).fns) (named : p.fn = f.name) {s0 s : Tree}
    (stands : stmtAt f.body p.pos = some s0) (rowed : Rowed f p s0 s) (kind : s.prod = "return_stmt") {e : Tree}
    (at_ : RowCall s e) (transfers : Transfers (R.params src) (R.source src) e) : False := by
  obtain ⟨ck, n, kids, mark, callee⟩ := transfers
  obtain ⟨s', rowed', _, _, _, ⟨_, _, _, _, made, _⟩ | ⟨_, _, _, _, start, _⟩⟩ :=
    placed_makes accepts reads caller hf named stands kids (.inl callee) (.inl ⟨s, rowed, at_⟩)
  · rw [declared_unmarked kids made] at mark
    cases mark
  · obtain rfl := (rowed_same rfl rowed rowed').1
    cases start with
    | bound is => simp [kind] at is
    | alone is => simp [kind] at is

/-- The row at a point the program reaches ends as an expression of the point's
statement says, or as the point's phase does. -/
theorem row_fired (accepts : R.Accepts src) (reads : R.Reads src) {p : SourcePt} (caller : p.caller = none)
    {st : State (R.setting src)} (state : R.stateAt src (SPt.of p) = some st) {act : ActId} {reach : StrandReach}
    {store store' : Store} {events : List RowEvent} {ctl : Control SourcePt}
    (ran : execRow reach (sourceRowOf (R.params src) (R.source src) posInfo p act) store [] = .ok store' events ctl) :
    ∃ f ∈ (R.source src).fns, p.fn = f.name ∧ ∃ s0, stmtAt f.body p.pos = some s0 ∧
      Fired (R.params src) (R.source src) f p s0 ctl := by
  obtain ⟨f, hf, named, s0, stands, e0, he0, at0⟩ := point_edge accepts reads caller state
  have some_ := List.ne_nil_of_mem (edge_from he0).1
  rw [at0] at some_
  exact ⟨f, hf, named, s0, stands, own_execRow_finishes reach (sourceRow_fired (prm := R.params src) caller
    (by rw [named]; exact found_fn reads hf) named stands (symEdges_later stands some_)) ran⟩

/-- A row of an accepted source at a point the program reaches that begins an
activation enters a function of the source, and the symbolic code gives what
the function is given: at a continuation of the point for a call, and among
the starts there for a start. None ends in a self-tail transfer. -/
theorem row_begins (accepts : R.Accepts src) (reads : R.Reads src) {p : SourcePt} (caller : p.caller = none)
    {st : State (R.setting src)} (state : R.stateAt src (SPt.of p) = some st) {act : ActId} {reach : StrandReach}
    {store store' : Store} {events : List RowEvent} {ctl : Control SourcePt}
    (ran : execRow reach (sourceRowOf (R.params src) (R.source src) posInfo p act) store [] = .ok store' events ctl) :
    match ctl with
    | .call entry _ _ _ => Gives R src p false entry
    | .start entry _ _ _ _ => Gives R src p true entry
    | .tail .. => False
    | _ => True := by
  obtain ⟨f, hf, named, s0, stands, fired⟩ := row_fired accepts reads caller state ran
  cases ctl with
  | call entry args dests resume =>
    obtain ⟨e, enters, placed⟩ := fired
    exact placed_given accepts reads caller hf named stands enters placed
  | start entry args dest next walk =>
    obtain ⟨e, enters, placed⟩ := fired
    exact placed_given accepts reads caller hf named stands enters placed
  | tail entry args rel =>
    obtain ⟨s, e, rowed, kind, at_, transfers⟩ := fired
    exact no_transfer accepts reads caller hf named stands rowed kind at_ transfers
  | _ => exact True.intro

end Source

end Kernel.DescribeProof.EntryCalls
