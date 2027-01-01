module

public import Whitefoot.DescribeProof.CallEdges
public import Whitefoot.DescribeProof.TransferRows
public import Whitefoot.DescribeProof.PointEdges
public import Whitefoot.DescribeProof.RootTypes.Trees
public import Whitefoot.DescribeProof.RootTypes.Backed

/-!
# The edge of a row's call (part L8, #1992)

A row of an accepted source that begins an activation or calls the host
evaluates one expression of its statement (`sourceRow_fired`). The call that
expression is stands in the statement, so acceptance lists an owed call for it
(`missingCalls`), which is an edge's of the statement's point
(`CallEdges.owed_edge`). An edge says so of the one expression the row evaluates
(`rowCall_same`), so the edge and the row have one point and one callee, a
function of the source or an instance, and the symbolic code gives what the
callee is given there (`row_begins`): at a continuation for a call, and among its
starts for a start. A stage of a result list has the edges of its own expression
alone (`CallEdges.symEdges_stage`), so there the edge the point goes on by
(`Formed.point_edge`) has the call. A transfer uses the enclosing declaration (`transfer_listed`).
-/

@[expose] public section


namespace Kernel.DescribeProof.EntryCalls

open CallEdges SourceStarts
open _root_.Kernel.DescribeProof.Formed (edge_from edge_into exitEdges fnEdges_eq found_fn point_edge)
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

/-- The child of a `let` statement its row's expression is read from. -/
theorem let_side {s e : Tree} (kind : s.prod = "let_stmt") (h : RowCall s e) :
    ∃ k ∈ s.kids, k.prod ≠ "place" ∧ letParts.contains k.prod = true ∧ sideExpr k = some e := by
  cases h with
  | @tuple c _ _ call =>
    have is := found_prod call
    exact ⟨c, List.mem_of_find?_eq_some call, by rw [is]; decide, by rw [is]; decide, by simp [sideExpr, is]⟩
  | @value v e _ form expr =>
    obtain ⟨mem, is⟩ := value_side form
    refine ⟨v, mem, ?_, ?_, ?_⟩
    · rcases is with is | is <;>
        · rw [is]
          decide
    · rcases is with is | is <;>
        · rw [is]
          decide
    · rcases is with is | is <;> simp [sideExpr, is, expr]
  | @bound rhs e _ _ right expr =>
    have is := found_prod right
    exact ⟨rhs, List.mem_of_find?_eq_some right, by rw [is]; decide, by rw [is]; decide, by simp [sideExpr, is, expr]⟩
  | @passed rhs e _ _ right expr =>
    have is := found_prod right
    exact ⟨rhs, List.mem_of_find?_eq_some right, by rw [is]; decide, by rw [is]; decide, by simp [sideExpr, is, expr]⟩
  | tested other => rcases other with other | other | other | other <;> simp [kind] at other
  | assigned other => simp [kind] at other
  | given other => simp [kind] at other
  | alone other => simp [kind] at other
  | returned other => simp [kind] at other

theorem let_evaluates {s e : Tree} (kind : s.prod = "let_stmt") (h : RowCall s e) :
    ∃ k ∈ s.kids, letParts.contains k.prod = true ∧ sideExpr k = some e :=
  let ⟨k, mem, _, side, is⟩ := let_side kind h
  ⟨k, mem, side, is⟩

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

/-- Replacing moved operands keeps the callee and both call markers
of the original expression at the same list index. -/
theorem listed_original {scope : List (String × String)} {s e : Tree} {i : Nat} {second : Bool} {ck : List Tree}
    (h : listedExpr scope (s.kids.filter (·.prod == "expr")) i second = some e)
    (kids : e.kids = [.node "call" ck]) : ∃ x ck0, (s.kids.filter (·.prod == "expr"))[i]? = some x ∧
      x.kids = [.node "call" ck0] ∧ SameCall ck ck0 ∧ hasLeaf ck "musttail" = hasLeaf ck0 "musttail" := by
  unfold listedExpr at h
  obtain ⟨e0, there, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, kind⟩ := List.mem_filter.1 (List.mem_of_getElem? there)
  have kind : e0.prod = "expr" := by simpa using kind
  split at h
  · cases h
    exact ⟨_, ck, there, kids, ⟨rfl, rfl⟩, rfl⟩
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
      obtain ⟨ck0, inner, alike, tail⟩ := operands_call_marks from' kids
      exact ⟨_, ck0, there, inner, alike, tail⟩
    · cases h

/-- The call an expression of a result list is, is one the return holds of its
own. -/
theorem listed_own {scope : List (String × String)} {s e : Tree} {i : Nat} {second : Bool} {ck : List Tree}
    (h : listedExpr scope (s.kids.filter (·.prod == "expr")) i second = some e)
    (kids : e.kids = [.node "call" ck]) : ∃ ck0, Tree.node "call" ck0 ∈ s.own ∧ SameCall ck ck0 := by
  obtain ⟨x, ck0, there, inner, alike, _⟩ := listed_original h kids
  obtain ⟨mem, kind⟩ := List.mem_filter.1 (List.mem_of_getElem? there)
  exact ⟨ck0, expr_own mem (eq_of_beq kind) inner, alike⟩

/-! ## The row at a point -/

section Row

variable {prm : RowParams} {src : Source} {f : SourceFn} {p : SourcePt} {s0 : Tree}

/-- What a control that begins an activation, calls the host, transfers or joins a started
call says of the row at `p`. -/
def Fired (prm : RowParams) (src : Source) (f : SourceFn) (p : SourcePt) (s0 : Tree) : Control SourcePt → Prop
  | .call entry args _ _ => ∃ e, Enters prm src f.name false e entry args ∧ Placed prm src f p s0 e
  | .start entry args _ _ _ => ∃ e, Enters prm src f.name true e entry args ∧ ∃ s, Rowed f p s0 s ∧ RowStart s e
  | .host fn .. => ∃ e, CallsHost prm src f.name e fn ∧ Placed prm src f p s0 e
  | .tail entry .. => entry = entryOf f ∧ ∃ s e, TransferRow f p s0 s ∧ (p.phase = 16 ↔ startsWhole f.body = true) ∧
      s.prod = "return_stmt" ∧ RowCall s e ∧ Transfers prm src f.name e
  | .joinOne .. => p.phase = 5
  | _ => True

theorem fired_called {s : Tree} {ph : Nat} (rowed : Rowed f p s0 s) (plain : p.phase ≠ guardCallPhase) (first : ph = 0)
    (c : Control SourcePt) (h : Called prm src f f.name ph s c) : Fired prm src f p s0 c := by
  have row : ∀ {e}, CallAt ph s e → RowCall s e := fun at_ => at_.row (by rw [first]; decide)
  cases c with
  | call entry args dests resume =>
    obtain ⟨e, at_, enters⟩ := h
    exact ⟨e, enters, .inl ⟨s, rowed, row at_⟩⟩
  | start entry args dest next walk =>
    obtain ⟨e, at_, enters⟩ := h
    exact ⟨e, enters, s, rowed, at_⟩
  | host fn args waits dest writes next =>
    obtain ⟨e, at_, enters⟩ := h
    exact ⟨e, enters.calls, .inl ⟨s, rowed, row at_⟩⟩
  | tail entry args rel =>
    obtain ⟨point, kind, e, at_, waits, transfers⟩ := h
    have early : p.phase ≠ 16 := by
      rcases rowed with ⟨at', _⟩ | ⟨at', _⟩ | ⟨at', _⟩ <;> rw [at'] <;> decide
    have none_ : ¬ startsWhole f.body = true := waits.resolve_left (by omega)
    exact ⟨point, s, e, .inl ⟨rowed, plain⟩, ⟨fun h => absurd h early, fun h => absurd h none_⟩, kind, at_, transfers⟩
  | joinOne dest next =>
    have five : ph = 5 := h
    omega
  | _ => exact True.intro

/-- At the call of an atomic statement's guard the row begins an activation or
calls the host only by the guard. -/
theorem fired_guard (at_ : AtGuard p s0.stmt) (c : Control SourcePt) (h : Called prm src f f.name p.phase s0.stmt c) :
    Fired prm src f p s0 c := by
  have placed : ∀ {e}, CallAt p.phase s0.stmt e → Placed prm src f p s0 e := by
    rintro e (row | ⟨phase, kind, found, expr⟩)
    · exact (rowCall_plain row at_.2).elim
    · exact .inl ⟨guardTest e, .inr (.inr ⟨phase, kind, e, found, expr, rfl⟩), guardTest_call expr⟩
  cases c with
  | call entry args dests resume =>
    obtain ⟨e, call, enters⟩ := h
    exact ⟨e, enters, placed call⟩
  | start entry args dest next walk =>
    obtain ⟨e, start, _⟩ := h
    exact (rowCall_plain start.call at_.2).elim
  | host fn args waits dest writes next =>
    obtain ⟨e, call, enters⟩ := h
    exact ⟨e, enters.calls, placed call⟩
  | tail entry args rel =>
    obtain ⟨_, kind, _⟩ := h
    exact absurd (at_.2.symm.trans kind) (by decide)
  | joinOne dest next => exact h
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
    (phase : listStage? prm src f.name s0.stmt p.phase = none → (p.phase = 0 ∨ TransferAt prm src f p s0) ∨ laterAt s0.stmt.prod p.phase = true ∨
      p.phase = afterPartMove ∧ (partMove? (scopeAt f p.pos) s0.stmt).isSome = true ∨ AtGuard p s0.stmt) :
    RowFinishes (Fired prm src f p s0) (sourceRowOf prm src posInfo p act) := by
  by_cases joined : TransferAt prm src f p s0
  · obtain ⟨fuel, s, e, as, rewritten, kind, sole, args, row⟩ := joined.row caller fn_ stands act
    rw [row]
    exact RowFinishes.of_tailRow fun _ _ => ⟨rfl, s, e, .inr ⟨joined.1, rewritten⟩,
      ⟨fun _ => joined.2.2.1, fun _ => joined.1⟩, kind, .returned kind sole, tail_transfers args⟩
  obtain ⟨pi, info, st, sc⟩ : ∃ pi, posInfo f p.pos = some pi ∧ pi.stmt = s0.stmt ∧ pi.scope = scopeAt f p.pos := by
    unfold posInfo
    rw [stands]
    exact ⟨_, rfl, rfl, rfl⟩
  unfold sourceRowOf sourceRowWith
  simp only [caller, fn_, info]
  have called : ∀ {pt : SourcePt} {pi : PosInfo}, pt.fn = p.fn →
      RowFinishes (Called prm src f f.name pt.phase pi.stmt) (stmtRow (fun q _ => q) prm src posInfo pt act f pi) := by
    intro pt pi same
    rw [← named, ← same]
    exact stmtRow_called
  cases stage : listStage? prm src p.fn pi.stmt p.phase with
  | some x =>
    obtain ⟨es, i, second⟩ := x
    dsimp only
    refine listRow_called.mono fun c h => ?_
    rw [named] at h
    cases c with
    | call entry args dests resume =>
      obtain ⟨e, listed, enters, _⟩ := h
      rw [sc] at listed
      rw [st, named] at stage
      exact ⟨e, enters, .inr ⟨es, i, second, stage, listed⟩⟩
    | start entry args dest next walk => exact h.elim
    | host fn args waits dest writes next =>
      obtain ⟨e, listed, enters, _⟩ := h
      rw [sc] at listed
      rw [st, named] at stage
      exact ⟨e, enters.calls, .inr ⟨es, i, second, stage, listed⟩⟩
    | joinOne dest next => exact h.elim
    | tail entry args rel => exact h.elim
    | _ => exact True.intro
  | none =>
    dsimp only
    rw [st, named] at stage
    have phase := (phase stage).imp_left fun first => first.resolve_right joined
    cases moved : partMove? pi.scope pi.stmt with
    | none =>
      dsimp only
      have moved' := moved
      rw [sc, st] at moved'
      rcases phase with zero | later | ⟨_, moves⟩ | guard
      · exact (called rfl).mono (fired_called (.inl ⟨zero, moved', st⟩) (by rw [zero]; decide) zero)
      · exact (stmtRow_quiet (by rw [st]; exact later)).mono (fired_quiet id)
      · rw [moved'] at moves
        cases moves
      · exact (called rfl).mono fun c h => fired_guard guard c (by rw [← st]; exact h)
    | some m =>
      dsimp only
      have moved' := moved
      rw [sc, st] at moved'
      refine RowFinishes.of_ite (fun _ => (holdRow_quiet (ph := 0)).mono
        (fired_quiet fun no => by cases no)) fun notZero => ?_
      rcases phase with zero | later | ⟨eleven, _⟩ | guard
      · exact absurd zero notZero
      · have other : p.phase ≠ afterPartMove := fun h => later_eleven (h ▸ later)
        refine (stmtRow_quiet ?_).mono (fired_quiet moved_five)
        show laterAt m.stmt.prod (if p.phase = afterPartMove then 0 else p.phase) = true
        rw [ite_eq_right other, Formed.partMove_prod moved']
        exact later
      · refine (called ?_).mono ?_
        · rfl
        · exact fired_called (.inr (.inl ⟨eleven, m, moved', rfl⟩)) (by rw [eleven]; decide) (ite_eq_left eleven)
      · exact (Kernel.partMove_not_atomic moved' ((Formed.partMove_prod moved').trans guard.2)).elim

/-- What the row at a point evaluates, a call, stands in the statement. -/
theorem Placed.own {e : Tree} {ck : List Tree} (h : Placed prm src f p s0 e) (kids : e.kids = [.node "call" ck]) :
    ∃ ck0, Tree.node "call" ck0 ∈ s0.stmt.own ∧ SameCall ck ck0 := by
  rcases h with ⟨s, rowed, at_⟩ | ⟨es, i, second, stage, listed⟩
  · rcases rowed with ⟨_, _, rfl⟩ | ⟨_, m, moved, rfl⟩ | ⟨_, kind, g, found, expr, rfl⟩
    · exact rowCall_own (scope := scopeAt f p.pos) (.inl rfl) at_ kids
    · exact rowCall_own (scope := scopeAt f p.pos) (.inr ⟨m, moved, rfl⟩) at_ kids
    · obtain ⟨rfl, _⟩ := guardTest_only at_
      have kid := RootTypes.guard_kid found
      rw [RootTypes.stmt_same (s := s0.stmt) (by rw [kind]; decide)] at kid
      exact ⟨ck, expr_own kid expr kids, rfl, rfl⟩
  · obtain ⟨_, rfl, _⟩ := stage_facts stage
    exact listed_own listed kids

/-- The row of a `let` the grammar derives has at most one child its expression
is read from. -/
theorem rowed_side {s : Tree} (derived : Each RootTypes.Derived s0.stmt) (rowed : Rowed f p s0 s)
    (kind : s.prod = "let_stmt") : (among letParts s.kids).length ≤ 1 := by
  have carries : SourceStarts.Carries (scopeAt f p.pos) s0.stmt s := by
    rcases rowed with ⟨_, _, rfl⟩ | ⟨_, m, moved, rfl⟩ | ⟨_, _, g, _, _, rfl⟩
    · exact .inl rfl
    · exact .inr ⟨m, moved, rfl⟩
    · exact absurd (show ("if_stmt" : String) = "let_stmt" from kind) (by decide)
  have kind := carries.prod.symm.trans kind
  obtain ⟨ks, eq⟩ := node_of kind (by decide)
  have here := derived.self
  rw [eq] at here
  rw [among_prods, carries.sides kind, ← among_prods, eq]
  exact few_kids (by decide) let_parts here

end Row

/-- No row of the point that begins at the statement's first row returns by the
self-tail transfer `e`. -/
def Ordinary (prm : RowParams) (src : Source) (f : SourceFn) (p : SourcePt) (s0 e : Tree) : Prop :=
  ∀ s, Rowed f p s0 s → s.prod = "return_stmt" → ¬ Transfers prm src f.name e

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

/-- A call of a function or of an instance that stands in a statement has an owed
call at the statement, at the row that evaluates its arguments. -/
theorem owed_of_written {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {c : SrcCode σ}
    (complete : missingCalls prm sp src c = []) {f : SourceFn} (hf : f ∈ src.fns) {pos : SPos} {s : Tree}
    (stands : stmtAt f.body pos = some s) {ck : List Tree} (mem : Tree.node "call" ck ∈ s.stmt.own)
    (named : (∃ n, resolveCall prm src (.node "call" ck) = .function n) ∨
      ∃ n, resolveCall prm src (.node "call" ck) = .external n) :
    ∃ p before info, (p, before, info) ∈ c.owedCalls ∧ p.fn = f.name ∧ p.pos = pos ∧
      (p.phase = 0 ∨ ((p.phase = guardCallPhase ∨ p.phase = afterPartMove) ∨ p.phase = 16) ∨ 20 ≤ p.phase) := by
  unfold missingCalls at complete
  obtain ⟨n, listed⟩ : ∃ n : String, (match resolveCall prm src (.node "call" ck) with
      | .function g => g
      | .external g => ((instanceAt prm f.name (.node "call" ck)).map (·.name)).getD g
      | _ => "") = n := ⟨_, rfl⟩
  have written := erased_all (fun o : SPt × List (Act σ) × CallInfo σ =>
      (({ o.1 with phase := if o.1.phase == guardCallPhase || o.1.phase == afterPartMove || o.1.phase == 16 || 20 ≤ o.1.phase then 0 else o.1.phase } : SPt),
        o.2.2.callee))
    (fun _ _ => rfl) _ _ complete (({ fn := f.name, pos } : SPt), n) (by
      refine List.mem_flatMap.2 ⟨f, hf, List.mem_flatMap.2 ⟨pos, mem_bodyPositions stands, ?_⟩⟩
      simp only [stands]
      refine List.mem_filterMap.2 ⟨_, mem, ?_⟩
      rcases named with ⟨_, named⟩ | ⟨_, named⟩ <;> rw [named] at listed <;> simp [named, Tree.prod, listed])
  obtain ⟨⟨p, before, info⟩, listed, eq⟩ := written
  have eq := (Prod.mk.inj eq).1
  have fnEq : p.fn = f.name := congrArg SPt.fn eq
  have posEq : p.pos = pos := congrArg SPt.pos eq
  have phaseEq : (if p.phase == guardCallPhase || p.phase == afterPartMove || p.phase == 16 || 20 ≤ p.phase then 0 else p.phase) = 0 := congrArg SPt.phase eq
  refine ⟨p, before, info, listed, fnEq, posEq, ?_⟩
  split at phaseEq
  · rename_i either
    exact .inr ((Bool.or_eq_true_iff.1 either).imp
      (fun h => (Bool.or_eq_true_iff.1 h).imp (fun h => (Bool.or_eq_true_iff.1 h).imp eq_of_beq eq_of_beq) eq_of_beq)
      of_decide_eq_true)
  · exact .inl phaseEq

/-! ## The row and its edge -/

section Callee

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {caller : String}
  {marked : Bool} {e : Tree} {name : String}

/-- An expression that calls a declared function is a call of it. -/
theorem names_declared (names : Names prm src caller marked e name) {dc : DeclaredCall σ}
    (h : declaredCall? prm sp src caller e = some dc) : marked = false ∧ dc.callee = name := by
  obtain ⟨ck, kids, mark, resolved⟩ := names
  have one : ∀ {ck' : List Tree}, e.kids = [.node "call" ck'] → ck = ck' := fun kids' => by
    rw [kids] at kids'
    simpa using kids'
  rcases declared_cases h with ⟨g, as, d, call, _, rfl⟩ | ⟨t, as, d, _, inst, _, rfl⟩ |
    ⟨ck', _, _, _, _, _, kids', _, callee', _⟩
  · unfold callOf at call
    split at call
    · rename_i ck' kids'
      obtain rfl := one kids'
      split at call
      · cases call
      · rename_i marks
        obtain ⟨_, plain⟩ : hasLeaf ck "musttail" = false ∧ hasLeaf ck "spawn" = false := by simpa using marks
        rcases resolved with callee | ⟨_, _, callee, _⟩
        · simp only [callee] at call
          obtain ⟨g', found, eq⟩ := Option.map_eq_some_iff.1 call
          cases eq
          exact ⟨mark.symm.trans plain, by simpa using List.find?_some found⟩
        · simp [callee] at call
    · cases call
  · obtain ⟨ck', n, kids', plain, callee', at_⟩ := instance_shape inst
    obtain rfl := one kids'
    rcases resolved with callee | ⟨_, t', _, at', rfl⟩
    · rw [callee] at callee'
      cases callee'
    · rw [at_] at at'
      cases at'
      exact ⟨mark.symm.trans plain, rfl⟩
  · obtain rfl := one kids'
    rcases resolved with callee | ⟨_, _, callee, _⟩ <;> · rw [callee] at callee'; cases callee'

/-- A call an edge makes has no mark of a self-tail transfer. -/
theorem declared_unmarked {ck : List Tree} (kids : e.kids = [.node "call" ck]) {dc : DeclaredCall σ}
    (h : declaredCall? prm sp src caller e = some dc) : hasLeaf ck "musttail" = false := by
  cases mark : hasLeaf ck "musttail" with
  | false => rfl
  | true => simp [declaredCall?, callOf, instanceOf?, kids, mark] at h

/-- The original list element names a declared call even when the row
uses temporary bindings for moved operands. -/
theorem listed_declared {scope : List (String × String)} {s : Tree} {i : Nat} {second : Bool}
    {dc : DeclaredCall σ}
    (listed : listedExpr scope (s.kids.filter (·.prod == "expr")) i second = some e)
    (resolved : (∃ entry args, Enters prm src caller false e entry args) ∨
      ∃ fn, CallsHost prm src caller e fn)
    (decl : declaredCall? prm sp src caller e = some dc) :
    ∃ x, (s.kids.filter (·.prod == "expr"))[i]? = some x ∧ (declaredCall? prm sp src caller x).isSome = true := by
  obtain ⟨ck, kids, spawn, source⟩ : ∃ ck, e.kids = [.node "call" ck] ∧ hasLeaf ck "spawn" = false ∧
      ((∃ n g, resolveCall prm src (.node "call" ck) = .function n ∧ src.fn? n = some g) ∨
       ∃ n t, resolveCall prm src (.node "call" ck) = .external n ∧ instanceAt prm caller (.node "call" ck) = some t) := by
    rcases resolved with ⟨_, _, ck, kids, ⟨mark, _⟩, origin⟩ | ⟨_, ck, n, t, _, _, kids, mark, callee, target, _⟩
    · refine ⟨ck, kids, mark, ?_⟩
      rcases origin with ⟨n, g, callee, found, _⟩ | ⟨n, t, callee, inst, _⟩
      · exact .inl ⟨n, g, callee, found⟩
      · exact .inr ⟨n, t, callee, inst⟩
    · exact ⟨ck, kids, mark, .inr ⟨n, t, callee, target⟩⟩
  obtain ⟨x, ck0, there, original, same, tail⟩ := listed_original listed kids
  refine ⟨x, there, ?_⟩
  have ordinary := tail.symm.trans (declared_unmarked kids decl)
  have unmarked := same.1.symm.trans spawn
  have path : resolveCall prm src (.node "call" ck0) = resolveCall prm src (.node "call" ck) := by
    simp only [resolveCall, Tree.kids, same.2]
  have declared := declared_of decl
  rcases source with ⟨n, g, callee, found⟩ | ⟨n, t, callee, inst⟩
  · have names : Names prm src caller false e n := ⟨ck, kids, spawn, .inl callee⟩
    have named : g.name = n := by simpa using List.find?_some found
    rw [(names_declared names decl).2] at declared
    simp [declaredCall?, callOf, original, ordinary, unmarked, path, callee, found, named, declared]
  · have names : Names prm src caller false e t.name :=
      ⟨ck, kids, spawn, .inr ⟨n, t, callee, inst, rfl⟩⟩
    have target : instanceAt prm caller (.node "call" ck0) = some t := same.target.symm.trans inst
    rw [(names_declared names decl).2] at declared
    simp [declaredCall?, callOf, instanceOf?, original, ordinary, unmarked, path, callee, target, declared]

/-- An expression that starts a call starts one of the function or the instance
it names. -/
theorem names_started (names : Names prm src caller marked e name) {callee : String} {as : List (String × Tree)}
    (h : startedCall? prm src caller e = some (callee, as)) : marked = true ∧ callee = name := by
  obtain ⟨ck, kids, mark, resolved⟩ := names
  have one : ∀ {ck' : List Tree}, e.kids = [.node "call" ck'] → ck = ck' := fun kids' => by
    rw [kids] at kids'
    simpa using kids'
  rcases started_cases h with ⟨g, spawned, rfl⟩ | ⟨t, ts, _, inst, rfl, _⟩
  · obtain ⟨ck', call⟩ := spawnOf_marked spawned
    obtain ⟨kids', marks⟩ := spawnCall_shape call
    obtain rfl := one kids'
    unfold spawnOf at spawned
    simp only [call] at spawned
    rcases resolved with callee | ⟨_, _, callee, _⟩
    · simp only [callee] at spawned
      obtain ⟨g', found, eq⟩ := Option.map_eq_some_iff.1 spawned
      cases eq
      exact ⟨mark.symm.trans marks, by simpa using List.find?_some found⟩
    · simp [callee] at spawned
  · obtain ⟨ck', n, kids', marks, callee', at_⟩ := startInstance_shape inst
    obtain rfl := one kids'
    rcases resolved with callee | ⟨_, t', _, at', rfl⟩
    · rw [callee] at callee'
      cases callee'
    · rw [at_] at at'
      cases at'
      exact ⟨mark.symm.trans marks, rfl⟩

end Callee

/-- The statement whose first row a position's row is and its phase are one,
where neither is the whole of an atomic statement. -/
theorem rowed_same {f : SourceFn} {p q : SourcePt} {s0 s s' : Tree} (pos : q.pos = p.pos) (h : Rowed f p s0 s)
    (h' : Rowed f q s0 s') (plain : s.prod ≠ "atomic_stmt") (plain' : s'.prod ≠ "atomic_stmt") :
    s' = s ∧ q.phase = p.phase := by
  unfold Rowed at h h'
  rw [pos] at h'
  rcases h with ⟨ph, none_, rfl⟩ | ⟨ph, ⟨m, some_, rfl⟩⟩ | ⟨ph, kind, g, found, _, rfl⟩ <;>
    rcases h' with ⟨ph', none_', rfl⟩ | ⟨ph', ⟨m', some_', rfl⟩⟩ | ⟨ph', kind', g', found', _, rfl⟩
  · exact ⟨rfl, ph'.trans ph.symm⟩
  · rw [none_] at some_'
    cases some_'
  · exact (plain kind').elim
  · rw [some_] at none_'
    cases none_'
  · rw [some_] at some_'
    cases some_'
    exact ⟨rfl, ph'.trans ph.symm⟩
  · exact (plain ((Formed.partMove_prod some_).trans kind')).elim
  · exact (plain' kind).elim
  · exact (plain' ((Formed.partMove_prod some_').trans kind)).elim
  · rw [found] at found'
    cases found'
    exact ⟨rfl, ph'.trans ph.symm⟩

/-- An expression a start evaluates is of no return. -/
theorem start_ordinary {prm : RowParams} {src : Source} {f : SourceFn} {p : SourcePt} {s0 s e : Tree}
    (rowed : Rowed f p s0 s) (start : RowStart s e) : Ordinary prm src f p s0 e := by
  intro s' rowed' kind
  obtain rfl := (rowed_same rfl rowed rowed' (rowCall_plain start.call) (by rw [kind]; decide)).1
  cases start with
  | bound is => simp [kind] at is
  | alone is => simp [kind] at is

/-- A return's row evaluates a sole expression. -/
theorem returned_sole {s e : Tree} (kind : s.prod = "return_stmt") (at_ : RowCall s e) :
    s.kids.filter (·.prod == "expr") = [e] := by
  cases at_ with
  | returned _ exprs => exact exprs
  | tested other => rcases other with other | other | other | other <;> simp [kind] at other
  | tuple other => simp [kind] at other
  | value other => simp [kind] at other
  | bound other => simp [kind] at other
  | passed other => simp [kind] at other
  | assigned other => simp [kind] at other
  | given other => simp [kind] at other
  | alone other => simp [kind] at other

/-- A result list has more than the one expression such a row evaluates. -/
theorem stage_sole {prm : RowParams} {src : Source} {caller : String} {f : SourceFn} {p : SourcePt} {s0 s e : Tree}
    {ph i : Nat} {es : List Tree} {second : Bool} (rewritten : Rewritten f p s0 s) (at_ : RowCall s e)
    (stage : listStage? prm src caller s0.stmt ph = some (es, i, second)) : False := by
  obtain ⟨returns, rfl, many, _⟩ := stage_facts stage
  rcases rewritten with ⟨_, rfl⟩ | ⟨m, moved, rfl⟩
  · rw [returned_sole returns at_] at many
    exact absurd many (by simp)
  · have kindM : m.stmt.prod = "return_stmt" := (Formed.partMove_prod moved).trans returns
    obtain ⟨e0, _, only, _⟩ := moved_return moved returns (returned_sole kindM at_)
    rw [only] at many
    exact absurd many (by simp)

theorem stage_rowed {prm : RowParams} {src : Source} {caller : String} {f : SourceFn} {p : SourcePt} {s0 s e : Tree}
    {ph i : Nat} {es : List Tree} {second : Bool} (rowed : Rowed f p s0 s) (at_ : RowCall s e)
    (stage : listStage? prm src caller s0.stmt ph = some (es, i, second)) : False :=
  stage_sole (rewritten_of_row rowed (rowed_plain rowed fun guard =>
    absurd (guard.2.symm.trans (stage_facts stage).1) (by decide))) at_ stage

/-- The row of a transfer's edge neither calls a function whose return resumes
it nor calls the host. -/
theorem tail_row {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn}
    {p : SourcePt} {s0 : Tree} {ed : SymEdge σ} {act : ActId} (tail : TailEdge prm sp src f p s0 ed)
    (caller : p.caller = none) (fn_ : src.fn? p.fn = some f) (named : p.fn = f.name)
    (stands : stmtAt f.body p.pos = some s0) :
    RowFinishes (fun c => match c with | .call .. => False | .host .. => False | _ => True)
      (sourceRowOf prm src posInfo p act) := by
  obtain ⟨stage, s, _, _, _, rowed, _, _, _, _, kind, outside, iff, _, e, _, _, _, _, _, sole, made, _⟩ := tail
  have args := (declared_tail made).2.2.2
  have transfers := tail_transfers args
  have phase : (p.phase = 0 ∨ TransferAt prm src f p s0) ∨ laterAt s0.stmt.prod p.phase = true ∨
      p.phase = afterPartMove ∧ (partMove? (scopeAt f p.pos) s0.stmt).isSome = true ∨ AtGuard p s0.stmt := by
    rcases rowed with ⟨⟨zero, _⟩ | ⟨eleven, m, moved, _⟩ | ⟨guard, _⟩, other⟩ | ⟨joined, rewritten⟩
    · exact .inl (.inl zero)
    · exact .inr (.inr (.inl ⟨eleven, by rw [moved]; rfl⟩))
    · exact (other guard).elim
    · exact .inl (.inr ⟨joined, outside, iff.1 joined, s, e, _, rewritten, kind, sole, args⟩)
  have other : p.phase ≠ guardCallPhase := by
    rcases rowed with ⟨_, other⟩ | ⟨joined, _⟩
    · exact other
    · rw [joined]
      decide
  have placed : ∀ {e'}, Placed prm src f p s0 e' → e' = e := by
    rintro e' (⟨s', rowed', at_⟩ | ⟨es, i, second, stage', _⟩)
    · obtain rfl := rewritten_same rfl rowed.rewritten (rewritten_of_row rowed' other)
      exact rowCall_same (fun is => absurd (kind.symm.trans is) (by decide)) at_ (.returned kind sole)
    · rw [stage] at stage'
      cases stage'
  refine (sourceRow_fired caller fn_ named stands fun _ => phase).mono fun c h => ?_
  cases c with
  | call entry args dests resume =>
    obtain ⟨e', enters, at_⟩ := h
    exact enters.plain (n := f.name) (by rw [placed at_]; exact transfers)
  | host fn args waits dest writes next =>
    obtain ⟨e', calls, at_⟩ := h
    exact calls.plain (n := f.name) (by rw [placed at_]; exact transfers)
  | _ => exact True.intro

theorem point_ext : ∀ {p q : SourcePt}, p.fn = q.fn → p.pos = q.pos → p.phase = q.phase → p.caller = q.caller →
    p = q
  | ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, rfl, rfl, rfl, rfl => rfl

section Source

variable {R : Reader} {src : SourceProgram}

/-- What the symbolic code says at the point `p` of a row that calls the function
or the instance `name`, or starts it where `marked`: the callee is given `info`,
by the acts `before`. -/
def Gives (R : Reader) (src : SourceProgram) (p : SourcePt) (marked : Bool) (name : String) : Prop :=
  ∃ before info, CallEdges.Given (R.stateParams src) before info ∧
    info.callee = name ∧ (SPt.of p, before, info) ∈ (R.symbolic src).owedCalls ∧
    (marked = false ∧ (∃ q after, SymCode.into (R.symbolic src) q = .continuation (SPt.of p) before info after) ∨
      marked = true ∧ (SPt.of p, before, info) ∈ (R.symbolic src).starts)

/-- A stage of a result list whose expression is a call: the edge the point goes
on by has it. -/
theorem staged_given (accepts : R.Accepts src) (reads : R.Reads src) {p : SourcePt} (caller : p.caller = none)
    {st : State (R.setting src)} (state : R.stateAt src (SPt.of p) = some st)
    {f : SourceFn} (hf : f ∈ (R.source src).fns) (named : p.fn = f.name) {s0 : Tree}
    (stands : stmtAt f.body p.pos = some s0) {es : List Tree} {i : Nat} {second : Bool}
    (stage : listStage? (R.params src) (R.source src) f.name s0.stmt p.phase = some (es, i, second)) {e : Tree}
    (listed : listedExpr (scopeAt f p.pos) es i second = some e) {name : String}
    (names : Names (R.params src) (R.source src) f.name false e name) : Gives R src p false name := by
  obtain ⟨g, hg, named', s1, _, e0, he0, at0⟩ := point_edge accepts reads caller state
  obtain rfl : g = f := Formed.same_of_nodup_map reads.functionKeys g hg f hf (named'.symm.trans named)
  subst at0
  obtain ⟨_, call, has⟩ := symEdges_stage stands stage (edge_from he0).1
  obtain ⟨c, called⟩ := Option.isSome_iff_exists.1 (Option.isSome_iff_ne_none.2 (has e name listed names))
  obtain ⟨e', dc, listed', made, given⟩ := call c called
  obtain rfl := Option.some.inj (listed.symm.trans listed')
  obtain ⟨q, after, into, mem⟩ := edge_into accepts reads hg he0 called
  refine ⟨_, _, ⟨_, _, _, _, dc, given⟩, given.callee.trans (names_declared names made).2, List.mem_append_left _
    (List.mem_filter.2 ⟨mem, ?_⟩), .inl ⟨rfl, q, after, into⟩⟩
  have phase : e0.src.phase = 0 ∨ 20 ≤ e0.src.phase := by
    unfold listStage? at stage
    repeat' split at stage
    all_goals first
      | (cases stage; done)
      | exact .inl (by assumption)
      | exact .inr (by assumption)
      | (simp at stage; done)
  rw [SPt.of_plain caller]
  show (e0.src.phase != 5) = true
  refine bne_iff_ne.2 fun five => ?_
  rw [five] at phase
  exact absurd phase (by decide)

/-- Every owed call at this position belongs to the expression the row
evaluates. In particular the callee does not depend on which edge was listed. -/
theorem placed_listed (reads : R.Reads src) {p : SourcePt} (caller : p.caller = none)
    {f : SourceFn} (hf : f ∈ (R.source src).fns) (named : p.fn = f.name) {s0 : Tree}
    (stands : stmtAt f.body p.pos = some s0) {e : Tree}
    (placed : ∃ s, Rowed f p s0 s ∧ RowCall s e) (plain : Ordinary (R.params src) (R.source src) f p s0 e)
    {p' : SPt} {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    (listed : (p', before, info) ∈ (R.symbolic src).owedCalls) (fn' : p'.fn = f.name) (pos' : p'.pos = p.pos) :
    p' = SPt.of p ∧ ∃ s, Rowed f p s0 s ∧
      ((∃ dc q after, SymCode.into (R.symbolic src) q = .continuation (SPt.of p) before info after ∧
          declaredCall? (R.params src) (R.stateParams src) (R.source src) f.name e = some dc ∧
          GivenBy (R.params src) (R.source src) (callNames f p s0) (callPlaces (R.params src) (R.source src) f p s0)
            (R.stateParams src) dc before info) ∨
        ∃ args, (SPt.of p, before, info) ∈ (R.symbolic src).starts ∧
          CallEdges.Given (R.stateParams src) before info ∧ RowStart s e ∧
          startedCall? (R.params src) (R.source src) f.name e = some (info.callee, args)) := by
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
  obtain ⟨s, rowed, at_⟩ := placed
  rcases symEdges_sited stands' here has with ⟨_, s', _, _, _, rowed', _, _, _, _, kind', _, _, _, y, dc, _, _, _, _, sole, made, _⟩ |
      ⟨five, noStart, _⟩ |
      ⟨stage, s', _, _, rowed', reading, ⟨_, names', _⟩, x, sited, startEq, callEq, actsEq⟩ |
      ⟨es, i, second, stage⟩
  · exfalso
    have kind0 : s0.stmt.prod = "return_stmt" := rowed'.rewritten.carries.prod.symm.trans kind'
    obtain rfl := rewritten_same posEq (rewritten_of_row rowed (rowed_plain rowed fun guard =>
      absurd (guard.2.symm.trans kind0) (by decide))) rowed'.rewritten
    obtain rfl : e = y := by simpa using (returned_sole kind' at_).symm.trans sole
    exact plain _ rowed kind' (tail_transfers (declared_tail made).2.2.2)
  · rcases kind with ⟨_, phase, _⟩ | ⟨_, started⟩
    · exact absurd (by rw [lies]; exact five) phase
    · rw [noStart] at started
      cases started
  -- The edge's own call or start, as the edges of the statement's row say it.
  · have edgeCall : ∀ c, e'.call = some c → ∃ dc, Making (R.params src) (R.stateParams src) (R.source src) f'.name s' dc ∧
        GivenBy (R.params src) (R.source src) (callNames f' e'.src s0)
          (callPlaces (R.params src) (R.source src) f' e'.src s0) (R.stateParams src) dc e'.acts c.info := by
      intro c called
      rw [called] at callEq
      obtain ⟨c', called', infoEq⟩ := Option.map_eq_some_iff.1 callEq
      rcases sited.1 c' called' with ⟨five, _⟩ | ⟨_, dc, making, given⟩
      · cases five
      · rw [actsEq (by rw [called]; exact Option.some_ne_none _), infoEq] at given
        obtain ⟨e, at_, read⟩ := making
        have made := given.given reading.2 ⟨e, at_, read⟩
        rw [names'.names, reading.1] at made
        exact ⟨dc, ⟨e, at_, read⟩, made⟩
    have plain' : s'.prod ≠ "atomic_stmt" := by
      rcases kind with ⟨_, _, _, c, called, _⟩ | ⟨_, started⟩
      · obtain ⟨_, ⟨y, aty, _⟩, _⟩ := edgeCall c called
        exact rowCall_plain aty
      · obtain ⟨_, _, _, _, y, _, aty, _⟩ := sited.2 before info (startEq.trans started)
        exact rowCall_plain aty.call
    obtain ⟨rfl, phaseSame⟩ := rowed_same posEq rowed rowed' (rowCall_plain at_) plain'
    have point : e'.src = p := point_ext fnEq posEq phaseSame (edgeCaller.trans caller.symm)
    have one := rowed_side (stmt_derived reads hf stands) rowed
    have whole : p' = SPt.of p := by rw [← point, SPt.of_plain edgeCaller]; exact lies
    rw [whole] at kind
    rcases kind with ⟨into, _, acts, c, called, given⟩ | ⟨starts, started⟩
    · obtain ⟨dc, ⟨y, aty, made⟩, givenBy⟩ := edgeCall c called
      obtain rfl := rowCall_same one aty at_
      rw [← acts, ← given, point] at givenBy
      obtain ⟨q, after, into⟩ := into
      exact ⟨whole, _, rowed, .inl ⟨dc, q, after, into, made, givenBy⟩⟩
    · obtain ⟨_, given, _, _, y, as, aty, spawned⟩ := sited.2 before info (startEq.trans started)
      obtain rfl := rowCall_same one aty.call at_
      exact ⟨whole, _, rowed, .inr ⟨as, starts, given, aty, spawned⟩⟩
  · exact (stage_rowed rowed at_ stage).elim

/-- The call a row at the point `p` evaluates is one the symbolic code owes
there: the edge's call, which has no mark, or its start. -/
theorem placed_makes (accepts : R.Accepts src) (reads : R.Reads src) {p : SourcePt} (caller : p.caller = none)
    {f : SourceFn} (hf : f ∈ (R.source src).fns) (named : p.fn = f.name) {s0 : Tree}
    (stands : stmtAt f.body p.pos = some s0) {e : Tree} {ck : List Tree} {n : String}
    (kids : e.kids = [.node "call" ck])
    (resolved : resolveCall (R.params src) (R.source src) (.node "call" ck) = .function n ∨
      resolveCall (R.params src) (R.source src) (.node "call" ck) = .external n)
    (placed : ∃ s, Rowed f p s0 s ∧ RowCall s e) (plain : Ordinary (R.params src) (R.source src) f p s0 e) :
    ∃ s, Rowed f p s0 s ∧ ∃ before info, (SPt.of p, before, info) ∈ (R.symbolic src).owedCalls ∧
      ((∃ dc q after, SymCode.into (R.symbolic src) q = .continuation (SPt.of p) before info after ∧
          declaredCall? (R.params src) (R.stateParams src) (R.source src) f.name e = some dc ∧
          GivenBy (R.params src) (R.source src) (callNames f p s0) (callPlaces (R.params src) (R.source src) f p s0)
            (R.stateParams src) dc before info) ∨
        ∃ args, (SPt.of p, before, info) ∈ (R.symbolic src).starts ∧
          CallEdges.Given (R.stateParams src) before info ∧ RowStart s e ∧
          startedCall? (R.params src) (R.source src) f.name e = some (info.callee, args)) := by
  obtain ⟨ck0, own, same⟩ := Placed.own (prm := R.params src) (src := R.source src) (.inl placed) kids
  have alike : resolveCall (R.params src) (R.source src) (.node "call" ck0) =
      resolveCall (R.params src) (R.source src) (.node "call" ck) := by
    simp only [resolveCall, Tree.kids, same.2]
  obtain ⟨p', before, info, listed, fn', pos', -⟩ := owed_of_written accepts.complete.2.1 hf stands own
    (by rw [alike]; exact resolved.imp (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩)
  obtain ⟨rfl, s, rowed, given⟩ := placed_listed reads caller hf named stands placed plain listed fn' pos'
  exact ⟨s, rowed, before, info, listed, given⟩

theorem placed_given (accepts : R.Accepts src) (reads : R.Reads src) {p : SourcePt} (caller : p.caller = none)
    {st : State (R.setting src)} (state : R.stateAt src (SPt.of p) = some st)
    {f : SourceFn} (hf : f ∈ (R.source src).fns) (named : p.fn = f.name) {s0 : Tree}
    (stands : stmtAt f.body p.pos = some s0) {marked : Bool} {e : Tree} {name : String}
    (names : Names (R.params src) (R.source src) f.name marked e name)
    (placed : (∃ s, Rowed f p s0 s ∧ RowCall s e) ∨ marked = false ∧ ∃ es i second,
      listStage? (R.params src) (R.source src) f.name s0.stmt p.phase = some (es, i, second) ∧
        listedExpr (scopeAt f p.pos) es i second = some e)
    (plain : Ordinary (R.params src) (R.source src) f p s0 e) : Gives R src p marked name := by
  rcases placed with placed | ⟨rfl, es, i, second, stage, listed⟩
  case inr => exact staged_given accepts reads caller state hf named stands stage listed names
  obtain ⟨ck, kids, _, resolved⟩ := id names
  obtain ⟨_, res⟩ : ∃ n, resolveCall (R.params src) (R.source src) (.node "call" ck) = .function n ∨
      resolveCall (R.params src) (R.source src) (.node "call" ck) = .external n := by
    rcases resolved with own | ⟨n, _, ext, _⟩
    · exact ⟨_, .inl own⟩
    · exact ⟨n, .inr ext⟩
  obtain ⟨_, _, before, info, listed, ⟨dc, q, after, into, decl, given⟩ | ⟨_, starts, given, _, spawned⟩⟩ :=
    placed_makes accepts reads caller hf named stands kids res placed plain
  · obtain ⟨plain, callee⟩ := names_declared names decl
    exact ⟨before, info, ⟨_, _, _, _, dc, given⟩, given.callee.trans callee, listed, .inl ⟨plain, q, after, into⟩⟩
  · obtain ⟨marked_, callee⟩ := names_started names spawned
    exact ⟨before, info, given, callee, listed, .inr ⟨marked_, starts⟩⟩

/-- The particular symbolic call at a row that enters an activation uses
the declaration of the function or library instance entered. -/
theorem owed_enters (reads : R.Reads src) {p : SourcePt} (caller : p.caller = none)
    {f : SourceFn} (hf : f ∈ (R.source src).fns) (named : p.fn = f.name) {s0 : Tree}
    (stands : stmtAt f.body p.pos = some s0) {marked : Bool} {e : Tree} {entry : SourcePt}
    {args : List (String × Held)} (enters : Enters (R.params src) (R.source src) f.name marked e entry args)
    (placed : Placed (R.params src) (R.source src) f p s0 e) (plain : Ordinary (R.params src) (R.source src) f p s0 e)
    {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    (listed : (SPt.of p, before, info) ∈ (R.symbolic src).owedCalls) :
    EntryOf (R.params src) (R.source src) p.fn entry info.callee ∧
      CallEdges.Given (R.stateParams src) before info ∧
      ((marked = false ∧ ∃ q after, SymCode.into (R.symbolic src) q =
        .continuation (SPt.of p) before info after) ∨
       (marked = true ∧ (SPt.of p, before, info) ∈ (R.symbolic src).starts)) := by
  obtain ⟨name, names, at_⟩ := enters.names
  have entered : EntryOf (R.params src) (R.source src) p.fn entry name := named ▸ at_
  rcases placed with placed | ⟨es, i, second, stage, expr⟩
  · obtain ⟨_, _, _, ⟨dc, q, after, into, made, given⟩ | ⟨_, starts, given, _, spawned⟩⟩ :=
      placed_listed reads caller hf named stands placed plain listed (by rw [SPt.of_plain caller]; exact named)
        (by rw [SPt.of_plain caller])
    · obtain ⟨plain, callee⟩ := names_declared names made
      exact ⟨by rw [given.callee, callee]; exact entered, ⟨_, _, _, _, dc, given⟩, .inl ⟨plain, q, after, into⟩⟩
    · obtain ⟨start, callee⟩ := names_started names spawned
      exact ⟨by rw [callee]; exact entered, given, .inr ⟨start, starts⟩⟩
  · obtain ⟨g, hg, ed, mem, lies, kind⟩ := owed_edge reads listed
    obtain ⟨here, edgeFn, edgeCaller⟩ := edge_from mem
    rw [SPt.of_plain caller, SPt.of_plain edgeCaller] at lies
    have point : p = ed.src := point_ext (congrArg SPt.fn lies) (congrArg SPt.pos lies)
      (congrArg SPt.phase lies) (caller.trans edgeCaller.symm)
    subst p
    obtain rfl : g = f := Formed.same_of_nodup_map reads.functionKeys g hg f hf (edgeFn.symm.trans named)
    obtain ⟨none_, call, _⟩ := symEdges_stage stands stage here
    rcases kind with ⟨into, _, acts, c, called, eq⟩ | ⟨_, started⟩
    · obtain ⟨e', dc, expr', made, given⟩ := call c called
      obtain rfl := Option.some.inj (expr.symm.trans expr')
      obtain ⟨plain, callee⟩ := names_declared names made
      rw [← acts, ← eq] at given
      exact ⟨by rw [given.callee, callee]; exact entered, ⟨_, _, _, _, dc, given⟩, .inl ⟨plain, into⟩⟩
    · rw [none_] at started
      cases started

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

/-- An owed call listed at the position of a transfer's row is that transfer's:
at its point, with a continuation for the logical return, on an edge that ends
its activation and after which only roots leave. The listed point can be
given by its phase, or by whether the function's calls are joined first. The
arguments use the scope of the row, including the bindings left by a part move. -/
theorem transfer_edge (reads : R.Reads src) {p : SourcePt} (caller : p.caller = none)
    {f : SourceFn} (hf : f ∈ (R.source src).fns) (named : p.fn = f.name) {s0 s : Tree}
    (stands : stmtAt f.body p.pos = some s0) (rowed : TransferRow f p s0 s) (kind : s.prod = "return_stmt")
    {e : Tree} (at_ : RowCall s e) (transfers : Transfers (R.params src) (R.source src) f.name e)
    {p' : SPt} {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    (listed : (p', before, info) ∈ (R.symbolic src).owedCalls) (fn' : p'.fn = f.name) (pos' : p'.pos = p.pos)
    (phase' : p'.phase = p.phase ∨ (p.phase = 16 ↔ startsWhole f.body = true)) :
    p' = SPt.of p ∧ info.callee = f.name ∧
      (∃ q after, SymCode.into (R.symbolic src) q = .continuation (SPt.of p) before info after) ∧
      (∃ dc, declaredTail? (R.params src) (R.stateParams src) (R.source src) f e = some dc ∧
        GivenBy (R.params src) (R.source src) (rowNames f p.pos s0)
          (selectedReferent ((R.params src).storage (R.source src)) f p.pos) (R.stateParams src) dc before info) ∧
      ∃ ed ∈ exitEdges (R.params src) (R.stateParams src) (R.source src) f, ed.src = p ∧ before = ed.acts ∧
        ∃ c, ed.call = some c ∧ info = c.info ∧ ∀ x ∈ c.after, ∃ root, x = .leave root := by
  obtain ⟨f', hf', e', he', lies, kind'⟩ := owed_edge reads listed
  obtain ⟨here, edgeFn, edgeCaller⟩ := edge_from he'
  rw [SPt.of_plain edgeCaller] at lies
  have fnEq : e'.src.fn = p.fn := by rw [named, ← fn', lies]
  have posEq : e'.src.pos = p.pos := by rw [← pos', lies]
  have phaseEq : p'.phase = e'.src.phase := by rw [lies]
  obtain rfl : f' = f := Formed.same_of_nodup_map reads.functionKeys f' hf' f hf
    (edgeFn.symm.trans (fnEq.trans named))
  have has : e'.call ≠ none ∨ e'.start ≠ none := by
    rcases kind' with ⟨_, _, _, c, called, _⟩ | ⟨_, started⟩
    · exact .inl (by rw [called]; exact Option.some_ne_none _)
    · exact .inr (by rw [started]; exact Option.some_ne_none _)
  have stands' : stmtAt f'.body e'.src.pos = some s0 := by rw [posEq]; exact stands
  rcases symEdges_sited stands' here has with
      ⟨_, s', _, _, _, rowed', place, measure, names', _, _, _, joins, noStart, y, dc, c, _, _, _, sole, made, called, read, ends, leaves⟩ |
      ⟨five, noStart, _⟩ | ⟨_, s', _, _, rowed', _, _, _, sited, startEq, callEq, _⟩ | ⟨es, i, second, stage⟩
  · obtain rfl := rewritten_same posEq rowed.rewritten rowed'.rewritten
    obtain rfl : e = y := by simpa using (returned_sole kind at_).symm.trans sole
    have phaseSame : e'.src.phase = p.phase := by
      rcases phase' with same | same
      · exact phaseEq.symm.trans same
      · by_cases starts : startsWhole f'.body = true
        · rw [same.2 starts, joins.2 starts]
        · have first := rowed.resolve_right fun h => starts (same.1 h.1)
          have first' := rowed'.resolve_right fun h => starts (joins.1 h.1)
          exact (rowed_same posEq first.1 first'.1 (by rw [kind]; decide) (by rw [kind]; decide)).2
    have point : e'.src = p := point_ext fnEq posEq phaseSame (edgeCaller.trans caller.symm)
    have whole : p' = SPt.of p := by rw [← point, SPt.of_plain edgeCaller]; exact lies
    rcases kind' with ⟨into, _, acts, c', called', eq⟩ | ⟨_, started⟩
    · obtain rfl := Option.some.inj (called.symm.trans called')
      have given := given_of measure (declared_tail made).1 read
      rw [names'.names, place, ← acts, ← eq, posEq] at given
      rw [whole] at into
      have ending : e' ∈ exitEdges (R.params src) (R.stateParams src) (R.source src) f' := by
        refine he'.resolve_left fun live => ?_
        have mem := (List.mem_filter.1 live).1
        rw [fnEdges_eq] at mem
        have none_ := (List.mem_filter.1 mem).2
        rw [ends] at none_
        cases none_
      exact ⟨whole, given.callee.trans (declared_tail made).2.1, into, ⟨dc, made, given⟩, e', ending, point, acts,
        c, called, eq, leaves⟩
    · rw [noStart] at started
      cases started
  · rcases kind' with ⟨_, phase, _⟩ | ⟨_, started⟩
    · exact absurd (phaseEq.trans five) phase
    · rw [noStart] at started
      cases started
  · exfalso
    have kind0 : s0.stmt.prod = "return_stmt" := rowed.rewritten.carries.prod.symm.trans kind
    obtain rfl := rewritten_same posEq rowed.rewritten (rewritten_of_row rowed' (rowed_plain rowed' fun guard =>
      absurd (guard.2.symm.trans kind0) (by decide)))
    rcases kind' with ⟨_, _, _, c, called, _⟩ | ⟨_, started⟩
    · rw [called] at callEq
      obtain ⟨c', called', _⟩ := Option.map_eq_some_iff.1 callEq
      rcases sited.1 c' called' with ⟨five, _⟩ | ⟨_, dc, ⟨y, aty, made⟩, _⟩
      · cases five
      · obtain rfl := rowCall_same (fun is => by simp [kind] at is) aty at_
        obtain ⟨ck, kids, marked, _⟩ := transfers
        rw [declared_unmarked kids made] at marked
        cases marked
    · obtain ⟨_, _, ⟨_, _, _, _, start, _⟩, _⟩ := sited.2 before info (startEq.trans started)
      cases start with
      | bound is => simp [kind] at is
      | alone is => simp [kind] at is
  · exact (stage_sole rowed.rewritten at_ stage).elim

/-- The owed call at a transfer has a continuation for the logical return, and
passes the operands of the transfer. -/
theorem transfer_listed (reads : R.Reads src) {p : SourcePt} (caller : p.caller = none)
    {f : SourceFn} (hf : f ∈ (R.source src).fns) (named : p.fn = f.name) {s0 s : Tree}
    (stands : stmtAt f.body p.pos = some s0) (rowed : TransferRow f p s0 s) (kind : s.prod = "return_stmt")
    {e : Tree} (at_ : RowCall s e) (transfers : Transfers (R.params src) (R.source src) f.name e)
    {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    (listed : (SPt.of p, before, info) ∈ (R.symbolic src).owedCalls) :
    info.callee = f.name ∧
      (∃ q after, SymCode.into (R.symbolic src) q = .continuation (SPt.of p) before info after) ∧
      ∃ dc, declaredTail? (R.params src) (R.stateParams src) (R.source src) f e = some dc ∧
        GivenBy (R.params src) (R.source src) (rowNames f p.pos s0)
          (selectedReferent ((R.params src).storage (R.source src)) f p.pos) (R.stateParams src) dc before info :=
  have edge := transfer_edge reads caller hf named stands rowed kind at_ transfers listed
    (by rw [SPt.of_plain caller]; exact named) (by rw [SPt.of_plain caller]) (.inl (by rw [SPt.of_plain caller]))
  ⟨edge.2.1, edge.2.2.1, edge.2.2.2.1⟩

/-- Keep the expression's token when moving from evaluation to the target table. -/
def EntryAt (prm : RowParams) (src : Source) (p entry : SourcePt) (name : String) (args : List (String × Held)) : Prop :=
  (∃ g ∈ src.fns, entry = entryOf g ∧ g.name = name) ∨
    ∃ offset t, prm.target p.fn offset = some t ∧ t.kind = .supplied entry ∧ t.name = name ∧
      t.Binds args ∧ ∃ path, AtToken prm src p offset path

theorem EntryAt.forget {prm : RowParams} {source : Source} {p entry : SourcePt} {name : String}
    {args : List (String × Held)} (h : EntryAt prm source p entry name args) : EntryOf prm source p.fn entry name := by
  rcases h with own | ⟨offset, t, target, kind, eq, _⟩
  · exact .inl own
  · exact .inr ⟨offset, t, target, kind, eq⟩

theorem entry_at {prm : RowParams} {source : Source} {p entry : SourcePt} {f : SourceFn}
    {s e : Tree} {marked : Bool} (found : source.fn? p.fn = some f) (named : p.fn = f.name)
    (stmt : stmtAt f.body p.pos = some s) (placed : Placed prm source f p s e)
    {args : List (String × Held)} (enters : Enters prm source f.name marked e entry args) :
    ∃ name, Names prm source f.name marked e name ∧ EntryAt prm source p entry name args := by
  obtain ⟨ck, kids, ⟨mark, _⟩, ⟨n, g, callee, fn, point⟩ | ⟨n, t, callee, inst, kind, binds⟩⟩ := enters
  · have eq : g.name = n := by simpa using List.find?_some fn
    exact ⟨n, ⟨ck, kids, mark, .inl callee⟩, .inl ⟨g, List.mem_of_find?_eq_some fn, point, eq⟩⟩
  · obtain ⟨tok, token, target⟩ := Option.bind_eq_some_iff.mp inst
    obtain ⟨c, which, first⟩ := Option.bind_eq_some_iff.mp token
    rw [← named] at target
    exact ⟨t.name, ⟨ck, kids, mark, .inr ⟨n, t, callee, inst, rfl⟩⟩,
      .inr ⟨tok.start, t, target, kind, rfl, binds, _, f, s, e, ck, c, tok, found, stmt, placed, kids,
        which, first, rfl, rfl⟩⟩

/-- A row of an accepted source at a point the program reaches that begins an
activation enters a function of the source or a library definition, and the
symbolic code gives what the callee is given: at a continuation of the point for a
call, and among the starts there for a start. A transfer uses the enclosing function’s declaration. -/
theorem row_begins_at (accepts : R.Accepts src) (reads : R.Reads src) {p : SourcePt} (caller : p.caller = none)
    {st : State (R.setting src)} (state : R.stateAt src (SPt.of p) = some st) {act : ActId} {reach : StrandReach}
    {store store' : Store} {events : List RowEvent} {ctl : Control SourcePt}
    (ran : execRow reach (sourceRowOf (R.params src) (R.source src) posInfo p act) store [] = .ok store' events ctl) :
    match ctl with
    | .call entry args _ _ => ∃ name, EntryAt (R.params src) (R.source src) p entry name args ∧ Gives R src p false name
    | .start entry args _ _ _ => ∃ name, EntryAt (R.params src) (R.source src) p entry name args ∧ Gives R src p true name
    | .tail entry .. => ∃ name, EntryOf (R.params src) (R.source src) p.fn entry name ∧ Gives R src p false name
    | _ => True := by
  obtain ⟨f, hf, named, s0, stands, fired⟩ := row_fired accepts reads caller state ran
  cases ctl with
  | call entry args dests resume =>
    obtain ⟨e, enters, placed⟩ := fired
    obtain ⟨name, names, at_⟩ := entry_at (p := p) (by rw [named]; exact found_fn reads hf) named stands placed enters
    exact ⟨name, at_, placed_given accepts reads caller state hf named stands names (placed.imp id (⟨rfl, ·⟩))
      fun _ _ _ => enters.plain⟩
  | start entry args dest next walk =>
    obtain ⟨e, enters, s, rowed, start⟩ := fired
    obtain ⟨name, names, at_⟩ := entry_at (p := p) (by rw [named]; exact found_fn reads hf) named stands
      (.inl ⟨s, rowed, start.call⟩) enters
    exact ⟨name, at_, placed_given accepts reads caller state hf named stands names
      (.inl ⟨s, rowed, start.call⟩) (start_ordinary rowed start)⟩
  | tail entry args rel =>
    obtain ⟨point, s, e, rowed, joins, kind, at_, transfers⟩ := fired
    obtain ⟨ck, kids, _, resolved⟩ := id transfers
    obtain ⟨ck0, own, same⟩ := rowCall_own rowed.rewritten.carries at_ kids
    have alike : resolveCall (R.params src) (R.source src) (.node "call" ck0) =
        resolveCall (R.params src) (R.source src) (.node "call" ck) := by
      simp only [resolveCall, Tree.kids, same.2]
    obtain ⟨p', before, info, listed, fn', pos', -⟩ := owed_of_written accepts.complete.2.1 hf stands own
      (.inl ⟨_, alike.trans resolved⟩)
    obtain ⟨rfl, callee, into, ⟨dc, _, given⟩, _⟩ :=
      transfer_edge reads caller hf named stands rowed kind at_ transfers listed fn' pos' (.inr joins)
    exact ⟨f.name, .inl ⟨f, hf, point, rfl⟩, before, info, ⟨_, _, _, _, dc, given⟩,
      callee, listed, .inl ⟨rfl, into⟩⟩
  | _ => exact True.intro

/-- A row of an accepted source at a point the program reaches that begins an
activation enters a function of the source or a library definition, and the
symbolic code gives what the callee is given: at a continuation of the point for a
call, and among the starts there for a start. A transfer uses the enclosing function’s declaration. -/
theorem row_begins (accepts : R.Accepts src) (reads : R.Reads src) {p : SourcePt} (caller : p.caller = none)
    {st : State (R.setting src)} (state : R.stateAt src (SPt.of p) = some st) {act : ActId} {reach : StrandReach}
    {store store' : Store} {events : List RowEvent} {ctl : Control SourcePt}
    (ran : execRow reach (sourceRowOf (R.params src) (R.source src) posInfo p act) store [] = .ok store' events ctl) :
    match ctl with
    | .call entry _ _ _ => ∃ name, EntryOf (R.params src) (R.source src) p.fn entry name ∧ Gives R src p false name
    | .start entry _ _ _ _ => ∃ name, EntryOf (R.params src) (R.source src) p.fn entry name ∧ Gives R src p true name
    | .tail entry .. => ∃ name, EntryOf (R.params src) (R.source src) p.fn entry name ∧ Gives R src p false name
    | _ => True := by
  have fired := row_begins_at accepts reads caller state ran
  cases ctl with
  | call | start =>
    obtain ⟨name, origin, gives⟩ := fired
    exact ⟨name, origin.forget, gives⟩
  | _ => exact fired

end Source

end Kernel.DescribeProof.EntryCalls
