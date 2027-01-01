module

public import Whitefoot.DescribeProof.HeldReferences.CallTakes

/-!
# A call carried out where it stands moves out what its arguments' acts do

The row that applies an operation evaluates its operands first. The walk of
that expression therefore consumes each binding the acts of the edge consume
(`read_take`), as the row of a call does that ends with the call.
-/

@[expose] public section


namespace Kernel.DescribeProof.HeldReferences

open CallEdges EntryCalls
open RootTypes (among letParts one_among)

section Forms

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {caller : String} {e s : Tree}
  {dc : DeclaredCall σ}

/-- A call that does not end its row is of an operation. -/
theorem in_place_form (h : declaredCall? prm sp src caller e = some dc) (stays : dc.endsRow = false) :
    callOf prm src e = none ∧ instanceOf? prm src caller none e = none ∧
      ∀ ck, e.kids = [.node "call" ck] → ∃ row, resolveCall prm src (.node "call" ck) = .operation row := by
  unfold declaredCall? at h
  cases call : callOf prm src e with
  | some x =>
    obtain ⟨g, as⟩ := x
    simp only [call] at h
    obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.1 h
    subst eq
    exact absurd stays (by simp [DeclaredCall.endsRow, DeclaredCall.applies])
  | none =>
    cases found : instanceOf? prm src caller none e with
    | some x =>
      obtain ⟨t, as⟩ := x
      simp only [call, found] at h
      obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.1 h
      subst eq
      exact absurd stays (by simp [DeclaredCall.endsRow, DeclaredCall.applies])
    | none =>
      refine ⟨rfl, rfl, fun ck kids => ?_⟩
      simp only [call, found, kids] at h
      split at h
      · cases h
      · split at h
        · exact ⟨_, by assumption⟩
        · cases h

theorem toList_head {α : Type} (o : Option α) : o.toList.head? = o := by
  cases o <;> rfl

/-- The first expression a statement's row evaluates, where it is a call, is
the one that can be the row's call. -/
theorem row_first {e' : Tree} {ck : List Tree} (one : s.prod = "let_stmt" → (among letParts s.kids).length ≤ 1)
    (stands : RowCall s e') (first : (rowExprs s).head? = some e) (kids : e.kids = [.node "call" ck]) : e = e' := by
  by_cases kind : s.prod = "let_stmt"
  · obtain ⟨k, mem, side, is⟩ := let_evaluates kind stands
    simp only [rowExprs, kind, toList_head] at first
    obtain ⟨k', mem', is'⟩ := List.exists_of_findSome?_eq_some first
    have both : letParts.contains k'.prod = true ∧ sideExpr k' = some e := by
      split at is'
      · rename_i call
        have call := eq_of_beq call
        exact ⟨by rw [call]; decide, by simpa [sideExpr, call] using is'⟩
      · rename_i notCall
        have notCall : k'.prod ≠ "call" := fun h => notCall (beq_iff_eq.2 h)
        split at is'
        · rename_i right
          refine ⟨?_, by rw [sideExpr, ite_eq_right notCall]; exact is'⟩
          simp only [letRights, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false,
            decide_eq_true_eq] at right
          rcases right with right | right | right | right <;>
            · rw [right]
              decide
        · split at is'
          · cases Option.some.inj is'
            simp [Tree.kids] at kids
          · cases is'
    obtain rfl := one_among (one kind) mem mem' side both.1
    exact Option.some.inj (both.2.symm.trans is)
  · cases stands with
    | tuple is => exact absurd is kind
    | value is => exact absurd is kind
    | bound is => exact absurd is kind
    | passed is => exact absurd is kind
    | tested is expr =>
      rcases is with is | is | is | is <;> simp only [rowExprs, is, toList_head, expr] at first
      · exact (Option.some.inj first).symm
      · exact (Option.some.inj first).symm
      · exact (Option.some.inj first).symm
      · cases first
    | assigned is expr =>
      simp only [rowExprs, is, toList_head, expr] at first
      exact (Option.some.inj first).symm
    | given is expr =>
      simp only [rowExprs, is, toList_head, expr] at first
      exact (Option.some.inj first).symm
    | alone is parts =>
      simp only [rowExprs, is, toList_head, parts, List.head?_cons, Option.map_some] at first
      exact (Option.some.inj first).symm
    | returned is exprs =>
      simp only [rowExprs, is, exprs, List.head?_cons] at first
      exact (Option.some.inj first).symm

/-- The walk of the operation takes the place an operand takes. -/
theorem operation_take {c : Taking SourcePt} {ck : List Tree} {row : String} (takes : CallTakes c caller e)
    (call : callOf c.prm c.src e = none) (found : instanceOf? c.prm c.src caller none e = none)
    (kids : e.kids = [.node "call" ck]) (resolved : resolveCall c.prm c.src (.node "call" ck) = .operation row)
    (m : Nat) (k : Held → Row SourcePt) :
    Takes c.place c.ends (withExpr c.prm c.src c.act c.scope m e k) := by
  have has := takes.2.2 ck row call found kids resolved
  unfold withExpr
  dsimp only
  split
  · next is =>
    rw [kids] at is
    simp at is
  · next is =>
    rw [kids] at is
    simp at is
  · next is =>
    rw [kids] at is
    simp at is
  · next ck' is =>
    obtain rfl : ck = ck' := by
      rw [kids] at is
      simpa using is
    rw [resolved]
    exact atoms_take has _ _
  · next no => exact absurd kids (no ck)

end Forms

section Edges

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn} {pt : SourcePt}
  {act : ActId} {p : Place} {ends : Control SourcePt → Prop} {ed : SymEdge σ} {cl : SymCall σ} {r : String}

/-- The first expression the row of an edge's point evaluates, where the row
applies an operation by it, takes what the acts of the edge consume. -/
theorem read_take {s0 : Tree} (stands : stmtAt f.body pt.pos = some s0) (named : pt.fn = f.name)
    (h : ed ∈ symEdgesOf prm sp src f pt) (called : ed.call = some cl) (cons : Consumes r ed.acts)
    (at_ : RootAt (scopeAt f pt.pos) pt.pos act r p)
    (one : ∀ s, Rowed f pt s0 s → s.prod = "let_stmt" → (among letParts s.kids).length ≤ 1)
    {stmt e : Tree} {scope : List (String × String)} {fuel : Nat}
    (read : statementRead prm src f pt = some (stmt, scope, fuel)) (first : (rowExprs stmt).head? = some e)
    {dc : DeclaredCall σ} (declared : declaredCall? prm sp src f.name e = some dc) (stays : dc.endsRow = false)
    {ck : List Tree} (kids : e.kids = [.node "call" ck]) (m : Nat) (k : Held → Row SourcePt) :
    Takes p ends (withExpr prm src act scope m e k) := by
  obtain ⟨call, found, resolved⟩ := in_place_form declared stays
  obtain ⟨row, resolved⟩ := resolved ck kids
  suffices takes : CallTakes ⟨prm, src, act, scope, p, ends⟩ f.name e from
    operation_take takes call found kids resolved m k
  have takes := edge_takes (act := act) (ends := ends) stands h called cons at_ one
  obtain ⟨pi, info⟩ : ∃ pi, posInfo f pt.pos = some pi := by
    unfold posInfo
    rw [stands]
    exact ⟨_, rfl⟩
  obtain ⟨st, sc⟩ : pi.stmt = s0.stmt ∧ pi.scope = scopeAt f pt.pos := by
    unfold posInfo at info
    rw [stands] at info
    obtain rfl := Option.some.inj info
    exact ⟨rfl, rfl⟩
  by_cases guard : AtGuard pt s0.stmt
  · obtain ⟨g, guardCalls⟩ := symEdges_guard stands guard h
    rw [← st, ← named] at guardCalls
    have ends := guard_ends info guard.1 (by rw [st]; exact guard.2) guardCalls read first (by rw [named]; exact declared)
    rw [stays] at ends
    cases ends
  rw [statementRead_plain info fun two kind => guard ⟨two, by rw [← st]; exact kind⟩] at read
  dsimp only at read
  rw [st, named, sc] at read
  cases stage : listStage? prm src f.name s0.stmt pt.phase with
  | none =>
    rw [stage] at read
    obtain ⟨stmt0, staged, read⟩ := Option.bind_eq_some_iff.1 read
    obtain rfl : s0.stmt = stmt0 := Option.some.inj staged
    obtain ⟨s, rowed, e', aty⟩ : ∃ s, Rowed f pt s0 s ∧ ∃ e', RowCall s e' := by
      rcases symEdges_sited stands h (.inl (by rw [called]; exact Option.some_ne_none _)) with
        ⟨_, s, _, _, _, rowed, _, _, _, _, kind, _, _, _, y, _, _, _, _, _, sole, made, _⟩ |
        ⟨_, _, empty⟩ | ⟨_, s, _, _, rowed, _, _, x, sited, _, same, _⟩ | ⟨_, _, _, is⟩
      · exfalso
        obtain rfl : stmt = s := by
          refine rewritten_same rfl rowed.rewritten ?_
          cases moved : partMove? (scopeAt f pt.pos) s0.stmt with
          | none =>
            rw [moved] at read
            have read : some (s0.stmt, scopeAt f pt.pos, pi.fuel) = some (stmt, scope, fuel) := read
            cases read
            exact .inl ⟨moved, rfl⟩
          | some m' =>
            rw [moved] at read
            have read : some (m'.stmt, m'.names pt.pos ++ scopeAt f pt.pos, pi.fuel) = some (stmt, scope, fuel) := read
            cases read
            exact .inr ⟨m', moved, rfl⟩
        obtain rfl : y = e := by simpa [rowExprs, kind, sole] using first
        obtain ⟨_, kids', marked, _⟩ := tail_transfers (declared_tail made).2.2.2
        rw [declared_unmarked kids' declared] at marked
        cases marked
      · rw [empty] at cons
        exact (still_nil cons).elim
      · rw [called] at same
        obtain ⟨c', called', _⟩ := Option.map_eq_some_iff.1 same
        rcases sited.1 c' called' with ⟨five, _⟩ | ⟨_, _, ⟨e', aty, _⟩, _⟩
        · cases five
        · exact ⟨s, rowed, e', aty⟩
      · rw [stage] at is
        cases is
    obtain ⟨rfl, within⟩ : stmt = s ∧ RowedIn f pt s0 s scope := by
      rcases rowed with ⟨zero, moved, rfl⟩ | ⟨eleven, m', moved, rfl⟩ | ⟨two, kind, _⟩
      rotate_right
      · exact absurd ⟨two, kind⟩ guard
      · rw [moved] at read
        have read : some (s0.stmt, scopeAt f pt.pos, pi.fuel) = some (stmt, scope, fuel) := read
        cases read
        exact ⟨rfl, .inl ⟨zero, moved, rfl, rfl⟩⟩
      · rw [moved] at read
        have read : some (m'.stmt, m'.names pt.pos ++ scopeAt f pt.pos, pi.fuel) = some (stmt, scope, fuel) := read
        cases read
        exact ⟨rfl, .inr (.inl ⟨eleven, m', moved, rfl, rfl⟩)⟩
    obtain rfl := row_first (one _ rowed) aty first kids
    refine (takes.1 stage _ _ within).calls _ aty fun kind => ?_
    have expr : stmt.kids.find? (·.prod == "expr") = some e := by
      simpa only [rowExprs, kind, toList_head] using first
    constructor
    · cases is : updateOf prm src stmt with
      | none => rfl
      | some u =>
        obtain ⟨e', _, expr', call'⟩ := update_parts is
        obtain rfl := Option.some.inj (expr.symm.trans expr')
        cases call.symm.trans call'
    · cases is : targetUpdateOf? prm src f.name stmt with
      | none => rfl
      | some u =>
        obtain ⟨e', _, expr', found'⟩ := target_parts is
        obtain rfl := Option.some.inj (expr.symm.trans expr')
        cases found.symm.trans found'
  | some x =>
    obtain ⟨es, i, second⟩ := x
    rw [stage] at read
    obtain ⟨stmt0, staged, read⟩ := Option.bind_eq_some_iff.1 read
    have staged : (es[i]?.map fun e => Tree.node "return_stmt" [e]) = some stmt0 := staged
    obtain ⟨e0, there, rfl⟩ := Option.map_eq_some_iff.1 staged
    have expr0 : e0.prod = "expr" := by
      obtain ⟨_, rfl, _⟩ := stage_facts stage
      exact eq_of_beq (List.mem_filter.1 (List.mem_of_getElem? there)).2
    obtain ⟨e', _, listed, _⟩ := (symEdges_stage stands stage h).2.1 _ called
    cases moved : partMove? (scopeAt f pt.pos) (.node "return_stmt" [e0]) with
    | none =>
      rw [moved] at read
      have read : some (Tree.node "return_stmt" [e0], scopeAt f pt.pos, pi.fuel) = some (stmt, scope, fuel) := read
      cases read
      have same : e0 = e := (by simpa [rowExprs, Tree.prod, Tree.kids, expr0] using first : _ ∧ e0 = e).2
      exact takes.2 es i second stage e _ ⟨e0, there, .inl ⟨moved, same.symm, rfl⟩⟩
    | some m' =>
      rw [moved] at read
      have read : some (m'.stmt, m'.names pt.pos ++ scopeAt f pt.pos, pi.fuel) = some (stmt, scope, fuel) := read
      cases read
      have two : second = true := by
        cases second with
        | true => rfl
        | false => simp [listedExpr, there, moved] at listed
      have head : e = (rowExprs m'.stmt).headD e0 := by
        cases all : rowExprs m'.stmt with
        | nil =>
          rw [all] at first
          cases first
        | cons x xs =>
          rw [all] at first
          exact (Option.some.inj first).symm
      exact takes.2 es i second stage e _ ⟨e0, there, .inr ⟨m', moved, two, head, rfl⟩⟩

end Edges

end Kernel.DescribeProof.HeldReferences
