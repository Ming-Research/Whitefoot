module

public import Whitefoot.DescribeProof.EntryCalls
public import Whitefoot.DescribeProof.RootTypes.Restored
public import Whitefoot.SyntaxProof.DeliveryWalk

/-!
# Which second row evaluates a subscript (#2200)

The statement and its restoration travel together. A result list at phase
zero has no whole-statement rewrite for evaluation, even if the names of
such a rewrite are listed for bookkeeping at another phase.
-/

@[expose] public section


namespace Kernel.DescribeProof

open RootTypes (Each found_prod)
open EntryCalls (stage_facts value_side)

namespace HeldOrigin

variable {prm : RowParams} {src : Source} {fn : SourceFn} {pt : SourcePt} {s0 s e : Tree}
  {w : Tree → Tree} {m : PartMove}

def Contains (s k : Tree) : Prop :=
  k.prod = "psuffix" → ∃ n ∈ ownNodes true (s.size + 1) s,
    ["call", "expr", "place"].contains n.prod = true ∧ DeliveryProof.Desc k n

def FromRow (prm : RowParams) (src : Source) (fn : SourceFn) (pt : SourcePt)
    (s : Tree) (w : Tree → Tree) (e : Tree) : Prop :=
  w = id ∨ ∃ row ∈ heldRows prm src fn pt.pos,
    (∀ ph, row.1 = some ph → (SPt.of pt).phase = ph) ∧ pt.pos ∈ fnPositions fn ∧
    w = row.2.written ∧ s = row.2.stmt ∧ Each (Contains s) e

theorem FromRow.origin {R : Reader} {prog : SourceProgram} {f : Frame SourcePt}
    {rd : ActReads (R.setting prog)} {fuel : Nat}
    (source : FromRow (R.params prog) (R.source prog) fn f.point s w e)
    (listed : (s, rd, fuel, f.point.pos, w) ∈ rowReads (R.params prog) (R.stateParams prog) (R.source prog) fn f.point) :
    RowOrigin R prog f fn rd f.point.pos w e := by
  rcases source with rfl | ⟨row, hr, phase, pos, back, rfl, each⟩
  · exact .plain
  intro k hk is
  obtain ⟨n, hn, kind, sub⟩ := each k hk is
  refine .inr ⟨row, hr, phase, pos, back, ⟨fuel, listed⟩, ?_⟩
  exact List.mem_flatMap.mpr ⟨n, List.mem_filter.mpr ⟨hn, kind⟩,
    List.mem_filter.mpr ⟨(DeliveryProof.all_mem _ _ _ (Nat.le_refl _)).mpr sub, beq_iff_eq.mpr is⟩⟩

theorem FromRow.argument (source : FromRow prm src fn pt s w e) {a : Tree} (arg : a ∈ operandsOf e) :
    FromRow prm src fn pt s w (atomExpr a) := by
  rcases source with rfl | ⟨row, hr, phase, pos, back, same, each⟩
  · exact .inl rfl
  refine .inr ⟨row, hr, phase, pos, back, same, Each.node (fun is => absurd is (by change "expr" ≠ "psuffix"; decide)) ?_⟩
  intro k hk
  cases List.mem_singleton.mp hk
  exact RootTypes.operand_fit each _ arg

private theorem from_node (mem : e ∈ ownNodes true (s.size + 1) s)
    (kind : e.prod = "expr" ∨ e.prod = "call") : Each (Contains s) e :=
  fun _ below _ => ⟨e, mem, by rcases kind with h | h <;> rw [h] <;> decide, below⟩

private theorem from_call {ck : List Tree} (call : RowCall s e) (kids : e.kids = [.node "call" ck]) :
    Each (Contains s) e := by
  have live : Listed.erased true s.prod = false := by
    cases call with
    | tested kind => rcases kind with h | h | h | h <;> rw [h] <;> decide
    | tuple h | value h | bound h | passed h | assigned h | given h | alone h | returned h => rw [h]; decide
  have direct : ∀ t ∈ s.kids, t.prod = "expr" ∨ t.prod = "call" → Each (Contains s) t := by
    intro t ht kind
    refine from_node (RootTypes.own_child (Nat.le_succ _) (Listed.own_self live) ht ?_ ?_) kind
    · rcases kind with h | h <;> rw [h] <;> decide
    · rcases kind with h | h <;> simp [Listed.nestedIn, h]
  have wrapped : Tree.node "call" ck ∈ s.kids → Each (Contains s) (.node "expr" [.node "call" ck]) := by
    intro ht
    refine Each.node (fun is => absurd is (by change "expr" ≠ "psuffix"; decide)) ?_
    intro t hm
    cases List.mem_singleton.mp hm
    exact direct _ ht (.inr rfl)
  have side : ∀ t ∈ s.kids, s.prod = "let_stmt" →
      t.prod = "ordinary_let_rhs" ∨ t.prod = "propagate_let_rhs" ∨ t.prod = "value_if" ∨ t.prod = "value_match" →
      ∀ x ∈ t.kids, x.prod = "expr" → Each (Contains s) x := by
    intro t ht kind tags x hx expr
    have mem : t ∈ ownNodes true (s.size + 1) s := by
      refine RootTypes.own_child (Nat.le_succ _) (Listed.own_self live) ht ?_ ?_
      · rcases tags with h | h | h | h <;> rw [h] <;> decide
      · rcases tags with h | h | h | h <;> simp [Listed.nestedIn, kind, h]
    exact from_node (RootTypes.own_child (Nat.le_succ _) mem hx (by rw [expr]; decide)
      (by simp [Listed.nestedIn, expr])) (.inl expr)
  cases call with
  | tuple _ _ found =>
    obtain rfl := List.singleton_inj.mp kids
    exact wrapped (List.mem_of_find?_eq_some found)
  | alone _ shape =>
    obtain rfl := List.singleton_inj.mp kids
    exact wrapped (by rw [shape]; exact List.mem_cons_self)
  | value kind form expr =>
    obtain ⟨mem, tag⟩ := value_side form
    exact side _ mem kind (.inr (.inr tag)) _ (List.mem_of_find?_eq_some expr) (found_prod expr)
  | bound kind _ right expr =>
    exact side _ (List.mem_of_find?_eq_some right) kind (.inl (found_prod right))
      _ (List.mem_of_find?_eq_some expr) (found_prod expr)
  | passed kind _ right expr =>
    exact side _ (List.mem_of_find?_eq_some right) kind (.inr (.inl (found_prod right)))
      _ (List.mem_of_find?_eq_some expr) (found_prod expr)
  | tested _ expr | assigned _ expr | given _ expr =>
    exact direct _ (List.mem_of_find?_eq_some expr) (.inl (found_prod expr))
  | returned _ exprs =>
    obtain ⟨mem, is⟩ := List.mem_filter.mp (show e ∈ s.kids.filter (·.prod == "expr") by rw [exprs]; exact List.mem_cons_self)
    exact direct _ mem (.inl (eq_of_beq is))

/-- An ordinary call cannot be a rewrite of all the expressions of a
staged return. A returned call has just one expression before the move too. -/
theorem ordinary (stands : stmtAt fn.body pt.pos = some s0)
    (moved : partMove? (scopeAt fn pt.pos) s0.stmt = some m)
    (call : RowCall m.stmt e) {ck : List Tree} (kids : e.kids = [.node "call" ck]) :
    FromRow prm src fn pt m.stmt m.written e := by
  have none_ : listStage? prm src fn.name s0.stmt 0 = none := by
    cases stage : listStage? prm src fn.name s0.stmt 0 with
    | none => rfl
    | some tuple =>
      obtain ⟨es, i, b⟩ := tuple
      obtain ⟨kind, rfl, many, _⟩ := stage_facts stage
      have ret : m.stmt.prod = "return_stmt" := (Formed.partMove_prod moved).trans kind
      have only : m.stmt.kids.filter (·.prod == "expr") = [e] := by
        cases call with
        | returned _ eq => exact eq
        | tested h => rcases h with h | h | h | h <;> simp [ret] at h
        | tuple h | value h | bound h | passed h | assigned h | given h | alone h => simp [ret] at h
      obtain ⟨_, _, one, _⟩ := SourceStarts.moved_return moved kind only
      rw [one] at many
      exact absurd many (by simp)
  refine .inr ⟨(none, m), ?_, (fun _ bad => nomatch bad), mem_bodyPositions stands, rfl, rfl, from_call call kids⟩
  simp [heldRows, stands, none_, moved]

theorem rewritten_call {σ : StateSetting} {rd : ActReads σ} (stands : stmtAt fn.body pt.pos = some s0)
    (rowed : CallEdges.Rewritten fn pt s0 s) (named : CallEdges.NamedAt fn pt s0 rd w)
    (at_ : RowCall s e) {ck : List Tree} (kids : e.kids = [.node "call" ck]) :
    FromRow prm src fn pt s w e := by
  rcases named with ⟨_, _, rfl⟩ | ⟨m, moved, _, rfl⟩
  · exact .inl rfl
  rcases rowed with ⟨no, _⟩ | ⟨m', moved', rfl⟩
  · rw [no] at moved
    cases moved
  cases Option.some.inj (moved.symm.trans moved')
  exact ordinary stands moved at_ kids

theorem call {σ : StateSetting} {rd : ActReads σ} (stands : stmtAt fn.body pt.pos = some s0)
    (rowed : CallEdges.Rowed fn pt s0 s) (named : CallEdges.CallNamed fn pt s0 rd w)
    (at_ : RowCall s e) {ck : List Tree} (kids : e.kids = [.node "call" ck]) :
    FromRow prm src fn pt s w e := by
  rcases named with ⟨off, named⟩ | ⟨_, _, rfl⟩
  · exact rewritten_call stands (CallEdges.rewritten_of_row rowed (CallEdges.rowed_plain rowed off)) named at_ kids
  · exact .inl rfl

private theorem second_phase {ph i : Nat} {es : List Tree}
    (stage : listStage? prm src fn.name s ph = some (es, i, true)) : ph = 21 + 2 * i := by
  unfold listStage? at stage
  split at stage
  · dsimp only at stage
    split at stage
    · split at stage
      · cases stage
      · split at stage
        · obtain ⟨index, odd⟩ := Prod.mk.inj (Prod.mk.inj (Option.some.inj stage)).2
          have parity := eq_of_beq odd
          omega
        · cases stage
    · cases stage
  · cases stage

/-- This branch is common to calls, object creations and ordinary expressions. -/
theorem staged {es : List Tree} {i : Nat} {e0 : Tree} (caller : pt.caller = none)
    (stands : stmtAt fn.body pt.pos = some s0)
    (stage : listStage? prm src fn.name s0.stmt pt.phase = some (es, i, true))
    (there : es[i]? = some e0)
    (moved : partMove? (scopeAt fn pt.pos) (.node "return_stmt" [e0]) = some m)
    (one : rowExprs m.stmt = [e]) : FromRow prm src fn pt m.stmt m.written e := by
  obtain ⟨_, list, _, yes⟩ := stage_facts stage
  obtain ⟨⟨es', j, b⟩, first⟩ := Option.ne_none_iff_exists'.mp yes
  have eq := (stage_facts first).2.1.trans list.symm
  subst es'
  refine .inr ⟨(some (21 + 2 * i), m), ?_, ?_, mem_bodyPositions stands, rfl, rfl, ?_⟩
  · rw [heldRows, stands]
    simp only [first]
    refine List.mem_filterMap.mpr ⟨i, List.mem_range.mpr (List.getElem?_eq_some_iff.mp there).1, ?_⟩
    simp [there, moved]
  · intro ph h
    cases h
    rw [SPt.of_plain caller]
    exact second_phase (fn := fn) stage
  · have kind : m.stmt.prod = "return_stmt" := Formed.partMove_prod moved
    rw [SourceStarts.return_rows kind] at one
    obtain ⟨mem, is⟩ := List.mem_filter.mp (show e ∈ m.stmt.kids.filter (·.prod == "expr") by rw [one]; exact List.mem_cons_self)
    have expr := eq_of_beq is
    refine from_node (RootTypes.own_child (Nat.le_succ _) (Listed.own_self ?_) mem ?_ ?_) (.inl expr)
    · rw [kind]; decide
    · rw [expr]; decide
    · simp [Listed.nestedIn, expr]

end HeldOrigin
end Kernel.DescribeProof
