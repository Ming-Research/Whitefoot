module

public import Whitefoot.DescribeProof.DeclaredCalls
public import Whitefoot.DescribeProof.Expressions.CallShape
public import Whitefoot.OwnProofs.Store

/-!
# An operation at a call point (#2154)

Identify the expression that the statement starts by evaluating, even when
the operation is the scrutinee of a value form. The same expression cannot
also start a context or enter a function.
-/

@[expose] public section


namespace Kernel.DescribeProof.CallShape

open EntryCalls
open RootTypes (among letParts one_among)

variable {s e : Tree} {prm : RowParams} {src : Source} {ck : List Tree} {op : String}

def right (ks : List Tree) (k : Tree) : Option Tree :=
  if k.prod == "call" then some (.node "expr" [k])
  else if letRights.contains k.prod then k.kids.find? (·.prod == "expr")
  else if k.prod == "place" && hasLeaf ks "move" then some (.node "expr" [.node "atom" [wordLeaf "move", k]])
  else none

private theorem let_first (kind : s.prod = "let_stmt")
    (one : s.prod = "let_stmt" → (among letParts s.kids).length ≤ 1) (at_ : RowCall s e) :
    s.kids.findSome? (right s.kids) = some e := by
  obtain ⟨k, mem, side, expr⟩ := let_evaluates kind at_
  have notPlace : k.prod ≠ "place" := by
    intro is
    cases h : s.kids.find? (·.prod == "place") with
    | none => exact List.find?_eq_none.1 h k mem (beq_iff_eq.2 is)
    | some _ => exact no_place kind one h at_
  have found : right s.kids k = some e := by
    simp only [List.contains_iff_mem, letParts, List.mem_cons, List.not_mem_nil, or_false] at side
    rcases side with is | is | is | is | is | is
    all_goals first
      | exact absurd is notPlace
      | simpa [right, sideExpr, is, letRights] using expr
  cases h : s.kids.findSome? (right s.kids) with
  | none =>
    have miss := List.findSome?_eq_none_iff.1 h k mem
    rw [found] at miss
    cases miss
  | some y =>
    obtain ⟨j, hj, gives⟩ := List.exists_of_findSome?_eq_some h
    have member : letParts.contains j.prod = true := by
      unfold right at gives
      simp only [List.contains_iff_mem, letParts, List.mem_cons, List.not_mem_nil, or_false]
      split at gives
      · exact .inl (eq_of_beq (by assumption))
      · split at gives
        · next yes =>
          simp only [List.contains_iff_mem, letRights, List.mem_cons, List.not_mem_nil, or_false] at yes
          rcases yes with is | is | is | is <;> simp [is]
        · split at gives
          · next yes => simp [eq_of_beq (Bool.and_eq_true_iff.1 yes).1]
          · cases gives
    obtain rfl := one_among (one kind) hj mem member side
    exact gives.symm.trans found

/-- A value match only occurs inside a let. As a statement in its own
right it has no row that finishes. -/
theorem first_expression (one : s.prod = "let_stmt" → (among letParts s.kids).length ≤ 1)
    (at_ : RowCall s e) (outside : s.prod ≠ "value_match") : (rowExprs s).head? = some e := by
  by_cases kind : s.prod = "let_stmt"
  · simp only [rowExprs, kind]
    change (s.kids.findSome? (right s.kids)).toList.head? = some e
    rw [let_first kind one at_] <;> rfl
  cases at_ with
  | tuple is | value is | bound is | passed is => exact absurd is kind
  | tested is expr =>
    rcases is with is | is | is | is
    all_goals first | exact absurd is outside | simp [rowExprs, is, expr]
  | assigned is expr | given is expr | alone is expr | returned is expr => simp [rowExprs, is, expr]

theorem operation_of {σ : StateSetting} {sp : SourceStateParams σ} {dc : DeclaredCall σ}
    {caller : String} (read : declaredCall? prm sp src caller e = some dc) (runs : dc.endsRow = false) :
    ∃ ck, e.kids = [.node "call" ck] ∧ resolveCall prm src (.node "call" ck) = .operation dc.callee := by
  rcases declared_cases read with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ |
      ⟨ck, _, _, _, _, _, kids, _, resolved, _, rfl⟩
  · cases runs
  · cases runs
  · exact ⟨ck, kids, resolved⟩

/-- An operation enters no function and calls no host. -/
theorem not_entered (kids : e.kids = [.node "call" ck])
    (resolved : resolveCall prm src (.node "call" ck) = .operation op)
    {caller : String} {marked : Bool} {entry : SourcePt}
    {args : List (String × Held)} (entered : Enters prm src caller marked e entry args) : False := by
  obtain ⟨cs, kids', _, call⟩ := entered
  have eq : ck = cs := by simpa using kids.symm.trans kids'
  subst cs
  simp [resolved] at call

theorem not_hosted (kids : e.kids = [.node "call" ck])
    (resolved : resolveCall prm src (.node "call" ck) = .operation op)
    {caller : String} {fn : HostFn} (host : CallsHost prm src caller e fn) : False := by
  obtain ⟨cs, _, _, _, _, kids', _, external, _⟩ := host
  have eq : ck = cs := by simpa using kids.symm.trans kids'
  subst cs
  rw [resolved] at external
  cases external

theorem operation_end {pt : SourcePt} {act : ActId} {f : SourceFn} {pi : PosInfo} {info : PosLookup}
    (one : pi.stmt.prod = "let_stmt" → (among letParts pi.stmt.kids).length ≤ 1)
    (at_ : RowCall pi.stmt e) (kids : e.kids = [.node "call" ck])
    (resolved : resolveCall prm src (.node "call" ck) = .operation op)
    {r : StrandReach} {t store : Store} {events : List RowEvent} {c : Control SourcePt}
    (ran : execRow r (stmtRow (fun q _ => q) prm src info pt act f pi) t [] = .ok store events c) :
    (∀ entry args dest resume, c ≠ .call entry args dest resume) ∧
    (∀ entry args dest next walk, c ≠ .start entry args dest next walk) ∧
    (∀ fn args waits dest writes next, c ≠ .host fn args waits dest writes next) ∧
    (∀ fn args status dest, c ≠ .endExecution fn args status dest) ∧
    (∀ entry args rel, c ≠ .tail entry args rel) := by
  have ends := own_execRow_finishes r stmtRow_called ran
  have row : ∀ {y}, CallAt pt.phase pi.stmt y → RowCall pi.stmt y :=
    fun h => h.resolve_right fun guard => rowCall_plain at_ guard.2.1
  have noHost : ∀ fn waits stopsHere, (∃ y, CallAt pt.phase pi.stmt y ∧ HostRow prm src pt.fn y fn waits stopsHere) → False := by
    rintro fn waits stopsHere ⟨y, here, host⟩
    obtain rfl := rowCall_same one (row here) at_
    exact not_hosted kids resolved host.calls
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro entry args dest resume rfl
    obtain ⟨y, here, entered⟩ := ends
    obtain rfl := rowCall_same one (row here) at_
    exact not_entered kids resolved entered
  · rintro entry args dest next walk rfl
    obtain ⟨y, here, entered⟩ := ends
    obtain rfl := rowCall_same one here.call at_
    exact not_entered kids resolved entered
  · rintro fn args waits dest writes next rfl
    exact noHost fn waits false ends
  · rintro fn args status dest rfl
    exact noHost fn true true ends
  · rintro entry args rel rfl
    obtain ⟨_, _, y, here, _, cs, shape, _, fn⟩ := ends
    obtain rfl := rowCall_same one here at_
    obtain rfl : ck = cs := by simpa using kids.symm.trans shape
    rw [resolved] at fn
    cases fn

local macro "stops" : tactic => `(tactic| exact .inr ⟨_, rfl, by decide +kernel⟩)

set_option maxHeartbeats 4000000 in
/-- An operation goes on in the same row with its result. An unavailable
continuation can also stop a row before the operands are reached. -/
theorem stmtRow_operates {Q : Type} {mk : SourcePt → List Passed → Q} {info : PosLookup}
    {name : String} {pos : SPos} {caller : Option SiteCaller} {act : ActId} {f : SourceFn} {pi : PosInfo}
    (one : pi.stmt.prod = "let_stmt" → (among letParts pi.stmt.kids).length ≤ 1)
    (at_ : RowCall pi.stmt e) (kids : e.kids = [.node "call" ck])
    (resolved : resolveCall prm src (.node "call" ck) = .operation op) :
    Leads (fun row => ∃ k, row = withExpr prm src act pi.scope pi.fuel e k)
      (stmtRow mk prm src info ⟨name, pos, 0, caller⟩ act f pi) := by
  have call : callOf prm src e = none := by simp [callOf, kids, resolved]
  have obj : objectOf prm src e = none := by simp [objectOf, kids, resolved]
  have inst : ∀ mark, instanceOf? prm src name mark e = none := by
    intro mark
    simp [instanceOf?, kids, resolved]
  have through : scrutineeThrough? e = none := by simp [scrutineeThrough?, kids]
  have spawn : spawnOf prm src e = none := by
    unfold spawnOf
    split
    · next cs h =>
      have eq : ck = cs := by simpa using kids.symm.trans (SourceStarts.spawnCall_shape h).1
      subst cs
      rw [resolved]
    · rfl
  by_cases kind : pi.stmt.prod = "let_stmt"
  · have same : ∀ {y}, RowCall pi.stmt y → y = e := fun here => rowCall_same one here at_
    simp only [stmtRow, Formed.early0, kind, BEq.rfl, ↓reduceIte]
    repeat' first
      | stops
      | exact .inl ⟨_, rfl⟩
      | exact (no_place kind one (by assumption) at_).elim
      | exact absurd (show (0 == 1) = true by assumption) (by decide)
      | (rename_i c pick
         have eq := same (.tuple kind (by simp only [*, Option.map_some]) pick)
         simp only [pick, Option.bind_some, eq, call, inst])
      | (have eq := same (.value kind (by assumption) (by assumption))
         simp only [eq, through, call, obj, inst])
      | (have eq := same (.bound kind (by assumption) (by assumption) (by assumption))
         simp only [eq, call, spawn, obj, inst])
      | (have eq := same (.passed kind (by assumption) (by assumption) (by assumption))
         simp only [eq, call, obj, inst])
      | split
      | dsimp only
  · cases at_ with
    | tuple other | value other | bound other | passed other => exact absurd other kind
    | tested other expr =>
      rcases other with other | other | other | other
      · simp only [stmtRow, Formed.early0, other, expr, call, obj, inst, BEq.rfl, ↓reduceIte]
        exact .inl ⟨_, rfl⟩
      · simp only [stmtRow, Formed.early0, other, expr, through, call, obj, inst, BEq.rfl, ↓reduceIte]
        exact .inl ⟨_, rfl⟩
      · simp only [stmtRow, Formed.early0, other, expr, call, obj, inst, BEq.rfl, ↓reduceIte]
        exact .inl ⟨_, rfl⟩
      · simp only [stmtRow, Formed.early0, other, ↓reduceIte]
        stops
    | assigned other expr =>
      have update : updateOf prm src pi.stmt = none := by simp [updateOf, expr, call]
      have target : targetUpdateOf? prm src name pi.stmt = none := by simp [targetUpdateOf?, expr, inst]
      simp only [stmtRow, Formed.early0, other, update, target, expr, call, obj, inst, BEq.rfl, ↓reduceIte]
      exact .inl ⟨_, rfl⟩
    | given other expr =>
      cases init : enclosingInit f.body pos with
      | none =>
        simp only [stmtRow, Formed.early0, other, init, ↓reduceIte]
        stops
      | some found =>
        obtain ⟨q, x⟩ := found
        simp only [stmtRow, Formed.early0, other, init, expr, call, obj, inst, Nat.reduceBEq, Bool.or_self,
          Bool.false_eq_true, ↓reduceIte]
        exact .inl ⟨_, rfl⟩
    | alone other cs =>
      simp only [stmtRow, Formed.early0, other, cs, call, spawn, obj, inst, ↓reduceIte]
      exact .inl ⟨_, rfl⟩
    | returned other exprs =>
      have tail : tailArgs prm src f e = none := by simp [tailArgs, kids, resolved]
      simp only [stmtRow, Formed.early0, other, exprs, tail, call, obj, inst, BEq.rfl, Bool.true_or, ↓reduceIte]
      exact .inl ⟨_, rfl⟩

end Kernel.DescribeProof.CallShape
