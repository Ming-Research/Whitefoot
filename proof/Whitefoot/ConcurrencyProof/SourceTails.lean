import Whitefoot.ConcurrencyProof.OwedEdges
import Whitefoot.SourceGuards
import Whitefoot.SourceStarts

/-!
# The self-tail calls of an accepted source

A self-tail call inside an atomic block is a call of the function that holds
the atomic statement. WAIT-1's judgment admits the statement only where that
function waits, and SHARE-2's refuses a block that holds a waiting call. So an
accepted source has none (`tail_outside`), and no row gives the reason
`whyTailInAtomic`.

Nothing here formalizes a sentence of the specification: it is proof
machinery over the judgments of atomic statements.
-/

namespace Kernel.SourceTails

open OwedJoins SourceStarts DescribeProof.Formed

/-- A statement inside the block of another is one of those `innerNodes`
reads. -/
private theorem inside {body : List Tree} {pos q : SPos} {t s : Tree} (at' : stmtAt body pos = some t)
    (inner : q ∈ enclosing pos) (here : stmtAt body q = some s) : pos ∈ (positionsUnder body q).drop 1 := by
  obtain ⟨r, some_, rfl, _⟩ := mem_enclosing inner
  obtain ⟨shape, even⟩ := snoc_of_statement here
  have under : q ++ r ∈ positionsUnder body q := by
    have single := stmtAt_snoc q.dropLast body (q.getLast?.getD 0) even
    rw [← shape, here] at single
    obtain ⟨ss, block, own⟩ := Option.bind_eq_some_iff.1 single.symm
    have own : ss[q.getLast?.getD 0]? = some s := own
    have whole : stmtAt ss (q.getLast?.getD 0 :: r) = some t := by
      have eq := stmtAt_append q.dropLast body (q.getLast?.getD 0 :: r) even (by simp)
      have same : q.dropLast ++ (q.getLast?.getD 0 :: r) = q ++ r := by
        rw [List.append_cons, ← shape]
      rw [same, at', block] at eq
      exact eq.symm
    cases r with
    | nil => exact absurd rfl some_
    | cons k rest =>
      simp only [stmtAt, own] at whole
      split at whole
      · rename_i blk hb
        exact mem_positionsUnder here hb whole
      · cases whole
  simp only [positionsUnder, here] at under ⊢
  rcases List.mem_cons.1 under with eq | mem
  · exact absurd (by simpa using eq) some_
  · exact mem

private theorem waiting_refused {T : TypeTable} {a : AtomicStmt} (h : atomicRejection T a = none) :
    a.functionWaits = true ∧ a.waitingCalls = [] := by
  unfold atomicRejection at h
  cases first : atomicInWaitingFunction a with
  | some r =>
    rw [first] at h
    cases h
  | none =>
    rw [first] at h
    have share : atomicStatement T a = none := h
    constructor
    · unfold atomicInWaitingFunction at first
      split at first
      · assumption
      · cases first
    · cases calls : a.waitingCalls with
      | nil => rfl
      | cons p ps =>
        exfalso
        simp only [atomicStatement, calls] at share
        repeat' split at share
        all_goals cases share

/-- In an accepted source no block of an atomic statement holds a self-tail
call [WAIT-1, SHARE-2]. -/
theorem tail_outside {prm : RowParams} {src : Source} {ty : SourceTyping} {scope : List (String × String)}
    (accepts : sourceRejections prm src ty = []) {f : SourceFn} (self : src.fn? f.name = some f) {pos : SPos}
    {t s' e : Tree} {as : List Tree} (at' : stmtAt f.body pos = some t) (h : SourceStarts.Carries scope t.stmt s')
    (prod : s'.prod = "return_stmt") (one : s'.kids.filter (·.prod == "expr") = [e])
    (tail : tailArgs prm src f e = some as) : atomicAround f.body pos = none := by
  cases around : atomicAround f.body pos with
  | none => rfl
  | some q =>
    exfalso
    have hf : f ∈ src.fns := List.mem_of_find?_eq_some self
    obtain ⟨ck, kids, callee⟩ : ∃ ck, e.kids = [.node "call" ck] ∧
        resolveCall prm src (.node "call" ck) = .function f.name := by
      unfold tailArgs at tail
      split at tail
      · rename_i ck kids
        split at tail
        · split at tail
          · rename_i name callee
            split at tail
            · rename_i same
              exact ⟨ck, kids, by rw [callee, eq_of_beq same]⟩
            · cases tail
          · cases tail
        · cases tail
      · cases tail
    obtain ⟨ck0, own, same⟩ := return_call (h.prod.symm.trans prod) h one kids
    have path : prm.callee src (callPath (.node "call" ck0)) = .function f.name := by
      rw [← same.path]
      exact resolved callee (by simp)
    have inner := List.mem_of_find?_eq_some around
    have is := List.find?_some around
    cases atQ : stmtAt f.body q with
    | none => simp [atQ] at is
    | some s0 =>
      have kind : s0.stmt.prod = "atomic_stmt" := by simpa [atQ] using is
      have mem : Tree.node "call" ck0 ∈ innerNodes f q := by
        refine List.mem_flatMap.2 ⟨pos, inside at' inner atQ, ?_⟩
        simp only [at']
        exact own
      obtain ⟨a, view, waits, holds⟩ : ∃ a, atomicStmtAt prm src ty f q = some a ∧ a.functionWaits = f.waits ∧
          (f.waits = true → f.name ∈ a.waitingCalls) := by
        have is : (s0.stmt.prod != "atomic_stmt") = false := by simp [kind]
        unfold atomicStmtAt
        simp only [atQ, is, Bool.false_eq_true, ↓reduceIte]
        refine ⟨_, rfl, rfl, fun waits => ?_⟩
        refine List.mem_filterMap.2 ⟨.node "call" ck0,
          List.mem_filter.2 ⟨List.mem_append_right _ mem, by simp [Tree.prod]⟩, ?_⟩
        simp [path, self, waits]
      obtain ⟨yes, none_⟩ := waiting_refused (SourceGuards.atomic_of_accepted accepts hf atQ view)
      have held := holds (waits.symm.trans yes)
      rw [none_] at held
      cases held

end Kernel.SourceTails
