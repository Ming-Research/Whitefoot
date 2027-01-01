module

public import Whitefoot.ReadRecords.BodiesProof
public import Whitefoot.SyntaxProof.DeliveryWalk

/-! # Return records inside a written function -/

@[expose] public section

namespace Kernel.ReadRecords

open DeliveryProof Modules (StmtW StmtKind)

theorem child_desc {root n k : Tree} (parent : Desc n root) (mem : k ∈ n.kids) : Desc k root := by
  cases n with
  | leaf => cases mem
  | node => exact (Desc.kid mem (.refl k)).trans parent

/-- The same statement supplies the site, the expressions and any
reports, even inside a nested block. -/
def ReturnIn (w : Where) (root : Tree) (b : Block) : Prop :=
  ∀ s ∈ b.stmts, ∀ es, s.kind = .ret es →
    ∃ n, Desc n root ∧ n.prod = "return_stmt" ∧ s.site = nodeSpan w.file n ∧
      (gather (readExpr w) (children n "expr")).1 = es ∧
      (b.met.unread = [] → (readSimple w n).2.unread = [])

namespace ReturnIn

variable {w : Where} {root : Tree} {b : Block}

theorem empty {k : Nat} {m : Met} : ReturnIn w root { next := k, met := m } := by
  intro s mem
  cases mem

theorem join {a : Block} {k : Nat} (left : ReturnIn w root a) (right : ReturnIn w root b) :
    ReturnIn w root { stmts := a.stmts ++ b.stmts, next := k, met := a.met ++ b.met } := by
  intro s mem es ret
  rcases List.mem_append.mp mem with first | last
  · obtain ⟨n, sub, kind, site, exprs, quiet⟩ := left s first es ret
    exact ⟨n, sub, kind, site, exprs, fun h => quiet (List.append_eq_nil_iff.mp h).1⟩
  obtain ⟨n, sub, kind, site, exprs, quiet⟩ := right s last es ret
  exact ⟨n, sub, kind, site, exprs, fun h => quiet (List.append_eq_nil_iff.mp h).2⟩

theorem fold {α : Type} {step : Block → α → Block} {xs : List α}
    (init : ReturnIn w root b)
    (each : ∀ a, ∀ x ∈ xs, ReturnIn w root a → ReturnIn w root (step a x)) :
    ReturnIn w root (xs.foldl step b) := by
  induction xs generalizing b with
  | nil => exact init
  | cons x xs ih =>
    exact ih (each b x List.mem_cons_self init) fun a y hy => each a y (List.mem_cons_of_mem _ hy)

theorem after {kind : Option StmtKind} {scope : List Nat} {n : Tree} {m : Met}
    (inside : ReturnIn w root b) (skip : ∀ es, kind ≠ some (.ret es)) :
    ReturnIn w root (b.after kind scope n w m) := by
  intro s mem es ret
  rcases List.mem_append.mp mem with front | rest
  · cases kind with
    | none => cases front
    | some k =>
      cases List.mem_singleton.mp front
      exact False.elim (skip es (congrArg some ret))
  obtain ⟨t, sub, prod, site, exprs, quiet⟩ := inside s rest es ret
  exact ⟨t, sub, prod, site, exprs, fun h => quiet (List.append_eq_nil_iff.mp h).2⟩

theorem guarded {scope : List Nat} {n : Tree} (inside : ReturnIn w root b) :
    ReturnIn w root (withGuard w n scope b) := by
  unfold withGuard
  split
  · exact inside
  apply after inside
  intro es hit
  obtain ⟨_, _, bad⟩ := Option.map_eq_some_iff.mp hit
  cases bad

theorem counted {n : Tree} {k : Nat} (es : List Modules.ExprW) :
    (readCounted w n k).1 ≠ some (.ret es) := by
  intro hit
  unfold readCounted at hit
  split at hit <;> try contradiction
  split at hit <;> try contradiction
  obtain ⟨_, _, mapped⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_, _, bad⟩ := Option.map_eq_some_iff.mp mapped
  cases bad

private theorem not_let {n : Tree} (es : List Modules.ExprW) :
    (readLet w n).1 ≠ some (.ret es) := by
  intro hit
  unfold readLet at hit
  split at hit <;> try contradiction
  · obtain ⟨_, _, bad⟩ := Option.map_eq_some_iff.mp hit
    cases bad
  · cases hit
  split at hit <;> try contradiction
  obtain ⟨_, _, bad⟩ := Option.map_eq_some_iff.mp hit
  split at bad <;> cases bad

theorem simple {scope : List Nat} {n : Tree} {k : Nat} (sub : Desc n root) :
    ReturnIn w root (({ next := k } : Block).after (readSimple w n).1 scope n w (readSimple w n).2) := by
  by_cases ret : n.prod = "return_stmt"
  · have eq : (readSimple w n).1 = some (.ret (gather (readExpr w) (children n "expr")).1) := by
      simp [readSimple, ret]
    intro s mem es kind
    unfold Block.after at mem
    rw [eq] at mem
    cases List.mem_singleton.mp mem
    exact ⟨n, sub, ret, rfl, StmtKind.ret.inj kind, fun h => (List.append_eq_nil_iff.mp h).1⟩
  apply after empty
  intro es hit
  unfold readSimple at hit
  split at hit
  · exact not_let es hit
  split at hit
  · split at hit <;> try contradiction
    obtain ⟨_, _, bad⟩ := Option.map_eq_some_iff.mp hit
    cases bad
  split at hit
  · split at hit <;> try contradiction
    obtain ⟨_, _, bad⟩ := Option.map_eq_some_iff.mp hit
    cases bad
  simp only [beq_iff_eq, ret, ↓reduceIte] at hit
  split at hit
  · obtain ⟨_, _, bad⟩ := Option.map_eq_some_iff.mp hit
    cases bad
  split at hit
  · cases hit
  split at hit <;> cases hit

end ReturnIn
end Kernel.ReadRecords
