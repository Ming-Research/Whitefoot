module

public import Whitefoot.ReadProgram.Agreement
public import Whitefoot.SafetyProof.HostPosts

@[expose] public section

namespace Kernel.ReadProgram

private theorem firstSome {α β : Type} {g : α → Option β} {a : α} {b : β}
    {pre post : List α} (skip : ∀ x ∈ pre, g x = none) (hit : g a = some b) :
    (pre ++ a :: post).findSome? g = some b := by
  induction pre with
  | nil => simp only [List.nil_append, List.findSome?_cons, hit]
  | cons x xs ih =>
    rw [List.cons_append, List.findSome?_cons, skip x List.mem_cons_self]
    exact ih fun y hy => skip y (List.mem_cons_of_mem _ hy)

/-- The caller, offset, declaration and scope are those of one
occurrence. An earlier non-host call cannot change its reading. -/
theorem Parallel.hostRootsAt {r : Parallel} {pt : SourcePt} {f : SourceFn} {s call : Tree}
    {pre post : List Tree} {t : CallTarget} {fn names ends sig ty written}
    (source : r.code.base.source.fn? pt.fn = some f)
    (stmt : stmtAt f.body pt.pos = some s) (position : s.stmt.own = pre ++ call :: post)
    (prior : ∀ x ∈ pre, x.prod = "call" → ∀ u, instanceAt r.code.base.params pt.fn x = some u →
      ∀ n ws last, u.kind ≠ .host n ws last)
    (form : call.prod = "call") (target : instanceAt r.code.base.params pt.fn call = some t)
    (kind : t.kind = .host fn names ends)
    (decl : declarationOf? r.built r.outer r.input.chapterSetting some fn = some (sig,ty,written))
    (act : ActId) (store : Store) :
    r.hostRoots pt act store =
      MemberEntry.readHostEntries sig t r.code.base.params r.code.base.source pt act
        (scopeAt f pt.pos) (s.tokens.length * 4 + 8) store (callArgs call.kids) := by
  have skip : ∀ x ∈ pre, r.hostEntriesAt pt act store f s x = none := by
    intro x mem
    unfold Parallel.hostEntriesAt
    by_cases h : x.prod = "call"
    · cases ht : instanceAt r.code.base.params pt.fn x with
      | none => simp [h]
      | some u =>
        cases hk : u.kind with
        | supplied => simp [h, hk]
        | host => exact (prior x mem h u ht _ _ _ hk).elim
    · simp [h]
  have hit : r.hostEntriesAt pt act store f s call =
      some (MemberEntry.readHostEntries sig t r.code.base.params r.code.base.source pt act
        (scopeAt f pt.pos) (s.tokens.length * 4 + 8) store (callArgs call.kids)) := by
    simp [Parallel.hostEntriesAt, form, target, kind, decl]
  unfold Parallel.hostRoots
  rw [source]
  simp only [stmt, position, firstSome skip hit, Option.getD_some]
  <;> rfl

end Kernel.ReadProgram

#print axioms Kernel.ReadProgram.Parallel.hostRootsAt
