module

public import Whitefoot.DescribeProof.ClauseReads.ReturnUses
public import Whitefoot.DescribeProof.ClauseReads.RootedReads

/-!
# What an exit's obligations read (part L8, #2189)

An exit owes each postcondition and each type invariant of its function, and the
definedness of the reads in them. By the contract's formation such an obligation
reads the result, a parameter, a named constant or a binder of its route, and
reads through a reference parameter only, one that a clause of a call's return
reads through too (`OwedReads`). So what a call gives of the references its
return reads through covers what the exit reads.
-/

@[expose] public section


namespace Kernel.DescribeProof.CalleeEnds

open ClauseRoots ClauseReads

variable {σ : StateSetting} {info : CallInfo σ}

/-- What an obligation of an exit reads: which names, and through which. -/
structure OwedReads (info : CallInfo σ) (o : Obligation) : Prop where
  roots : ∀ t ∈ o.rootReads, ∃ x, t.rootName? = some x ∧
    ((∃ i rt, exitRoute info.contract o = some (i, rt) ∧ ∃ b ∈ rt.binds, b.bound = x) ∨ ReturnName σ info x)
  through : ∀ t ∈ o.rootReads, ∀ x atEntry, t.throughParameter? = some (x, atEntry) →
    ReturnReference σ info x ∧ info.readsThrough x
  uses : ∀ u ∈ o.readUses,
    ((∃ i rt, exitRoute info.contract o = some (i, rt) ∧ ∃ b ∈ rt.binds, b.bound = u.root) ∨
      ReturnName σ info u.root) ∧
    (u.selection.isSome = true → ReturnReference σ info u.root ∧ info.readsThrough u.root)

/-- An obligation that reads as a clause does reads what the clause may. -/
private theorem reads_as {o : Obligation} {s : Stated} (roots : o.rootReads = s.rootReads)
    (uses : o.readUses = s.readUses) {A : String → Prop} (rooted : StatedRooted A (ReturnReference σ info) s)
    (names : ∀ x, A x →
      (∃ i rt, exitRoute info.contract o = some (i, rt) ∧ ∃ b ∈ rt.binds, b.bound = x) ∨ ReturnName σ info x)
    (used : ∀ x, ReturnReference σ info x → StatedThrough x s → info.readsThrough x) : OwedReads info o := by
  refine ⟨fun t ht => ?_, fun t ht x atEntry through => ?_, fun u hu => ⟨?_, fun selects => ?_⟩⟩
  · obtain ⟨x, name, here⟩ := stated_named s rooted (roots ▸ ht)
    exact ⟨x, name, names x here⟩
  · obtain ⟨root, reads⟩ := parameter_through through
    have clause := stated_through root reads s (roots ▸ ht)
    have reference := statedRooted_through s rooted clause
    exact ⟨reference, used x reference clause⟩
  · exact names _ (stated_uses rooted u (uses ▸ hu)).1
  · have clause := uses_through s rooted u (uses ▸ hu) selects
    have reference := statedRooted_through s rooted clause
    exact ⟨reference, used _ reference clause⟩

/-- What an exit owes of the written postconditions reads as a return's clauses
do, where no route binds the name of a parameter. -/
theorem owed_reads (laws : StateLaws σ) (plain : ∀ x ty k, σ.constant x = some (ty, k) → σ.referent ty = none)
    (shape : ReturnShape info) {ex : ExitInfo} {variantOf : Route → Option Nat} {o : Obligation}
    (owed : o ∈ owedAtExit info.contract ex false variantOf)
    (fresh : ∀ e ∈ info.contract.ensures, ∀ rt, e.route = some rt → ∀ b ∈ rt.binds, ∀ ty,
      (b.bound, ty) ∉ info.ctx.params) : OwedReads info o := by
  simp only [owedAtExit, Bool.false_eq_true, ite_false] at owed
  obtain ⟨i, e, at_, form⟩ := owed_from _ _ owed
  rw [Nat.zero_add] at form
  have he := List.mem_of_getElem? at_
  have rooted := postcondition_body_rooted laws plain shape he
  have routed := owed_route at_ form
  have names : ∀ x, ((∃ rt, e.route = some rt ∧ ∃ b ∈ rt.binds, b.bound = x) ∨ ReturnName σ info x) →
      (∃ i rt, exitRoute info.contract o = some (i, rt) ∧ ∃ b ∈ rt.binds, b.bound = x) ∨ ReturnName σ info x :=
    fun x h => h.imp (fun ⟨rt, route, bound⟩ => ⟨i, rt, routed rt route, bound⟩) id
  have used : ∀ x, ReturnReference σ info x → StatedThrough x e.body → info.readsThrough x := by
    rintro x ⟨ty, param, _⟩ clause
    obtain ⟨u, mem, name, selects⟩ := result_used (result := info.contract.result) clause fun rt route b hb eq =>
      fresh e he rt route b hb ty (by rw [eq]; exact param)
    exact ⟨_, _, List.mem_append_left _ (List.mem_map.2 ⟨e, he, rfl⟩), u, mem, name, selects⟩
  rcases form with ⟨r, hr, rfl⟩ | ⟨rfl, _⟩ | ⟨n, rfl⟩
  · exact reads_as (readClause_roots r _ _) (readClause_uses r _ _) (readClause_rooted rooted hr) names
      fun x reference h => used x reference (readClause_through hr h)
  · exact reads_as rfl rfl rooted names used
  · exact reads_as rfl rfl rooted names used

/-- What an exit owes of the type invariants reads as a return's clauses do. -/
theorem owed_invariant_reads (laws : StateLaws σ)
    (plain : ∀ x ty k, σ.constant x = some (ty, k) → σ.referent ty = none) (shape : ReturnShape info) {o : Obligation}
    (owed : o ∈ invariantsOwedAtExit info) : OwedReads info o := by
  obtain ⟨⟨s, i⟩, mem, rfl⟩ := List.mem_map.1 owed
  have listed := List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.1 mem)
  have clause : (s, none) ∈ info.returnClauses := List.mem_append_right _ (List.mem_map.2 ⟨s, listed, rfl⟩)
  exact reads_as rfl rfl (return_rooted laws plain shape clause) (fun _ h => .inr h) fun x _ h => by
    obtain ⟨u, mem, name, selects⟩ := stated_used s h
    exact ⟨s, none, clause, u, mem, name, selects⟩

end Kernel.DescribeProof.CalleeEnds
