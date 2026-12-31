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

/-- Existence of a selection in the continuation, before classifying
the use of the selected parameter. A bare domain prefix alone proves
only this fact. -/
def Mentions (info : CallInfo σ) (x : String) : Prop :=
  ∃ s tag, (s, tag) ∈ info.returnClauses ∧ UsedThrough x s.readUses

/-- When the continuation needs no storage for this parameter, *every*
selection of it has the exact direct-length shape at its own version.
This covers both orders of a mixed clause without choosing a witness
by the parameter name. -/
theorem only_counts (laws : StateLaws σ)
    (plain : ∀ x ty k, σ.constant x = some (ty, k) → σ.referent ty = none)
    (shape : ReturnShape info) {x : String} (absent : ¬ info.readsThrough x)
    {s : Stated} {tag : Option String} (hc : (s, tag) ∈ info.returnClauses)
    {u : ReadUse} (hu : u ∈ s.readUses) (root : u.root = x) (sel : u.selection.isSome = true) :
    info.sig.captures x = true ∧ (∀ b ∈ u.scope, b.var ≠ x) ∧
      ∃ early, u.selection = some early ∧ u.term.directLength? = some (x, early) := by
  have count : info.capturedCount u = true := by
    cases h : info.capturedCount u with
    | true => rfl
    | false => exact False.elim (absent ⟨s, tag, hc, u, hu, root, sel, h⟩)
  obtain ⟨direct, kind⟩ := Bool.and_eq_true_iff.mp count
  have loc := located_uses (return_rooted laws plain shape hc) u hu
  subst x
  exact ⟨kind, loc.2.1, loc.direct direct⟩

theorem Mentions.storage_or_range (laws : StateLaws σ)
    (plain : ∀ x ty k, σ.constant x = some (ty, k) → σ.referent ty = none)
    (shape : ReturnShape info) {x : String} (mentioned : Mentions info x) :
    info.readsThrough x ∨ info.sig.captures x = true := by
  by_cases physical : info.readsThrough x
  · exact Or.inl physical
  obtain ⟨_, _, hc, _, hu, root, sel⟩ := mentioned
  exact Or.inr (only_counts laws plain shape physical hc hu root sel).1

/-- What an obligation of an exit reads: which names, and through which. -/
structure OwedReads (info : CallInfo σ) (o : Obligation) : Prop where
  roots : ∀ t ∈ o.rootReads, ∃ x, t.rootName? = some x ∧
    ((∃ i rt, exitRoute info.contract o = some (i, rt) ∧ ∃ b ∈ rt.binds, b.bound = x) ∨ ReturnName σ info x)
  through : ∀ t ∈ o.rootReads, ∀ x atEntry, t.throughParameter? = some (x, atEntry) →
    ReturnReference σ info x ∧ Mentions info x
  uses : ∀ u ∈ o.readUses,
    ((∃ i rt, exitRoute info.contract o = some (i, rt) ∧ ∃ b ∈ rt.binds, b.bound = u.root) ∨
      ReturnName σ info u.root) ∧
    (u.selection.isSome = true → ReturnReference σ info u.root ∧ Mentions info u.root)

/-- An obligation that reads as a clause does reads what the clause may. -/
private theorem reads_as {o : Obligation} {s : Stated} (roots : o.rootReads = s.rootReads)
    (uses : o.readUses = s.readUses) {A : String → Prop} (rooted : StatedRooted A (ReturnReference σ info) s)
    (names : ∀ x, A x →
      (∃ i rt, exitRoute info.contract o = some (i, rt) ∧ ∃ b ∈ rt.binds, b.bound = x) ∨ ReturnName σ info x)
    (used : ∀ x, ReturnReference σ info x → StatedThrough x s → Mentions info x) : OwedReads info o := by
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
  have used : ∀ x, ReturnReference σ info x → StatedThrough x e.body → Mentions info x := by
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
