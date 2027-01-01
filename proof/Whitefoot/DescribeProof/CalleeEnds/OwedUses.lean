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

A parameter that no clause reads through is read for its direct count alone, in
the clause as written over a route's binders too (`OwedCounts`).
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

/-- How an obligation of an exit reads a parameter that no clause of a call's
return reads through: each selection of its referent is its direct count. A read
of a parameter's referent is one of the obligation's uses at that version. -/
structure OwedCounts (info : CallInfo σ) (o : Obligation) : Prop where
  reads : ∀ t ∈ o.rootReads, ∀ x early, t.throughParameter? = some (x, early) →
    ∃ u ∈ o.readUses, u.root = x ∧ u.selection = some early
  counts : ∀ u ∈ o.readUses, ∀ early, u.selection = some early → ¬ info.readsThrough u.root →
    u.term.directLength? = some (u.root, early) ∧ ∀ b ∈ u.scope, b.var ≠ u.root

/-- The check of the reads at an exit takes such a parameter's count from its
argument. -/
theorem OwedCounts.only {o : Obligation} (h : OwedCounts info o) {t : Term} (ht : t ∈ o.rootReads) {x : String}
    {early : Bool} (through : t.throughParameter? = some (x, early)) (absent : ¬ info.readsThrough x) :
    (ExitOccurrence.mk o none).onlyLengths x early = true := by
  have same : (ExitOccurrence.mk o none).readUses = o.readUses := by cases o <;> rfl
  obtain ⟨u, hu, root, sel⟩ := h.reads t ht x early through
  unfold ExitOccurrence.onlyLengths
  simp only [same, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem, List.all_eq_true,
    List.mem_filter, beq_iff_eq, bne_iff_ne]
  refine ⟨⟨u, hu, root, sel⟩, fun w hw => ?_⟩
  obtain ⟨hw, rfl, sel⟩ := hw
  exact h.counts w hw early sel absent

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

/-- An obligation that reads as a clause does counts as the clause does, where a
selection of a parameter that is not its direct count has one in a clause of the
return. -/
private theorem counts_as (laws : StateLaws σ) (plain : ∀ x ty k, σ.constant x = some (ty, k) → σ.referent ty = none)
    (shape : ReturnShape info) {o : Obligation} {s : Stated} (roots : o.rootReads = s.rootReads)
    (uses : o.readUses = s.readUses) {A : String → Prop} (rooted : StatedRooted A (ReturnReference σ info) s)
    (moved : ∀ x, ReturnReference σ info x →
      (∀ u ∈ s.readUses, u.root = x → u.selection.isSome = true → ∀ b ∈ u.scope, b.var ≠ x) →
      UsedElsewhere x s.readUses → ∃ s' tag, (s', tag) ∈ info.returnClauses ∧ UsedElsewhere x s'.readUses) :
    OwedCounts info o := by
  refine ⟨fun t ht x early through => ?_, fun u hu early sel absent => ?_⟩
  · rw [uses]
    exact stated_read_used through s (roots ▸ ht)
  rw [uses] at hu
  have loc := located_uses rooted u hu
  refine ⟨?_, loc.2.1⟩
  cases direct : u.term.directLength? with
  | some p =>
    obtain ⟨early', sel', count⟩ := loc.direct (by rw [direct]; rfl)
    rw [sel] at sel'
    cases sel'
    exact direct.symm.trans count
  | none =>
    exfalso
    have selects : u.selection.isSome = true := by rw [sel]; rfl
    have reference := statedRooted_through s rooted (uses_through s rooted u hu selects)
    obtain ⟨s', tag, hc, w, hw, root, chosen, other⟩ := moved u.root reference
      (fun w hw root _ => root ▸ (located_uses rooted w hw).2.1)
      ⟨u, hu, rfl, selects, fun _ => by rw [direct]; exact fun h => by cases h⟩
    refine absent ⟨s', tag, hc, w, hw, root, chosen, ?_⟩
    cases counted : info.capturedCount w with
    | false => rfl
    | true =>
      obtain ⟨a, _, count⟩ :=
        (located_uses (return_rooted laws plain shape hc) w hw).direct (Bool.and_eq_true_iff.1 counted).1
      rw [root] at count
      exact absurd count (other a)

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

/-- What an exit owes of the written postconditions, each clause whole, counts as
the return's clauses do. -/
theorem owed_counts (laws : StateLaws σ) (plain : ∀ x ty k, σ.constant x = some (ty, k) → σ.referent ty = none)
    (shape : ReturnShape info) {ex : ExitInfo} {variantOf : Route → Option Nat} {o : Obligation}
    (owed : o ∈ owedAtExit info.contract ex false variantOf) (goal : ExitOccurrence.domain o = none)
    (fresh : ∀ e ∈ info.contract.ensures, ∀ rt, e.route = some rt → ∀ b ∈ rt.binds, ∀ ty,
      (b.bound, ty) ∉ info.ctx.params) : OwedCounts info o := by
  simp only [owedAtExit, Bool.false_eq_true, ite_false] at owed
  obtain ⟨i, e, at_, form⟩ := owed_from _ _ owed
  have he := List.mem_of_getElem? at_
  have rooted := postcondition_body_rooted laws plain shape he
  have moved : ∀ x, ReturnReference σ info x →
      (∀ u ∈ e.body.readUses, u.root = x → u.selection.isSome = true → ∀ b ∈ u.scope, b.var ≠ x) →
      UsedElsewhere x e.body.readUses → ∃ s' tag, (s', tag) ∈ info.returnClauses ∧ UsedElsewhere x s'.readUses := by
    rintro x ⟨ty, param, _⟩ free used
    exact ⟨_, _, List.mem_append_left _ (List.mem_map.2 ⟨e, he, rfl⟩),
      result_elsewhere (result := info.contract.result) free
        (fun rt route b hb eq => fresh e he rt route b hb ty (by rw [eq]; exact param)) used⟩
  rcases form with ⟨⟨binders, t⟩, _, rfl⟩ | ⟨rfl, _⟩ | ⟨n, rfl⟩
  · cases binders <;> simp [ScopedRead.obligation, ExitOccurrence.domain] at goal
  · exact counts_as laws plain shape rfl rfl rooted moved
  · exact counts_as laws plain shape rfl rfl rooted moved

/-- A clause of a call's return, owed whole, reads as itself. -/
theorem clause_reads (laws : StateLaws σ) (plain : ∀ x ty k, σ.constant x = some (ty, k) → σ.referent ty = none)
    (shape : ReturnShape info) {s : Stated} {tag : Option String} (clause : (s, tag) ∈ info.returnClauses)
    (i : Nat) : OwedReads info (.holds .typeInvariant i s none) :=
  reads_as rfl rfl (return_rooted laws plain shape clause) (fun _ h => .inr h) fun x _ h => by
    obtain ⟨u, mem, name, selects⟩ := stated_used s h
    exact ⟨s, tag, clause, u, mem, name, selects⟩

theorem clause_counts (laws : StateLaws σ) (plain : ∀ x ty k, σ.constant x = some (ty, k) → σ.referent ty = none)
    (shape : ReturnShape info) {s : Stated} {tag : Option String} (clause : (s, tag) ∈ info.returnClauses)
    (i : Nat) : OwedCounts info (.holds .typeInvariant i s none) :=
  counts_as laws plain shape rfl rfl (return_rooted laws plain shape clause) fun _ _ _ used => ⟨s, tag, clause, used⟩

/-- What an exit owes of the type invariants is the clauses a return adds for
them. -/
theorem owed_invariant {o : Obligation} (owed : o ∈ invariantsOwedAtExit info) :
    ∃ i s, (s, none) ∈ info.returnClauses ∧ o = .holds .typeInvariant i s none := by
  obtain ⟨⟨s, i⟩, mem, rfl⟩ := List.mem_map.1 owed
  exact ⟨i, s, List.mem_append_right _
    (List.mem_map.2 ⟨s, List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.1 mem), rfl⟩), rfl⟩

end Kernel.DescribeProof.CalleeEnds
