module

public import Whitefoot.DescribeProof.Returns.Compared
public import Whitefoot.DescribeProof.Returns.Parameters
public import Whitefoot.OwnProofs.ConstantsKept
public import Whitefoot.StateCallsAgree
public import Whitefoot.StateProof.Entry

/-!
# The comparison at a declaration and at the call

The entry signature records which parameters are ranges. The call's
signature omits that list. The comparison takes the projection from
the argument value and needs only the types of the entry nodes, so the
mode of a formal does not affect the result.
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open StateProof

variable {σ : StateSetting} {sig other : EntrySig σ}

private theorem shape_for (formed : sig.formed = true) (same : other.params = sig.params) :
    EntryShape σ other sig.params (entryRoots σ other) := by
  obtain ⟨pw, names, refs⟩ := params_apart formed
  rw [entryRoots_eq, same]
  exact entryShape other sig.params [] {} pw names (fun p hp => (refs p hp).2)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun f hf => by cases hf⟩

private theorem node_types (ps : List (String × σ.Ty × Bool)) (x : String) :
    let read := fun (ns : List (SNode σ)) => (ns.find? (·.name == x)).map (·.ty)
    read (ps.flatMap (paramNodes σ sig)) = read (ps.flatMap (paramNodes σ other)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨y, ty, ref⟩ := p
    cases ref <;> cases h : σ.referent ty <;>
      simp only [List.flatMap_cons, paramNodes, h, List.cons_append, List.nil_append, List.find?_cons]
    all_goals repeat' first | exact ih | rfl | split

/-- The same declared parameter list fixes the formal bindings and the
types read by position evaluation even when a call omits guarantees. -/
theorem comparison_inputs (formed : sig.formed = true) (same : other.params = sig.params) :
    EntryShape σ other sig.params (entryRoots σ other) ∧
    frozenIndex (entryRoots σ other) = frozenIndex (entryRoots σ sig) := by
  have entry := entryRoots_shape formed
  have call := shape_for formed same
  have types : (entryRoots σ other).tyOf = (entryRoots σ sig).tyOf := by
    funext x
    unfold State.tyOf State.node?
    rw [call.nodes, entry.nodes]
    exact node_types _ x
  refine ⟨call, ?_⟩
  funext store memo reads t
  unfold frozenIndex
  rw [types]

private theorem map_groups {α β γ : Type} (xs : List α) (f g : α → β) (l r : β → Option γ)
    (same : ∀ x ∈ xs, l (f x) = r (g x)) :
    (xs.map f).mapM l = (xs.map g).mapM r := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.map_cons, List.mapM_cons, List.mapM_cons, same x List.mem_cons_self,
      ih fun y hy => same y (List.mem_cons_of_mem _ hy)]

/-- Compare only the carried clauses of reference parameters. In
particular, the declaration may list invariants of the result. -/
theorem comparison_signature (formed : sig.formed = true) (same : other.params = sig.params)
    (name : other.fn = sig.fn) (contract : other.contract = sig.contract)
    (carried : ∀ p ∈ sig.params, p.2.2 = true → ∀ k, k = PlaceKind.requirement ∨ k = PlaceKind.postcondition →
      (invariantPositions σ.toRelSetting other.ctx).filterMap (carriedAt σ p.1 k) =
        (invariantPositions σ.toRelSetting sig.ctx).filterMap (carriedAt σ p.1 k))
    (s : Store) (params : List (RootEntry σ.toRelSetting)) :
    comparisonParts σ other s params = comparisonParts σ sig s params := by
  have entry := entryRoots_shape formed
  obtain ⟨call, eval⟩ := comparison_inputs formed same
  unfold comparisonParts
  dsimp only
  congr 1
  rw [call.known, entry.known]
  apply map_groups
  intro p hp
  obtain ⟨mem, ref⟩ := List.mem_filter.mp hp
  have clauses := carried p (List.mem_reverse.mp mem) ref
  have d : formalReads σ other p.1 = { formalReads σ sig p.1 with mode := other.ranges.lookup p.1 } := by
    have req : (formalReads σ other p.1).requirements = (formalReads σ sig p.1).requirements := by
      rw [formalReads_requirements, formalReads_requirements, contract]
      unfold clauseReads
      rw [clauses .requirement (.inl rfl)]
    have post : (formalReads σ other p.1).postconditions = (formalReads σ sig p.1).postconditions := by
      rw [formalReads_postconditions, formalReads_postconditions, contract]
      unfold clauseReads
      rw [clauses .postcondition (.inr rfl)]
    generalize h : formalReads σ other p.1 = a at req post ⊢
    have base : a = { formalReads σ sig p.1 with
        mode := other.ranges.lookup p.1
        requirements := a.requirements
        postconditions := a.postconditions } := by
      rw [← h]
      simp only [formalReads, same, name, contract]
    rw [req, post] at base
    exact base
  dsimp only
  rw [d]
  rw [eval]
  rfl

/-- Relate the two signatures before considering a particular run. Only
the clauses of the declaration selected by the call are needed. -/
theorem source_comparison {R : Reader} {src : SourceProgram} (reads : R.Reads src)
    {g : SourceFn} (hg : g ∈ (R.source src).fns) {sig : EntrySig (R.setting src)}
    (entry : (R.stateParams src).entry g = some sig)
    (agreement : ∀ d, (R.stateParams src).declared g.name = some d → ParameterClausesAgree sig d)
    {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    (given : CallEdges.Given (R.stateParams src) before info) (callee : info.callee = g.name)
    (entered : EntryFrame.Entered sig info) (s : Store) (params : List (RootEntry (R.setting src).toRelSetting)) :
    comparisonParts (R.setting src) info.sig s params = comparisonParts (R.setting src) sig s params := by
  obtain ⟨_, found, name, _⟩ := reads.entry g hg
  rw [entry] at found
  cases found
  obtain ⟨d, declared, contract, ctx, _⟩ := given.contract
  rw [callee] at declared
  obtain ⟨_, entry', _, sameContract, _⟩ := reads.declared g hg d declared
  rw [entry] at entry'
  cases entry'
  have clauses := agreement d declared
  refine comparison_signature entered.formed entered.same (callee.trans name.symm) (contract.trans sameContract)
    ?_ s params
  · rintro ⟨x, ty, ref⟩ mem flag k kind
    change ref = true at flag
    subst ref
    change (invariantPositions _ info.ctx).filterMap (carriedAt _ x k) = _
    rw [ctx]
    exact clauses x ty mem k kind

/-- A signature with no reference parameters makes no comparisons.
In particular this does not inspect the extra guarantees of a close. -/
theorem comparison_values (formed : sig.formed = true) (same : other.params = sig.params)
    (values : ∀ p ∈ sig.params, p.2.2 = false)
    (s : Store) (params : List (RootEntry σ.toRelSetting)) :
    comparisonParts σ other s params = some [] := by
  have empty : sig.params.reverse.filter (·.2.2) = [] := by
    apply List.eq_nil_iff_forall_not_mem.2
    intro p mem
    obtain ⟨hp, ref⟩ := List.mem_filter.1 mem
    rw [values p (List.mem_reverse.1 hp)] at ref
    cases ref
  have known := (shape_for formed same).known
  rw [empty, List.map_nil] at known
  unfold comparisonParts
  dsimp only
  rw [known]
  rfl

/-- The comparison of a source function at entry also holds with
the signature the calling row made from the declaration. -/
theorem compared_from_entry {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed}
    (h : DescribePremises w permits src env start received)
    {g : SourceFn} (hg : g ∈ (R.source src).fns) {sig : EntrySig (R.setting src)}
    (entry : (R.stateParams src).entry g = some sig)
    {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    (given : CallEdges.Given (R.stateParams src) before info) (callee : info.callee = g.name)
    {st : State (R.setting src)} {v : SValuation} {params : List (RootEntry (R.setting src).toRelSetting)}
    {a : ArrivalAt (R.setting src)} (args : ReturnArgs (R.setting src) st info v params)
    (arrived : EntryFrame.Arrived params sig a)
    (compared : comparedApart (R.setting src) sig a.entry (entryFrame (R.setting src) sig a).roots = true) :
    comparedApart (R.setting src) info.sig a.store params = true := by
  have entered := EntryRows.entered_signature h.accepts h.reads hg entry given callee
  have result := compared_at_entry entered args arrived compared
  unfold comparedApart at result ⊢
  rw [source_comparison h.reads hg entry (h.parameterClauses g hg sig entry) given callee entered]
  exact result

/-- Rebinding only the holder leaves the comparison of the originally
passed values unchanged. This does not identify the two physical frames. -/
theorem compared_parameters {σ : StateSetting} (a b : ActId) (info : CallInfo σ)
    (passed : List (String × Held)) (store : Store) :
    comparedApart σ info.sig store (parameters a info passed) =
      comparedApart σ info.sig store (parameters b info passed) := by
  have rebind : parameters a info passed = (parameters b info passed).map
      (fun e => { e with root := .binding a (entryName e.name) }) := by
    unfold parameters
    rw [List.map_filterMap]
    refine congrArg (fun F => List.filterMap F info.ctx.params) (funext fun p => ?_)
    cases passed.lookup p.1 <;> rfl
  unfold comparedApart
  rw [rebind, comparison_rebind info.sig (fun e => .binding a (entryName e.name))]

/-- Transfer the entry comparison to the store left by the calling row, a call's
or a self transfer's. The arrival at the callee's first row, `m`, sees the same
arguments as the entry, even when the row has vacated a destination for an
in-place update or the releases a transfer owes have run since. -/
theorem source_compared {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
    {received : start.Formed} {w : Witness R} {permits : HostPermits}
    {m made recent : Machine SourcePt} {earlier history : List (Machine SourcePt)}
    {s : StrandId} {g f : Frame SourcePt} {strand : Strand SourcePt} {store : Store} {events : List RowEvent}
    {c : Control SourcePt} {fn : SourceFn} {args : List (String × Held)} {st : State (R.setting src)}
    {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)} {inputs values : SValuation → Prop}
    {a1 : ArrivalAt (R.setting src)}
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (m :: recent :: history))
    (reached : Reaches (R.started src start received) env (Machine.start (R.started src start received)) made)
    (apart : EntryComparedApart R src env start m (recent :: history))
    (bound : EntryRows.Received m store f.act args) (distinct : (args.map Prod.fst).Nodup)
    (passed : EntryRows.Passed R src made earlier s g strand store events c fn args st before info inputs a1 values)
    (gives : ArgumentsPassed R src st before info (R.reading src made earlier s g) inputs store (entryOf fn) args a1 values)
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: recent :: history) s f)
    (first : R.lastPoint src (recent :: history) s f = none) (point : f.point = entryOf fn) :
    comparedApart (R.setting src) info.sig store (parameters f.act info args) = true := by
  obtain ⟨sig, entry, _⟩ := h.reads.entry fn passed.mem
  obtain ⟨v, hv, cov⟩ := passed.covers
  have given := return_args f.act distinct (passed.toPassedTo.arguments hv cov)
  obtain ⟨arrived, kept⟩ := EntryRows.passed_arrived (h.lands free ex) ex bound passed.toPassedTo gives ready arrives
    first (EntryRows.source_signed h.accepts h.reads passed.mem entry passed.given passed.callee)
    hv cov given (at_entry (info := info) (passed := args) f.act).2
  have checked := compared_from_entry h passed.mem entry passed.given passed.callee given arrived
    (apart (by simp) s f ready arrives first sig (.inl ⟨fn, passed.mem, point, entry⟩))
  have same : ∀ x ty k, (R.setting src).constant x = some (ty, k) →
      a1.store.get? ⟨.constant x, []⟩ = made.store.get? ⟨.constant x, []⟩ :=
    fun x ty k hk => ((acts_keepConstants passed.taken.1 hv).2.2 x ty k hk).symm
  have transfer := comparison_at_call info.sig gives hv cov given fun x ty k hk =>
    (same x ty k hk).trans (ConstantsKept.execRow_consts strand.reach
      (Code.rowAt (R.code src) g.point g.act) passed.ran x).symm
  rw [← transfer]
  unfold comparedApart at checked ⊢
  rw [comparison_same (s := a1.store) (t := m.store) (params := parameters f.act info args) info.sig kept]
  · exact checked
  · intro x ty k hk
    obtain ⟨_, there, _⟩ := EntryRows.constant_there (env := env) (received := received) h.reads hk
    exact (same x ty k hk).trans ((there made reached).trans
      (there m (newest_reached ex)).symm)

end Kernel.DescribeProof.Returns
