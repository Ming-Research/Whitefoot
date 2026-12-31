module

public import Whitefoot.ConcurrencyProof.ReplayKeep
public import Whitefoot.EntryReturnStatements
public import Whitefoot.OwnProofs.HostCalls
public import Whitefoot.OwnProofs.StepSharesReturns
public import Whitefoot.StateProof.Basics

/-!
# Host results in the caller's frame (#2192)

A host answers in the store of the concrete row. The caller's symbolic
arrivals can differ from that store. The result and parameters are the
same roots in both frames, so clauses that read no referent only need
agreement on constants, even when other strands step during the wait.
-/

@[expose] public section


namespace Kernel.DescribeProof.HostCalls

private theorem stable_exit {τ : RelSetting} {f g : RelFrame τ} (same : StateProof.StableFrame f g)
    (name : String) (clause : Stated × Option String) (stable : clause.1.stable = true)
    (holds : ExitHolds τ f name clause) : ExitHolds τ g name clause := by
  rcases clause with ⟨body, _ | variant⟩
  · exact (same.holds body stable).1 holds
  · intro selected
    have test := same.rel (.isV (.name name) false variant) rfl
    exact (same.holds body stable).1 (holds (test.trans selected))

theorem result_in_stores {σ : StateSetting} {sig : EntrySig σ} {ty : σ.Ty}
    {params : List (RootEntry σ.toRelSetting)} {root : Root} {value : Held}
    {before after : Store} {history : σ.History} {a1 a2 : ArrivalAt σ}
    (meets : ResultMeets σ sig ty params root before after history value)
    (stable : ∀ e ∈ sig.contract.ensures, (e.atResult sig.contract.result).1.stable = true)
    (entry : ConstantsKept σ.toRelSetting before a1.store)
    (now : ConstantsKept σ.toRelSetting after a2.store) :
    ResultMeets σ sig ty params root a1.store a2.store a2.history value := by
  refine ⟨meets.1, meets.2.1, fun e he => ?_⟩
  refine stable_exit ?_ _ _ (stable e he) (meets.2.2 e he)
  exact ⟨rfl, rfl, entry, now⟩

private theorem written_constants (ws : List (Place × Held)) (store : Store)
    (fixed : ∀ p ∈ ws, ∀ c, p.1.root ≠ .constant c) (c : String) :
    (hostWritten store ws).root? (.constant c) = store.root? (.constant c) := by
  induction ws generalizing store with
  | nil => rfl
  | cons p ws ih =>
    change (hostWritten ((store.put p.1 (some p.2)).getD store) ws).root? _ = _
    rw [ih _ (fun q h => fixed q (List.mem_cons_of_mem _ h))]
    cases put : store.put p.1 (some p.2) with
    | none => rfl
    | some u => exact ReplayKeep.put_root_other put (Ne.symm (fixed p (by simp) c))

private theorem option_ok {α β : Type} {r : Except α β} {x : β}
    (h : r.toOption = some x) : r = .ok x := by
  cases r with
  | error _ => cases h
  | ok _ => exact congrArg Except.ok (Option.some.inj h)

private theorem wrote_fixed {ms earlier : List (Machine SourcePt)} {s : StrandId}
    {made atEnd : Machine SourcePt} {g : Frame SourcePt} {strand : Strand SourcePt}
    {store : Store} {events : List RowEvent} {fn : HostFn} {args : List Owned}
    {waits : Bool} {dest : Place} {writes : List Place} {next : SourcePt}
    {value : Held} {values : List Held}
    (wrote : HostWrote ms s made earlier g strand store events fn args waits dest writes next value values atEnd) :
    ∀ p ∈ (writes.map strand.reached).zip values, ∀ c, p.1.root ≠ .constant c := by
  cases waits <;> simp only [HostWrote, Bool.false_eq_true, ↓reduceIte] at wrote
  · obtain ⟨seen, _, now⟩ := wrote
    unfold hostNowEnd? at now
    dsimp only at now
    split at now
    · exact StepShares.puts_fixed _ (StepShares.writePairs_puts _ (option_ok now))
    · cases now
  · obtain ⟨_, _, _, _, _, _, _, _, _, produced, _, _⟩ := wrote
    obtain ⟨_, h, _⟩ := Kernel.HostCalls.produce_step produced
    exact StepShares.puts_fixed _ (StepShares.writePairs_puts _ h)

/-- A short answer changes only the prefix actually written. For a waiting
call the production store may differ from the row store, but the production
step still rules out every constant among the destinations of that prefix. -/
theorem result_after_writes {R : Reader} {src : SourceProgram} {ms earlier : List (Machine SourcePt)}
    {s : StrandId} {made atEnd : Machine SourcePt} {g : Frame SourcePt} {strand : Strand SourcePt}
    {store : Store} {events : List RowEvent} {fn : HostFn} {args : List Owned}
    {waits : Bool} {dest : Place} {writes : List Place} {next : SourcePt}
    {value : Held} {values : List Held} {sig : EntrySig (R.setting src)} {ty : (R.setting src).Ty}
    {params : List (RootEntry (R.setting src).toRelSetting)} {root : Root}
    {st : State (R.setting src)} {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {a a1 a2 : ArrivalAt (R.setting src)} {inputs out : SValuation → Prop}
    (given : ArgumentsGiven R src made s g st before info a inputs store events
      (.host fn args waits dest writes next) a1 out)
    (fixed : ∀ c, dest.root ≠ .constant c)
    (wrote : HostWrote ms s made earlier g strand store events fn args waits dest writes next value values atEnd)
    (same : a1.sameBut a2)
    (stable : ∀ e ∈ sig.contract.ensures, (e.atResult sig.contract.result).1.stable = true)
    (meets : ResultMeets (R.setting src) sig ty params root store
      (hostWritten store ((writes.map strand.reached).zip values)) (R.history src made.trace) value) :
    ResultMeets (R.setting src) sig ty params root a1.store a2.store a2.history value := by
  have entry : ConstantsKept (R.setting src).toRelSetting store a1.store := by
    intro c _ _ _
    apply Eq.symm
    apply BodyStoresAgree.single_read (dest := dest) given.2.2.2.2.1 ⟨.constant c, []⟩
    intro _
    simp only [Place.overlaps, Place.covers, beq_eq_false_iff_ne.2 (fixed c),
      beq_eq_false_iff_ne.2 (Ne.symm (fixed c)), Bool.false_and, Bool.or_self]
  refine result_in_stores meets stable entry ?_
  intro c t k h
  exact (written_constants _ _ (wrote_fixed wrote) c).trans
    ((entry c t k h).trans (same.2.2.2 c t k h))

/-- A supplied declaration has invariant requirements, but contributes
no carried postconditions to the caller's continuation. -/
theorem supplied_posts_empty {σ : StateSetting} {info : CallInfo σ}
    (supplied : info.ctx.supplied = true) : info.carriedPosts = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro clause mem
  obtain ⟨p, hp, _⟩ := List.mem_map.1 mem
  obtain ⟨pos, post⟩ := List.mem_filter.1 hp
  simp only [invariantPositions, supplied, ↓reduceIte, List.append_nil] at pos
  split at pos
  · cases pos
  · obtain ⟨_, _, found⟩ := List.mem_flatMap.1 pos
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 found
    cases post

theorem supplied_invariants {σ : StateSetting} {info : CallInfo σ}
    (supplied : info.ctx.supplied = true) (frame : RelFrame σ.toRelSetting) :
    InvariantsAtReturn σ info frame := by
  intro clause mem
  rw [supplied_posts_empty supplied] at mem
  cases mem

/-- The return clauses include the variant substitutions. The absence of
selections is needed on those clauses, after substituting the payloads. -/
theorem host_no_reads {σ : StateSetting} {info : CallInfo σ} {sig : EntrySig σ}
    (supplied : info.ctx.supplied = true) (contract : info.contract = sig.contract)
    (plain : ∀ e ∈ sig.contract.ensures, ∀ u ∈ (e.atResult sig.contract.result).1.readUses,
      u.selection = none) (name : String) : ¬ info.readsThrough name := by
  rintro ⟨body, tag, clause, u, used, _, selected⟩
  rw [CallInfo.returnClauses, supplied_posts_empty supplied, List.map_nil, List.append_nil, contract] at clause
  obtain ⟨e, he, eq⟩ := List.mem_map.mp clause
  have bodyEq : (e.atResult sig.contract.result).1 = body := congrArg Prod.fst eq
  rw [← bodyEq] at used
  rw [plain e he u used] at selected
  cases selected

/-- The caller still checks availability on every route. With no parameter
selection there is no additional referent to locate in the return frame. -/
theorem host_read_sources {σ : StateSetting} {info : CallInfo σ} {frame : RelFrame σ.toRelSetting}
    (plain : ∀ name, ¬ info.readsThrough name)
    (available : ∀ s tag, (s, tag) ∈ info.returnClauses → ∀ u ∈ s.readUses, u.available σ frame)
    (st : State σ) (v : SValuation) : CallReadSources σ st info v frame := by
  intro s tag clause u used
  refine ⟨available s tag clause u used, ?_⟩
  intro atEntry selected
  exact False.elim (plain u.root ⟨s, tag, clause, u, used, rfl, by rw [selected]; rfl⟩)

/-- The host result in the frame of the caller. A host target cannot
close a shared object, so its contract adds no close clauses. -/
theorem host_result {R : Reader} {src : SourceProgram} {t : CallTarget}
    {sig : EntrySig (R.setting src)} {ty : (R.setting src).Ty} {written : List (R.setting src).Ty}
    {d : DeclaredFn (R.setting src)} {info : CallInfo (R.setting src)}
    {params : List (RootEntry (R.setting src).toRelSetting)} {root : Root} {value : Held}
    {a1 a2 : ArrivalAt (R.setting src)}
    (agree : DeclarationAgrees R src t sig ty written d)
    (ordinary : t.closes = false) (supplied : d.ctx.supplied = true)
    (contract : info.contract = d.contract) (ctx : info.ctx = d.ctx) (type : info.resultTy = ty)
    (meets : ResultMeets (R.setting src) sig ty params root a1.store a2.store a2.history value) :
    ResultGiven R src info a1 a2 params
      { name := sig.contract.result, root, held := value, ty } := by
  have same : info.contract = sig.contract := by
    rw [contract, agree.contract, ordinary]
    simp [Contract.promising]
  obtain ⟨⟨w, held⟩, typed, posts⟩ := meets
  constructor
  · refine ⟨by rw [same], type.symm, w, held, ?_⟩
    rw [held] at typed
    rw [type]
    simp only [typedHeld, Bool.and_eq_true] at typed
    exact typed.2
  · unfold PostconditionsAtReturn
    rw [same]
    exact posts
  · exact supplied_invariants (by rw [ctx]; exact supplied) _

/-- The caller receives the host value with its declared type and all
applicable clauses in the two symbolic arrival stores. -/
theorem delivered_result {R : Reader} {src : SourceProgram} {ms earlier : List (Machine SourcePt)}
    {s : StrandId} {made atEnd : Machine SourcePt} {g : Frame SourcePt} {strand : Strand SourcePt}
    {store : Store} {events : List RowEvent} {fn : HostFn} {args : List Owned}
    {waits : Bool} {dest : Place} {writes : List Place} {next : SourcePt}
    {value : Held} {values : List Held} {sig : EntrySig (R.setting src)} {ty : (R.setting src).Ty}
    {params : List (RootEntry (R.setting src).toRelSetting)} {root : Root}
    {t : CallTarget} {written : List (R.setting src).Ty} {d : DeclaredFn (R.setting src)}
    {st : State (R.setting src)} {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {a a1 a2 : ArrivalAt (R.setting src)} {inputs out : SValuation → Prop}
    (given : ArgumentsGiven R src made s g st before info a inputs store events
      (.host fn args waits dest writes next) a1 out)
    (fixed : ∀ c, dest.root ≠ .constant c)
    (wrote : HostWrote ms s made earlier g strand store events fn args waits dest writes next value values atEnd)
    (same : a1.sameBut a2)
    {names : List String} {ends : Bool} (kind : t.kind = .host fn names ends)
    (meets : ResultMeets (R.setting src) sig ty params root store
      (hostWritten store ((writes.map strand.reached).zip values)) (R.history src made.trace) value)
    (agree : DeclarationAgrees R src t sig ty written d)
    (ordinary : t.closes = false) (supplied : d.ctx.supplied = true)
    (contract : info.contract = d.contract) (ctx : info.ctx = d.ctx) (type : info.resultTy = ty) :
    ResultGiven R src info a1 a2 params
      { name := sig.contract.result, root, held := value, ty } :=
  host_result agree ordinary supplied contract ctx type
    (result_after_writes given fixed wrote same (agree.hostStable fn names ends kind) meets)

end Kernel.DescribeProof.HostCalls
