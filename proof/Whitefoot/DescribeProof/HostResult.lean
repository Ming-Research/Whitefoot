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

mutual
private theorem norm_stable (e : Bool) : ∀ t : Term, t.stable = true → (t.normAt e).stable = true
  | .lit .., _ | .flt .., _ => rfl
  | .name _, _ => by cases e <;> rfl
  | .deref _, h => by cases h
  | .entry t, h => norm_stable true t h
  | .field t _, h | .payload t _ _, h | .measure t _, h => norm_stable e t h
  | .index a b, h => by
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨norm_stable e a ha, norm_stable false b hb⟩
  | .add a b, h | .sub a b, h | .mul a b, h => by
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨norm_stable e a ha, norm_stable e b hb⟩
  | .row _ _ ts, h => norms_stable ts h

private theorem norms_stable : ∀ ts : Terms, ts.stable = true → ts.normAt.stable = true
  | .nil, _ => rfl
  | .cons t ts, h => by
    obtain ⟨ht, hts⟩ := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨norm_stable false t ht, norms_stable ts hts⟩
end

mutual
private theorem term_counts_stable (cs : ArgumentCounts) :
    ∀ t : Term, t.stable = true → (t.withCounts cs).stable = true
  | .lit .., _ | .flt .., _ | .name _, _ => rfl
  | .deref _, h => by cases h
  | .entry t, h | .field t _, h | .payload t _ _, h => term_counts_stable cs t h
  | .measure t k, h => by
    unfold Term.withCounts
    split
    · rfl
    · exact term_counts_stable cs t h
  | .index a b, h | .add a b, h | .sub a b, h | .mul a b, h => by
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨term_counts_stable cs a ha, term_counts_stable cs b hb⟩
  | .row _ _ ts, h => terms_counts_stable cs ts h

private theorem terms_counts_stable (cs : ArgumentCounts) :
    ∀ ts : Terms, ts.stable = true → (ts.withCounts cs).stable = true
  | .nil, _ => rfl
  | .cons t ts, h => by
    obtain ⟨ht, hts⟩ := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨term_counts_stable cs t ht, terms_counts_stable cs ts hts⟩
end

private theorem formed_counts_stable (cs : ArgumentCounts) {t : Term} (h : t.stable = true) :
    (t.norm.withCounts cs).stable = true :=
  term_counts_stable cs _ (norm_stable false t h)

private theorem rel_counts_stable (cs : ArgumentCounts) :
    ∀ r : Rel, r.stable = true → (r.withCounts cs).stable = true
  | .truth1 _ a, h => rel_counts_stable cs a h
  | .truth2 _ a b, h => by
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨rel_counts_stable cs a ha, rel_counts_stable cs b hb⟩
  | .cmp _ _ _, h | .defined _ _ _, h | .paired _ _, h => by
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨formed_counts_stable cs ha, formed_counts_stable cs hb⟩
  | .isV _ _ _, h | .bare _, h => formed_counts_stable cs h
  | .unchanged _, h => by cases h

private theorem binders_counts_stable : ∀ (bs : List Binder) (cs : ArgumentCounts),
    bs.all (fun b => b.lo.stable && b.hi.stable) = true →
    (bindersWithCounts cs bs).all (fun b => b.lo.stable && b.hi.stable) = true
  | [], _, _ => rfl
  | b :: bs, cs, h => by
    obtain ⟨hb, hbs⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨lo, hi⟩ := Bool.and_eq_true_iff.mp hb
    exact Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨formed_counts_stable cs lo, formed_counts_stable cs hi⟩,
        binders_counts_stable bs _ hbs⟩

private theorem rels_counts_stable (cs : ArgumentCounts) {rs : List Rel} (h : rs.all Rel.stable = true) :
    (rs.map (·.withCounts cs)).all Rel.stable = true := by
  refine List.all_eq_true.mpr fun r mem => ?_
  obtain ⟨r, there, rfl⟩ := List.mem_map.mp mem
  exact rel_counts_stable cs r (List.all_eq_true.mp h r there)

/-- A clause that follows no reference still follows none once the counts
of the arguments replace the reads of them. -/
theorem counts_stable (cs : ArgumentCounts) : ∀ s : Stated, s.stable = true → (s.withCounts cs).stable = true
  | .rel r, h => rel_counts_stable cs r h
  | .range _, h => by
    obtain ⟨h, concl⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨binders, guards⟩ := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨binders_counts_stable _ cs binders, rels_counts_stable _ guards⟩,
        rels_counts_stable _ concl⟩

theorem result_in_stores {σ : StateSetting} {sig : EntrySig σ} {ty : σ.Ty}
    {params : List (RootEntry σ.toRelSetting)} {root : Root} {value : Held}
    {before after : Store} {history : σ.History} {a1 a2 : ArrivalAt σ}
    (meets : ResultMeets σ sig ty params root before after history value)
    (stable : ∀ e ∈ sig.contract.ensures, (e.atResult sig.contract.result).1.stable = true)
    (entry : ConstantsKept σ.toRelSetting before a1.store)
    (now : ConstantsKept σ.toRelSetting after a2.store) :
    ResultMeets σ sig ty params root a1.store a2.store a2.history value := by
  refine ⟨meets.1, meets.2.1, fun e he => ?_⟩
  let result : RootEntry σ.toRelSetting := { name := sig.contract.result, root, held := value, ty }
  let clause := e.atResult sig.contract.result
  -- The counts are of the arguments, which the two frames share.
  have same : returnClause σ sig.contract (returnFrame σ params result before after history) clause =
      returnClause σ sig.contract (returnFrame σ params result a1.store a2.store a2.history) clause := rfl
  have holds : ExitHolds σ.toRelSetting (returnFrame σ params result before after history) sig.contract.result
      (returnClause σ sig.contract (returnFrame σ params result before after history) clause) := meets.2.2 e he
  have frames : StateProof.StableFrame (returnFrame σ params result before after history)
      (returnFrame σ params result a1.store a2.store a2.history) := ⟨rfl, rfl, entry, now⟩
  have moved : ExitHolds σ.toRelSetting (returnFrame σ params result a1.store a2.store a2.history) sig.contract.result
      (returnClause σ sig.contract (returnFrame σ params result before after history) clause) :=
    stable_exit frames _ _ (counts_stable _ _ (stable e he)) holds
  rw [same] at moved
  exact moved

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

/-- A return clause reads nothing through a parameter: it selects no
referent and names no count a range argument captured. -/
def ReadsNoReferent {σ : StateSetting} (info : CallInfo σ) : Prop :=
  ∀ s tag, (s, tag) ∈ info.returnClauses → ∀ u ∈ s.readUses,
    u.selection = none ∧ u.term.directLength? = none

theorem ReadsNoReferent.through {σ : StateSetting} {info : CallInfo σ} (plain : ReadsNoReferent info)
    (name : String) : ¬ info.readsThrough name := by
  rintro ⟨s, tag, clause, u, used, _, selected, _⟩
  rw [(plain s tag clause u used).1] at selected
  cases selected

/-- A read that selects no referent, in a term that follows none. -/
private def Plain (u : ReadUse) : Prop := u.selection = none ∧ u.term.stable = true

mutual
private theorem spine_plain : ∀ (t : Term) (bs : List Binder) (whole : Term), whole.stable = true →
    t.stable = true → ∀ u ∈ Term.usesIn bs whole t, Plain u
  | .lit .., _, _, _, _, u, hu | .flt .., _, _, _, _, u, hu => by simp [Term.usesIn] at hu
  | .name _, _, _, hw, _, u, hu => by
    simp only [Term.usesIn] at hu
    split at hu
    · cases hu
    · rw [List.mem_singleton.mp hu]
      exact ⟨rfl, hw⟩
  | .deref _, _, _, _, h, _, _ => by cases h
  | .entry t, bs, whole, hw, h, u, hu | .field t _, bs, whole, hw, h, u, hu
  | .payload t _ _, bs, whole, hw, h, u, hu | .measure t _, bs, whole, hw, h, u, hu => by
    simp only [Term.usesIn] at hu
    exact spine_plain t bs whole hw h u hu
  | .index a b, bs, whole, hw, h, u, hu => by
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    simp only [Term.usesIn, List.mem_append] at hu
    rcases hu with hu | hu
    · exact spine_plain a bs whole hw ha u hu
    · exact spine_plain b bs b hb hb u hu
  | .add a b, bs, _, _, h, u, hu | .sub a b, bs, _, _, h, u, hu | .mul a b, bs, _, _, h, u, hu => by
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    simp only [Term.usesIn, List.mem_append] at hu
    rcases hu with hu | hu
    · exact spine_plain a bs a ha ha u hu
    · exact spine_plain b bs b hb hb u hu
  | .row _ _ ts, bs, _, _, h, u, hu => by
    simp only [Term.usesIn] at hu
    exact args_plain ts bs h u hu

private theorem args_plain : ∀ (ts : Terms) (bs : List Binder), ts.stable = true →
    ∀ u ∈ Terms.usesIn bs ts, Plain u
  | .nil, _, _, _, hu => by simp [Terms.usesIn] at hu
  | .cons t ts, bs, h, u, hu => by
    obtain ⟨ht, hts⟩ := Bool.and_eq_true_iff.mp h
    simp only [Terms.usesIn, List.mem_append] at hu
    rcases hu with hu | hu
    · exact spine_plain t bs t ht ht u hu
    · exact args_plain ts bs hts u hu
end

private theorem term_plain (bs : List Binder) {t : Term} (h : t.stable = true) : ∀ u ∈ t.readUses bs, Plain u :=
  spine_plain _ bs _ (norm_stable false t h) (norm_stable false t h)

private theorem rel_plain (bs : List Binder) : ∀ r : Rel, r.stable = true → ∀ u ∈ r.readUses bs, Plain u
  | .truth1 _ a, h, u, hu => rel_plain bs a h u hu
  | .truth2 _ a b, h, u, hu => by
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    rcases List.mem_append.mp hu with hu | hu
    · exact rel_plain bs a ha u hu
    · exact rel_plain bs b hb u hu
  | .cmp _ _ _, h, u, hu | .defined _ _ _, h, u, hu | .paired _ _, h, u, hu => by
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    rcases List.mem_append.mp hu with hu | hu
    · exact term_plain bs ha u hu
    · exact term_plain bs hb u hu
  | .isV t _ v, h, u, hu => term_plain bs (t := .payload t v "") h u hu
  | .bare _, h, u, hu => term_plain bs h u hu
  | .unchanged _, h, _, _ => by cases h

private theorem binders_plain : ∀ (cs bs : List Binder), cs.all (fun b => b.lo.stable && b.hi.stable) = true →
    ∀ u ∈ binderUses bs cs, Plain u
  | [], _, _, _, hu => by cases hu
  | b :: cs, bs, h, u, hu => by
    obtain ⟨hb, hcs⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨lo, hi⟩ := Bool.and_eq_true_iff.mp hb
    rcases List.mem_append.mp hu with hu | hu
    · rcases List.mem_append.mp hu with hu | hu
      · exact term_plain bs lo u hu
      · exact term_plain bs hi u hu
    · exact binders_plain cs (bs ++ [b]) hcs u hu

private theorem stated_plain : ∀ s : Stated, s.stable = true → ∀ u ∈ s.readUses, Plain u
  | .rel r, h, u, hu => rel_plain [] r h u hu
  | .range c, h, u, hu => by
    obtain ⟨h, concl⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨binders, guards⟩ := Bool.and_eq_true_iff.mp h
    rcases List.mem_append.mp hu with hu | hu
    · exact binders_plain c.binders [] binders u hu
    · obtain ⟨r, hr, hu⟩ := List.mem_flatMap.mp hu
      rcases List.mem_append.mp hr with hr | hr
      · exact rel_plain _ r (List.all_eq_true.mp guards r hr) u hu
      · exact rel_plain _ r (List.all_eq_true.mp concl r hr) u hu

private theorem Plain.uncounted {u : ReadUse} (plain : Plain u) : u.term.directLength? = none := by
  cases direct : u.term.directLength? with
  | none => rfl
  | some p =>
    obtain ⟨b, eq⟩ := Term.measure_of_directLength (x := p.1) (early := p.2) direct
    have stable := plain.2
    rw [eq] at stable
    cases stable

/-- The return clauses include the variant substitutions. A host declares
clauses that follow no reference (`DeclarationAgrees.hostStable`), after
substituting the payloads, so they read neither a referent nor a count. -/
theorem host_no_reads {σ : StateSetting} {info : CallInfo σ} {sig : EntrySig σ}
    (supplied : info.ctx.supplied = true) (contract : info.contract = sig.contract)
    (stable : ∀ e ∈ sig.contract.ensures, (e.atResult sig.contract.result).1.stable = true) :
    ReadsNoReferent info := by
  intro body tag clause u used
  rw [CallInfo.returnClauses, supplied_posts_empty supplied, List.map_nil, List.append_nil, contract] at clause
  obtain ⟨e, he, eq⟩ := List.mem_map.mp clause
  have bodyEq : (e.atResult sig.contract.result).1 = body := congrArg Prod.fst eq
  rw [← bodyEq] at used
  have plain := stated_plain _ (stable e he) u used
  exact ⟨plain.1, plain.uncounted⟩

/-- The caller still checks availability on every route. With no parameter
selection there is no additional referent to locate in the return frame. -/
theorem host_read_sources {σ : StateSetting} {info : CallInfo σ} {frame : RelFrame σ.toRelSetting}
    (plain : ReadsNoReferent info)
    (available : ∀ s tag, (s, tag) ∈ info.returnClauses → ∀ u ∈ s.readUses,
      info.capturedCount u = false → u.available σ frame)
    (st : State σ) (v : SValuation) : CallReadSources σ st info v frame := by
  intro s tag clause u used
  obtain ⟨none_, uncounted⟩ := plain s tag clause u used
  refine .inl ⟨available s tag clause u used (by simp [CallInfo.capturedCount, uncounted]), ?_⟩
  intro atEntry selected
  rw [none_] at selected
  cases selected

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
