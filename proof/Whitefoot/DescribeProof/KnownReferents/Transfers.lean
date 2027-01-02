module

public import Whitefoot.DescribeProof.KnownReferents.Holds
public import Whitefoot.StateProof.ExitView

/-!
# What the transfers do to the bindings that hold one reference (part L8, #2193)

What `Good` says of a state holds after each transfer. The reads of measures and
a local invariant give no root a version, and a call's continuation gives one to
the roots its references are to alone, which are none of these bindings. A
loop's header keeps it where it gives these bindings no version (`Avoids`), and
a join where its inputs have it, since they have each such binding at the one
version the source gives it (`good_join`). A function's entry state has it where
the source fixes of the parameters what they are passed (`Enters`).
-/

@[expose] public section


namespace Kernel.DescribeProof.KnownReferents

open StateProof StateProof.Growing StateProof.ValueActs
open StateProof.Extend hiding Plain

variable {σ : StateSetting} {F : Fixes}

theorem good_quiet (S : F.Sound) {st T : State σ} (g : Good F st) (q : Quiet st T)
    (s : ∀ A, Stores A st T) : Good F T :=
  g.same S (same_quiet q) ((s _).clear g.clear) ((s _).clear g.projects)

/-- What `Good` says holds after the reads of measures. -/
theorem good_measures (hl : StateLaws σ) (S : F.Sound) {st : State σ} (w : WF st) (g : Good F st) :
    WF st.readMeasures ∧ Good F st.readMeasures :=
  ⟨(readMeasures_more hl w).wf, good_quiet S g (readMeasures_more hl w).quiet (fun _ => stores_readMeasures st)⟩

theorem good_measured (hl : StateLaws σ) (S : F.Sound) {a b : State σ} (m : RootTypes.Measured a b) (w : WF a)
    (g : Good F a) : WF b ∧ Good F b :=
  m (fun t => WF t ∧ Good F t) (fun _ h => good_measures hl S h.1 h.2) ⟨w, g⟩

theorem good_invariant (hl : StateLaws σ) (S : F.Sound) (derives : State σ → Obligation → Bool) {st : State σ}
    (w : WF st) (g : Good F st) (inv : LocalInvariant) (site : String) :
    WF (st.localInvariant derives inv site) ∧ Good F (st.localInvariant derives inv site) :=
  have q := RootTypes.invariant_quiet hl derives w inv site
  ⟨q.2, good_quiet S g q.1 (fun _ => stores_invariant derives st inv site)⟩

/-! ## A call's continuation -/

/-- A call gives a version to no binding whose referent the source fixes, since
no reference is to one. -/
theorem call_roots {st : State σ} (c : Clear (fun r => ¬ F.Whole r) st) (info : CallInfo σ) :
    ∀ r, F.Whole r → (callValued σ st info).rootVer r = st.rootVer r := by
  have written : Clear (fun r => ¬ F.Whole r) (callWritten σ st info) ∧
      ∀ r, F.Whole r → (callWritten σ st info).rootVer r = st.rootVer r := by
    unfold callWritten
    dsimp only
    refine fold_keeps (P := fun T : State σ => Clear (fun r => ¬ F.Whole r) T ∧
      ∀ r, F.Whole r → T.rootVer r = st.rootVer r) _ _ ⟨c, fun _ _ => rfl⟩ fun s hs a _ => ?_
    obtain ⟨⟨r, row⟩, i⟩ := a
    dsimp only
    exact ⟨(stores_writeThrough _ _ _ _ _ _ _).clear hs.1,
      fun x hx => ((through_same (targetsOf_clear hs.1)).2 x hx).trans (hs.2 x hx)⟩
  unfold callValued
  split
  · next op _ =>
    dsimp only
    refine fold_keeps (P := fun T : State σ => ∀ r, F.Whole r → T.rootVer r = st.rootVer r) _ _ written.2
      fun s hs x hx r hr => ?_
    obtain ⟨_, _, _, _, mem, _, same⟩ := tableTarget_spec (windows_targets hx)
    have off : ¬ F.Whole x.2.src.root := by
      rw [same]
      exact targetsOf_clear c _ mem
    have ne : r ≠ x.2.src.root := fun e => off (e ▸ hr)
    unfold storedStep
    split
    · split
      · exact (setRoot_rootVer_ne _ _ ne).trans ((addNode_rootVer _ _ _ _ _).trans (hs r hr))
      · exact hs r hr
    · exact hs r hr
  · exact written.2

theorem call_same (hl : StateLaws σ) {st : State σ} (w : WF st) (g : Good F st) {info : CallInfo σ}
    (hf : info.formedIn st = true) :
    WF (callContinuation σ st info) ∧ Same F st (callContinuation σ st info) := by
  have formed := callFormed_of hf
  have V := CallReads.callValued_versions w.wellFormed info formed.formed.nodes
  have valued : Same F st (callValued σ st info) :=
    ⟨(callValued_inv hl w formed).rooted.adds.kept, V.known, call_roots g.clear info⟩
  have q := callContinuation_quiet hl w hf
  exact ⟨q.2, valued.trans (same_quiet q.1)⟩

theorem good_call (hl : StateLaws σ) (S : F.Sound) {st : State σ} (w : WF st) (g : Good F st) {info : CallInfo σ}
    (hf : info.formedIn st = true) :
    WF (callContinuation σ st info) ∧ Good F (callContinuation σ st info) :=
  have same := call_same hl w g hf
  ⟨same.1, g.same S same.2 ((stores_call st info).clear g.clear) ((stores_call st info).clear g.projects)⟩

/-! ## A loop's header -/

/-- The header gives no version to a binding whose referent the source fixes, and
summarizes no reference to one. -/
structure Avoids (F : Fixes) (h : HeaderInfo) : Prop where
  writes : ∀ w ∈ h.writes, ¬ F.Whole w.1
  holders : ∀ x ∈ h.summaries, ¬ F.Whole x.1
  targets : ∀ x ∈ h.summaries, ∀ l ∈ x.2, ¬ F.Whole l.root
  binder : ∀ b, h.counted = some b → ¬ F.Whole b.root

theorem header_same (hl : StateLaws σ) (derives : State σ → Obligation → Bool) {st : State σ}
    (w : WF st) {h : HeaderInfo} (away : Avoids F h) {nexts : List (State σ)}
    (hf : h.formedIn st nexts = true) : WF (header σ derives st h) ∧ Same F st (header σ derives st h) := by
  have ok := headerOk_of hf
  have made := headerSummaries_made hl w ok
  obtain ⟨adds, wV⟩ := headerValues_wf hl derives w ok
  have q := header_wf hl derives wV
  have reads := ClauseReads.headerReads hl derives w.wellFormed hf
  have valued : Same F st (headerValues σ derives st h) := by
    refine ⟨fun x n hx => adds.kept x n (made.rooted.adds.kept x n hx), reads.known, fun r hr => ?_⟩
    refine (reads.roots r fun b hb e => away.binder b hb (e ▸ hr)).trans ?_
    refine HeaderBinder.headerSummaries_rootVer ?_ fun x hx e => away.writes x hx (e ▸ hr)
    refine Bool.eq_false_iff.2 fun any => ?_
    obtain ⟨x, hx, e⟩ := List.any_eq_true.1 any
    exact away.holders x hx (beq_iff_eq.1 e ▸ hr)
  exact ⟨q.2, valued.trans (same_quiet q.1)⟩

theorem good_header (hl : StateLaws σ) (S : F.Sound) (derives : State σ → Obligation → Bool) {st : State σ}
    (w : WF st) (g : Good F st) {h : HeaderInfo} (away : Avoids F h) {nexts : List (State σ)}
    (hf : h.formedIn st nexts = true) : WF (header σ derives st h) ∧ Good F (header σ derives st h) :=
  have same := header_same hl derives w away hf
  have bases := headerBases_made w (headerOk_of hf)
  have projected : Stores (Projects F) st (header σ derives st h) :=
    stores_header_of derives st h fun _ _ l _ _ =>
      (passedRun_of_known (F := F) bases.wf (bases.rooted.known.trans g.known) l.root).symm
  ⟨same.1, g.same S same.2 ((stores_header derives st h away.targets).clear g.clear) (projected.clear g.projects)⟩

/-! ## A join -/

theorem kept_of_mem {st T : State σ} (w : WF T) (h : ∀ n ∈ st.nodes, n ∈ T.nodes) : NodesKept st T := by
  intro x n hx
  obtain ⟨mem, name⟩ := node?_mem hx
  have at_ := node?_of_mem w.nodup (h n mem)
  rwa [name] at at_

/-- A join has each binding whose referent the source fixes at the version its
inputs have it at, and the nodes of one of them. -/
theorem join_good (hl : StateLaws σ) (S : F.Sound) {j : String} {fork : State σ} {inputs : List (State σ)}
    (hf : joinFormed j fork inputs = true) (each : ∀ s ∈ inputs, WF s ∧ Good F s) :
    (WF (join σ j fork inputs) ∧ Good F (join σ j fork inputs)) ∧
      ∃ first ∈ inputs, NodesKept first (join σ j fork inputs) ∧
        ∀ r ver, F.Whole r → (join σ j fork inputs).rootVer r = some ver → first.rootVer r = some ver := by
  have hw := fun s hs => (each s hs).1
  have B := Bounds.formed_of hl hf
  have I := inputs_of hl hf hw
  have wJ := wellFormed_iff.1 (joinExtends σ hl j fork inputs hf fun s hs => (hw s hs).wellFormed).1
  obtain ⟨k, first, live, _, G, _, _⟩ := JoinStages.join_grows (j := j) (fork := fork) B.nonempty
  have G := G.trans (JoinStages.join_whole_grows j fork inputs)
  have hfi : first ∈ inputs := List.mem_of_getElem? (JoinStages.mem_liveInputs live)
  have base := (base_kept B I hw (first := first) (liveInputs σ inputs)).2.2.2
  have made := JoinStages.joinVersions_made j inputs (joinedRoots (liveInputs σ inputs) first)
    (joinBase j fork inputs (joinRemaining σ inputs) (liveInputs σ inputs) first)
  have kept : NodesKept first (join σ j fork inputs) :=
    kept_of_mem wJ fun n hn => G.nodes.subset (made.nodes.subset (base.1 first hfi n hn))
  have hhas : ∀ q ∈ joinedRoots (liveInputs σ inputs) first,
      (joinBase j fork inputs (joinRemaining σ inputs) (liveInputs σ inputs) first).has q.2 = true := by
    intro q hq
    have mem : q ∈ first.roots := (List.mem_filter.1 (List.mem_filter.1 hq).1).1
    obtain ⟨t, ht⟩ := Writes.version_typed (hw first hfi)
      (Bounds.lookup_mem_nodup first.roots (B.roots first hfi) (r := q.1) (ver := q.2) mem)
    exact has_of_tyOf ((base.2 first hfi).tyOf t ht)
  have G' : (join σ j fork inputs).rootVer = (JoinStages.versionsOf j fork inputs first).rootVer :=
    funext (HeaderSummary.rootVer_of_roots G.roots)
  -- A binding whose referent the source fixes has the version it has in the first input.
  have same : ∀ r ver, F.Whole r → (join σ j fork inputs).rootVer r = some ver → first.rootVer r = some ver := by
    intro r ver hr hv
    rw [G'] at hv
    have mem := mem_of_lookup _ hv
    rcases JoinStages.joinVersions_roots j inputs _ _ hhas (r, ver) mem with ⟨q, hq, e⟩ | ⟨mem, _⟩
    · have e1 : r = q.1 := congrArg Prod.fst e
      have bound : ∀ s ∈ inputs, ∀ v, s.rootVer q.1 = some v → F.version q.1 v := by
        intro s hs v hv'
        rcases hr with ⟨R, hR⟩ | part | run
        · exact ((each s hs).2.held q.1 R v (e1 ▸ hR) hv').1
        · obtain ⟨R, path, spot⟩ := part
          exact ((each s hs).2.parts q.1 R path v (e1 ▸ spot) hv').1
        · exact (each s hs).2.runs q.1 v (e1 ▸ run) hv'
      obtain ⟨common, differ⟩ := List.mem_filter.1 hq
      obtain ⟨here, all⟩ := List.mem_filter.1 common
      have at_ := Bounds.lookup_mem_nodup first.roots (B.roots first hfi) (r := q.1) (ver := q.2) here
      have agree : ((liveInputs σ inputs).all fun (_, st) => st.rootVer q.1 == some q.2) = true := by
        refine List.all_eq_true.2 fun p hp => ?_
        obtain ⟨i, s⟩ := p
        have some_ : (s.roots.lookup q.1).isSome = true := List.all_eq_true.1 all (i, s) hp
        obtain ⟨v, hv'⟩ := Option.isSome_iff_exists.1 some_
        have hs : s ∈ inputs := List.mem_of_getElem? (JoinStages.mem_liveInputs hp)
        have v1 := bound s hs v hv'
        have v2 := bound first hfi q.2 at_
        show (s.rootVer q.1 == some q.2) = true
        rw [show s.rootVer q.1 = some v from hv', S.one _ _ _ v1 v2]
        exact beq_self_eq_true _
      have differ : (!(liveInputs σ inputs).all fun (_, st) => st.rootVer q.1 == some q.2) = true := differ
      rw [agree] at differ
      cases differ
    · exact Bounds.lookup_mem_nodup first.roots (B.roots first hfi) (List.mem_filter.1 mem).1
  -- The fork's nodes are an input's, and its known referents every input's.
  have forked : Clear (fun r => ¬ F.Whole r) fork := by
    intro n hn
    rw [B.forkNodes first hfi] at hn
    exact (each first hfi).2.clear n (List.mem_of_mem_drop hn)
  have forkKnown : fork.known = F.known := (I.known first hfi).symm.trans (each first hfi).2.known
  have clear := clear_join j forked fun s hs => (each s hs).2.clear
  have projects : AllTargets (Projects F) fork := by
    intro n hn
    rw [B.forkNodes first hfi] at hn
    exact (each first hfi).2.projects n (List.mem_of_mem_drop hn)
  have joined := clear_join j projects fun s hs => (each s hs).2.projects
  refine ⟨⟨wJ, ?_, clear, joined, fun r R ver hr hv => ?_, fun y hy => ?_, fun r R path ver hr hv => ?_,
    fun r ver hr hv => (each first hfi).2.runs r ver hr (same r ver (.inr (.inr hr)) hv)⟩, first, hfi, kept, same⟩
  · exact G.known.trans (made.known.trans forkKnown)
  · obtain ⟨h1, h2⟩ := (each first hfi).2.held r R ver hr (same r ver (F.whole_of hr) hv)
    exact ⟨h1, h2.kept kept⟩
  · have at_ := (each first hfi).2.passed y hy
    have there : (JoinStages.versionsOf j fork inputs first).rootVer y ≠ none := by
      refine JoinStages.joinVersions_keeps j inputs y _ _ fun none_ => ?_
      have common : (y, entryVerName y) ∈ commonRoots (liveInputs σ inputs) first := by
        refine List.mem_filter.2 ⟨mem_of_lookup _ at_, List.all_eq_true.2 fun p hp => ?_⟩
        obtain ⟨i, s⟩ := p
        have found : s.roots.lookup y = some (entryVerName y) :=
          (each s (List.mem_of_getElem? (JoinStages.mem_liveInputs hp))).2.passed y hy
        show (s.roots.lookup y).isSome = true
        rw [found]
        rfl
      have some_ := ExitProof.lookup_isSome_of_mem common
      rw [show (commonRoots (liveInputs σ inputs) first).lookup y = none from none_] at some_
      cases some_
    cases hv : (join σ j fork inputs).rootVer y with
    | none => exact absurd ((congrFun G' y).symm.trans hv) there
    | some ver => exact (same y ver (S.whole y hy) hv).symm.trans at_
  · obtain ⟨h1, h2⟩ := (each first hfi).2.parts r R path ver hr (same r ver (.inr (.inl ⟨R, path, hr⟩)) hv)
    exact ⟨h1, h2.kept kept⟩

theorem good_join (hl : StateLaws σ) (S : F.Sound) {j : String} {fork : State σ} {inputs : List (State σ)}
    (hf : joinFormed j fork inputs = true) (each : ∀ s ∈ inputs, WF s ∧ Good F s) :
    WF (join σ j fork inputs) ∧ Good F (join σ j fork inputs) := (join_good hl S hf each).1

/-! ## A function's entry -/

/-- What the source fixes of the parameters: each whose referent it fixes is a
reference to its own, bound at the entry's version. -/
structure Enters (F : Fixes) (sig : EntrySig σ) : Prop where
  known : F.known = (entryRoots σ sig).known
  own : ∀ p ∈ sig.params, ∀ R, F.refers p.1 R →
    p.2.2 = true ∧ R = referentName p.1 ∧ F.version p.1 (entryVerName p.1)
  passed : ∀ y, F.passed y → ∃ ty, (y, ty, true) ∈ sig.params
  apart : ∀ p ∈ sig.params, p.2.2 = true → ¬ F.Whole (referentName p.1)
  part : ∀ p ∈ sig.params, ¬ F.part p.1
  run : ∀ p ∈ sig.params, ¬ F.run p.1

theorem good_entry (hl : StateLaws σ) {sig : EntrySig σ} (hf : sig.formed = true) (E : Enters F sig) :
    WF (stateAtEntry σ sig) ∧ Good F (stateAtEntry σ sig) := by
  have shape := entryRoots_shape hf
  have w := wellFormed_iff.1 (entryRoots_wellFormed hl hf)
  have knows : ∀ p ∈ sig.params, p.2.2 = true → (referentName p.1, formalReads σ sig p.1) ∈ F.known := by
    intro p hp isRef
    rw [E.known, shape.known]
    exact List.mem_map.2 ⟨p, List.mem_filter.2 ⟨List.mem_reverse.2 hp, isRef⟩, rfl⟩
  have q : QuietWF (entryRoots σ sig) (stateAtEntry σ sig) := by
    unfold stateAtEntry
    dsimp only
    have h0 := valuesFor_inv hl w
      ((entryClauses σ sig).flatMap Stated.names ++ (entryUses σ sig).map (·.root)).eraseDups
      (entryRoots σ sig).rootVer (some (entryUses σ sig))
    generalize (entryRoots σ sig).valuesFor
      ((entryClauses σ sig).flatMap Stated.names ++ (entryUses σ sig).map (·.root)).eraseDups
      (entryRoots σ sig).rootVer (some (entryUses σ sig)) = p at h0 ⊢
    obtain ⟨t, m⟩ := p
    have h1 := RootTypes.addMapped_fold h0.wf m .entry (fun i => s!"entry requirement {i}") sig.contract.requires
    have h2 := RootTypes.addMapped_fold h1.2 m .entry (fun i => s!"entry invariant {i}") (entryInvariants σ sig)
    exact ⟨(h0.quiet.trans h1.1).trans h2.1, h2.2⟩
  have clear : Clear (fun r => ¬ F.Whole r) (stateAtEntry σ sig) :=
    clear_entry sig E.apart
  -- A root of the entry that the source fixes is a parameter's own.
  have param : ∀ r ver, F.Whole r → (stateAtEntry σ sig).rootVer r = some ver →
      ∃ ty isRef, (r, ty, isRef) ∈ sig.params := by
    intro r ver hr hv
    rw [q.1.rootVer] at hv
    have mem := mem_of_lookup _ hv
    rw [shape.roots] at mem
    obtain ⟨⟨x, ty, isRef⟩, hp, at_⟩ := List.mem_flatMap.1 mem
    have hp := List.mem_reverse.1 hp
    have same : r = x := by
      cases isRef with
      | false =>
        simp only [paramRoots, List.mem_singleton, Prod.mk.injEq] at at_
        exact at_.1
      | true =>
        simp only [paramRoots, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at at_
        rcases at_ with at_ | at_
        · exact at_.1
        · exact absurd (at_.1 ▸ hr) (E.apart _ hp rfl)
    subst same
    exact ⟨ty, isRef, hp⟩
  have projects : AllTargets (Projects F) (stateAtEntry σ sig) := by
    apply all_entry
    rintro ⟨x, ty, isRef⟩ mem ref
    change isRef = true at ref
    subst isRef
    have formal := (entry_formal hf mem).2
    intro single
    change none = F.passedRun (referentName x)
    rw [passedRun_of_known w E.known.symm, State.projectionOf, formal]
    show none = (do guard (formalReads σ sig x).mode.isSome; return (formalReads σ sig x).capture)
    change (((formalReads σ sig x).mode.map Capture.formal).getD .plain).isRun = false at single
    cases mode : (formalReads σ sig x).mode with
    | none => rfl
    | some m => rw [mode] at single; cases single
  refine ⟨q.2, q.1.known.trans E.known.symm, clear, projects, fun r R ver hr hv => ?_, fun y hy => ?_,
    fun r R path ver hr hv => ?_, fun r ver hr hv => ?_⟩
  · obtain ⟨ty, isRef, hp⟩ := param r ver (F.whole_of hr) hv
    rw [q.1.rootVer] at hv
    obtain ⟨isRef', whole, version⟩ := E.own _ hp R hr
    cases (show isRef = true from isRef')
    have ver_ := (entryRoots_rootVer hf r ver hv).1
    subst ver_
    refine ⟨version, Holds.kept q.1.adds.kept ?_⟩
    have refers : (σ.referent ty).isSome = true := ((params_apart hf).2.2 _ hp).2
    obtain ⟨rty, hrty⟩ := Option.isSome_iff_exists.1 refers
    have n1 := node?_of_mem w.nodup (entryRoots_node_of hf hp
      (n := ⟨entryVerName r, .ver (.value ("&" ++ r)), ty⟩) (by simp [paramNodes, hrty]))
    have n2 := node?_of_mem w.nodup (entryRoots_node_of hf hp
      (n := ⟨"&" ++ r, .val (paramRef σ sig r), ty⟩) (by simp [paramNodes, hrty]))
    refine ⟨_, _, ty, n1, n2, whole.symm, rfl, rfl, rfl, ?_⟩
    have found : F.known.lookup R = some (formalReads σ sig r) := by
      have mem := knows _ hp rfl
      rw [← whole] at mem
      cases at' : F.known.lookup R with
      | none =>
        have some_ := ExitProof.lookup_isSome_of_mem mem
        rw [at'] at some_
        cases some_
      | some d =>
        have mem' := lookup_some_mem at'
        rw [E.known, shape.known] at mem'
        obtain ⟨p, _, e⟩ := List.mem_map.1 mem'
        obtain ⟨e1, e2⟩ := Prod.mk.inj e
        rw [← e2, referentName_inj (e1.trans whole)]
    refine ⟨?_, fun _ => ⟨_, found, rfl⟩⟩
    unfold Fixes.capture
    rw [found]
    rfl
  · obtain ⟨ty, hp⟩ := E.passed y hy
    rw [q.1.rootVer]
    exact entryRoots_rootVer_param hf hp
  · obtain ⟨_, _, hp⟩ := param r ver (.inr (.inl ⟨R, path, hr⟩)) hv
    exact absurd ⟨R, path, hr⟩ (E.part _ hp)
  · obtain ⟨_, _, hp⟩ := param r ver (.inr (.inr hr)) hv
    exact absurd hr (E.run _ hp)

/-- No binding of a run whose start the source fixes is bound at a function's entry. -/
theorem entry_no_run (hl : StateLaws σ) {sig : EntrySig σ} (hf : sig.formed = true) (E : Enters F sig) {r ver : String}
    (run : F.run r) : (stateAtEntry σ sig).rootVer r ≠ some ver := by
  intro hv
  -- The same walk with no version at all for such a binding.
  let bare : Fixes :=
    { refers := fun _ _ => False, spot := fun _ _ _ => False, run := F.run, version := fun _ _ => False,
      passed := fun _ => False, stays := F.stays, known := F.known }
  have E' : Enters bare sig :=
    ⟨E.known, fun _ _ _ h => h.elim, fun _ h => h.elim, fun p hp is whole => E.apart p hp is (by
      rcases whole with ⟨_, h⟩ | ⟨_, _, h⟩ | h
      · exact h.elim
      · exact h.elim
      · exact .inr (.inr h)), fun _ _ ⟨_, _, h⟩ => h, E.run⟩
  exact (good_entry hl hf E').2.runs r ver run hv

end Kernel.DescribeProof.KnownReferents
