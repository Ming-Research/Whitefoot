module

public import Whitefoot.DescribeProof.Expressions.RunParent
public import Whitefoot.DescribeProof.Forms.ReferencesHome
public import Whitefoot.DescribeProof.HeldReferences.Entry
public import Whitefoot.DescribeProof.HeldReferences.Header
public import Whitefoot.DescribeProof.ReferentVersions.WrittenOperands
public import Whitefoot.DescribeProof.WaysKept.CallActs
public import Whitefoot.StateProof.Header.Iterations

/-! # A nested run used as a projection parent (#2272)

Keep the prefix from the standing arrival when witnessing a temporary.
The projection and the slice each divide their own input at the state
where it was used.
-/

@[expose] public section

namespace Kernel.DescribeProof

open FormsProof StateProof StateProof.Growing StateProof.Extend StateProof.ValueActs

variable {σ : StateSetting} {S : State σ} {entry a b c : ArrivalAt σ}
  {inputs out mid next : SValuation → Prop} {pre since : List (Act σ)}
  {name : String} {useAct : Act σ}

/-- A range parent needs strict elements only when the generated act
actually divides it. A projection before a slice produces one place. -/
def StrictInput (S : State σ) (a : ArrivalAt σ) (inputs : SValuation → Prop) (x : String) : Prop :=
  ∀ v, inputs v → CoversUnder σ S a v → PassedLive.ParentValid S a v x →
    ∀ g, contentIn (evalAll σ v S) (S.canon x) = some g →
      ((S.tyOf (S.canon x)).bind σ.referent).isSome = true → StrictRun g

/-- At function entry the residual path must contain a slot index.
An empty residual path can never supply one. -/
theorem StrictRun.argument {sig : EntrySig σ} {x : String} {tx ty : σ.Ty} {p : Place}
    {g : Held} (led : ArgumentsLed σ sig a) (param : (x, tx, true) ∈ sig.params)
    (place : a.place x = some p) (got : a.store.get? p = some g)
    (refers : σ.referent tx = some ty) : StrictRun g := by
  intro rb es ks eq e mem same
  subst g
  subst e
  have index := (led.2 x tx p rb es ks ty param place got refers _ mem).2
  have empty : slotUnder σ ty [] = none := by
    unfold slotUnder
    split <;> simp
  change (slotUnder σ ty (rb.path.drop rb.path.length)).isSome = true at index
  simp [empty] at index

open HeldReferences

/-- Track the version itself. No current holder or later use is
required when a binding passes through a control-flow boundary. -/
def StrictBindings (S : State σ) (v : SValuation) : Prop :=
  ∀ r ver t ty, (r, ver) ∈ S.roots → S.tyOf ver = some t → σ.referent t = some ty →
    S.placesKnown ver = true →
    ∀ g, contentIn (evalAll σ v S) ver = some g → StrictRun g

/-- Track the canonical source of a whole binding update until the
declaration or assignment consumes it. -/
def StrictName (S : State σ) (v : SValuation) (x : String) : Prop :=
  ∀ t ty, S.tyOf x = some t → σ.referent t = some ty → S.placesKnown x = true →
    ∀ g, contentIn (evalAll σ v S) x = some g → StrictRun g

theorem StrictName.move {T : State σ} {v w : SValuation} {x : String}
    (was : StrictName S v x) (wf : WF S) (wt : WF T)
    (sub : ∀ n ∈ S.nodes, n ∈ T.nodes) (keeps : KeepsInputs S v w)
    (has : S.has x = true) : StrictName T w x := by
  intro t ty typed ref known g content
  rw [tyOf_cases wf.wellFormed wt.wellFormed sub (.inl has)] at typed
  rw [known_in wf.wellFormed wt.wellFormed sub has] at known
  rw [content_kept wf.wellFormed wt.wellFormed sub keeps has] at content
  exact was t ty typed ref known g content

/-- A new version with known targets copies the value of the operand
that this edge prepared. Conditional writes have no known targets. -/
theorem StrictBindings.after {T : State σ} {v w : SValuation} {act : Act σ} {made : List String}
    (was : StrictBindings S v) (wf : WF S) (wt : WF T)
    (sub : ∀ n ∈ S.nodes, n ∈ T.nodes) (keeps : KeepsInputs S v w)
    (temps : ∀ x ∈ made, StrictName S v x) (kept : ActKept S made act)
    (change : ∀ r x, (r, x) ∈ T.roots → ReferentVersions.BindingChange S T act r x) :
    StrictBindings T w := by
  intro r x t ty mem typed ref known g content
  rcases change r x mem with before | ⟨n, node, nothing⟩ | ⟨y, tp, binds, ht, node⟩
  · have old : StrictName S v x := fun t ty => was r x t ty before
    exact old.move wf wt sub keeps (has_of_isVer (wf_rootVer wf.wellFormed _ before))
      t ty typed ref known g content
  · obtain ⟨among, named⟩ := node?_mem node
    exact absurd known (by rw [← named, unknown_of_kind wt.wellFormed among nothing]; decide)
  · have eq : tp = t := Option.some.inj ((Extend.tyOf_of_node? node).symm.trans typed)
    subst t
    have temp := temps _ (kept.binds y binds (by rw [ht, Option.bind_some, ref]; rfl))
    have among := (node?_mem node).1
    have same : contentIn (evalAll σ w T) x = contentIn (evalAll σ w T) (S.canon y) :=
      node_content wt.wellFormed w among
    rw [(passes_on wt.wellFormed among (.inr (.inl rfl))).2] at known
    have type : T.tyOf (S.canon y) = some tp := by
      rw [tyOf_cases wf.wellFormed wt.wellFormed sub (.inl (has_of_tyOf ht)), ht]
    exact temp.move wf wt sub keeps (has_of_tyOf ht) tp ty type ref known g (same.symm.trans content)

theorem StrictBindings.quiet {T : State σ} {v w : SValuation}
    (was : StrictBindings S v) (wf : WF S) (wt : WF T)
    (q : Quiet S T) (keeps : KeepsInputs S v w) : StrictBindings T w := by
  intro r ver t ty mem typed ref known g content
  rw [q.roots] at mem
  have old : StrictName S v ver := fun t ty => was r ver t ty mem
  exact old.move wf wt q.adds.nodes keeps (has_of_isVer (wf_rootVer wf.wellFormed _ mem))
    t ty typed ref known g content

theorem StrictBindings.at_entry (laws : StateLaws σ) {sig : EntrySig σ} {v : SValuation}
    (arrival : EntryArrival σ sig a) (led : ArgumentsLed σ sig a)
    (cover : CoversUnder σ (stateAtEntry σ sig).readMeasures a v) :
    StrictBindings (stateAtEntry σ sig).readMeasures v := by
  have more := entry_state laws arrival.1
  have before := entry_cover laws arrival.1 more cover
  refine StrictBindings.quiet (v := v) ?_ (wellFormed_iff.mp (entryRoots_wellFormed laws arrival.1))
    more.2 more.1 (fun _ _ => rfl)
  intro r ver _ _ mem _ _ known g content
  obtain ⟨t, param⟩ := entry_known arrival.1 mem known
  obtain ⟨p, h, place, got, _, _, reference⟩ := arrival.2.2.2.1 r t true param
  obtain ⟨_, _, ty, _, refers, _⟩ := reference rfl
  rw [(entryRoots_root_mem arrival.1 mem).1] at content
  cases Option.some.inj (content.symm.trans (entryRoots_root_content arrival v before param place got))
  exact StrictRun.argument led param place got refers

theorem StrictBindings.held (laws : StateLaws σ) {v : SValuation} (strict : StrictBindings S v)
    (wf : S.WellFormed = true) (plain : ReferentVersions.PlainBindings S)
    (held : S.holdersOf name ≠ []) (known : S.placesKnown name = true)
    {g : Held} (content : contentIn (evalAll σ v S) (S.canon name) = some g)
    (type : ((S.tyOf (S.canon name)).bind σ.referent).isSome = true) : StrictRun g := by
  obtain ⟨⟨r, ver⟩, mem⟩ := List.exists_mem_of_ne_nil _ held
  obtain ⟨_, found⟩ := Option.isSome_iff_exists.mp type
  obtain ⟨t, typed, ref⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨root, _, same, types⟩ := holder_link_of_plain laws wf plain mem
  refine strict r ver t _ root (types.symm.trans typed) ref ?_ g (holder_value wf plain mem content)
  rw [← same]
  unfold State.placesKnown
  rw [known_canon S _ (canon_of_has wf (Iterations.has_of_content content))]
  exact known

section
open ClauseReads
variable {v w : SValuation}

/-- At the loop boundary a summary and its input read the same binding,
even if that binding is no longer valid. -/
theorem StrictBindings.atHeader {E I : State σ} (was : StrictBindings I v) (laws : StateLaws σ)
    (derives : State σ → Obligation → Bool) {h : HeaderInfo} {nexts : List (State σ)}
    (A : Arrived E I h) (formed : h.formedIn E nexts = true)
    (own : h.binderOwn E (HeaderInvariants.clauseNames h) = true)
    (described : h.describesInput I = true) (retained : I = E ∨ h.keptBy E I = true)
    (cover : CoversUnder σ I a v) (keeps : KeepsInputs E v w) (summary : SummaryHolds σ E h w a) :
    StrictBindings (header σ derives E h).readMeasures w := by
  intro r x t ty mem typed ref known g content
  have old := header_reference_mem laws derives A formed own mem typed ref
  have H := headerReads laws derives A.wE formed
  have final := FormsProof.header_made laws derives A.wE formed
  have has := has_of_isVer (wf_rootVer H.wfs (r, x) old)
  rw [tyOf_cases H.wfs final.wf final.sub (.inl has)] at typed
  rw [known_in H.wfs final.wf final.sub has] at known
  rw [content_kept H.wfs final.wf final.sub (show KeepsInputs (headerSummaries E h) w w from
    fun _ _ => rfl) has] at content
  cases summed : h.summaries.any (·.1 == r) with
  | true =>
    obtain ⟨⟨r', ls⟩, listed, eq⟩ := List.any_eq_true.mp summed
    have same : r' = r := beq_iff_eq.mp eq
    subst r'
    obtain ⟨y, input, yt, ky⟩ := summary_prior laws A formed described retained old typed ref known
    have ok := HeaderSummary.headerFormed_of formed
    have ordinary := (JoinCovered.formal_same A.wE A.wI A.known r).trans (ok.typed r ls listed).2
    obtain ⟨_, _, place, got, saved⟩ := HeaderSummary.summary_stored summary listed
    obtain ⟨_, _, D⟩ := (HeaderSummary.summariesShape ok).done r ls listed
    have name : x = HeaderSummary.versionName h r := D.root (r, x) old rfl
    have reads : contentIn (evalAll σ w (headerSummaries E h)) x =
        contentIn (evalAll σ w (headerSummaries E h)) (h.summaryName r) := by
      rw [name]
      exact node_content H.wfs w (node?_mem D.version).1
    rw [reads] at content
    exact was r y t ty input yt ref ky g
      ((ordinary_held cover input ordinary place).1.symm.trans (got.trans (saved.symm.trans content)))
  | false =>
    obtain ⟨here, input, _⟩ := unchanged_version laws A formed retained old summed typed ref known
    have sub := (headerSummaries_made laws (wellFormed_iff.mp A.wE) (headerOk_of formed)).rooted.adds.nodes
    rw [tyOf_cases A.wE H.wfs sub (.inl here), ← tyOf_cases A.wE A.wI A.sub (.inl here)] at typed
    rw [known_in A.wE H.wfs sub here, ← known_in A.wE A.wI A.sub here] at known
    have fixed : KeepsInputs E v v := fun _ _ => rfl
    rw [content_kept A.wE H.wfs sub keeps here, ← content_kept A.wE A.wI A.sub fixed here] at content
    exact was r x t ty input typed ref known g content

open JoinCovered JoinStages

theorem StrictBindings.joinWhole (was : StrictBindings S v) {j : String} {fork : State σ}
    {inputs : List (State σ)} {i k : Nat} {first J : State σ}
    (take : Take j fork inputs i k S first J (v.atJoin S a j i)) (fresh : S.namesJoin j = false) :
    StrictBindings J (v.atJoin S a j i) := by
  intro r x t ty mem typed ref known g content
  have wf := take.wf S take.mem
  obtain ⟨y, here, types, from_⟩ := join_input take (rv := (r, x)) mem
  have old : (r, y) ∈ S.roots := mem_of_lookup _ here
  have has := has_of_isVer (wf_rootVer wf (r, y) old)
  have moved : J.placesKnown y = true →
      contentIn (evalAll σ (v.atJoin S a j i) J) y = some g → StrictRun g := by
    intro hy got
    rw [known_in wf take.jwf take.sub has] at hy
    have type := types.symm.trans typed
    rw [tyOf_cases wf take.jwf take.sub (.inl has)] at type
    rw [content_kept wf take.jwf take.sub (Identities.keeps_atJoin fresh v a i) has] at got
    exact was r y t ty old type ref hy g got
  rcases from_ with same | ⟨_, ins, tx, input, node⟩
  · change x = y at same
    subst x
    exact moved known content
  let u := v.atJoin S a j i
  have same : contentIn (evalAll σ u J) x = contentIn (evalAll σ u J) y :=
    (node_content take.jwf u node).trans (joined_content J u (evalAll σ u J) x tx take.took input)
  have hy := (joined_selected take.jwf node input take.took (evalAll σ u J) known).1
  exact moved hy (same.symm.trans content)

theorem StrictBindings.atJoin (was : StrictBindings S v) (laws : StateLaws σ)
    {j : String} {fork : State σ} {inputs : List (State σ)} {i : Nat}
    (formed : joinFormed j fork inputs = true) (wfs : ∀ s ∈ inputs, s.WellFormed = true)
    (input : inputs[i]? = some S) (choice : (v.atJoin S a j i).choosesIn (join σ j fork inputs).readMeasures) :
    StrictBindings (join σ j fork inputs).readMeasures (v.atJoin S a j i) := by
  obtain ⟨_, _, take, _⟩ := FormsProof.join_taken laws formed wfs input
    (w := v.atJoin S a j i) (by simp [SValuation.atJoin]) choice
  have quiet := join_parts_wf laws (j := j) (fork := fork) (inputs := inputs) (wellFormed_iff.mp take.jwf)
  have more := readMeasures_more laws quiet.2
  exact (was.joinWhole take (join_fresh_input formed input)).quiet (wellFormed_iff.mp take.jwf)
    more.wf (quiet.1.trans more.quiet) (fun _ _ => rfl)

end

/-- The valid holder supplies both the placement and the stored
reference at this cut. No search by equality of referents is needed. -/
theorem StrictInput.of_holder (wf : S.WellFormed = true) (held : S.holdersOf name ≠ [])
    (stored : ∀ v, inputs v → CoversUnder σ S a v → ∀ r ∈ S.holdersOf name, ∀ p,
      a.place r.1 = some p → σ.refValid a.history p.root = true →
      ∀ g, a.store.get? p = some g → StrictRun g) : StrictInput S a inputs name := by
  intro v hv cv valid g content _
  have same := canon_of_has wf (Iterations.has_of_content content)
  obtain ⟨r, mem, p, place, live, value⟩ :=
    heldReferenceValid_source (PassedLive.holder_valid_of valid same held) held
  exact stored v hv cv r mem p place live g ((sameHeld_eq value).trans content)

/-- The arguments of a call may consume owners. Any range still
present when its continuation starts was stored at the same place
when the frame started the row. -/
theorem StrictRun.edge_entry {R : Reader} {src : SourceProgram} {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
    {st : State (R.setting src)} {c : ArrivalAt (R.setting src)} {ins : SValuation → Prop}
    (reads : R.Reads src) (origin : EdgeFrom R src m prior s f st c ins)
    (admitted : ∃ u, ins u) {p : Place} {g : Held} (got : c.store.get? p = some g)
    (initial : m.store.get? p = some g → StrictRun g) : StrictRun g := by
  cases origin with
  | point => exact initial got
  | called _ _ _ _ _ _ _ _ _ _ _ into _ _ taken _ _ _ =>
    obtain ⟨_, fromCall⟩ := admitted
    obtain ⟨v, held, covers, _⟩ := fromCall.1
    have kept := eaten_references taken (WaysKept.call_operands reads into).operands ⟨v, held, covers⟩
    intro rb es ks eq
    subst g
    exact initial (kept p _ got rfl) rb es ks rfl

private theorem interval_parent_type (laws : StateLaws σ) {v : SValuation}
    {len root lo hi parent : String} {path : SPath} {ty : σ.Ty} {mode : RangeMode} {e : Term}
    (formed : (Act.formRange name len root path ty (.interval mode lo hi (some parent)) e).formedIn S = true)
    (taken : ActTaken σ S v a b (.formRange name len root path ty (.interval mode lo hi (some parent)) e)) :
    ((S.tyOf (S.canon parent)).bind σ.referent).isSome = true := by
  obtain ⟨_, _, atRange, _⟩ := id taken
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  obtain ⟨⟨_, same⟩, _⟩ := formed.2.2
  rw [HeldReferences.sameTy_some laws same, Option.bind_some]
  unfold rangeAt at atRange
  dsimp only [Id.run, pure, bind] at atRange
  split at atRange
  · cases h : σ.referent ty with
    | some => rfl
    | none => rw [h] at atRange; cases atRange
  · cases atRange

private theorem slice_parent_type (laws : StateLaws σ) {v : SValuation}
    {len r lo hi : String} {ty : σ.Ty} {mode : RangeMode} {e : Term}
    (formed : (Act.slice name len r mode lo hi ty e).formedIn S = true)
    (took : ActTaken σ S v a b (.slice name len r mode lo hi ty e)) :
    ((S.tyOf (S.canon r)).bind σ.referent).isSome = true := by
  simp only [Act.formedIn, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at formed
  obtain ⟨t, mem⟩ := List.exists_mem_of_ne_nil _ formed.1.1.2
  have ok := (Bool.and_eq_true_iff.1 (List.all_eq_true.1 formed.2 t mem)).1
  unfold State.sliceFormed at ok
  split at ok
  · obtain ⟨u, found, eq⟩ := (Option.any_eq_true ..).1 (Bool.and_eq_true_iff.1 ok).2
    have same := laws.same_ty _ _ eq
    obtain ⟨_, _, at_, _⟩ := took
    rw [found, ← same]
    unfold sliceAt at at_
    dsimp only at at_
    split at at_
    · next target _ _ _ h _ => rw [Option.bind_some, h]; rfl
    · cases at_
  · obtain ⟨u, found, _⟩ := (Option.any_eq_true ..).1 ok
    exact Option.isSome_iff_exists.2 ⟨u, found⟩

section
variable {v w : SValuation} {act : Act σ} {made : List String}

/-- An evaluated range at a new reference node is the range supplied
to the producing act. A plain target cannot provide such a value. -/
private theorem strict_node (wt : WF (S.perform act)) (output : ActOutput S act v w)
    {ts : List RefTarget} {ty : σ.Ty}
    (node : (⟨name, .val (.ref ts), ty⟩ : SNode σ) ∈ (S.perform act).nodes)
    (strict : ∀ t ∈ ts, t.capture.isRun = true → ∀ g, v.own name = some g → StrictRun g) :
    (S.perform act).has ((S.perform act).canon name) = true ∧
      StrictName (S.perform act) w ((S.perform act).canon name) := by
  have val : (S.perform act).isVal name = true :=
    isVal_iff.mpr ⟨_, _, node?_of_mem (wf_parts wt.wellFormed).1 node, rfl⟩
  rw [wt.canon (has_of_isVal val)]
  refine ⟨has_of_isVal val, ?_⟩
  intro _ _ _ _ _ g content rb es keys eq
  subst g
  rw [← output.2 name val] at content
  have result := val_content wt.wellFormed node rfl content
  unfold nodeContent at result
  dsimp only at result
  split at result
  · next t found =>
    have run := range_given_run (st := S.perform act) (v := v) (t := t) (x := name) result
    refine strict t (List.mem_of_find?_eq_some found) run (.range rb es keys) ?_ rb es keys rfl
    unfold RefTarget.given at result
    rw [ite_eq_left run] at result
    split at result
    · next b ps ks own =>
      split at result
      · exact own.trans result
      · cases result
    · cases result
  · cases result

theorem StrictBindings.divided (was : StrictBindings S v) (laws : StateLaws σ) (wf : WF S)
    (plain : ReferentVersions.PlainBindings S) (temps : ∀ x ∈ made, StrictName S v x)
    (kept : ActKept S made act) {x : String} (divides : x ∈ act.divides)
    (known : S.placesKnown x = true) (type : ((S.tyOf (S.canon x)).bind σ.referent).isSome = true)
    (g : Held) (content : contentIn (evalAll σ v S) (S.canon x) = some g) : StrictRun g := by
  rcases kept.divides x divides type with held | mem
  · exact was.held laws wf.wellFormed plain held known content type
  obtain ⟨_, found⟩ := Option.isSome_iff_exists.mp type
  obtain ⟨t, typed, ref⟩ := Option.bind_eq_some_iff.mp found
  refine temps _ mem t _ typed ref ?_ g content
  unfold State.placesKnown
  rw [known_canon S _ (canon_of_has wf.wellFormed (has_of_tyOf typed))]
  exact known

private theorem strict_entries {len map set : String} {ty : σ.Ty} {e : Term}
    (taken : ActTaken σ S v a b (.entries name len map set ty e))
    {g : Held} (value : v.own name = some g) : StrictRun g := by
  obtain ⟨_, p, _, _, _, _, _, _, _, _, _, _, _, own, _⟩ := mapEntriesAt_parts taken.2.2
  cases Option.some.inj (value.symm.trans own)
  intro rb es ks eq
  cases eq
  intro q mem same
  obtain ⟨key, _, rfl⟩ := List.mem_map.mp mem
  have longer : p.path.length = (p.path ++ [Layout.slots, Sparse.index key]).length :=
    congrArg (fun place : Place => place.path.length) same
  simp at longer

theorem StrictBindings.makes (was : StrictBindings S v) (laws : StateLaws σ) (wf : WF S)
    (plain : ReferentVersions.PlainBindings S) (temps : ∀ x ∈ made, StrictName S v x)
    (kept : ActKept S made act) (formed : act.formedIn S = true)
    (taken : ActTaken σ S v a b act) (output : ActOutput S act v w)
    (makes : act.makesReference? = some name) :
    (S.perform act).has ((S.perform act).canon name) = true ∧
      StrictName (S.perform act) w ((S.perform act).canon name) := by
  have wt := (perform_addsWF laws wf act formed).2
  have quiet : act.quiet = true := by cases act <;> first | rfl | cases makes
  have same := quiet_same quiet taken
  subst b
  cases act <;> simp [Act.makesReference?] at makes
  case read x _ _ =>
    subst x
    refine ⟨(read_source_version laws wf.wellFormed formed output).1.1, ?_⟩
    intro t ty typed ref known g content
    obtain ⟨ver, root, old, type, places, _⟩ :=
      (read_source_version laws wf.wellFormed formed output).2 g t ty content typed ref known
    exact was _ ver t ty (mem_of_lookup _ root) type ref places g old
  case form x root path ty extent =>
    subst x
    have tests := formed
    simp only [Act.formedIn, Bool.and_eq_true] at tests
    obtain ⟨⟨fresh, pathOk⟩, reads, _⟩ := tests
    obtain ⟨_, ver, _, _, _, _, _, hr, _⟩ := referencePath_spec pathOk
    have added := formRef_added laws wf (fresh_name fresh) pathOk (extent := extent) (fun e eq => by
      subst eq
      exact termReads_ok reads) hr
    have node := added.2.1.adds.nodes _ (by
      rw [addValue_new_nodes _ _ _ _ (fresh_name fresh).new]
      exact List.mem_cons_self : (⟨name, .val (.ref [⟨[], root, ver, path.canonical S.canon,
        .plain, S.projectionOf root, none, false, false⟩]), ty⟩ : SNode σ) ∈ _)
    refine strict_node wt output node ?_
    intro t mem run
    rw [List.mem_singleton.mp mem] at run
    cases run
  case refPart x _ _ _ =>
    subst x
    have source := (KnownReferents.FixedSource.part formed).1
    refine ⟨?_, ?_⟩
    · rw [source.canon]
      exact has_of_mem (node?_mem source.node).1
    intro _ _ _ _ _ g content rb es ks eq
    subst g
    exact False.elim (RunOrigins.part_not_range laws wf.wellFormed formed content)
  case entries x _ _ _ _ _ =>
    subst x
    refine strict_node wt output (node?_mem (KnownReferents.FixedSource.entries formed).node).1 ?_
    exact fun _ _ _ _ value => strict_entries taken value
  case slice x _ _ _ _ _ _ _ =>
    subst x
    refine strict_node wt output (node?_mem (KnownReferents.FixedSource.slice formed).node).1 ?_
    intro _ _ _ g value
    refine StrictRun.slice laws taken value (was.divided laws wf plain temps kept List.mem_cons_self ?_
      (slice_parent_type laws formed taken))
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    exact formed.1.2
  case formRange x len root path ty sel e =>
    subst x
    obtain ⟨_, _, source⟩ := KnownReferents.FixedSource.interval formed
    refine strict_node wt output (node?_mem source.node).1 ?_
    intro _ _ _ g value
    cases sel with
    | interval mode lo hi parent =>
      refine StrictRun.interval laws taken value ?_
      intro x eq
      subst parent
      refine was.divided laws wf plain temps kept List.mem_cons_self ?_ (interval_parent_type laws formed taken)
      simp only [Act.formedIn, Bool.and_eq_true] at formed
      exact formed.2.2.1.1.2
    | page | segment | all =>
      obtain ⟨_, _, _, slots, _⟩ := taken
      obtain ⟨physical, _⟩ := slots (fun _ _ _ _ impossible => by cases impossible)
      rw [value] at physical
      exact StrictRun.slots physical
    | _ => simp [Act.formedIn] at formed

/-- The available temporaries are exactly those retained by madeNext.
An act that may end references clears this list. -/
structure StrictReady (S : State σ) (u : SValuation) (made : List String) : Prop where
  plain : ReferentVersions.PlainBindings S
  bindings : StrictBindings S u
  temps : ∀ x ∈ made, S.has x = true ∧ StrictName S u x

theorem StrictReady.advance (was : StrictReady S v made) (laws : StateLaws σ) (wf : WF S)
    (formed : act.formedIn S = true) (edge : S.edgeAct act = true)
    (kept : ActKept S made act) (taken : ActTaken σ S v a b act) (output : ActOutput S act v w) :
    StrictReady (S.perform act) w (madeNext S made act) := by
  obtain ⟨adds, wt⟩ := perform_addsWF laws wf act formed
  have change := fun r x (mem : (r, x) ∈ (S.perform act).roots) =>
    ReferentVersions.binding_change laws wf formed edge mem
  have temps := fun x mem => (was.temps x mem).2
  refine ⟨was.plain.after wf wt adds.nodes change,
    was.bindings.after wf wt adds.nodes output.1 temps kept change, ?_⟩
  intro x mem
  unfold madeNext at mem
  split at mem
  · cases mem
  · rcases List.mem_append.mp mem with new | old
    · obtain ⟨y, eq, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp new)
      exact was.bindings.makes laws wf was.plain temps kept formed taken output eq
    · obtain ⟨has, strict⟩ := was.temps x old
      refine ⟨?_, strict.move wf wt adds.nodes output.1 has⟩
      obtain ⟨n, hn, rfl⟩ := node_of_has has
      exact has_of_mem (adds.nodes n hn)

end

theorem RunForm.strict_output (laws : StateLaws σ) {rd : ActReads σ} {run : RunBorrow}
    {source : RunSource} {lo hi : String} {ty : σ.Ty} {form : List (Act σ)}
    (forms : RunForm rd name run source lo hi ty form)
    (wf : S.WellFormed = true) (formed : S.actsFormed form = true)
    (taken : ActsTaken σ S form a b inputs out)
    (prior : ∀ x, source.parent = some x → StrictInput S a inputs x)
    {w : SValuation} (holds : out w) (covers : CoversUnder σ (S.applyAll form) b w)
    {h : Held} (content : contentIn (evalAll σ w (S.applyAll form)) ((S.applyAll form).canon name) = some h) :
    StrictRun h := by
  cases forms with
  | known root path =>
    obtain ⟨_, v, batch, hv, cv, fresh, took, _, value⟩ :=
      IntervalInput.formRange laws wf (RootTypes.formed_cons formed).1 (from_one taken w holds) covers content
    refine StrictRun.interval laws took value ?_
    intro x parent g got
    rw [evalAll_supply v S batch fresh] at got
    refine prior x parent v hv cv (PassedLive.parent_valid ?_ fresh took) g got ?_
    · exact Option.mem_toList.mpr parent
    have ok := (RootTypes.formed_cons formed).1
    rw [parent] at ok took
    exact interval_parent_type laws ok took
  | part parent _ same _ =>
    obtain ⟨_, v, batch, hv, cv, fresh, took, _, value⟩ :=
      IntervalInput.slice laws wf (RootTypes.formed_cons formed).1 (from_one taken w holds) covers content
    refine StrictRun.slice laws took value ?_
    intro g got
    rw [evalAll_supply v S batch fresh] at got
    exact prior parent same v hv cv (PassedLive.parent_valid List.mem_cons_self fresh took) g got
      (slice_parent_type laws (RootTypes.formed_cons formed).1 took)
  | below parent tr =>
    let part : Act σ := .refPart ("%" ++ name ++ " base") parent source.below tr
    let slice : Act σ := .slice name (name ++ " length") ("%" ++ name ++ " base")
      source.mode lo hi ty (.sub (.name hi) (.name lo))
    obtain ⟨_, _, _, tail⟩ := taken_split [part] (ys := [slice]) taken
    obtain ⟨ok, rest⟩ := RootTypes.formed_cons formed
    have well := (RootTypes.perform_wf laws (wellFormed_iff.mp wf) ok).wellFormed
    obtain ⟨_, _, _, _, _, _, took, _, value⟩ :=
      IntervalInput.slice laws well (RootTypes.formed_cons rest).1 (from_one tail w holds) covers content
    refine StrictRun.slice laws took value ?_
    intro g got rb es ks eq
    subst g
    exact False.elim (RunOrigins.part_not_range laws wf ok got)

/-- Follow the same value through the operands between the inner
formation and the outer projection. -/
theorem RunForm.strict_after (laws : StateLaws σ) {rd : ActReads σ} {run : RunBorrow}
    {source : RunSource} {lo hi : String} {ty : σ.Ty} {form : List (Act σ)}
    (forms : RunForm rd name run source lo hi ty form)
    (wf : S.WellFormed = true) (formed : S.actsFormed (form ++ since) = true)
    (taken : ActsTaken σ S (form ++ since) a b inputs out)
    (still : ∀ x ∈ since, steady x = true)
    (prior : ∀ x, source.parent = some x → StrictInput S a inputs x) :
    StrictInput (S.applyAll (form ++ since)) b out name := by
  intro w holds covers _ h content _
  rw [State.applyAll_append] at covers content
  obtain ⟨first, rest⟩ := RootTypes.formed_append formed
  obtain ⟨_, _, made, tail⟩ := taken_split form taken
  obtain ⟨v, hv, cv, later⟩ := later_of_acts laws tail (acts_wellFormed laws wf first) rest still w holds covers
  have typed : ∃ t, RootTypes.valueTy (S.applyAll form) name = some t := by
    obtain ⟨init, last, eq, main⟩ := forms.last
    rw [eq] at first ⊢
    rw [State.applyAll_append]
    obtain ⟨before, final⟩ := RootTypes.formed_append first
    exact main_typed laws (acts_wellFormed laws wf before) main (RootTypes.formed_cons final).1
  obtain ⟨_, type⟩ := typed
  unfold RootTypes.valueTy at type
  rw [later.names name (RootTypes.known_of_ty (st := S.applyAll form) (x := name) type), later.content (has_of_tyOf type)] at content
  exact forms.strict_output laws wf first made prior hv cv content

/-- The parent is live at every covered input to the next act. -/
def LiveInput (S : State σ) (entry : ArrivalAt σ) (inputs : SValuation → Prop)
    (pre : List (Act σ)) (b : ArrivalAt σ) (out : SValuation → Prop) (name : String) : Prop :=
  ∀ v, out v → CoversUnder σ (S.applyAll pre) b v →
    LiveReference S entry inputs pre b out v name

private theorem live_production (laws : StateLaws σ) {act : Act σ}
    (first : ActsTaken σ S pre entry a inputs mid)
    (wf : (S.applyAll pre).WellFormed = true)
    (formed : (S.applyAll pre).actsFormed (act :: since) = true)
    (arg : Formed.argumentAct act = true) (makes : act.makesReference? = some name)
    (fresh : ∀ root path, act ≠ .read name root path)
    (taken : ActsTaken σ (S.applyAll pre) (act :: since) a b mid out)
    (safe : ∀ x ∈ since, x.mayEnd = false)
    (parents : ∀ x ∈ act.divides, (S.applyAll pre).holdersOf x ≠ [] ∨ LiveInput S entry inputs pre a mid x)
    (used : ActsTaken σ ((S.applyAll pre).applyAll (act :: since)) [useAct] b c out next)
    (divides : name ∈ useAct.divides) :
    LiveInput S entry inputs (pre ++ act :: since) b out name := by
  obtain ⟨one, rest⟩ := RootTypes.formed_cons formed
  obtain ⟨gives, new, how⟩ := PassedLive.makes_new one arg makes fun r p eq => (fresh r p eq).elim
  have has := how.resolve_left fun ⟨r, eq⟩ => fresh r [] eq
  have after := (RootTypes.perform_wf laws (wellFormed_iff.mp wf) one).wellFormed
  have later := keepsNames_acts laws since after rest
  have canon : (S.applyAll (pre ++ act :: since)).canon name = name := by
    rw [State.applyAll_append]
    exact (later.canon (.inl has)).trans (canon_of_has after has)
  obtain ⟨d, vals, made, tail⟩ := taken_split [act] (ys := since) taken
  intro v holds covers
  rw [State.applyAll_append] at covers
  obtain ⟨_, freshInputs, took⟩ := prepare_one used v holds covers
  have valid := PassedLive.parent_valid divides freshInputs took
  have here := canon
  rw [State.applyAll_append] at here
  obtain ⟨h, content⟩ := valid.content (congrArg ((S.applyAll pre).applyAll (act :: since)).canon here)
  refine .made pre since act a d b mid vals out v name h first made gives
    (by rw [canon]; exact new) (by rw [canon]; exact has) ?_ ?_ (PassedLive.taken_unended safe tail)
  · intro x mem u admitted before
    rcases parents x mem with holders | live
    · obtain ⟨_, supply, step⟩ := prepare_one made u admitted before
      exact .held _ _ _ _ _ (PassedLive.holder_valid_of (PassedLive.parent_valid mem supply step)
        (canon_of_has wf (PassedLive.parent_known one mem)) holders) holders
    · exact live u admitted before
  · rw [State.applyAll_append]
    exact content

/-- The inner run starts at its own base read. If a projection precedes
the slice, that intermediate reference is live by its production even
though no binding holds it. -/
theorem RunForm.live_input (laws : StateLaws σ) {rd : ActReads σ} {run : RunBorrow}
    {source : RunSource} {lo hi : String} {ty : σ.Ty} {form : List (Act σ)}
    (forms : RunForm rd name run source lo hi ty form)
    (first : ActsTaken σ S pre entry a inputs mid)
    (wf : (S.applyAll pre).WellFormed = true)
    (formed : (S.applyAll pre).actsFormed (form ++ since) = true)
    (taken : ActsTaken σ (S.applyAll pre) (form ++ since) a b mid out)
    (safe : ∀ x ∈ since, x.mayEnd = false)
    (held : ∀ x, source.parent = some x → (S.applyAll pre).holdersOf x ≠ [])
    (used : ActsTaken σ ((S.applyAll pre).applyAll (form ++ since)) [useAct] b c out next)
    (divides : name ∈ useAct.divides) :
    LiveInput S entry inputs (pre ++ (form ++ since)) b out name := by
  cases forms with
  | known root path =>
    refine live_production laws first wf (name := name) (since := since) formed rfl rfl
      (fun _ _ bad => by cases bad) taken safe ?_ used divides
    exact fun x mem => .inl (held x (Option.mem_toList.mp mem))
  | part parent _ same _ =>
    refine live_production laws first wf (name := name) (since := since) formed rfl rfl
      (fun _ _ bad => by cases bad) taken safe ?_ used divides
    intro x mem
    have eq : x = parent := List.mem_singleton.mp mem
    subst x
    exact .inl (held parent same)
  | below parent tr _ same _ _ =>
    let part : Act σ := .refPart ("%" ++ name ++ " base") parent source.below tr
    let slice : Act σ := .slice name (name ++ " length") ("%" ++ name ++ " base")
      source.mode lo hi ty (.sub (.name hi) (.name lo))
    obtain ⟨d, vals, projection, remaining⟩ := taken_split [part] (ys := slice :: since) taken
    obtain ⟨e, more, sliced, _⟩ := taken_split [slice] (ys := since) remaining
    obtain ⟨one, rest⟩ := RootTypes.formed_cons (a := part) (as := slice :: since) formed
    have live : LiveInput S entry inputs (pre ++ [part]) d vals ("%" ++ name ++ " base") := by
      refine live_production laws first wf (name := "%" ++ name ++ " base") (act := part) (since := [])
        (by simp [State.actsFormed, one]) rfl rfl (fun _ _ bad => by unfold part at bad; cases bad)
        projection (fun _ mem => by cases mem) ?_ sliced List.mem_cons_self
      intro x mem
      have eq : x = parent := List.mem_singleton.mp mem
      subst x
      exact .inl (held parent same)
    change LiveInput S entry inputs (pre ++ ([part] ++ (slice :: since))) b out name
    rw [← List.append_assoc]
    refine live_production laws (first.append projection) (act := slice) (since := since)
      (useAct := useAct) (c := c) (next := next)
      ?_ ?_ rfl rfl (fun _ _ bad => by unfold slice at bad; cases bad) ?_ safe ?_ ?_ divides
    · rw [State.applyAll_append]
      exact (RootTypes.perform_wf laws (wellFormed_iff.mp wf) one).wellFormed
    · rw [State.applyAll_append]
      exact rest
    · rw [State.applyAll_append]
      exact remaining
    · intro x mem
      have eq : x = "%" ++ name ++ " base" := List.mem_singleton.mp mem
      subst x
      exact .inr live
    · rw [State.applyAll_append]
      exact used

/-- An interval checks the parent's type against its own reference
type. The actual range operation also had to find its referent. -/
private theorem single_range_parent {act : Act σ} {v : SValuation} (laws : StateLaws σ)
    (formed : act.formedIn S = true) (taken : ActTaken σ S v a b act) :
    PassedLive.RangeParents S [act] := by
  intro first rest x len root path ty mode lo hi parent e eq _
  cases first with
  | cons =>
    have size := congrArg List.length eq
    simp only [List.length_cons, List.length_nil, List.length_append] at size
    omega
  | nil =>
    have is := (List.cons.inj eq).1
    subst act
    exact interval_parent_type laws formed taken

theorem RunForm.divides_first {rd : ActReads σ} {run : RunBorrow}
    {source : RunSource} {lo hi x : String} {ty : σ.Ty} {form : List (Act σ)}
    (forms : RunForm rd name run source lo hi ty form) (parent : source.parent = some x) :
    ∃ act rest, form = act :: rest ∧ x ∈ act.divides := by
  cases forms with
  | known => exact ⟨_, _, rfl, Option.mem_toList.mpr parent⟩
  | part y _ same _ | below y _ _ same _ _ =>
    cases Option.some.inj (same.symm.trans parent)
    exact ⟨_, _, rfl, List.mem_cons_self⟩

theorem RunForm.parent_known {rd : ActReads σ} {run : RunBorrow}
    {source : RunSource} {lo hi x : String} {ty : σ.Ty} {form : List (Act σ)}
    (forms : RunForm rd name run source lo hi ty form) (parent : source.parent = some x)
    (formed : S.actsFormed form = true) : S.placesKnown x = true := by
  cases forms with
  | known =>
    have ok := (RootTypes.formed_cons formed).1
    simp only [Act.formedIn, parent, Bool.and_eq_true] at ok
    exact ok.2.2.1.1.2
  | part y _ same _ | below y _ _ same _ _ =>
    cases Option.some.inj (same.symm.trans parent)
    have ok := (RootTypes.formed_cons formed).1
    simp only [Act.formedIn, Bool.and_eq_true] at ok
    exact ok.1.2

/-- The base of the first range in a place has no earlier range
step. A parent therefore comes from a binding read. The formation
itself witnesses the referent type needed to exclude an unheld alias. -/
theorem RunActsOf.inner_held {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
    {received : start.Formed} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    {s : StrandId} {f : Frame SourcePt} {Q : Type} {E : Prop}
    {K : Walking (R.setting src) Q f.readAct E} {fn : SourceFn} {rd : ActReads (R.setting src)}
    {q : SPos} {written : Tree → Tree}
    (given : OperandPremises env start received m prior s f K fn rd q written)
    {fuel : Nat} {run : RunBorrow} {e : Tree} {bs ls us form later : List (Act (R.setting src))}
    {at1 : PlaceAt} {source : RunSource} {lo hi : String} {ty : (R.setting src).Ty}
    {st : State (R.setting src)} {initial before after : ArrivalAt (R.setting src)}
    {ins vals final : SValuation → Prop}
    (parts : RunActsOf rd name fuel run e bs at1 ls lo us hi ty source form)
    {pr : String} {x : Tok} {above : List Tree} {step : Tree}
    (plain : ∀ k ∈ above, hasNode k.kids "range_tail" = false)
    (borrowed : runBorrow? (.node pr ((.node "pbase" [.leaf x] :: above) ++ [step])) = some run)
    (edge : Kernel.OnEdge R src m prior s f ((bs ++ ls ++ us) ++ (form ++ later)) st initial ins)
    (first : ActsTaken (R.setting src) st (bs ++ ls ++ us) initial before ins vals)
    (made : ActsTaken (R.setting src) (st.applyAll (bs ++ ls ++ us)) form before after vals final)
    (input : ∃ v, vals v ∧ CoversUnder (R.setting src) (st.applyAll (bs ++ ls ++ us)) before v) :
    ∀ parent, source.parent = some parent → (st.applyAll (bs ++ ls ++ us)).holdersOf parent ≠ [] := by
  intro parent from_ empty
  obtain ⟨_, _, prem⟩ := given.premises
  obtain ⟨_, _, listed⟩ := given.reads
  obtain ⟨_, root, tail, scope, read⟩ :=
    first_range_read plain borrowed parts.base (parent_through parts.source from_)
  have own := (edge.named prem.accepts prem.reads prem.laws given.fn_ listed scope).1
  have starts : FirstRead st (bs ++ ls ++ us) parent :=
    ⟨root, tail ++ ls ++ us, own, by rw [read]; rfl⟩
  have evals : Formed.ArgumentActs (bs ++ ls ++ us) := by
    have walks := Formed.argument_walks rd fuel
    intro act mem
    rcases List.mem_append.mp mem with left | upper
    · rcases List.mem_append.mp left with base | lower
      · exact walks.place _ _ _ parts.base act base
      · exact walks.atom _ _ _ parts.lower act lower
    · exact walks.atom _ _ _ parts.upper act upper
  obtain ⟨act, rest, rfl, divides⟩ := parts.forms.divides_first from_
  obtain ⟨_, _, one, _⟩ := taken_split [act] (ys := rest) made
  obtain ⟨v, holds, covers⟩ := input
  obtain ⟨_, _, took⟩ := prepare_one one v holds covers
  have formed := (onEdge_after edge first).formed prem.accepts prem.reads prem.laws
  have ok := (RootTypes.formed_cons (a := act) (as := rest ++ later) formed.2).1
  have ranges := single_range_parent prem.laws ok took
  have typed := PassedLive.parent_type (first := []) (rest := []) (act := act)
    prem.laws ranges ok took divides empty
  obtain ⟨_, found⟩ := Option.isSome_iff_exists.mp typed
  obtain ⟨_, type, refers⟩ := Option.bind_eq_some_iff.mp found
  exact given.divided_held (act := act) (rest := rest ++ later) edge first evals starts divides
    holds covers type refers empty

end Kernel.DescribeProof
