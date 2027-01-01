module

public import Whitefoot.StateProof.Header.JoinedLocations
public import Whitefoot.DescribeProof.ClauseReads.RootsSites
public import Whitefoot.StateProof.Header.Binder
public import Whitefoot.StateProof.Measures

/-!
# The roots a header's and an invariant's state keep (part L8, #2028)

What the arrivals on a way have of a binding is said of the roots of the state
at each point (`Reader.ValidIn`), and an invariant's reads are taken in the
state its input gives. So a root read there has to be one of the point's state
too, and no referent there that the state observes. A header gives each root it
changes another version, and an invariant statement leaves the roots as they
were (`header_keeps`, `invariant_quiet`).

The counter of a loop takes its next value from its own root
(`counter_next`), which the header's state has with the binder.
-/

@[expose] public section


namespace Kernel
namespace DescribeProof.RootsLive

open StateProof StateProof.Growing StateProof.Extend StateProof.HeaderBinder

variable {σ : StateSetting}

/-! ## The states -/

/-- What a state `S` keeps of the roots of the state `T`: the formals'
referents it observes are the same ones, and each root has a version. -/
structure RootsKept (T S : State σ) : Prop where
  known : S.known = T.known
  roots : ∀ r, (T.rootVer r).isSome = true → (S.rootVer r).isSome = true

theorem RootsKept.of_quiet {T S : State σ} (h : Quiet T S) : RootsKept T S :=
  ⟨h.known, fun r some_ => by rw [h.rootVer]; exact some_⟩

theorem RootsKept.trans {T S U : State σ} (h : RootsKept T S) (h' : RootsKept S U) : RootsKept T U :=
  ⟨h'.known.trans h.known, fun r some_ => h'.roots r (h.roots r some_)⟩

/-- An ordinary root is one in each well-formed state that observes the same
referents, whatever names read it there. -/
theorem plain_of_known {T S : State σ} (one : T.WellFormed = true) (two : S.WellFormed = true)
    (known : S.known = T.known) {x : String} (plain : T.formal? x = none) : S.formal? x = none := by
  rw [Iterations.formal?_known two, known, ← Iterations.formal?_known one]
  exact plain

theorem lookup_first {β : Type} (x : String) (y : β) (l : List (String × β)) : List.lookup x ((x, y) :: l) = some y := by
  simp [List.lookup]

/-- The state with a header's versions and its binder keeps the roots, and has
the binder's under its name. -/
theorem headerValues_keeps (laws : StateLaws σ) (derives : State σ → Obligation → Bool) {h : HeaderInfo}
    {st : State σ} {nexts : List (State σ)} (wf : st.WellFormed = true) (formed : h.formedIn st nexts = true) :
    RootsKept st (headerValues σ derives st h) ∧
      ∀ b, h.counted = some b → (headerValues σ derives st h).names.lookup b.name = some b.root ∧
        ((headerValues σ derives st h).rootVer b.root).isSome = true := by
  have made := headerSummaries_made laws (wellFormed_iff.1 wf) (headerOk_of formed)
  have base : ∀ r, (st.rootVer r).isSome = true → ((headerSummaries st h).rootVer r).isSome = true :=
    fun r some_ => headerSummaries_hasRoot some_
  unfold headerValues
  dsimp only
  cases hc : h.counted with
  | none => exact ⟨⟨made.rooted.known, base⟩, fun b eq => by cases eq⟩
  | some b =>
    dsimp only
    obtain ⟨rl, ru, vl, vu, tl, ok⟩ := countedOk_of laws formed hc
    have lowerName : (headerSummaries st h).names.lookup b.lower = some rl := by
      rw [made.rooted.names]
      exact ok.nameLower
    have upperName : (headerSummaries st h).names.lookup b.upper = some ru := by
      rw [made.rooted.names]
      exact ok.nameUpper
    obtain ⟨sl, lowerRoot, _⟩ := summaries_typed laws wf formed ok.verLower ok.tyLower
    obtain ⟨su, upperRoot, _⟩ := summaries_typed laws wf formed ok.verUpper ok.tyUpper
    have lower := valuesFor_named laws made.wf (xs := [b.lower, b.upper]) (ev := fun _ => none) (us := some [])
      List.mem_cons_self lowerName lowerRoot
    have upper := valuesFor_named laws made.wf (xs := [b.lower, b.upper]) (ev := fun _ => none) (us := some [])
      (List.mem_cons_of_mem _ List.mem_cons_self) upperName upperRoot
    have quiet := (valuesFor_inv laws made.wf [b.lower, b.upper] (fun _ => none) (some [])).quiet
    have values := valuesFor_name_isVal laws made.wf [b.lower, b.upper] (fun _ => none) (some [])
    generalize (headerSummaries st h).valuesFor [b.lower, b.upper] (fun _ => none) (some []) = R
      at lower upper quiet values ⊢
    obtain ⟨s, m⟩ := R
    obtain ⟨lo, hlo⟩ := Option.isSome_iff_exists.1 lower
    obtain ⟨hi, hhi⟩ := Option.isSome_iff_exists.1 upper
    obtain ⟨n, _, node, _⟩ := isVal_iff.1 (values _ _ hlo)
    have hlo : m.name b.lower = some lo := hlo
    have hhi : m.name b.upper = some hi := hhi
    have typed : s.tyOf lo = some n.ty := StateProof.Extend.tyOf_of_node? node
    dsimp only
    rw [hlo, hhi]
    dsimp only
    rw [typed]
    dsimp only
    have known : ((s.addValue b.value .own n.ty).addNode b.ver (.ver (.value b.value)) n.ty).known = st.known := by
      rw [addNode_known, addValue_known]
      exact quiet.known.trans made.rooted.known
    have binder : ((((s.addValue b.value .own n.ty).addNode b.ver (.ver (.value b.value)) n.ty).setRoot b.root
        b.ver).rootVer b.root).isSome = true := by
      rw [setRoot_rootVer_self]
      rfl
    have roots : ∀ r, (st.rootVer r).isSome = true →
        ((((s.addValue b.value .own n.ty).addNode b.ver (.ver (.value b.value)) n.ty).setRoot b.root
          b.ver).rootVer r).isSome = true := by
      intro r some_
      by_cases same : r = b.root
      · rw [same]
        exact binder
      · rw [setRoot_rootVer_ne _ _ same, addNode_rootVer, addValue_rootVer]
        exact (congrArg Option.isSome (quiet.rootVer r)).trans (base r some_)
    split
    · refine ⟨⟨?_, fun r some_ => ?_⟩, fun b' eq => ?_⟩
      · rw [addFact_known, addFact_known]
        exact known
      · rw [addFact_rootVer, addFact_rootVer]
        exact roots r some_
      · obtain rfl := Option.some.inj eq
        rw [addFact_rootVer, addFact_rootVer, addFact_names, addFact_names]
        exact ⟨lookup_first _ _ _, binder⟩
    · refine ⟨⟨?_, fun r some_ => ?_⟩, fun b' eq => ?_⟩
      · rw [addFact_known]
        exact known
      · rw [addFact_rootVer]
        exact roots r some_
      · obtain rfl := Option.some.inj eq
        rw [addFact_rootVer, addFact_names]
        exact ⟨lookup_first _ _ _, binder⟩

/-- A name of the state on entering the loop reads the root it did there, but the
binder's, which reads the binder's root. -/
theorem headerValues_names (laws : StateLaws σ) (derives : State σ → Obligation → Bool) {h : HeaderInfo}
    {st : State σ} {nexts : List (State σ)} (wf : st.WellFormed = true) (formed : h.formedIn st nexts = true)
    {y r : String} (name : st.names.lookup y = some r) : (headerValues σ derives st h).names.lookup y = some r ∨
      ∃ b, h.counted = some b ∧ b.name = y ∧ (headerValues σ derives st h).names.lookup y = some b.root := by
  cases hc : h.counted with
  | some b =>
    by_cases same : b.name = y
    · refine .inr ⟨b, rfl, same, ?_⟩
      rw [← same]
      exact ((headerValues_keeps laws derives wf formed).2 b hc).1
    · left
      have made := headerSummaries_made laws (wellFormed_iff.1 wf) (headerOk_of formed)
      have quiet := (valuesFor_inv laws made.wf [b.lower, b.upper] (fun _ => none) (some [])).quiet
      have base := (congrArg (List.lookup y) (quiet.names.trans made.rooted.names)).trans name
      unfold headerValues
      dsimp only
      rw [hc]
      dsimp only
      generalize (headerSummaries st h).valuesFor [b.lower, b.upper] (fun _ => none) (some []) = R at quiet base ⊢
      obtain ⟨s, m⟩ := R
      have base : s.names.lookup y = some r := base
      have kept : ((b.name, b.root) :: s.names.filter (·.1 != b.name)).lookup y = some r := by
        rw [List.lookup_cons, beq_false_of_ne (Ne.symm same)]
        exact (lookup_filter_ne _ _ (Ne.symm same) s.names).trans base
      have after : ∀ ty, ((b.name, b.root) :: ((s.addValue b.value .own ty).addNode b.ver (.ver (.value b.value))
          ty).names.filter (·.1 != b.name)).lookup y = some r := fun ty => by
        rw [addNode_names, addValue_names]
        exact kept
      dsimp only
      split
      · split
        · split
          · rw [addFact_names, addFact_names]
            exact after _
          · rw [addFact_names]
            exact after _
        · exact base
      · exact base
  | none =>
    left
    have made := headerSummaries_made laws (wellFormed_iff.1 wf) (headerOk_of formed)
    unfold headerValues
    dsimp only
    rw [hc]
    exact (congrArg (List.lookup y) made.rooted.names).trans name

/-- The invariants a header publishes read its values and add facts. -/
theorem header_quiet (laws : StateLaws σ) (derives : State σ → Obligation → Bool) {h : HeaderInfo} {st : State σ}
    (wf : WF (headerValues σ derives st h)) : Quiet (headerValues σ derives st h) (header σ derives st h) := by
  unfold header
  dsimp only
  split
  · have inv := valuesFor_inv laws wf ((h.invariants.map HeaderInvariant.stated).flatMap Stated.names).eraseDups
      (fun _ => none) (some ((h.invariants.map HeaderInvariant.stated).flatMap Stated.readUses))
    generalize (headerValues σ derives st h).valuesFor
      ((h.invariants.map HeaderInvariant.stated).flatMap Stated.names).eraseDups (fun _ => none)
      (some ((h.invariants.map HeaderInvariant.stated).flatMap Stated.readUses)) = R at inv ⊢
    obtain ⟨s, m⟩ := R
    dsimp only
    have facts : ∀ {T : State σ}, FactsWF s T → Quiet (headerValues σ derives st h) T :=
      fun f => inv.quiet.trans f.1.quiet
    refine facts (factsWF_foldl inv.wf _ fun t _ wt a _ => ?_)
    obtain ⟨c, i⟩ := a
    exact addMapped_wf wt _ _ _ _ none (Or.inl rfl)
  · exact Quiet.refl _

/-- A header's state, with the measures its relations read, keeps the roots of
the state on entering the loop, and has the binder's under its name. -/
theorem header_keeps (laws : StateLaws σ) (derives : State σ → Obligation → Bool) {h : HeaderInfo} {st : State σ}
    {nexts : List (State σ)} (wf : st.WellFormed = true) (formed : h.formedIn st nexts = true) :
    RootsKept st (header σ derives st h).readMeasures ∧
      ∀ b, h.counted = some b → (header σ derives st h).readMeasures.names.lookup b.name = some b.root ∧
        ((header σ derives st h).readMeasures.rootVer b.root).isSome = true := by
  have values := (headerValues_wf laws derives (wellFormed_iff.1 wf) (headerOk_of formed)).2
  have quiet := (header_quiet laws derives values).trans
    (readMeasures_more laws (header_wf laws derives values).2).quiet
  obtain ⟨kept, binder⟩ := headerValues_keeps laws derives wf formed
  exact ⟨kept.trans (.of_quiet quiet), fun b eq => by rw [quiet.rootVer, quiet.names]; exact binder b eq⟩

/-- A header's state, with the measures its relations read, has the names of the
state on entering the loop, but the binder's. -/
theorem header_names (laws : StateLaws σ) (derives : State σ → Obligation → Bool) {h : HeaderInfo} {st : State σ}
    {nexts : List (State σ)} (wf : st.WellFormed = true) (formed : h.formedIn st nexts = true) {y r : String}
    (name : st.names.lookup y = some r) : (header σ derives st h).readMeasures.names.lookup y = some r ∨
      ∃ b, h.counted = some b ∧ b.name = y ∧ (header σ derives st h).readMeasures.names.lookup y = some b.root := by
  have values := (headerValues_wf laws derives (wellFormed_iff.1 wf) (headerOk_of formed)).2
  have quiet := (header_quiet laws derives values).trans
    (readMeasures_more laws (header_wf laws derives values).2).quiet
  rw [quiet.names]
  exact headerValues_names laws derives wf formed name

/-- An invariant statement's state, with the measures its relations read, has the
names and roots there were. -/
theorem invariant_quiet (laws : StateLaws σ) (derives : State σ → Obligation → Bool) {st : State σ}
    (inv : LocalInvariant) (site : String) (wf : st.WellFormed = true) :
    Quiet st (st.localInvariant derives inv site).readMeasures := by
  have w := wellFormed_iff.1 wf
  have made : Quiet st (st.localInvariant derives inv site) ∧ WF (st.localInvariant derives inv site) := by
    unfold State.localInvariant
    split
    · dsimp only
      have read := valuesFor_inv laws w (Stated.rel inv.rel).names (fun _ => none)
        (some (Stated.rel inv.rel).readUses)
      generalize st.valuesFor (Stated.rel inv.rel).names (fun _ => none)
        (some (Stated.rel inv.rel).readUses) = r at read ⊢
      obtain ⟨t, m⟩ := r
      dsimp only
      have facts := addMapped_wf read.wf site (.rel inv.rel) m .invariant none (Or.inl rfl)
      exact ⟨read.quiet.trans facts.1.quiet, facts.2⟩
    · exact ⟨Quiet.refl st, w⟩
  exact made.1.trans (readMeasures_more laws made.2).quiet

/-! ## A loop's counter and reference summaries -/

/-- The counter takes its next value from its own root. -/
def OwnNext (h : HeaderInfo) : Prop := ∀ b, h.counted = some b → b.next = b.root

/-- The source supplies the counter and starts with no locations.
The same induction tracks the shape of every summary added by a round. -/
def HeaderShape (h : HeaderInfo) : Prop := OwnNext h ∧ SavedInput.NoSuffix h

section Function

variable {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn}

theorem opened_shape {q : SPos} {head : SourcePt} {edges : List (SymEdge σ)} {o : OpenHeader σ}
    (h : headerOf prm sp src f q head edges = some o) : HeaderShape o.info := by
  unfold headerOf at h
  split at h
  · dsimp only at h
    split at h
    · obtain rfl := Option.some.inj h
      refine ⟨?_, fun _ _ mem => by cases mem⟩
      intro b eq
      cases eq
    · split at h
      · split at h
        · obtain rfl := Option.some.inj h
          refine ⟨?_, fun _ _ mem => by cases mem⟩
          intro b eq
          obtain rfl := Option.some.inj eq
          rfl
        · cases h
      · cases h
  · cases h

/-- What the source gives each header, and the header the table has where the
settled ones do. -/
theorem part_shape {settled : List (SPt × HeaderInfo)} (own : ∀ x ∈ settled, HeaderShape x.2) {edges : List (SymEdge σ)}
    {chains : List (EdgeChain σ)} {q : SPos} {part : HeaderPart σ}
    (h : headerPartOf prm sp src f settled edges chains q = some part) :
    HeaderShape part.2.2.2.2.2.info ∧ HeaderShape part.2.2.1.2.1 := by
  unfold headerPartOf at h
  dsimp only at h
  split at h
  · rename_i e _ _ _ _ _
    cases opened : headerOf prm sp src f q e.dst edges with
    | none => rw [opened] at h; cases h
    | some o =>
      rw [opened] at h
      simp only [Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at h
      subst h
      have next := opened_shape opened
      refine ⟨next, ?_⟩
      dsimp only
      cases found : settled.lookup ({ fn := f.name, pos := q, tag := "header" } : SPt) with
      | none => exact next
      | some info => exact own _ (Formed.mem_of_lookup _ _ _ found)
  · cases h

theorem built_shape {settled : List (SPt × HeaderInfo)} (own : ∀ x ∈ settled, HeaderShape x.2) :
    ∀ x ∈ (buildFn prm sp src f settled).headers, HeaderShape x.2.info := by
  intro x mem
  unfold buildFn at mem
  cases entry : sp.entry f with
  | none =>
    rw [entry] at mem
    exact absurd mem List.not_mem_nil
  | some sig =>
    rw [entry] at mem
    obtain ⟨part, hp, rfl⟩ := List.mem_map.1 mem
    obtain ⟨q, _, found⟩ := List.mem_filterMap.1 hp
    exact (part_shape own found).1

/-- The rounds that settle the headers leave their counters as they are. -/
theorem round_shape {c : FnCode σ} {gone : List (SPt × String)} {hs : List (SPt × HeaderInfo)}
    (own : ∀ x ∈ hs, HeaderShape x.2) : ∀ x ∈ c.joinRound gone hs, HeaderShape x.2 := by
  intro x mem
  refine ⟨?_, SavedInput.round_shapes c gone (fun y hy => (own y hy).2) x mem⟩
  obtain ⟨⟨H, info⟩, hy, rfl⟩ := List.mem_map.1 mem
  exact (own (H, info) hy).1

theorem rounds_shape {c : FnCode σ} {gone : List (SPt × String)} : ∀ (n : Nat) (hs out : List (SPt × HeaderInfo)),
    c.rounds gone n hs = some out → (∀ x ∈ hs, HeaderShape x.2) → ∀ x ∈ out, HeaderShape x.2
  | 0, _, _, h, _ => by cases h
  | n + 1, hs, out, h, own => by
    unfold FnCode.rounds at h
    dsimp only at h
    split at h
    · obtain rfl := Option.some.inj h
      exact own
    · exact rounds_shape n _ out h (round_shape own)

theorem settle_shape {c : FnCode σ} {s : Nat} {hs : List (SPt × HeaderInfo)} (h : c.settle s = some hs)
    (own : ∀ x ∈ c.headers, HeaderShape x.2.info) : ∀ x ∈ hs, HeaderShape x.2 := by
  have start : ∀ x ∈ c.headers.map (fun (x : SPt × OpenHeader σ) => (x.1, x.2.header fun _ _ _ => none)),
      HeaderShape x.2 := by
    intro x mem
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 mem
    exact own y hy
  unfold FnCode.settle at h
  dsimp only at h
  split at h
  · obtain rfl := Option.some.inj h
    exact start
  · obtain ⟨settled, found, rfl⟩ := Option.map_eq_some_iff.1 h
    have each : ∀ x ∈ settled, HeaderShape x.2 := by
      clear h
      revert found
      generalize (c.headers.map fun x => x.2.holders.length).sum + 1 = n
      generalize ([] : List (SPt × String)) = gone
      induction n generalizing gone with
      | zero =>
        intro found
        unfold FnCode.settle.go at found
        cases found
      | succ n ih =>
        intro found
        unfold FnCode.settle.go at found
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at found
        obtain ⟨out, rounds, rest⟩ := found
        split at rest
        · obtain rfl := Option.some.inj rest
          exact rounds_shape _ _ _ rounds start
        · exact ih _ rest
    intro x mem
    obtain ⟨⟨H, info⟩, hy, rfl⟩ := List.mem_map.1 mem
    dsimp only
    split
    · rename_i o found
      exact ⟨(own _ (Formed.mem_of_lookup _ _ _ found)).1, (each (H, info) hy).2⟩
    · exact each (H, info) hy

/-- Both properties of a header a function's settled code has. -/
theorem settled_shape {sig : EntrySig σ} (entry : sp.entry f = some sig) {steps : Nat} {q p : SPt}
    {acts : List (Act σ)} {h : HeaderInfo} (mem : (q, .header p acts h) ∈ (settledFn prm sp src steps f).table) :
    HeaderShape h := by
  obtain ⟨settled, own, table⟩ : ∃ settled : List (SPt × HeaderInfo), (∀ x ∈ settled, HeaderShape x.2) ∧
      (settledFn prm sp src steps f).table = (buildFn prm sp src f settled).table := by
    unfold settledFn
    dsimp only
    split
    · exact ⟨[], fun _ h => (by cases h), rfl⟩
    · split
      · rename_i hs found
        exact ⟨hs, settle_shape found (built_shape fun _ h => (by cases h)), rfl⟩
      · exact ⟨[], fun _ h => (by cases h), rfl⟩
  rw [table] at mem
  obtain ⟨q', part, _, found, _, _, _, rfl⟩ := Formed.header_part entry mem
  exact (part_shape own found).2

end Function

variable {R : Reader} {src : SourceProgram}

/-- Both properties of a generated header, before its state is evaluated. -/
theorem header_shape (reads : R.Reads src) {q p : SPt} {acts : List (Act (R.setting src))} {h : HeaderInfo}
    (mem : (q, .header p acts h) ∈ (R.symbolic src).table) : HeaderShape h := by
  rw [Formed.symbolic_table] at mem
  obtain ⟨f, hf, mem⟩ := List.mem_flatMap.1 mem
  obtain ⟨sig, entry, _⟩ := reads.entry f hf
  exact settled_shape entry mem

/-- Each header of a source's symbolic code has a counter that takes its next
value from its own root. -/
theorem counter_next (reads : R.Reads src) {q p : SPt} {acts : List (Act (R.setting src))} {h : HeaderInfo}
    (mem : (q, .header p acts h) ∈ (R.symbolic src).table) : OwnNext h := by
  exact (header_shape reads mem).1

end DescribeProof.RootsLive
end Kernel
