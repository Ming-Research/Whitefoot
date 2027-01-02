module

public import Whitefoot.DescribeProof.RootKeys.Acts
public import Whitefoot.DescribeProof.StartedCalls

/-!
# Key sets at entry and at a change of state

At entry the reference and the parameter that supplies its selectors have
the same version. A call keeps that version's content. At joins and headers
we use the common store instead, so this argument does not have to identify
the two valuations' choices or the values of loop summaries.
-/

@[expose] public section


namespace Kernel.DescribeProof.RootKeys

open StateProof StateProof.Growing StateProof.ValueActs KnownReferents
open StateProof.Extend hiding Plain

variable {σ : StateSetting} {F : KnownReferents.Fixes} {st T : State σ}
  {a b : ArrivalAt σ} {prior : SValuation → Prop}

theorem entry (laws : StateLaws σ) (S : F.Sound) {sig : EntrySig σ}
    (formed : sig.formed = true) (E : KnownReferents.Enters F sig) (v : SValuation) :
    Carries F (stateAtEntry σ sig) v := by
  obtain ⟨wf, g⟩ := good_entry laws formed E
  intro r R ver hr hv h content
  obtain ⟨ty, ht⟩ := Writes.version_typed wf hv
  obtain ⟨p, hp, ⟨rfl, _⟩ | ⟨ref, rfl, _⟩⟩ :=
    RootTypes.rootTyOf_entry laws formed (RootTypes.rootTyOf_some hv ht)
  · have hr : F.refers p.1 R := hr.resolve_right fun ⟨path, spot⟩ => E.part p hp ⟨R, path, spot⟩
    obtain ⟨ref, whole, bound⟩ := E.own p hp R hr
    have eq := S.one _ _ _ (g.held _ R ver hr hv).1 bound
    rw [eq] at content
    have mem : (R, formalReads σ sig p.1) ∈ F.known := by
      rw [E.known, (entryRoots_shape formed).known, whole]
      exact List.mem_map.2 ⟨p, List.mem_filter.2 ⟨List.mem_reverse.2 hp, ref⟩, rfl⟩
    obtain ⟨d, found⟩ := Option.isSome_iff_exists.1 (ExitProof.lookup_isSome_of_mem mem)
    have listed := lookup_some_mem found
    rw [E.known, (entryRoots_shape formed).known] at listed
    obtain ⟨q, _, e⟩ := List.mem_map.1 listed
    obtain ⟨name, data⟩ := Prod.mk.inj e
    have param : d.parameter = p.1 := by
      rw [← data]
      exact referentName_inj (name.trans whole)
    unfold keys
    rw [found]
    dsimp only
    rw [param, content]
    rfl
  · exact absurd hr.whole (E.apart p hp ref)

theorem measures (laws : StateLaws σ) (S : F.Sound) (wf : WF st) (g : KnownReferents.Good F st)
    (held : At F st a prior) : At F st.readMeasures a prior := by
  intro v admit cover r R ver hr hv h content
  have more := readMeasures_more laws wf
  rw [more.quiet.rootVer] at hv
  exact carry_old S wf g (held v admit (FormsProof.covers_down laws wf.wellFormed cover))
    (kept_of_sub wf more.wf more.quiet.adds.nodes (fun _ _ => rfl)) hr hv content

theorem called (laws : StateLaws σ) (S : F.Sound) (wf : WF st) (g : KnownReferents.Good F st)
    {info : CallInfo σ} {result : Held} (formed : info.formedIn st = true) (held : At F st a prior) :
    At F (callContinuation σ st info) b (FromCall st info a b result prior) := by
  intro w from_ _ r R ver hr hv h content
  obtain ⟨v, admit, cover, keeps⟩ := from_.1
  have adds := (callValued_inv laws wf (callFormed_of formed)).rooted.adds
  have q := callContinuation_quiet laws wf formed
  rw [q.1.rootVer, call_roots g.clear info r hr.whole] at hv
  exact carry_old S wf g (held v admit cover) (kept_of_sub wf q.2 (adds.trans q.1.adds).nodes keeps)
    hr hv content

theorem invariant_keeps (laws : StateLaws σ) (S : F.Sound) (derives : State σ → Obligation → Bool)
    (wf : WF st) (g : KnownReferents.Good F st) (inv : LocalInvariant) (site : String)
    (held : At F st a prior) : At F (st.localInvariant derives inv site) a (FromInput st a prior) := by
  intro w from_ _ r R ver hr hv h content
  obtain ⟨v, admit, cover, keeps⟩ := from_
  have q := RootTypes.invariant_quiet laws derives wf inv site
  rw [q.1.rootVer] at hv
  exact carry_old S wf g (held v admit cover) (kept_of_sub wf q.2 q.1.adds.nodes keeps) hr hv content

/-- Every root after the join was present in the selected input. A joined
version replaces one of those common roots. -/
theorem joined_old {j : String} {fork : State σ} {inputs : List (State σ)} {i : Nat}
    (input : inputs[i]? = some st) (possible : basisContradictory σ st = false)
    (r : String) (present : ((join σ j fork inputs).rootVer r).isSome = true) :
    (st.rootVer r).isSome = true := by
  have live := mem_live input (.inl possible)
  have ne : inputs ≠ [] := by intro eq; rw [eq] at input; cases input
  obtain ⟨_, first, _, _, G, _, _⟩ := JoinStages.join_grows (j := j) (fork := fork) ne
  have common : ∀ q ∈ commonRoots (liveInputs σ inputs) first, (st.rootVer q.1).isSome = true :=
    fun _ mem => List.all_eq_true.1 (List.mem_filter.1 mem).2 (i, st) live
  let P := fun t : State σ => ∀ q ∈ t.roots, (st.rootVer q.1).isSome = true
  have versions : P (JoinStages.versionsOf j fork inputs first) := by
    unfold JoinStages.versionsOf joinVersions
    refine fold_keeps (P := P) _ _ common fun t ih q hq rv mem => ?_
    unfold joinVersion at mem
    split at mem
    · rcases Iterations.setRoot_mem mem with rfl | ⟨old, _⟩
      · exact common q (List.mem_filter.1 hq).1
      · rw [addNode_roots] at old
        exact ih rv old
    · exact ih rv mem
  obtain ⟨ver, hv⟩ := Option.isSome_iff_exists.1 present
  have mem := mem_of_lookup _ hv
  rw [(G.trans (JoinStages.join_whole_grows j fork inputs)).roots] at mem
  exact versions (r, ver) mem

theorem joined (laws : StateLaws σ) (S : F.Sound) {j : String} {fork : State σ} {inputs : List (State σ)}
    {i : Nat} (input : inputs[i]? = some st) (formed : joinFormed j fork inputs = true)
    (each : ∀ t ∈ inputs, WF t ∧ KnownReferents.Good F t) (held : At F st a prior) :
    At F (join σ j fork inputs).readMeasures { a with took := fun x => if x == j then some i else a.took x }
      (fun w => ∃ v, prior v ∧ CoversUnder σ st a v ∧ w = v.atJoin st a j i) := by
  intro w from_ cover
  have possible := FormsProof.input_possible laws formed (fun t ht => (each t ht).1.wellFormed)
    input cover (by simp)
  obtain ⟨v, admit, before, _⟩ := from_
  obtain ⟨wf, g⟩ := each st (List.mem_of_getElem? input)
  obtain ⟨wt, gt⟩ := good_join laws S formed each
  obtain ⟨wm, gm⟩ := good_measures laws S wt gt
  refine same_store S wf g before wm gm cover rfl rfl ?_ (held v admit before)
  intro r _
  rw [(readMeasures_more laws wt).quiet.rootVer]
  exact joined_old (j := j) (fork := fork) input possible r

/-- A loop counter cannot be a reference. The other bindings come from
the entering state, and a back edge must supply each of them too. -/
theorem header_keeps (laws : StateLaws σ) (S : F.Sound) (derives : State σ → Obligation → Bool)
    {h : HeaderInfo} {nexts : List (State σ)} (formed : h.formedIn T nexts = true) (away : Avoids F h)
    (wt : WF T) (gt : KnownReferents.Good F T) (wf : WF st) (g : KnownReferents.Good F st)
    (input : st = T ∨ st ∈ nexts) (held : At F st a prior) :
    At F (header σ derives T h) a (FromHeader T st h a prior) := by
  intro w from_ cover
  obtain ⟨v, admit, before, _⟩ := from_
  obtain ⟨wh, gh⟩ := good_header laws S derives wt gt away formed
  refine same_store S wf g before wh gh cover rfl rfl ?_ (held v admit before)
  intro r whole present
  obtain ⟨ver, hv⟩ := Option.isSome_iff_exists.1 present
  obtain ⟨ty, ht⟩ := Writes.version_typed wh hv
  rcases RootTypes.rootTyOf_header laws derives wt formed (RootTypes.rootTyOf_some hv ht) with
    old | ⟨b, _, counted, rfl, _⟩
  · obtain ⟨u, hu, _⟩ := RootTypes.rootTyOf_ver old
    rcases input with rfl | mem
    · rw [hu]; rfl
    · obtain ⟨x, _, _, found, _⟩ := (HeaderSummary.headerFormed_of formed).incoming st mem r u
        (mem_of_lookup _ hu)
      rw [found]
      rfl
  · exact absurd whole (away.binder b counted)

end Kernel.DescribeProof.RootKeys
