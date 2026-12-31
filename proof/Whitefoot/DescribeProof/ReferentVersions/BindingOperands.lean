module

public import Whitefoot.DescribeProof.ReferentVersions.SummaryOperands
public import Whitefoot.DescribeProof.VersionsKept
public import Whitefoot.DescribeProof.ReferentVersions.EntryOperands

/-! # Selection of reference versions at control flow boundaries (#2263)

An invalid summary may have no selected alternative. The property carried
between points does not assume that a binding is still valid. -/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof StateProof.Extend StateProof.Growing ClauseReads DescribeProof.HeldReferences

variable {σ : StateSetting} {S T E I : State σ} {v w : SValuation} {a : ArrivalAt σ}

def BindingOperands (S : State σ) (v : SValuation) : Prop :=
  ∀ r x t ty, (r, x) ∈ S.roots → S.tyOf x = some t → σ.referent t = some ty →
    S.placesKnown x = true → OperandAt S v x

theorem BindingOperands.entry (laws : StateLaws σ) {sig : EntrySig σ} (formed : sig.formed = true) :
    BindingOperands (stateAtEntry σ sig).readMeasures v :=
  fun _ _ _ _ mem _ _ known => (ChosenOperand.entry laws formed mem known).atName

theorem BindingOperands.quiet (was : BindingOperands S v) (wf : WF S) (wt : WF T)
    (q : Quiet S T) (keeps : KeepsInputs S v w) (took : w.took = v.took)
    (place : w.place = v.place) : BindingOperands T w := by
  intro r x t ty mem typed ref known
  rw [q.roots] at mem
  have has := has_of_isVer (wf_rootVer wf.wellFormed _ mem)
  rw [tyOf_cases wf.wellFormed wt.wellFormed q.adds.nodes (.inl has)] at typed
  rw [known_in wf.wellFormed wt.wellFormed q.adds.nodes has] at known
  exact (was r x t ty mem typed ref known).move wf wf wt (fun _ h => h) q.adds.nodes rfl q.known
    keeps took (fun _ _ _ => congrFun place _) has

theorem BindingOperands.atHeader (was : BindingOperands I v) (laws : StateLaws σ)
    (derives : State σ → Obligation → Bool) {h : HeaderInfo} {nexts : List (State σ)}
    (A : Arrived E I h) (formed : h.formedIn E nexts = true)
    (own : h.binderOwn E (HeaderInvariants.clauseNames h) = true)
    (retained : I = E ∨ h.keptBy E I = true) (cover : CoversUnder σ I a v)
    (keeps : KeepsInputs E v w) (summary : SummaryHolds σ E h w a)
    (took : w.took = a.took) (place : w.place = a.place) :
    BindingOperands (header σ derives E h).readMeasures w := by
  intro r x t ty mem typed ref known
  have old := header_reference_mem laws derives A formed own mem typed ref
  have H := headerReads laws derives A.wE formed
  have final := FormsProof.header_made laws derives A.wE formed
  have has := has_of_isVer (wf_rootVer H.wfs (r, x) old)
  have ws := wellFormed_iff.mp H.wfs
  refine OperandAt.move (S := headerSummaries E h) (A := headerSummaries E h) (u := w) ?_
    ws ws (wellFormed_iff.mp final.wf) (fun _ h => h) final.sub rfl (final.known.trans H.knowns.symm)
    (fun _ _ => rfl) rfl (fun _ _ _ => rfl) has
  cases summed : h.summaries.any (·.1 == r) with
  | true =>
    obtain ⟨⟨r', ls⟩, listed, eq⟩ := List.any_eq_true.mp summed
    have same : r' = r := beq_iff_eq.mp eq
    subst r'
    exact (summary_operands laws A formed cover summary listed old).1
  | false =>
    rw [tyOf_cases H.wfs final.wf final.sub (.inl has)] at typed
    rw [known_in H.wfs final.wf final.sub has] at known
    obtain ⟨here, input, _⟩ := unchanged_version laws A formed retained old summed typed ref known
    have sub := (headerSummaries_made laws (wellFormed_iff.mp A.wE) (headerOk_of formed)).rooted.adds.nodes
    rw [tyOf_cases A.wE H.wfs sub (.inl here), ← tyOf_cases A.wE A.wI A.sub (.inl here)] at typed
    rw [known_in A.wE H.wfs sub here, ← known_in A.wE A.wI A.sub here] at known
    exact (was r x t ty input typed ref known).move (wellFormed_iff.mp A.wE) (wellFormed_iff.mp A.wI)
      ws A.sub sub A.known H.knowns keeps (took.trans cover.1.symm)
      (fun _ _ _ => congrFun (place.trans cover.2.1.symm) _) here

theorem OperandAt.atJoin {x j : String} (was : OperandAt S v x) (ws : WF S) (wt : WF T)
    (sub : ∀ n ∈ S.nodes, n ∈ T.nodes) (known : T.known = S.known)
    (fresh : S.namesJoin j = false) (i : Nat) (a : ArrivalAt σ) (has : S.has x = true) :
    OperandAt T (v.atJoin S a j i) x := by
  intro h content
  have keeps := Identities.keeps_atJoin fresh v a i
  have wS := ws.wellFormed
  have wJ := wt.wellFormed
  rw [content_kept wS wJ sub keeps has] at content
  have ok := targetsOf_ok ws S.nodes.length x
  dsimp only
  rw [targets_in wS wJ sub has]
  have alike : ∀ u ∈ S.targetsOf S.nodes.length x,
      u.selected (v.atJoin S a j i) (evalAll σ (v.atJoin S a j i) T) = u.selected v (evalAll σ v S) := by
    intro u hu
    have cond : (v.atJoin S a j i).holds u.cond = v.holds u.cond :=
      holds_retook v j (some i) u.cond (target_unnamed fresh _ _ _ hu)
    unfold RefTarget.selected
    rw [cond]
    cases choice : u.choice with
    | none => rfl
    | some c =>
      have named : S.has c = true := choice_has (ok u hu) c (by rw [choice]; exact List.mem_cons_self)
      change (_ && (contentIn (evalAll σ (v.atJoin S a j i) T) c).isSome) =
        (_ && (contentIn (evalAll σ v S) c).isSome)
      rw [content_kept wS wJ sub keeps named]
  rw [List.filter_congr alike]
  rcases was h content with empty | ⟨tg, one, target⟩
  · exact .inl empty
  have hit : tg ∈ (S.targetsOf S.nodes.length x).filter (RefTarget.selected v (evalAll σ v S)) := by
    rw [one]
    exact List.mem_cons_self
  exact .inr ⟨tg, one, target.move ws ws wt (fun _ h => h) sub rfl known keeps
    (ok tg (List.mem_filter.mp hit).1) (fun _ _ => rfl)⟩

open JoinCovered JoinStages

theorem BindingOperands.joinWhole (was : BindingOperands S v) {j : String} {fork : State σ}
    {inputs : List (State σ)} {i k : Nat} {first J : State σ}
    (take : Take j fork inputs i k S first J (v.atJoin S a j i)) (fresh : S.namesJoin j = false) :
    BindingOperands J (v.atJoin S a j i) := by
  intro r x t ty mem typed ref known
  have wf := take.wf S take.mem
  obtain ⟨y, here, types, from_⟩ := join_input take (rv := (r, x)) mem
  have old : (r, y) ∈ S.roots := mem_of_lookup _ here
  have has := has_of_isVer (wf_rootVer wf (r, y) old)
  have moved : J.placesKnown y = true → OperandAt J (v.atJoin S a j i) y := by
    intro hy
    rw [known_in wf take.jwf take.sub has] at hy
    have type := types.symm.trans typed
    rw [tyOf_cases wf take.jwf take.sub (.inl has)] at type
    exact (was r y t ty old type ref hy).atJoin (wellFormed_iff.mp wf) (wellFormed_iff.mp take.jwf)
      take.sub take.known fresh i a has
  rcases from_ with same | ⟨_, ins, tx, input, node⟩
  · change x = y at same
    subst x
    exact moved known
  let u := v.atJoin S a j i
  have same : contentIn (evalAll σ u J) x = contentIn (evalAll σ u J) y :=
    (node_content take.jwf u node).trans (joined_content J u (evalAll σ u J) x tx take.took input)
  have hy := (joined_selected take.jwf node input take.took (evalAll σ u J) known).1
  exact (moved hy).join (wellFormed_iff.mp take.jwf) node input take.took known same

theorem BindingOperands.atJoin (was : BindingOperands S v) (laws : StateLaws σ)
    {j : String} {fork : State σ} {inputs : List (State σ)} {i : Nat}
    (formed : joinFormed j fork inputs = true) (wfs : ∀ s ∈ inputs, s.WellFormed = true)
    (input : inputs[i]? = some S) (choice : (v.atJoin S a j i).choosesIn (join σ j fork inputs).readMeasures) :
    BindingOperands (join σ j fork inputs).readMeasures (v.atJoin S a j i) := by
  obtain ⟨_, _, take, _⟩ := FormsProof.join_taken laws formed wfs input
    (w := v.atJoin S a j i) (by simp [SValuation.atJoin]) choice
  have quiet := join_parts_wf laws (j := j) (fork := fork) (inputs := inputs) (wellFormed_iff.mp take.jwf)
  have more := readMeasures_more laws quiet.2
  exact (was.joinWhole take (join_fresh_input formed input)).quiet (wellFormed_iff.mp take.jwf)
    more.wf (quiet.1.trans more.quiet) (fun _ _ => rfl) rfl rfl

end Kernel.ReferentVersions
