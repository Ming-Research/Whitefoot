module

public import Whitefoot.DescribeProof.ReferentVersions.EdgeOperands
public import Whitefoot.DescribeProof.HeldReferences.CallVersions
public import Whitefoot.DescribeProof.HeldReferences.Continuation
public import Whitefoot.DescribeProof.HeldReferences.HeaderRoots

/-! # Selection at the boundaries between transfers

Each transfer starts with the current bindings. At a continuation
the result is also available, with no known reference targets. -/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof StateProof.Extend StateProof.Growing ClauseReads DescribeProof.HeldReferences

variable {σ : StateSetting} {S T E : State σ} {v w : SValuation} {a : ArrivalAt σ}
  {made : List String}

theorem ReadyOperands.restart (was : ReadyOperands S v made) : ReadyOperands S v [] :=
  ⟨was.plain, was.parameters, was.bindings, by simp⟩

theorem PlainBindings.quiet (plain : PlainBindings S) (wf : WF S) (wt : WF T)
    (q : Quiet S T) : PlainBindings T := by
  intro r x n old y mem node
  rw [q.roots] at mem
  rw [node?_cases wf.wellFormed wt.wellFormed q.adds.nodes
    (.inl (has_of_isVer (wf_rootVer wf.wellFormed _ mem)))] at node
  exact plain r x n old y mem node

theorem ReadyOperands.entry (laws : StateLaws σ) {sig : EntrySig σ} (formed : sig.formed = true) :
    ReadyOperands (stateAtEntry σ sig).readMeasures v [] := by
  obtain ⟨quiet, wt⟩ := DescribeProof.entry_state laws formed
  have wf := wellFormed_iff.mp (entryRoots_wellFormed laws formed)
  refine ⟨PlainBindings.quiet ?_ wf wt quiet, PlainParameters.entry laws formed,
    BindingOperands.entry laws formed, by simp⟩
  intro r ver n old y mem found
  obtain ⟨_, ⟨node, _⟩ | ⟨_, node⟩⟩ := entry_kinds formed mem <;>
    rw [node] at found <;> cases found <;> exact fun eq => nomatch eq

theorem ReadyOperands.quiet (was : ReadyOperands S v made) (wf : WF S) (wt : WF T)
    (q : Quiet S T) (keeps : KeepsInputs S v w) (took : w.took = v.took)
    (place : w.place = v.place) : ReadyOperands T w [] :=
  ⟨was.plain.quiet wf wt q, was.parameters.move wf wt q.known,
    was.bindings.quiet wf wt q keeps took place, by simp⟩

open JoinCovered JoinStages

theorem ReadyOperands.atJoin (was : ReadyOperands S v made) (laws : StateLaws σ)
    {j : String} {fork : State σ} {inputs : List (State σ)} {i : Nat}
    (formed : joinFormed j fork inputs = true) (wfs : ∀ s ∈ inputs, s.WellFormed = true)
    (input : inputs[i]? = some S) (choice : (v.atJoin S a j i).choosesIn (join σ j fork inputs).readMeasures) :
    ReadyOperands (join σ j fork inputs).readMeasures (v.atJoin S a j i) [] := by
  obtain ⟨_, _, take, _⟩ := FormsProof.join_taken laws formed wfs input
    (w := v.atJoin S a j i) (by simp [SValuation.atJoin]) choice
  have quiet := join_parts_wf laws (j := j) (fork := fork) (inputs := inputs) (wellFormed_iff.mp take.jwf)
  have more := readMeasures_more laws quiet.2
  have q := quiet.1.trans more.quiet
  have wf := take.wf S take.mem
  refine ⟨PlainBindings.quiet ?_ (wellFormed_iff.mp take.jwf) more.wf q,
    was.parameters.move (wellFormed_iff.mp wf) more.wf (q.known.trans take.known),
    was.bindings.atJoin laws formed wfs input choice, by simp⟩
  intro r x n old z mem found kind
  obtain ⟨y, here, _, same | ⟨_, _, _, _, node⟩⟩ := join_input take (rv := (r, x)) mem
  · change x = y at same
    subst x
    have root : (r, y) ∈ S.roots := mem_of_lookup _ here
    rw [node?_cases wf take.jwf take.sub (.inl (has_of_isVer (wf_rootVer wf _ root)))] at found
    exact was.plain r y n old z root found kind
  · have eq := node?_of_mem (wf_parts take.jwf).1 node
    cases Option.some.inj (eq.symm.trans found)
    cases kind

theorem ReadyOperands.atHeader (was : ReadyOperands S v made) (laws : StateLaws σ)
    (derives : State σ → Obligation → Bool) {h : HeaderInfo} {nexts : List (State σ)}
    (A : Arrived E S h) (formed : h.formedIn E nexts = true)
    (own : h.binderOwn E (HeaderInvariants.clauseNames h) = true)
    (stay : h.keptByNexts E nexts = true) (retained : S = E ∨ h.keptBy E S = true)
    (cover : CoversUnder σ S a v) (keeps : KeepsInputs E v w) (summary : SummaryHolds σ E h w a)
    (took : w.took = a.took) (place : w.place = a.place) :
    ReadyOperands (header σ derives E h).readMeasures w [] := by
  have final := FormsProof.header_made laws derives A.wE formed
  refine ⟨header_plain laws derives A.wE formed (entered_plain stay),
    was.parameters.move (wellFormed_iff.mp A.wI) (wellFormed_iff.mp final.wf) (final.known.trans A.known.symm),
    was.bindings.atHeader laws derives A formed own retained cover keeps summary took place, by simp⟩

theorem ReadyOperands.returned (was : ReadyOperands S v made) (laws : StateLaws σ) (wf : WF S)
    {info : CallInfo σ} (formed : info.formedIn S = true)
    (keeps : KeepsInputs S v w) (took : w.took = v.took) (place : w.place = v.place) :
    let T := callContinuation σ S info
    ReadyOperands T w [T.canon info.result] := by
  obtain ⟨adds, wt⟩ := callContinuation_wf laws wf formed
  have q := callContinuation_quiet laws wf formed
  have before := Extend.callValued_inv laws wf (callFormed_of formed)
  have known := q.1.known.trans before.rooted.known
  refine ⟨PlainBindings.quiet ?_ before.wf wt q.1, was.parameters.move wf wt known, ?_, ?_⟩
  · intro r x n old y mem found kind
    have versions := call_versions formed
    rcases versions.roots (r, x) mem with root | ⟨pref, _⟩
    · have has := has_of_isVer (wf_rootVer wf.wellFormed _ root)
      rw [node?_cases wf.wellFormed before.wf.wellFormed before.rooted.adds.nodes (.inl has)] at found
      exact was.plain r x n old y root found kind
    obtain ⟨node, name⟩ := node?_mem found
    have nothing := versions.nodes n node (by rw [name]; exact pref)
    rw [kind] at nothing
    exact nothing ⟨rfl, y, rfl⟩
  · intro r x t ty mem typed refers places
    rcases call_root_version laws wf.wellFormed formed mem with root | ⟨_, unknown, _⟩
    · have old : OperandName S v x := ⟨has_of_isVer (wf_rootVer wf.wellFormed _ root),
        fun t ty => was.bindings r x t ty root⟩
      exact (old.move wf wt adds.nodes known keeps took (fun _ _ _ => congrFun place _)).2 t ty typed refers places
    · rw [unknown] at places
      cases places
  · intro x mem
    obtain rfl := List.mem_singleton.mp mem
    obtain ⟨has, unknown⟩ := result_unknown laws wf.wellFormed formed
    refine ⟨has, ?_⟩
    intro t ty _ _ places
    rw [unknown] at places
    cases places

end Kernel.ReferentVersions
