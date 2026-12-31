module

public import Whitefoot.DescribeProof.Forms.ParameterActs
public import Whitefoot.DescribeProof.KnownReferents.Transfers

/-!
# Parameter roots at transitions between walks (part L8, #2123)

A call preserves the types of existing roots. A loop header may give a
root a summary version or a counter version. At a join the version can
differ between inputs, but each live input must still have the root.
-/

@[expose] public section


namespace Kernel.FormsProof.ParameterRoots

open StateProof StateProof.Growing StateProof.ValueActs
open StateProof.Extend hiding Plain
open DescribeProof DescribeProof.KnownReferents

variable {σ : StateSetting} {F : DescribeProof.KnownReferents.Fixes} {st : State σ}

def HoldsAt (F : DescribeProof.KnownReferents.Fixes) (s : State σ) : Prop :=
  WF s ∧ DescribeProof.KnownReferents.Good F s ∧ ParameterRoots s

theorem steps (laws : StateLaws σ) (sound : F.Sound) (stay : ParamsStay F) {acts : List (Act σ)}
    (walks : DescribeProof.KnownReferents.Walks F acts) (before : HoldsAt F st) (formed : st.actsFormed acts = true) :
    HoldsAt F (st.applyAll acts) := by
  obtain ⟨w, g, inputs⟩ := before
  obtain ⟨wf, good⟩ := walks.done laws sound w g formed
  exact ⟨wf, good, walk laws sound stay walks w g inputs formed⟩

theorem at_call (laws : StateLaws σ) (sound : F.Sound) (before : HoldsAt F st)
    {info : CallInfo σ} (formed : info.formedIn st = true) :
    HoldsAt F (callContinuation σ st info) := by
  obtain ⟨w, g, inputs⟩ := before
  obtain ⟨wf, good⟩ := good_call laws sound w g formed
  have ok := callFormed_of formed
  have versions := CallReads.callValued_versions w.wellFormed info ok.formed.nodes
  have adds := (callValued_inv laws w ok).rooted.adds.kept
  have q := (callContinuation_quiet laws w formed).1
  refine ⟨wf, good, inputs.kept w wf (fun x n h => q.adds.kept x n (adds x n h))
    (good.known.trans g.known.symm) ?_⟩
  intro r present
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 present
  obtain ⟨ty, ht⟩ := Writes.version_typed w hv
  rw [q.rootVer]
  have eq := versions.types r
  cases found : (callValued σ st info).rootVer r with
  | some _ => rfl
  | none => simp [found, hv, ht] at eq

theorem at_header (laws : StateLaws σ) (sound : F.Sound) (derives : State σ → Obligation → Bool)
    (before : HoldsAt F st) {h : HeaderInfo} (away : DescribeProof.KnownReferents.Avoids F h)
    {nexts : List (State σ)}
    (formed : h.formedIn st nexts = true) : HoldsAt F (header σ derives st h) := by
  obtain ⟨w, g, inputs⟩ := before
  obtain ⟨wf, good⟩ := good_header laws sound derives w g away formed
  have reads := ClauseReads.headerReads laws derives w.wellFormed formed
  have q := (header_wf laws derives (wellFormed_iff.1 reads.wf)).1
  have kept := kept_of_mem (wellFormed_iff.1 reads.wf) (st := st)
    (fun n hn => reads.sub n (reads.inner n hn))
  refine ⟨wf, good, inputs.kept w wf (fun x n h => q.adds.kept x n (kept x n h))
    (good.known.trans g.known.symm) ?_⟩
  intro r present
  rw [q.rootVer]
  by_cases counter : ∃ b, h.counted = some b ∧ r = b.root
  · obtain ⟨b, hb, rfl⟩ := counter
    obtain ⟨_, shape, _⟩ := reads.counter b hb
    rw [shape.root]; rfl
  · rw [reads.roots r (fun b hb eq => counter ⟨b, hb, eq⟩)]
    exact HeaderBinder.headerSummaries_hasRoot present

theorem at_join (laws : StateLaws σ) (sound : F.Sound) {j : String} {fork : State σ}
    {inputs : List (State σ)} (formed : joinFormed j fork inputs = true)
    (each : ∀ s ∈ inputs, HoldsAt F s) : HoldsAt F (join σ j fork inputs) := by
  have hw := fun s hs => (each s hs).1
  obtain ⟨wf, good⟩ := good_join laws sound formed fun s hs => ⟨hw s hs, (each s hs).2.1⟩
  have bounds := Bounds.formed_of laws formed
  have valid := inputs_of laws formed hw
  obtain ⟨_, first, live, _, grown, _, _⟩ := JoinStages.join_grows (j := j) (fork := fork) bounds.nonempty
  have grown := grown.trans (JoinStages.join_whole_grows j fork inputs)
  have member : first ∈ inputs := List.mem_of_getElem? (JoinStages.mem_liveInputs live)
  have base := (base_kept bounds valid hw (first := first) (liveInputs σ inputs)).2.2.2
  have made := JoinStages.joinVersions_made j inputs (joinedRoots (liveInputs σ inputs) first)
    (joinBase j fork inputs (joinRemaining σ inputs) (liveInputs σ inputs) first)
  have kept : NodesKept first (join σ j fork inputs) :=
    kept_of_mem wf fun n hn => grown.nodes.subset (made.nodes.subset (base.1 first member n hn))
  refine ⟨wf, good, ?_⟩
  intro e mem x hx
  have source : e ∈ F.known := good.known ▸ mem
  have at_input : ∀ s ∈ inputs, (s.rootVer x).isSome = true ∧ s.formal? x = none ∧
      s.has (entryVerName x) = true := by
    intro s hs
    exact (each s hs).2.2 e (by rw [(each s hs).2.1.known]; exact source) x hx
  obtain ⟨present, plain, entry⟩ := at_input first member
  refine ⟨?_, ?_, kept.has entry⟩
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 present
    have common : (x, v) ∈ commonRoots (liveInputs σ inputs) first := by
      refine List.mem_filter.2 ⟨mem_of_lookup _ hv, List.all_eq_true.2 fun p hp => ?_⟩
      obtain ⟨i, s⟩ := p
      exact (at_input s (List.mem_of_getElem? (JoinStages.mem_liveInputs hp))).1
    have there : (JoinStages.versionsOf j fork inputs first).rootVer x ≠ none := by
      refine JoinStages.joinVersions_keeps j inputs x _ _ fun none_ => ?_
      have exists_ := ExitProof.lookup_isSome_of_mem common
      rw [show (commonRoots (liveInputs σ inputs) first).lookup x = none from none_] at exists_
      cases exists_
    rw [HeaderSummary.rootVer_of_roots grown.roots x]
    cases eq : (JoinStages.versionsOf j fork inputs first).rootVer x with
    | none => exact absurd eq there
    | some _ => rfl
  · rw [Iterations.formal?_known wf.wellFormed, good.known, ← (each first member).2.1.known,
      ← Iterations.formal?_known (hw first member).wellFormed]
    exact plain

end Kernel.FormsProof.ParameterRoots
