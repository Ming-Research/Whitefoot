import Whitefoot.DescribeProof.ClauseReads.Invariants
import Whitefoot.DescribeProof.ClauseReads.RootsSites
import Whitefoot.DescribeProof.Forms.Formals
import Whitefoot.DescribeProof.Forms.Points
import Whitefoot.DescribeProof.RootTypes.Roots

/-!
# No atomic statement's root is a reference parameter's (part L8, #2123)

What a state knows from the entry on, it knows of the referents of the function's
parameters: the entry's signature names the parameters its declaration writes
(`entry_params`), and no act adds to it. An atomic statement names the root at its
object's state by its binding, which is keyed by the block, as no parameter is. So no
such root is a reference parameter's referent (`states_own`).
-/

namespace Kernel

namespace FormsProof

open DescribeProof DescribeProof.Formed DescribeProof.RootTypes StateProof StateProof.Extend StateProof.Growing

section Tables

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn}
  {settled : List (SPt × HeaderInfo)}

/-- The one entry of a function's table is that of its signature. -/
theorem entry_sig {sig s : EntrySig σ} (entry : sp.entry f = some sig) {y : SPt}
    (mem : (y, .entry s) ∈ (buildFn prm sp src f settled).table) : s = sig := by
  rcases table_cases entry mem with ⟨_, eq⟩ | mem | ⟨_, _, _, eq⟩ | ⟨e, he, mem⟩ | ⟨q, part, hq, found, mem⟩ |
    ⟨t, r, found, eq⟩ | ⟨e, _, ⟨_, _, _, _, eq⟩ | ⟨_, _, _, eq⟩⟩
  · cases eq
    rfl
  · obtain ⟨_, _, _, _, eq⟩ := passChain_kinds (σ := σ) f (sp.localInvariant f) _ "entry" _ _ _ mem
    cases eq
  · cases eq
  · rcases chainOf_kinds f (sp.localInvariant f) e _ mem with ⟨_, _, _, _, eq⟩ | ⟨_, _, _, _, eq⟩ <;> cases eq
  · obtain ⟨_, _, _, _, _, shape, _⟩ := headerPart_whole found
    rw [shape] at mem
    rcases List.mem_append.1 mem with mem | mem
    · rcases List.mem_cons.1 mem with same | mem
      · cases same
      · obtain ⟨_, _, _, _, eq⟩ := passChain_kinds (σ := σ) f (sp.localInvariant f) (headerPt f q) "header" _ _ _ mem
        cases eq
    · cases List.mem_singleton.1 mem
  · rcases joined_form found with ⟨_, _, is⟩ | ⟨_, _, _, is⟩ <;> rw [eq] at is <;> cases is
  · cases eq
  · cases eq

end Tables

variable {R : Reader} {src : SourceProgram}

/-- The parameters of an entry of the code are those a function of the source
declares. -/
theorem entry_params (reads : R.Reads src) {p : SPt} {sig : EntrySig (R.setting src)}
    (into : SymCode.into (R.symbolic src) p = .entry sig) :
    ∃ f ∈ (R.source src).fns, sig.params.map (·.1) = f.params := by
  have mem := into_mem into fun _ _ e => by cases e
  rw [symbolic_table] at mem
  obtain ⟨f, hf, mem⟩ := List.mem_flatMap.1 mem
  obtain ⟨settled, table, _⟩ := part_nexts R src f
  rw [table] at mem
  obtain ⟨sig', entry, _, params, _⟩ := reads.entry f hf
  rw [← entry_sig entry mem] at params
  exact ⟨f, hf, params⟩

/-- What a state knows is of no atomic statement's root. -/
def KnownApart {σ : StateSetting} (st : State σ) : Prop :=
  ∀ e ∈ st.known, ∀ x b, e.1 ≠ referentName (binderName x b)

theorem KnownApart.fewer {σ : StateSetting} {st T : State σ} (h : KnownApart st) (less : ∀ e ∈ T.known, e ∈ st.known) :
    KnownApart T := fun e mem => h e (less e mem)

theorem KnownApart.same {σ : StateSetting} {st T : State σ} (h : KnownApart st) (eq : T.known = st.known) :
    KnownApart T := h.fewer fun e mem => by rw [← eq]; exact mem

theorem KnownApart.acts {σ : StateSetting} (laws : StateLaws σ) : ∀ {acts : List (Act σ)} {st : State σ}, WF st →
    st.actsFormed acts = true → KnownApart st → KnownApart (st.applyAll acts)
  | [], _, _, _, h => h
  | act :: acts, st, w, formed, h => by
    have formed : (act.formedIn st && (st.perform act).actsFormed acts) = true := formed
    obtain ⟨one, rest⟩ := Bool.and_eq_true_iff.1 formed
    exact KnownApart.acts laws (acts := acts) (DescribeProof.RootTypes.perform_wf laws w one) rest
      (h.fewer (perform_known laws w one))

theorem states_apart (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src)) :
    ∀ p st, R.stateAt src p = some st → KnownApart st := by
  have there : ∀ {p st}, stateAt (R.symbolic src) (R.derives src) p = some st → WF st := fun h =>
    wellFormed_iff.1 (accepted_wellFormed R src accepts reads laws _ _ h)
  refine states_induction (acceptedCodeFormed R src accepts reads) (fun _ st => KnownApart st)
    (fun _ st h => h.same (readMeasures_kept st).known) ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ sig into good e mem x b same
    rw [(entry_quiet laws good).known, (entryRoots_shape good).known] at mem
    obtain ⟨q, there, rfl⟩ := List.mem_map.1 mem
    obtain ⟨f, hf, params⟩ := entry_params reads into
    have param : q.1 ∈ f.params := by
      rw [← params]
      exact List.mem_map_of_mem (List.mem_reverse.1 (List.mem_filter.1 there).1)
    exact param_binder reads hf param x b (referentName_inj same)
  · intro _ _ _ _ _ _ at_ h good
    exact h.acts laws (there at_) good
  · intro _ _ j _ _ fs sts _ _ h good _
    exact h.same ((JoinStages.join_whole_grows j fs sts).known.trans (join_known (JoinStages.joinFormed_parts good)))
  · intro _ _ _ _ _ _ _ _ at_ known good made
    have w := DescribeProof.RootTypes.applyAll_wf laws (there at_) good
    have headed := header_made laws (R.derives src) w.wellFormed made
    exact (known.acts laws (there at_) good).same ((readMeasures_kept _).known.symm.trans headed.known)
  · intro _ _ _ _ info _ _ _ at_ known good called rest
    have w := DescribeProof.RootTypes.applyAll_wf laws (there at_) good
    have quiet := callContinuation_quiet laws w called
    refine KnownApart.acts laws quiet.2 rest ?_
    exact (known.acts laws (there at_) good).same (quiet.1.known.trans
      (CallReads.callValued_versions w.wellFormed info (callFormed_of called).formed.nodes).known)
  · intro _ _ _ _ inv site _ _ at_ known good
    have w := DescribeProof.RootTypes.applyAll_wf laws (there at_) good
    exact (known.acts laws (there at_) good).same
      (DescribeProof.RootTypes.invariant_quiet laws (R.derives src) w inv site).1.known

/-- No atomic statement's root is a reference parameter's referent. -/
theorem states_own (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src)) {p : SPt}
    {st : State (R.setting src)} (state : R.stateAt src p = some st) (x : String) (b : SPos) :
    st.formal? (referentName (binderName x b)) = none := by
  rw [formal?_eq]
  split
  · rfl
  · cases found : st.known.lookup (referentName (binderName x b)) with
    | none => rfl
    | some d => exact absurd rfl (states_apart accepts reads laws p st state _ (StateProof.mem_of_lookup _ found) x b)

end FormsProof

end Kernel
