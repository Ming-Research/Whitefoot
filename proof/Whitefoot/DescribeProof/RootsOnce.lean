module

public import Whitefoot.DescribeProof.FormalsApart
public import Whitefoot.DescribeProof.RootTypes.Kept
public import Whitefoot.DescribeProof.VersionsKept

/-!
# A state lists each root once (part L8, #2179)

Each state of an accepted program's symbolic code gives a root one version
(`states_once`), so a root listed with a version is looked up as that version
(`listed_ver`). What is shown of a root's one type, `State.tyOf` of the version
`State.rootVer` gives, holds then of each root `State.roots` lists.
-/

@[expose] public section


namespace Kernel
namespace DescribeProof.RootsMade

open StateProof StateProof.Extend StateProof.Growing

variable {σ : StateSetting}

/-- A root's name and version, where each root is listed once. -/
theorem OneEach.listed_ver {st : State σ} (one : OneEach st) {r ver : String} (mem : (r, ver) ∈ st.roots) :
    st.rootVer r = some ver := CallReads.lookup_of_mem one mem

theorem act_once (laws : StateLaws σ) {st : State σ} (wf : st.WellFormed = true) {act : Act σ}
    (formed : act.formedIn st = true) (one : OneEach st) : OneEach (st.perform act) := by
  by_cases keeps : keepsRoots act = true
  · exact (act_from laws wf formed keeps).once one
  cases act with
  | declare x root v ver =>
    obtain ⟨_, _, _, roots, _⟩ := declare_state formed
    have placed := one.setRoot root ver
    unfold OneEach at placed ⊢
    rw [roots]
    exact placed
  | atomic root ver ty site => exact (atomic_from st root ver ty site).2.2 one
  | leave root => exact OneEach.filter (l := st.roots) one _
  | _ => exact absurd rfl keeps

theorem acts_once (laws : StateLaws σ) : ∀ {acts : List (Act σ)} {st : State σ}, WF st →
    st.actsFormed acts = true → OneEach st → OneEach (st.applyAll acts)
  | [], _, _, _, one => one
  | act :: acts, st, w, formed, one => by
    have formed : (act.formedIn st && (st.perform act).actsFormed acts) = true := formed
    obtain ⟨first, rest⟩ := Bool.and_eq_true_iff.1 formed
    exact acts_once laws (acts := acts) (RootTypes.perform_wf laws w first) rest
      (act_once laws w.wellFormed first one)

theorem paramRoots_name {p : String × σ.Ty × Bool} {r : String} (mem : r ∈ (paramRoots p).map (·.1)) :
    r = p.1 ∨ p.2.2 = true ∧ r = referentName p.1 := by
  obtain ⟨x, ty, isRef⟩ := p
  cases isRef with
  | false => exact .inl (List.mem_singleton.1 mem)
  | true =>
    rcases List.mem_cons.1 mem with eq | mem
    · exact .inl eq
    · exact .inr ⟨rfl, List.mem_singleton.1 mem⟩

/-- The parameters and their referents have names of their own. -/
theorem paramRoots_once : ∀ (ps : List (String × σ.Ty × Bool)), ps.Pairwise (fun p q => p.1 ≠ q.1) →
    (∀ p ∈ ps, ∀ q ∈ ps, q.2.2 = true → p.1 ≠ referentName q.1) → ((ps.flatMap paramRoots).map (·.1)).Nodup
  | [], _, _ => List.nodup_nil
  | p :: ps, apart, plain => by
    obtain ⟨off, rest⟩ := List.pairwise_cons.1 apart
    rw [List.flatMap_cons, List.map_append]
    refine List.nodup_append.2 ⟨?_, paramRoots_once ps rest fun a ha b hb =>
      plain a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb), fun a ha b hb eq => ?_⟩
    · obtain ⟨x, ty, isRef⟩ := p
      cases isRef with
      | false => exact List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩
      | true => exact List.nodup_cons.2 ⟨fun mem => ne_referentName x (List.mem_singleton.1 mem),
          List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩⟩
    · subst eq
      obtain ⟨e, he, eq⟩ := List.mem_map.1 hb
      obtain ⟨q, hq, mem⟩ := List.mem_flatMap.1 he
      have hq' : q ∈ p :: ps := List.mem_cons_of_mem _ hq
      have second := paramRoots_name (List.mem_map.2 ⟨e, mem, eq⟩)
      rcases paramRoots_name ha with first | ⟨ref, first⟩ <;> rcases second with second | ⟨ref', second⟩
      · exact off q hq (first.symm.trans second)
      · exact plain p List.mem_cons_self q hq' ref' (first.symm.trans second)
      · exact plain q hq' p List.mem_cons_self ref (second.symm.trans first)
      · exact off q hq (referentName_inj (first.symm.trans second))

/-- The entry of a function lists each root once. -/
theorem entry_once (laws : StateLaws σ) {sig : EntrySig σ} (formed : sig.formed = true) :
    OneEach (stateAtEntry σ sig) := by
  obtain ⟨apart, plain, _⟩ := params_apart formed
  refine (FormalsApart.entry_from laws formed).once ?_
  unfold OneEach
  rw [(entryRoots_shape formed).roots]
  exact paramRoots_once _ (List.pairwise_reverse.2 (apart.imp fun ne eq => ne eq.symm))
    fun p hp q hq => plain p (List.mem_reverse.1 hp) q (List.mem_reverse.1 hq)

/-- Each state of an accepted program's code lists each root once. -/
theorem states_once {R : Reader} {src : SourceProgram} (accepts : R.Accepts src) (reads : R.Reads src)
    (laws : StateLaws (R.setting src)) : ∀ p st, R.stateAt src p = some st → OneEach st := by
  have wf := Formed.accepted_wellFormed R src accepts reads laws
  have there : ∀ {p st}, stateAt (R.symbolic src) (R.derives src) p = some st → WF st :=
    fun h => wellFormed_iff.1 (wf _ _ h)
  refine Formed.states_induction (acceptedCodeFormed R src accepts reads) (fun _ st => OneEach st)
    (fun _ st one => ?_) ?_ ?_ ?_ ?_ ?_ ?_
  · unfold OneEach
    rw [(FormsProof.readMeasures_kept st).roots]
    exact one
  · exact fun _ _ _ _ formed => entry_once laws formed
  · exact fun _ _ _ _ _ _ at_ one formed => acts_once laws (there at_) formed one
  · exact fun _ _ _ _ _ _ _ _ _ _ formed _ => join_once formed
  · intro _ _ _ _ _ _ _ into at_ one good made
    exact (header_from laws (R.derives src) (RootTypes.applyAll_wf laws (there at_) good).wellFormed made
      (HeaderCounters.header_own reads into)).once (acts_once laws (there at_) good one)
  · intro _ _ _ _ _ _ _ _ at_ one good called rest
    have w := RootTypes.applyAll_wf laws (there at_) good
    exact acts_once laws (callContinuation_quiet laws w called).2 rest
      ((call_from laws w.wellFormed called).once (acts_once laws (there at_) good one))
  · intro _ _ _ _ inv site _ _ at_ one good
    exact (invariant_from laws (R.derives src) (RootTypes.applyAll_wf laws (there at_) good).wellFormed inv site).once
      (acts_once laws (there at_) good one)

end DescribeProof.RootsMade
end Kernel
