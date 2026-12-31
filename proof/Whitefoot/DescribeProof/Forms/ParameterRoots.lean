module

public import Whitefoot.DescribeProof.RootTypes.Kept
public import Whitefoot.StateProof.Header.Iterations

/-!
# The parameters of a formal observation (part L8, #2123)

The paths of a reference parameter can read other parameters, including
ones passed by value. Their current versions can change, but the roots
and entry nodes used to recover the original arguments must remain.
-/

@[expose] public section


namespace Kernel.FormsProof

open StateProof StateProof.Extend DescribeProof.RootTypes

variable {σ : StateSetting} {st t : State σ}

/-- The inputs used to observe any recorded referent are still present. -/
def ParameterRoots (st : State σ) : Prop :=
  ∀ e ∈ st.known, ∀ x ∈ e.2.parameter :: e.2.params,
    (st.rootVer x).isSome = true ∧ st.formal? x = none ∧ st.has (entryVerName x) = true

theorem ParameterRoots.rooted (present : ParameterRoots st) (well : WF st) :
    st.formalsRooted = true := by
  unfold State.formalsRooted
  refine List.all_eq_true.2 fun ⟨r, _⟩ _ => ?_
  dsimp only
  rw [Iterations.formal?_known well.wellFormed]
  cases found : st.known.lookup r with
  | none => rfl
  | some d =>
    rw [Option.all_some]
    refine List.all_eq_true.2 fun x mem => ?_
    obtain ⟨exists_, plain, has⟩ := present (r, d) (mem_of_lookup _ found) x mem
    rw [exists_, plain, has]
    rfl

theorem ParameterRoots.kept (present : ParameterRoots st) (well : WF st) (after : WF t)
    (nodes : NodesKept st t) (known : t.known = st.known)
    (roots : ∀ x, (st.rootVer x).isSome = true → (t.rootVer x).isSome = true) :
    ParameterRoots t := by
  intro e mem x hx
  rw [known] at mem
  obtain ⟨exists_, plain, has⟩ := present e mem x hx
  refine ⟨roots x exists_, ?_, nodes.has has⟩
  rw [Iterations.formal?_known after.wellFormed, known, ← Iterations.formal?_known well.wellFormed]
  exact plain

theorem ParameterRoots.quiet (present : ParameterRoots st) (well : WF st) (after : WF t)
    (same : StateProof.Extend.Quiet st t) : ParameterRoots t :=
  present.kept well after same.adds.kept same.known fun x h => by rw [same.rootVer]; exact h

/-- Leaving a local removes neither a parameter nor its entry version. -/
theorem ParameterRoots.leave (present : ParameterRoots st) (well : WF st) {root : String}
    (local_ : ∀ e ∈ st.known, root ∉ e.2.parameter :: e.2.params) :
    ParameterRoots (st.leave root) := by
  intro e mem x hx
  have before : e ∈ st.known :=
    (List.mem_filter.1 (show e ∈ st.known.filter (·.1 != root) from mem)).1
  have ne : x ≠ root := fun eq => local_ e before (eq ▸ hx)
  obtain ⟨exists_, plain, has⟩ := present e before x hx
  have same : (st.leave root).rootVer x = st.rootVer x := lookup_filter_ne root x ne st.roots
  refine ⟨by rw [same]; exact exists_, ?_, has⟩
  rw [Iterations.formal?_known (leave_wf well root).2.wellFormed]
  exact (lookup_filter_ne root x ne st.known).trans
    ((Iterations.formal?_known well.wellFormed x).symm.trans plain)

theorem entry_parameters (laws : StateLaws σ) {sig : EntrySig σ} (formed : sig.formed = true) :
    ParameterRoots (stateAtEntry σ sig) := by
  have well := wellFormed_iff.1 (entryRoots_wellFormed laws formed)
  have after := wellFormed_iff.1 ((transfersExtend σ (fun _ _ => false) laws).1 sig formed)
  refine ParameterRoots.quiet ?_ well after (entry_quiet laws formed)
  intro e he x hx
  rw [(entryRoots_shape formed).known] at he
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
  have parameter : x ∈ sig.params.map (·.1) := by
    rcases List.mem_cons.1 hx with rfl | rest
    · exact List.mem_map.2 ⟨p, List.mem_reverse.1 (List.mem_filter.1 hp).1, rfl⟩
    · exact rest
  obtain ⟨⟨y, ty, ref⟩, mem, rfl⟩ := List.mem_map.1 parameter
  have ver := entryRoots_rootVer_param formed mem
  refine ⟨Option.isSome_iff_exists.2 ⟨_, ver⟩, formal?_of_name (entryRoots_names_param formed mem), ?_⟩
  exact has_of_isVer (well.rootsVer _ (entryRoots_root_param formed mem))

end Kernel.FormsProof
