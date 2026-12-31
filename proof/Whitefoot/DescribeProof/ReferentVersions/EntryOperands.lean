module

public import Whitefoot.DescribeProof.ReferentVersions.CreatedOperands
public import Whitefoot.DescribeProof.HeldReferences.Entry

/-! # A reference operand at entry and across state extensions (#2263)

Entry admits every valuation. Read the parameter node itself, so a
successful selection needs no assumption about the store at entry. -/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof StateProof.Extend StateProof.Growing ClauseReads DescribeProof.HeldReferences

variable {σ : StateSetting} {S A B : State σ} {u v : SValuation} {x y : String}

theorem ChosenOperand.move (chosen : ChosenOperand A u x)
    (wf : WF S) (wa : WF A) (wb : WF B)
    (sa : ∀ n ∈ S.nodes, n ∈ A.nodes) (sb : ∀ n ∈ S.nodes, n ∈ B.nodes)
    (ka : A.known = S.known) (kb : B.known = S.known)
    (keeps : KeepsInputs S u v) (took : v.took = u.took)
    (place : ∀ r d, S.formal? r = some d → v.place r = u.place r)
    (has : S.has x = true) : ChosenOperand B v x := by
  intro h content
  rw [content_shared wf.wellFormed wa.wellFormed wb.wellFormed sa sb keeps has] at content
  obtain ⟨t, one, target⟩ := chosen h content
  rw [targets_in wf.wellFormed wa.wellFormed sa has] at one
  have ok := targetsOf_ok wf S.nodes.length x
  have mem : t ∈ (S.targetsOf S.nodes.length x).filter (RefTarget.selected u (evalAll σ u A)) := by
    rw [one]
    exact List.mem_cons_self
  refine ⟨t, ?_, target.move wf wa wb sa sb ka kb keeps (ok t (List.mem_filter.mp mem).1) (place _)⟩
  rw [targets_in wf.wellFormed wb.wellFormed sb has, List.filter_congr fun t member =>
    selected_alike wf.wellFormed wa.wellFormed wb.wellFormed sa sb keeps took (ok t member)]
  exact one

theorem ChosenOperand.copy (chosen : ChosenOperand S u y) (wf : WF S)
    {kind : NodeKind} {ty : σ.Ty} (node : (⟨x, kind, ty⟩ : SNode σ) ∈ S.nodes)
    (is : kind = .val (.read y []) ∨ kind = .ver (.value y) ∨ ∃ old, kind = .ver (.write old [] (.value y)))
    (same : contentIn (evalAll σ u S) x = contentIn (evalAll σ u S) y) : ChosenOperand S u x := by
  unfold ChosenOperand
  rw [same, (passes_on wf.wellFormed node is).1]
  exact chosen

theorem ChosenOperand.join (chosen : ChosenOperand S u y) (wf : WF S) {j : String} {ins : List String}
    {i : Nat} {ty : σ.Ty} (node : (⟨x, .ver (.joined j ins), ty⟩ : SNode σ) ∈ S.nodes)
    (input : ins[i]? = some y) (took : u.took j = some i) (known : S.placesKnown x = true)
    (same : contentIn (evalAll σ u S) x = contentIn (evalAll σ u S) y) : ChosenOperand S u x := by
  intro h content
  obtain ⟨t, one, target⟩ := chosen h (same.symm.trans content)
  rw [(joined_selected wf.wellFormed node input took _ known).2, one]
  exact ⟨{ t with cond := ⟨j, i⟩ :: t.cond }, rfl, target.ordinary, target.fields⟩

theorem ChosenOperand.entryRoot (laws : StateLaws σ) {sig : EntrySig σ} (formed : sig.formed = true)
    (mem : (x, y) ∈ (entryRoots σ sig).roots) (known : (entryRoots σ sig).placesKnown y = true) :
    ChosenOperand (entryRoots σ sig) u y := by
  obtain ⟨ty, hp⟩ := entry_known formed mem known
  obtain ⟨el, ref⟩ := Option.isSome_iff_exists.mp (show (σ.referent ty).isSome = true from
    ((params_apart formed).2.2 _ hp).2)
  have wf := entryRoots_wellFormed laws formed
  have ver : (⟨entryVerName x, .ver (.value ("&" ++ x)), ty⟩ : SNode σ) ∈ (entryRoots σ sig).nodes :=
    entryRoots_node_of formed hp (by simp [paramNodes, ref])
  have node : (⟨"&" ++ x, .val (paramRef σ sig x), ty⟩ : SNode σ) ∈ (entryRoots σ sig).nodes :=
    entryRoots_node_of formed hp (by simp [paramNodes, ref])
  rw [(entryRoots_root_mem formed mem).1]
  intro h content
  have held : contentIn (evalAll σ u (entryRoots σ sig)) ("&" ++ x) = some h :=
    (node_content wf u ver).symm.trans content
  have value : (paramTarget σ sig x).given σ u (evalAll σ u (entryRoots σ sig))
      (entryRoots σ sig).tyOf ("&" ++ x) = some h := val_content wf node rfl held
  rw [entry_ref_targets formed hp ref]
  refine ⟨paramTarget σ sig x, rfl, ?_, ?_⟩
  · rintro p ks rfl
    exact given_not_run value
  intro d formal mode
  change (entryRoots σ sig).formal? (referentName x) = some d at formal
  cases Option.some.inj ((entry_formal formed hp).2.symm.trans formal)
  have plain : (paramTarget σ sig x).capture = .plain := by simp [paramTarget, mode]
  refine ⟨rfl, ?_⟩
  intro base t atBase type
  have parents : ParentFields σ t (paramTarget σ sig x) base (evalAll σ u (entryRoots σ sig)) := by
    intro r parent
    rw [plain] at parent
    cases parent
  exact ⟨parents.captured laws rfl (by rw [plain]; intro m; nofun) atBase type value, fun _ => parents⟩

theorem ChosenOperand.entry (laws : StateLaws σ) {sig : EntrySig σ} (formed : sig.formed = true)
    (mem : (x, y) ∈ (stateAtEntry σ sig).readMeasures.roots)
    (known : (stateAtEntry σ sig).readMeasures.placesKnown y = true) :
    ChosenOperand (stateAtEntry σ sig).readMeasures u y := by
  obtain ⟨quiet, wt⟩ := DescribeProof.entry_state laws formed
  have wf := wellFormed_iff.mp (entryRoots_wellFormed laws formed)
  rw [quiet.roots] at mem
  have has := has_of_isVer (wf_rootVer wf.wellFormed _ mem)
  rw [known_in wf.wellFormed wt.wellFormed quiet.adds.nodes has] at known
  exact (entryRoot (u := u) laws formed mem known).move wf wf wt (fun _ h => h) quiet.adds.nodes
    rfl quiet.known (fun _ _ => rfl) rfl (fun _ _ _ => rfl) has

theorem PlainParameters.entry (laws : StateLaws σ) {sig : EntrySig σ} (formed : sig.formed = true) :
    PlainParameters (stateAtEntry σ sig).readMeasures := by
  obtain ⟨quiet, wt⟩ := DescribeProof.entry_state laws formed
  have wf := wellFormed_iff.mp (entryRoots_wellFormed laws formed)
  refine PlainParameters.move ?_ wf wt quiet.known
  intro r d formal
  rw [Iterations.formal?_known wf.wellFormed] at formal
  obtain ⟨p, ty, hp, _, rfl⟩ := entry_observed_of_mem formed (mem_of_lookup _ formal)
  have named : (entryRoots σ sig).names.any (·.2 == p) = true :=
    List.any_eq_true.mpr ⟨(p, p), mem_of_lookup _ (entryRoots_names_param formed hp), by simp⟩
  change (entryRoots σ sig).formal? p = none
  simp [State.formal?, named]

end Kernel.ReferentVersions
