module

public import Whitefoot.DescribeProof.Expressions.RunParent

/-! # A nested run used as a projection parent (#2272)

Keep the prefix from the standing arrival when witnessing a temporary.
The projection and the slice each divide their own input at the state
where it was used.
-/

@[expose] public section

namespace Kernel.DescribeProof

open FormsProof StateProof StateProof.Growing StateProof.Extend

variable {σ : StateSetting} {S : State σ} {entry a b c : ArrivalAt σ}
  {inputs out mid next : SValuation → Prop} {pre since : List (Act σ)}
  {name : String} {useAct : Act σ}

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

end Kernel.DescribeProof
