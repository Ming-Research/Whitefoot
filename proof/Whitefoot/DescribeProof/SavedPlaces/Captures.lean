module

public import Whitefoot.DescribeProof.HeldReferences.Parameters
public import Whitefoot.DescribeProof.HeldReferences.Returns
public import Whitefoot.StateProof.ValuesFor
public import Whitefoot.DescribeProof.HeldReferences.NumberEdge

/-!
# The captures of reference parameters inside a transfer [STATE-2, REF-3]

A state at a point still has each parameter that its referents are
captured at (`State.formalsRooted`), so an arrival there gives the
capture. Inside a transfer that condition is not checked. The captures
themselves are carried instead. No act changes the store at entry, and a
new root is never a parameter, since the entry version of a parameter's
name exists.
-/

@[expose] public section


namespace Kernel.DescribeProof.SavedPlaces

open StateProof StateProof.Growing StateProof.Extend HeldReferences RootsMade

variable {σ : StateSetting} {S T : State σ} {a b : ArrivalAt σ} {v w : SValuation}

/-- Each referent root of the state is read of the capture its parameter
had at the activation's entry. -/
def Captured (S : State σ) (v : SValuation) (a : ArrivalAt σ) : Prop :=
  ∀ r k d, (r, k) ∈ S.roots → S.formal? r = some d → contentIn (evalAll σ v S) d.capture = a.capture d

theorem captured_rooted (cover : CoversUnder σ S a v) (rooted : S.formalsRooted = true) : Captured S v a :=
  fun _ _ _ mem formal => capture_held cover rooted mem formal

theorem Captured.move (wf : S.WellFormed = true) (wt : T.WellFormed = true)
    (sub : ∀ n ∈ S.nodes, n ∈ T.nodes) (keeps : KeepsInputs S v w) (was : Captured S v a)
    (roots : ∀ r k d, (r, k) ∈ T.roots → T.formal? r = some d → (∃ j, (r, j) ∈ S.roots) ∧ (r, d) ∈ S.known)
    (same : ∀ r d, (r, d) ∈ S.known → b.capture d = a.capture d) : Captured T w b := by
  intro r k d mem formal
  obtain ⟨⟨j, old⟩, known⟩ := roots r k d mem formal
  rw [same r d known, ← was r j d old (PointValues.formal_of_known wf known)]
  exact content_kept wf wt sub keeps (has_of_isVal (wf_known wf (r, d) known).2)

theorem Captured.quiet (wf : S.WellFormed = true) (wt : T.WellFormed = true) (q : Quiet S T)
    (keeps : KeepsInputs S v w) (was : Captured S v a) : Captured T w a := by
  refine was.move wf wt q.adds.nodes keeps ?_ (fun _ _ _ => rfl)
  intro r k d mem formal
  rw [q.roots] at mem
  exact ⟨⟨k, mem⟩, known_of_formal ((q.formal? r).symm.trans formal)⟩

/-- A transfer that adds no root of a referent, at an arrival with the
entry and the places it had. -/
theorem Captured.moved (wf : S.WellFormed = true) (wt : T.WellFormed = true)
    (sub : ∀ n ∈ S.nodes, n ∈ T.nodes) (keeps : KeepsInputs S v w) (was : Captured S v a)
    (moved : RootsFrom S T) (entry : b.entry = a.entry) (place : b.place = a.place) : Captured T w b := by
  refine was.move wf wt sub keeps ?_ (fun r d _ => by unfold ArrivalAt.capture; rw [entry, place])
  intro r k d mem formal
  have known : (r, d) ∈ S.known := by
    rw [← moved.known]
    exact known_of_formal formal
  refine ⟨?_, known⟩
  rcases moved.roots r ⟨k, mem⟩ with old | ⟨_, none_⟩
  · exact old
  · exact absurd none_ (lookup_ne_none _ known)

/-- A root that comes has no entry version, so it is no parameter's and no
referent's. -/
theorem Captured.opened (wf : S.WellFormed = true) (wt : T.WellFormed = true)
    (sub : ∀ n ∈ S.nodes, n ∈ T.nodes) (keeps : KeepsInputs S v w) (entries : HasEntry S)
    (was : Captured S v a) {root : String} (entry : b.entry = a.entry)
    (places : ∀ r, r ≠ root → b.place r = a.place r) (known : ∀ e ∈ T.known, e ∈ S.known)
    (absent : S.has (entryVerName root) = false)
    (roots : ∀ r k d, (r, k) ∈ T.roots → T.formal? r = some d → r = root ∨ ∃ j, (r, j) ∈ S.roots) :
    Captured T w b := by
  refine was.move wf wt sub keeps ?_ ?_
  · intro r k d mem formal
    have here : (r, d) ∈ S.known := known (r, d) (known_of_formal formal)
    refine ⟨?_, here⟩
    rcases roots r k d mem formal with eq | old
    · have has : S.has (entryVerName r) = true := has_of_isVer ((wellFormed_iff.1 wf).known (r, d) here).entry
      rw [eq, absent] at has
      cases has
    · exact old
  · intro r d here
    have ne : d.parameter ≠ root := by
      intro eq
      obtain ⟨_, typed, _⟩ := entries.parameter (PointValues.formal_of_known wf here)
      have has := has_of_tyOf typed
      rw [eq, absent] at has
      cases has
    unfold ArrivalAt.capture
    rw [entry, places _ ne]

/-- The captures along a transfer, with no condition on the act. -/
theorem captured_step (laws : StateLaws σ) (entries : HasEntry S) (act : Act σ) :
    NumberStepAt (fun S v a _ => Captured S v a) S act := by
  intro made wf formed coded _ a b v w cover _ was from_ _
  obtain ⟨u, batch, eq, _, fresh, taken, output⟩ := from_
  change u = v at eq
  subst u
  replace was : Captured S v a := was
  have keeps : KeepsInputs S v w := by
    intro n hn
    have h := output.1 n hn
    rw [evalAll_supply v S batch fresh] at h
    exact h
  obtain ⟨adds, well⟩ := perform_addsWF laws (wellFormed_iff.1 wf) act formed
  have wt := well.wellFormed
  by_cases same : keepsRoots act = true
  · have still : b.entry = a.entry ∧ b.place = a.place := by
      cases act with
      | entries => exact False.elim coded
      | constant =>
        obtain ⟨eq, _⟩ := taken
        subst b
        exact ⟨rfl, rfl⟩
      | write =>
        obtain ⟨_, _, _, _, _, _, same, _⟩ := taken
        exact ⟨same.1, same.2.1⟩
      | through =>
        obtain ⟨_, _, _, _, _, _, _, _, _, _, same, _⟩ := taken
        exact ⟨same.1, same.2.1⟩
      | declare | atomic | leave => exact nomatch (show false = true from same)
      | _ =>
        have eq := quiet_same (by rfl) taken
        subst b
        exact ⟨rfl, rfl⟩
    exact Captured.moved wf wt adds.nodes keeps was (act_from laws wf formed same) still.1 still.2
  cases act with
  | declare x root y ver =>
    obtain ⟨_, _, _, roots, _, _, known, _⟩ := declare_state formed
    obtain ⟨_, _, _, entry, _, places, _⟩ := taken
    have parts := formed
    simp only [Act.formedIn, Bool.and_eq_true] at parts
    refine was.opened wf wt adds.nodes keeps entries entry places (fun e h => by rwa [known] at h)
      (placementFresh_parts parts.1.2).2.1 ?_
    intro r k d mem _
    rw [roots] at mem
    rcases List.mem_cons.1 mem with eq | old
    · exact .inl (Prod.mk.inj eq).1
    · exact .inr ⟨k, (List.mem_filter.1 old).1⟩
  | atomic root ver ty site =>
    obtain ⟨known, roots, _⟩ := atomic_from S root ver ty site
    obtain ⟨_, _, _, entry, _, places, _⟩ := taken
    have parts := formed
    simp only [Act.formedIn, Bool.and_eq_true] at parts
    refine was.opened wf wt adds.nodes keeps entries entry places
      (fun e h => by rw [known] at h; exact (List.mem_filter.1 h).1)
      (placementFresh_parts parts.1.1.1.2).2.1 ?_
    intro r k d mem formal
    rcases roots r ⟨k, mem⟩ with eq | old | ⟨_, none_⟩
    · exact .inl eq
    · exact .inr old
    · exact absurd none_ (lookup_ne_none _ (known_of_formal formal))
  | leave root =>
    obtain ⟨same, _, _⟩ := taken
    refine was.move wf wt adds.nodes keeps ?_ (fun r d _ => by rw [same] <;> rfl)
    intro r k d mem formal
    have old : (r, k) ∈ S.roots.filter (·.1 != root) := mem
    have known : (r, d) ∈ S.known.filter (·.1 != root) := known_of_formal formal
    exact ⟨⟨k, (List.mem_filter.1 old).1⟩, (List.mem_filter.1 known).1⟩
  | _ => exact absurd rfl same

theorem captured_call (laws : StateLaws σ) (wf : S.WellFormed = true) {info : CallInfo σ}
    (formed : info.formedIn S = true) (keeps : KeepsInputs S v w) (was : Captured S v a)
    (entry : b.entry = a.entry) (place : b.place = a.place) : Captured (callContinuation σ S info) w b := by
  have more := callContinuation_wf laws (wellFormed_iff.1 wf) formed
  exact was.moved wf more.2.wellFormed more.1.nodes keeps (call_from laws wf formed) entry place

end Kernel.DescribeProof.SavedPlaces
