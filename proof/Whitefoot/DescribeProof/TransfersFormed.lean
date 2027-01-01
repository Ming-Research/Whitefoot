module

public import Whitefoot.DescribeProof.SiteOnward
public import Whitefoot.DescribeProof.StartedCalls
public import Whitefoot.HeaderIdentities

/-! # Formation along symbolic runs and on all incoming edges -/

@[expose] public section


namespace Kernel.DescribeProof

open FormsProof

/-- A predecessor with a state puts the target in the order, even if this
input is never taken. A successful transfer also rules out the vacuous
branch of the join check when an input or the fork is missing. -/
private theorem incomingFormed {σ : StateSetting} {c : SrcCode σ} {d : State σ → Obligation → Bool}
    (formed : CodeFormed σ c d)
    (states : ∀ q ∈ SymCode.order c, ∃ t, stateAt c d q = some t ∧ t.WellFormed = true)
    {p q : SPt} {s : State σ} (at_ : stateAt c d p = some s) {edge : Into σ SPt}
    (into : SymCode.into c q = edge) (mem : p ∈ edge.incoming) :
    ∃ nexts t, Into.formedIn d (stateAt c d) nexts edge = true ∧
      transferRule σ d (stateAt c d) edge = some t := by
  have listed := (Formed.states_fed c d p s at_).1
  obtain ⟨_, h, _⟩ := states q (formed.1.2.2 q (.inr ⟨p, by rw [into]; exact mem, listed⟩))
  obtain ⟨nexts, ok⟩ := (formed_into formed h).2
  obtain ⟨t, made, _⟩ := Option.map_eq_some_iff.1 (state_made formed.1 h)
  rw [into] at ok made
  exact ⟨nexts, t, ok, made⟩

theorem acceptedTransfersFormed (R : Reader) (src : SourceProgram) (accepts : R.Accepts src)
    (reads : R.Reads src) (laws : StateLaws (R.setting src)) :
    TransfersFormed (R.setting src) (R.symbolic src) (R.derives src) := by
  have states := Formed.accepted_states R src accepts reads laws
  have formed := acceptedCodeFormed R src accepts reads
  constructor
  · intro _ p a ins run
    obtain ⟨s, hs⟩ := SiteSteps.run_stated accepts reads run
    exact states p (Formed.states_fed _ _ p s hs).1
  · intro q p acts st into at_
    obtain ⟨_, _, ok, _⟩ := incomingFormed formed states at_ into List.mem_cons_self
    simpa only [Into.formedIn, at_, Option.map_some, Option.getD_some] using ok
  · intro q j fork inputs p acts st into mem at_
    obtain ⟨_, _, ok, made⟩ := incomingFormed formed states at_ into (List.mem_map.2 ⟨_, mem, rfl⟩)
    simp only [Into.formedIn, Bool.and_eq_true] at ok
    obtain ⟨each, joined⟩ := ok
    constructor
    · have one := List.all_eq_true.1 each (p, acts) mem
      simpa only [at_, Option.map_some, Option.getD_some] using one
    simp only [transferRule] at made
    split at made
    case h_2 => cases made
    case h_1 fs sts hf hs =>
      rw [hf, hs] at joined
      replace joined : (joinFormed j fs sts && sts.all (·.knownRooted) &&
        sts.all (·.sameRoots (Kernel.join _ j fs sts))) = true := joined
      obtain ⟨i, input⟩ := List.getElem?_of_mem mem
      obtain ⟨t, eq, place⟩ := mapM_get inputs sts hs i _ input
      change (stateAt _ _ p).map (·.applyAll acts) = some t at eq
      rw [at_, Option.map_some, Option.some.injEq] at eq
      subst eq
      have check := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp joined).1).1
      simp only [joinFormed, Bool.and_eq_true, List.all_eq_true] at check
      obtain ⟨⟨⟨⟨⟨_, names⟩, _⟩, _⟩, _⟩, _⟩ := check
      simpa using (names _ (List.mem_of_getElem? place)).1
  · intro q p acts h st into at_
    obtain ⟨_, _, ok, _⟩ := incomingFormed formed states at_ into List.mem_cons_self
    simp only [Into.formedIn, at_, Option.map_some, Option.getD_some, Bool.and_eq_true] at ok
    exact ok.1.1.1
  · intro q p before after info st into at_
    obtain ⟨_, _, ok, _⟩ := incomingFormed formed states at_ into List.mem_cons_self
    simp only [Into.formedIn, at_, Option.map_some, Option.getD_some, Bool.and_eq_true] at ok
    exact ⟨ok.1.1, ok.1.2, ok.2⟩
  · intro q p acts inv site st into at_
    obtain ⟨_, _, ok, _⟩ := incomingFormed formed states at_ into List.mem_cons_self
    simp only [Into.formedIn, at_, Option.map_some, Option.getD_some, Bool.and_eq_true] at ok
    exact ok.1.1

end Kernel.DescribeProof
