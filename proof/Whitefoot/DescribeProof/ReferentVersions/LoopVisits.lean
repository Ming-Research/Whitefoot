module

public import Whitefoot.DescribeProof.ReferentVersions.RunCases
public import Whitefoot.DescribeProof.Headers.Back
public import Whitefoot.DescribeProof.ReferentVersions.LoopPassages

/-! # The entering passage behind each visit of a loop header (#2263) -/

@[expose] public section


namespace Kernel.ReferentVersions

open DescribeProof FormsProof

variable {R : Reader} {src : SourceProgram} {s : StrandId} {id : ActId}
  {known : List (String × FormalReads)} {used : String → Prop}
  {fn : String} {history ms : List (Machine SourcePt)} {L : List (Passage (R.setting src))}
  {p : SPt} {a : ArrivalAt (R.setting src)} {prior : SValuation → Prop}

/-- Validity transported across individual edges of this activation. -/
structure LoopBack (R : Reader) (src : SourceProgram) (s : StrandId) (id : ActId)
    (fn : String) (known : List (String × FormalReads)) (used : String → Prop)
    (history : List (Machine SourcePt)) : Prop where
  acts : ∀ ms p a prior, ms <:+ history → R.Traced src s id ms p a prior → p.fn = fn →
    ∀ st, R.stateAt src p = some st → ∀ pre b after,
      (p, some st, pre) ∈ (R.symbolic src).transfers (R.derives src) →
      ActsTaken (R.setting src) st pre a b prior after →
      (∃ v, after v) → Back known used a b
  returned : ∀ ms p a prior, ms <:+ history → R.Traced src s id ms p a prior → p.fn = fn →
    ∀ a1 args a2 q b after, SymReturn (R.symbolic src) (R.derives src) p a prior a1 args a2 q b after →
      R.CallEnded src s id ms p q a a1 args a2 → (∃ v, after v) → Back known used a b
  settled : ∀ ms p a prior, ms <:+ history → R.Traced src s id ms p a prior → p.fn = fn →
    ∀ b, Settles (R.symbolic src) (R.derives src) p prior a b → R.ValidFrom src id p a b →
      Back known used a b

/-- Fix the final passage list and destination before following visits.
The valuation stored at the last visit still carries the original entry. -/
def EnteredAt (R : Reader) (src : SourceProgram) (known : List (String × FormalReads))
    (used : String → Prop) (M : List (Passage (R.setting src))) (dest : ArrivalAt (R.setting src))
    (q : SPt) (_ : ArrivalAt (R.setting src)) (_ : SValuation → Prop) (u : SValuation) : Prop :=
  ∀ e acts h est, SymCode.into (R.symbolic src) q = .header e acts h → R.stateAt src e = some est →
    PassedEntry known used M e est acts dest u

theorem LoopBack.visits (rules : LoopBack R src s id fn known used history)
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (M : List (Passage (R.setting src))) (dest : ArrivalAt (R.setting src))
    (over : TracedOver R src s id L ms p a prior) :
    L ⊆ M → ms <:+ history → p.fn = fn → Back known used a dest → ∀ v, prior v →
    EnteredAt R src known used M dest p a prior v ∧
    Headers.Visits R src s id (EnteredAt R src known used M dest) ms p a prior v := by
  induction over with
  | entry ms p sig a into arrival at_ begins =>
    intro _ _ _ _ v _
    refine ⟨?_, Headers.visits_entry reads into⟩
    intro e acts h est eq
    rw [into] at eq
    cases eq
  | along L ms p q a b before after earlier step run ih =>
    intro sub within name back w hw
    have prev := (ReferencesSelect.step_fn reads step).trans name
    obtain ⟨pre, st, mid, out, found, taken, goes⟩ := arriving_of_step step
    have valid : Back known used a b := by
      have prior := rules.acts _ _ _ _ within earlier.traced prev _ found _ _ _
        (goes_listed reads found goes) taken (arriving_given goes ⟨w, hw⟩)
      cases goes <;> exact prior
    obtain ⟨v, hv, keep, _⟩ := Headers.edge_back accepts reads laws step run hw
    have old : L ⊆ M := fun _ mem => sub (List.mem_cons_of_mem _ mem)
    obtain ⟨seen, visits⟩ := ih old within prev (valid.trans back) v hv
    refine ⟨?_, Headers.visits_edge accepts reads laws earlier.traced visits
      (fun _ _ _ _ => seen) step run keep⟩
    intro e acts h est into state
    cases goes with
    | step eq | join _ _ _ _ eq _ | invariant _ _ eq => rw [into] at eq; cases eq
    | headerEnter info eq =>
      rw [into] at eq
      cases eq
      obtain rfl := Option.some.inj (found.symm.trans state)
      obtain ⟨u, hu, cover, kept, _⟩ := hw
      exact (PassedEntry.enter (known := known) (used := used) earlier.newest taken hu cover).extend old kept back
    | headerNext e' acts' info est' eq next entering =>
      rw [into] at eq
      cases eq
      obtain ⟨_, _, _, _, _, entered, kept⟩ :=
        Headers.visits_next accepts reads laws visits into next state keep
      exact (entered _ _ _ _ into state).extend (fun _ mem => mem) kept (fun _ _ _ _ live => live)
  | returned L ms p q a b before after a1 args a2 earlier ret ended ih =>
    intro sub within name back w hw
    have prev := (ReferencesSelect.return_fn reads ret).trans name
    have valid := rules.returned _ _ _ _ within earlier.traced prev _ _ _ _ _ _ ret ended ⟨w, hw⟩
    obtain ⟨v, hv, keep, _⟩ := Headers.return_back accepts reads laws ret hw
    obtain ⟨seen, visits⟩ := ih (fun _ mem => sub (List.mem_cons_of_mem _ mem)) within prev (valid.trans back) v hv
    refine ⟨?_, Headers.visits_return accepts reads laws earlier.traced visits
      (fun _ _ _ _ => seen) ret ended keep⟩
    intro e acts h est eq
    obtain ⟨_, _, _, into⟩ := RootsLive.return_into ret
    rw [into] at eq
    cases eq
  | later L m ms p a inputs earlier ih =>
    intro sub within name back v hv
    obtain ⟨seen, visits⟩ := ih (fun _ mem => sub (List.mem_cons_of_mem _ mem))
      ((List.suffix_cons _ _).trans within) name back v hv
    exact ⟨seen, Headers.visits_later visits m⟩
  | settles L m prior f a inputs earlier ready same settled valid took ih =>
    intro sub within name back v hv
    have prev := rules.settled _ _ _ _ within earlier.traced name _ settled valid
    obtain ⟨seen, visits⟩ := ih (fun _ mem => sub (List.mem_cons_of_mem _ mem)) within name (prev.trans back) v hv
    exact ⟨seen, Headers.visits_settles visits ready same settled valid took⟩

/-- The final back edge need only have taken its own acts. There is no
assumption that a later header valuation or machine exists. -/
theorem LoopBack.passed (rules : LoopBack R src s id fn known used history)
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src)) :
    LoopEntryPassed R src s id fn known used history := by
  intro L ms p a prior within over name st state acts mid out taken q e eacts h est into enter next u hu _
  have listed := goes_listed (a := mid) (out := out) reads state (.headerNext e eacts h est into next enter)
  have valid := rules.acts _ _ _ _ within over.traced name _ state _ _ _ listed taken ⟨u, hu⟩
  have wf := DescribeProof.Formed.accepted_wellFormed R src accepts reads laws _ _ state
  obtain ⟨v, hv, keep, _⟩ := Headers.batch_back laws taken wf
    (transfers_formed R src accepts reads _ _ _ listed) u hu
  obtain ⟨_, visits⟩ := rules.visits accepts reads laws L mid over (fun _ mem => mem) within name valid v hv
  obtain ⟨_, _, _, _, _, seen, kept⟩ := Headers.visits_next accepts reads laws visits into next enter
    (Headers.keeps_step state wf keep)
  exact (seen _ _ _ _ into enter).extend (fun _ mem => mem) kept (fun _ _ _ _ live => live)

end Kernel.ReferentVersions
