module

public import Whitefoot.DescribeProof.RootTypes.Proved
public import Whitefoot.DescribeProof.CalleeEnds.Delivery

/-!
# Following an exit value through transfers (part L8, #2189)

The point that finishes a row takes a single input or joins several.
The valuation selects a particular live input. On an edge with a call
the result has already been delivered by the time its continuation runs.
-/

@[expose] public section


namespace Kernel.DescribeProof.CalleeEnds

open StateProof StateProof.Extend FormsProof

variable {σ : StateSetting} {c : SrcCode σ} {derives : State σ → Obligation → Bool}
  {p q : SPt} {st T : State σ} {a b : ArrivalAt σ} {prior out after : SValuation → Prop}
  {ex : SymExit} {ty : σ.Ty} {acts : List (Act σ)}

def Receives (good : SPt → List (Act σ) → Prop) : Into σ SPt → Prop
  | .step x xs => good x xs
  | .join _ _ inputs => ∀ input ∈ inputs, good input.1 input.2
  | _ => False

theorem ExitValue.supplies (laws : StateLaws σ) (wf : WF st) (value : ExitValue st prior ex ty) :
    Supplies st prior ex ty acts := by
  intro rest a b out formed taken
  exact value.kept laws wf formed taken

/-- The chosen input determines the canonical node and its contents.
Only the join case needs the cover at the destination. -/
theorem arriving_value (laws : StateLaws σ) (formed : CodeFormed σ c derives)
    (wf : ∀ p st, stateAt c derives p = some st → WF st)
    {good : SPt → List (Act σ) → Prop} (receives : Receives good (SymCode.into c q))
    {a' : ArrivalAt σ} (at_ : stateAt c derives p = some st)
    (taken : ActsTaken σ st acts a a' prior out) (goes : Arriving c derives p acts st a' out q b after)
    (state : stateAt c derives q = some T) (cover : ∃ v, CoversUnder σ T b v)
    (supply : good p acts → Supplies st prior ex ty acts) :
    ExitValue T after ex ty := by
  obtain ⟨rule, made, eq⟩ := Option.map_eq_some_iff.1 (state_made formed.1 state)
  obtain ⟨_, nexts, formedIn⟩ := formed_into formed state
  subst eq
  cases goes with
  | step into =>
    rw [into] at made formedIn receives
    simp only [transferRule, at_, Option.map_some, Option.some.injEq] at made
    simp only [Into.formedIn, at_, Option.map_some, Option.getD_some] at formedIn
    subst made
    exact ExitValue.measures laws (RootTypes.applyAll_wf laws (wf _ _ at_) formedIn).wellFormed
      ((supply receives).taken formedIn taken)
  | join j fork inputs i into input =>
    rw [into] at made formedIn receives
    simp only [transferRule] at made
    simp only [Into.formedIn, Bool.and_eq_true] at formedIn
    obtain ⟨each, joined⟩ := formedIn
    split at made
    case h_2 => cases made
    case h_1 fs sts hf hs =>
      rw [hf, hs] at joined
      replace joined : (joinFormed j fs sts && sts.all (·.knownRooted) &&
        sts.all (·.sameRoots (join σ j fs sts))) = true := joined
      replace joined : joinFormed j fs sts = true := by
        simp only [Bool.and_eq_true] at joined
        exact joined.1.1
      rw [Option.some.injEq] at made
      subst made
      -- Every input's state is well formed.
      have formedEach : ∀ y ∈ inputs, ∀ s, stateAt c derives y.1 = some s → s.actsFormed y.2 = true := by
        intro y hy s hs'
        have one := List.all_eq_true.1 each y hy
        change ((stateAt c derives y.1).map (·.actsFormed y.2)).getD true = true at one
        rw [hs'] at one
        exact one
      have wfs : ∀ s ∈ sts, s.WellFormed = true := by
        intro s hs'
        obtain ⟨y, hy, eq⟩ := mapM_from inputs sts hs s hs'
        obtain ⟨s0, h0, rfl⟩ := Option.map_eq_some_iff.1 eq
        exact (Grows.acts laws (wf _ _ h0).wellFormed (formedEach y hy s0 h0)).two
      obtain ⟨t, eq, place⟩ := FormsProof.mapM_get inputs sts hs i _ input
      replace eq : (stateAt c derives p).map (·.applyAll acts) = some t := eq
      rw [at_, Option.map_some, Option.some.injEq] at eq
      subst eq
      have mem := List.mem_of_getElem? input
      have ok : st.actsFormed acts = true := formedEach _ mem st at_
      have selected : good p acts := receives _ mem
      obtain ⟨u, covers⟩ := cover
      exact ExitValue.joined (a := a') laws ((supply selected).taken ok taken) joined wfs place covers (by simp)
  | headerEnter _ into => rw [into] at receives; exact False.elim receives
  | headerNext _ _ _ _ into _ _ => rw [into] at receives; exact False.elim receives
  | invariant _ _ into => rw [into] at receives; exact False.elim receives

/-- The result of an earlier call either is the value returned here, or
the failure arm builds the value from the outcome of that call. -/
theorem returned_value (laws : StateLaws σ) (formed : CodeFormed σ c derives)
    (wf : ∀ p st, stateAt c derives p = some st → WF st)
    {a1 a2 : ArrivalAt σ} {args : SValuation → Prop}
    (back : SymReturn c derives p a prior a1 args a2 q b after)
    (state : stateAt c derives q = some T)
    {x : SPt} {before post : List (Act σ)} {info : CallInfo σ}
    (rule : SymCode.into c q = .continuation x before info post)
    (delivered : Forwards ex ty info ∨ Failure ex ty post) :
    ExitValue T after ex ty := by
  obtain ⟨transfer, made, eq⟩ := Option.map_eq_some_iff.1 (state_made formed.1 state)
  obtain ⟨_, nexts, formedIn⟩ := formed_into formed state
  subst eq
  cases back with
  | mk _ _ pre rest called st _ _ _ _ _ _ _ params result _ into at_ _ _ given _ _ taken =>
    cases rule.symm.trans into
    rw [into] at made formedIn
    simp only [transferRule, at_, Option.map_some, Option.some.injEq] at made
    simp only [Into.formedIn, at_, Option.map_some, Option.getD_some, Bool.and_eq_true] at formedIn
    subst made
    obtain ⟨⟨preOk, callOk⟩, postOk⟩ := formedIn
    have ready := RootTypes.applyAll_wf laws (wf _ _ at_) preOk
    have calledWF := (callContinuation_wf laws ready callOk).2
    apply ExitValue.measures laws (RootTypes.applyAll_wf laws calledWF postOk).wellFormed
    rcases delivered with forward | failed
    · exact forward.taken laws ready callOk given postOk taken
    · exact (failed.supplies laws calledWF).taken postOk taken

open RootTypes

/-- Keep the part-move evidence from the proof of root typing, as well
as the types themselves. The operands of a second row use both. -/
theorem edge_state {R : Reader} {src : SourceProgram} (accepts : R.Accepts src)
    (reads : R.Reads src) (laws : StateLaws (R.setting src)) {f : SourceFn} (hf : f ∈ (R.source src).fns)
    {e : SymEdge (R.setting src)}
    (mem : e ∈ (Formed.fnPoints f).flatMap (symEdgesOf (R.params src) (R.stateParams src) (R.source src) f))
    {s : State (R.setting src)} (state : stateAt (R.symbolic src) (R.derives src) (SPt.of e.src) = some s) :
    RootTypes.At (Want (R.params src) (R.stateParams src) (R.source src) f)
      (RootTypes.Reached (R.params src) (R.stateParams src) (R.source src) f) e.src.pos e.src.phase s := by
  obtain ⟨_, fn, caller, _⟩ := Formed.edge_at _ _ _ _ mem
  obtain ⟨settled, sig, entry, counts, P, _⟩ := part_placed R src accepts reads laws hf
  obtain ⟨rootTy, pageTy, map⟩ := RootTypes.map_read reads hf
  have ok := walk_ok (S := stateAt (R.symbolic src) (R.derives src)) (jump := fun _ _ => False) reads laws hf
    map entry (RootTypes.entry_formed P entry) counts
  rw [SPt.of_plain caller] at state
  exact RootTypes.arrived_at ((base_all laws (P.states laws entry) entry ok _ s state fn).1 (.inl Formed.tagClass_empty) s state)

end Kernel.DescribeProof.CalleeEnds
