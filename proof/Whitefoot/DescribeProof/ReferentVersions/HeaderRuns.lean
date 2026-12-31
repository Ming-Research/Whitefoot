module

public import Whitefoot.DescribeProof.ReferentVersions.OverlayCuts
public import Whitefoot.DescribeProof.ReferentVersions.OverlayAt
public import Whitefoot.DescribeProof.ReferentVersions.ListedPaths
public import Whitefoot.DescribeProof.ReferentVersions.Remaining
public import Whitefoot.DescribeProof.ClauseReads.RootsCounter
public import Whitefoot.DescribeProof.ReferencesSelect.JoinNames

/-! # Whole writes at the headers of a function (#2263) -/

@[expose] public section


namespace Kernel.ReferentVersions

open DescribeProof FormsProof

/-- Check the declarations only for overlaid formals of this function.
An untouched parameter may have arbitrary row entries. -/
def BareHeaders (R : Reader) (src : SourceProgram) (fn : String) (row : List RowEntry) : Prop :=
  ∀ (q : SPt) e eacts h est, q.fn = fn →
    SymCode.into (R.symbolic src) q = .header e eacts h → R.stateAt src e = some est →
    ∀ r d, (est.applyAll eacts).formal? r = some d → r ∈ h.overlayRoots →
      (∃ b ∈ row, b.cat = .writes ∧ b.path.param = d.parameter) ∧
      (∀ b ∈ row, b.cat = .writes → b.path.param = d.parameter → b.path.steps = [])

/-- Use the exact list of next states in the transfer, including the
selected input on a back edge. No run reaching the destination is needed. -/
theorem headers_of_bare :
    EveryRun fun R src s id fn row known used history =>
      BareHeaders R src fn row → HeadersUnderCuts R src s id fn row known used history := by
  intro _ formed _ _ _ _ R w permits src env start received H _ m prior _ s id g _ body _ rows
    _ ms p a inputs _ _ name st state acts mid out _ q e eacts h est into enter edge
    alive _ values v given cover _
  have listed := RootsLive.into_listed H.reads into (by intro eq; cases eq)
  have here := (formed R src H.accepts H.reads).2 q (RootsLive.listed_order H.accepts H.reads listed)
  simp only [SymCode.formedAt, Bool.and_eq_true] at here
  have atHeader : Into.formedIn (R.derives src) (stateAt (R.symbolic src) (R.derives src))
      (nextStates (R.symbolic src) (R.derives src) q) (SymCode.into (R.symbolic src) q) = true := here.2
  rw [into] at atHeader
  have entry : stateAt (R.symbolic src) (R.derives src) e = some est := enter
  simp only [Into.formedIn, entry, Option.map_some, Option.getD_some, Bool.and_eq_true] at atHeader
  have wf := DescribeProof.Formed.accepted_wellFormed R src H.accepts H.reads H.laws
  have first := (Grows.acts H.laws (wf e est enter) atHeader.1.1.1).two
  have same : p.fn = q.fn := by
    rcases edge with eq | next
    · cases eq
      exact ReferencesSelect.incoming_fn H.reads (by rw [into]; exact List.mem_cons_self)
    exact ReferencesSelect.next_fn H.reads next
  refine HeaderCuts.of_bare H.laws first ?_ atHeader.1.1.2 atHeader.2.2 ?_
    cover (values v given cover) (rows q e eacts h est (same.symm.trans name) into enter)
  · rcases edge with eq | next
    · cases eq
      cases enter.symm.trans state
      exact first
    have one := List.all_eq_true.mp here.1.1 (p, acts) next
    change (R.stateAt src p).all (·.actsFormed acts) = true at one
    rw [state] at one
    exact (Grows.acts H.laws (wf p st state) one).two
  · rcases edge with eq | next
    · cases eq
      cases enter.symm.trans state
      exact .inl rfl
    refine .inr (List.mem_filterMap.mpr ⟨(p, acts), next, ?_⟩)
    change (R.stateAt src p).map (·.applyAll acts) = _
    rw [state]
    rfl

/-- For the parameters a header of the function overlays: no header lists the word
of a measure of a range, and each write entry of an ordinary referent that ends at
a measure has another entry above it. -/
def SharedMeasures (R : Reader) (src : SourceProgram) (fn : String) (row : List RowEntry) : Prop :=
  ∀ (q : SPt) e eacts h est, q.fn = fn →
    SymCode.into (R.symbolic src) q = .header e eacts h → R.stateAt src e = some est →
    ∀ r d, (est.applyAll eacts).formal? r = some d → r ∈ h.overlayRoots →
      (d.mode.isSome = true → ∀ change ∈ h.placesOf r, change.word = none) ∧
      (d.mode.isSome = false → MeasuresShared row d)

/-- The first part of `HeaderCuts`, at each edge into a loop header. -/
def HeadersStored (R : Reader) (src : SourceProgram) (s : StrandId) (id : ActId) (fn : String)
    (row : List RowEntry) (known : List (String × FormalReads)) (used : String → Prop)
    (history : List (Machine SourcePt)) : Prop :=
  ∀ L ms p a prior, ms <:+ history → TracedOver R src s id L ms p a prior → p.fn = fn →
    ∀ st, R.stateAt src p = some st → ∀ acts mid out, ActsTaken (R.setting src) st acts a mid prior out →
    ∀ q e eacts h est, SymCode.into (R.symbolic src) q = .header e eacts h →
    R.stateAt src e = some est → ((e, eacts) = (p, acts) ∨ (p, acts) ∈ SymCode.nextInputs (R.symbolic src) q) →
    ∀ alive, Lasting known used alive mid → ValuesUnder row alive (st.applyAll acts) mid out →
    ∀ u, out u → CoversUnder (R.setting src) (st.applyAll acts) mid u →
      ∀ r d, (est.applyAll eacts).formal? r = some d → r ∈ h.overlayRoots → ∀ ty c,
        (st.applyAll acts).tyOf (entryVerName r) = some ty →
        contentIn (evalAll (R.setting src) u (st.applyAll acts)) d.capture = some c →
        Tracked row alive r d → ReferentThere (R.setting src) mid.store ty c

/-- The cuts of every header where no write entry ends at a measure alone. The declared
path above each listed part comes from the formation of the header. -/
theorem headers_of_shared :
    EveryRun fun R src s id fn row known used history =>
      SharedMeasures R src fn row → HeadersStored R src s id fn row known used history →
        HeadersUnderCuts R src s id fn row known used history := by
  intro _ formed _ _ _ _ R w permits src env start received H _ m prior _ s id g hg body row shared stored
    L ms p a inputs within traced name st state acts mid out taken q e eacts h est into enter edge
    alive lasting values v given cover entered
  have listed := RootsLive.into_listed H.reads into (by intro eq; cases eq)
  have here := (formed R src H.accepts H.reads).2 q (RootsLive.listed_order H.accepts H.reads listed)
  simp only [SymCode.formedAt, Bool.and_eq_true] at here
  have atHeader : Into.formedIn (R.derives src) (stateAt (R.symbolic src) (R.derives src))
      (nextStates (R.symbolic src) (R.derives src) q) (SymCode.into (R.symbolic src) q) = true := here.2
  rw [into] at atHeader
  have entry : stateAt (R.symbolic src) (R.derives src) e = some est := enter
  simp only [Into.formedIn, entry, Option.map_some, Option.getD_some, Bool.and_eq_true] at atHeader
  have wf := DescribeProof.Formed.accepted_wellFormed R src H.accepts H.reads H.laws
  have first := (Grows.acts H.laws (wf e est enter) atHeader.1.1.1).two
  have own : e.fn = q.fn := ReferencesSelect.incoming_fn H.reads (by rw [into]; exact List.mem_cons_self)
  have same : p.fn = q.fn := by
    rcases edge with eq | next
    · cases eq
      exact own
    exact ReferencesSelect.next_fn H.reads next
  have second : (st.applyAll acts).WellFormed = true := by
    rcases edge with eq | next
    · cases eq
      cases enter.symm.trans state
      exact first
    have one := List.all_eq_true.mp here.1.1 (p, acts) next
    change (R.stateAt src p).all (·.actsFormed acts) = true at one
    rw [state] at one
    exact (Grows.acts H.laws (wf p st state) one).two
  have side : st.applyAll acts = est.applyAll eacts ∨
      st.applyAll acts ∈ nextStates (R.symbolic src) (R.derives src) q := by
    rcases edge with eq | next
    · cases eq
      cases enter.symm.trans state
      exact .inl rfl
    refine .inr (List.mem_filterMap.mpr ⟨(p, acts), next, ?_⟩)
    change (R.stateAt src p).map (·.applyAll acts) = _
    rw [state]
    rfl
  have start : ∃ before, AtFormals (est.applyAll eacts) v (ValueAt (R.setting src) body.row alive before) := by
    rcases edge with eq | next
    · cases eq
      cases enter.symm.trans state
      exact ⟨mid.store, values v given cover⟩
    · obtain ⟨_, _, _, b, _, _, _, _, _, _, first'⟩ := entered next
      exact ⟨b.store, first'.carried first⟩
  obtain ⟨before, start⟩ := start
  refine HeaderCuts.of_declared H.laws first second atHeader.1.1.2 atHeader.2.2 side cover
    (values v given cover) start
    (stored L ms p a inputs within traced name st state acts mid out taken q e eacts h est into enter edge
      alive lasting values v given cover) ?_
  intro r d formal written part ev ty store z c root type held
  have both := shared q e eacts h est (same.symm.trans name) into enter r d formal written
  exact row.parts_declared H.static hg (own.trans (same.symm.trans name)) into enter formal root type held
    atHeader.2.2 written part both.1 both.2

end Kernel.ReferentVersions
