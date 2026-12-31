module

public import Whitefoot.DescribeProof.ReferentVersions.OverlayCuts
public import Whitefoot.DescribeProof.ReferentVersions.OverlayAt
public import Whitefoot.DescribeProof.ReferentVersions.ListedPaths
public import Whitefoot.DescribeProof.ReferentVersions.WordsKept
public import Whitefoot.DescribeProof.ReferentVersions.Remaining
public import Whitefoot.DescribeProof.ClauseReads.RootsCounter
public import Whitefoot.DescribeProof.ReferencesSelect.JoinNames

/-! # Whole writes at the headers of a function (#2263) -/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof StateProof.Growing DescribeProof DescribeProof.FormalsApart FormsProof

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

/-- The cuts of every header from what the store holds at the parameters it lists. The
declared path above each listed part comes from the formation of the header. A listed
measure that the row names alone has kept its value since the loop was entered. -/
theorem headers_of_stored :
    EveryRun fun R src s id fn row known used history =>
      HeadersStored R src s id fn row known used history → HeadersUnderCuts R src s id fn row known used history := by
  intro covered formed _ _ _ _ R w permits src env start received H free m prior so s id g hg body row stored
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
  have know := runsKnown covered acceptedCodeFormed H.static
  have here' : (p, some st, acts ++ []) ∈ (R.symbolic src).transfers (R.derives src) := by
    rw [List.append_nil]
    rcases edge with eq | next
    · cases eq
      exact goes_listed (a := mid) (out := out) H.reads state (.headerEnter h into)
    · exact goes_listed (a := mid) (out := out) H.reads state (.headerNext e eacts h est into next enter)
  obtain ⟨rows, types, physical, versions⟩ := windows_after H covered free so row hg traced.traced within name state here'
    taken given cover
  -- The arrival that entered the loop, with the values this edge still has of it.
  have start : ∃ (b : ArrivalAt (R.setting src)) (initial : SValuation),
      AtFormals (est.applyAll eacts) v (ValueAt (R.setting src) body.row alive b.store) ∧ mid.entry = b.entry ∧
      RowStart (knownOf R src g) body id (est.applyAll eacts) b ∧ EntryTypes (R.cells src) b.entry body id ∧
      Physical R src g body id b ∧ AtFormals (est.applyAll eacts) initial (Auxiliary R src body id b.entry b) ∧
      CoversUnder (R.setting src) (est.applyAll eacts) b initial ∧ KeepsInputs (est.applyAll eacts) initial v ∧
      (e, some est, eacts ++ []) ∈ (R.symbolic src).transfers (R.derives src) := by
    rcases edge with eq | next
    · cases eq
      cases enter.symm.trans state
      exact ⟨mid, v, values v given cover, rfl, rows, types, physical, versions, cover, fun _ _ => rfl, here'⟩
    · obtain ⟨ms', a', prior', b, out', initial, passed, taken', given', _, first'⟩ := entered next
      obtain ⟨trace', sub, same'⟩ := over_passed know H.accepts traced _ passed
      have listed' : (e, some est, eacts ++ []) ∈ (R.symbolic src).transfers (R.derives src) := by
        rw [List.append_nil]
        exact goes_listed (a := b) (out := out') H.reads enter (q := q) (.headerEnter h into)
      obtain ⟨rows', types', physical', versions'⟩ := windows_after H covered free so row hg trace' (sub.trans within)
        (own.trans (same.symm.trans name)) enter listed' taken' given' first'.cover
      refine ⟨b, initial, first'.carried first, ?_, rows', types', physical', versions', first'.cover, first'.keeps, listed'⟩
      exact (unplaced_kept taken ⟨v, given⟩).2.1.trans (same'.symm.trans (unplaced_kept taken' ⟨initial, given'⟩).2.1.symm)
  obtain ⟨b, initial, start, entries, rows', types', physical', versions', cover', keeps, listed'⟩ := start
  refine HeaderCuts.of_declared H.laws first second atHeader.1.1.2 atHeader.2.2 side cover
    (values v given cover) start
    (stored L ms p a inputs within traced name st state acts mid out taken q e eacts h est into enter edge
      alive lasting values v given cover) (Alone := TypedWord R src body) ?_ ?_
  · intro r d formal written part ev ty store z c root type held
    exact row.parts_declared H free hg (own.trans (same.symm.trans name)) into enter formal root type held
      atHeader.2.2 written part
  intro r d formal _ _ ev ty base keys o x root type cap old actual left right c word
  have carried : ∀ y, (est.applyAll eacts).has y = true →
      contentIn (evalAll (R.setting src) v (est.applyAll eacts)) y =
        contentIn (evalAll (R.setting src) initial (est.applyAll eacts)) y :=
    fun _ has => content_carried first first (fun _ h => h) keeps has
  rw [carried _ (has_of_isVal (wf_known first (r, d) (known_of_formal formal)).2)] at cap
  unfold contentValue at old
  rw [carried _ (has_of_isVer (wf_rootVer first (r, ev) (StateProof.mem_of_lookup _ root)))] at old
  exact word.idle H entries rows' types' physical' versions' rows physical cover'
    (transfer_params H.accepts H.reads H.laws listed') formal root cap old actual left right

end Kernel.ReferentVersions
