module

public import Whitefoot.DescribeProof.ReferentVersions.HeaderValues
public import Whitefoot.DescribeProof.ReferentVersions.Outer
public import Whitefoot.DescribeProof.ReferentVersions.HeaderStart
public import Whitefoot.DescribeProof.HeaderParts
public import Whitefoot.DescribeProof.ReferentVersions.Steps

/-!
# Parameter versions on the two incoming loop edges (#2199)

On entry the overlay mixes two operands already equal at each row
cut. On a back edge use the checked list of changes to compare the
selected input with the entering operand before restricting the overlay.
-/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof StateProof.Growing StateProof.Iterations StateProof.HeaderPlaces FormsProof

variable {σ : StateSetting} {row : List RowEntry} {alive : String → Prop} {a : ArrivalAt σ} {v w : SValuation}
  {entering input : State σ} {h : HeaderInfo} {nexts : List (State σ)} {prior : ArrivalAt σ} {initial : SValuation}

/-- The physical facts still needed for one selected input. What the store
holds at a place a header lists is asked only of the parameters followed: where
one ended there can be nothing, or a value of another type. A list of parts of a
referent comes of the parameter's own writes, which its row names. On a back
edge the rebuilt version and the store agree at each declared cut, or the cut
is reached in both. A cut may have no part, or lead by another variant's
positions, so nothing is asked of its presence. -/
structure HeaderCuts (row : List RowEntry) (alive : String → Prop) (entering input : State σ) (h : HeaderInfo)
    (nexts : List (State σ)) (a : ArrivalAt σ) (v : SValuation) : Prop where
  stored : ∀ r d, entering.formal? r = some d → r ∈ h.overlayRoots → ∀ ty c,
      input.tyOf (entryVerName r) = some ty → contentIn (evalAll σ v input) d.capture = some c →
      Tracked row alive r d → ReferentThere σ a.store ty c
  partly : ∀ r d, entering.formal? r = some d → r ∈ h.overlayRoots →
      (h.placesOf r).any ChangedPlace.whole = false → ∃ e ∈ row, e.cat = .writes ∧ e.path.param = d.parameter
  cuts : ∀ r d, entering.formal? r = some d → r ∈ h.overlayRoots →
      (h.placesOf r).any ChangedPlace.whole = false → ∀ ev ty c o x,
      entering.rootVer r = some ev → entering.tyOf ev = some ty →
      contentIn (evalAll σ v entering) d.capture = some c →
      contentValue (evalAll σ v entering) ev = some o → captureContents a.store c = some x →
      let m := headerOverlay σ d.mode.isSome o x ty (h.placesOf r)
      (d.mode.isSome = true ∧ ∃ e ∈ row, e.cat = .writes ∧ e.path.param = d.parameter ∧ e.path.steps = []) ∨
      (∀ p, HeaderChange (namedAt σ (h.placesOf r) d.mode.isSome ty)
        (roomsAt σ (h.placesOf r) d.mode.isSome ty) o m p →
        ∃ q, TypedCut σ row d ty c o a.store q ∧ q <+: p) ∧
      (input ∈ nexts → ∀ e ∈ row, e.cat = .writes → e.path.param = d.parameter →
        ∀ cut z, CutPath e c cut z →
          m.at? cut = x.at? cut ∨ (StateProof.Reaches m cut ∧ StateProof.Reaches x cut))

theorem AtFormals.headerEdges (derives : State σ → Obligation → Bool)
    (laws : StateLaws σ) (wf : entering.WellFormed = true)
    (all : ∀ st ∈ nexts, st.WellFormed = true) (formed : h.formedIn entering nexts = true)
    (edge : input = entering ∨ input ∈ nexts) (kept : h.keptByNexts entering nexts = true)
    (keeps : KeepsInputs entering v w) (own : ∀ x ∈ h.rootValues entering a, w.own x.1 = x.2)
    (cover : CoversUnder σ input a v)
    (entry : HeaderStart row alive entering v prior initial)
    (incoming : AtFormals input v (ValueAt σ row alive a.store))
    (facts : HeaderCuts row alive entering input h nexts a v) :
    AtFormals (header σ derives entering h).readMeasures w (ValueAt σ row alive a.store) := by
  have start := entry.carried wf
  have parts := headerParts_of laws formed
  have shares : SharesRoots entering input := by
    rcases edge with eq | next
    · subst input
      exact ⟨wf, rfl, fun rv mem => ⟨rv.2, mem, rfl⟩, fun _ _ _ _ => rfl⟩
    exact ⟨all _ next, parts.known _ next, parts.roots _ next,
      fun e he x hx => (parts.params e he x hx).2.2 _ next⟩
  have values : ∀ n ∈ entering.nodes, n ∈ input.nodes := by
    rcases edge with eq | next
    · rw [eq]
      exact fun _ h => h
    exact backedge_nodes laws kept next
  have rooted := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp kept).1).1
  refine AtFormals.atHeader laws derives wf formed shares rooted values kept edge start cover incoming
    keeps own facts.stored (fun r d formal written part => .inr (facts.partly r d formal written part)) ?_
  intro r d formal written partial_ ev ty c prev first type last entryTy cap now there range x actual
  obtain ⟨old, t, saved, oldRoot, oldType, oldCap, before⟩ := start r d formal
  have same := Option.some.inj (oldRoot.symm.trans first)
  subst old
  have hasCap := has_of_isVal (wf_known wf (r, d) (known_of_formal formal)).2
  have savedEq := Option.some.inj (oldCap.symm.trans ((content_cases v wf shares.wf values (.inl hasCap)).symm.trans cap))
  subst saved
  have hasTy := has_of_isVer (wf_known wf (r, d) (known_of_formal formal)).1
  have inputTy := (tyOf_cases wf shares.wf values (.inl hasTy)).trans oldType
  have typeEq := Option.some.inj (inputTy.symm.trans entryTy)
  subst t
  have tracked : Tracked row alive r d := .inr (facts.partly r d formal written partial_)
  obtain ⟨o, oldVal⟩ := Option.isSome_iff_exists.mp (before.present tracked)
  rw [oldVal] at before
  refine ⟨o, oldVal, ?_⟩
  have evidence := facts.cuts r d formal written partial_ ev ty c o x first type oldCap oldVal actual
  have laid := overlay_differs d.mode.isSome o x ty (h.placesOf r)
  have mix := headerOverlay_mix (σ := σ) d.mode.isSome o x ty (h.placesOf r)
  let m := headerOverlay σ d.mode.isSome o x ty (h.placesOf r)
  suffices agree : ∀ e ∈ row, e.cat = .writes → e.path.param = d.parameter →
      AgreesAt a.store e c (some m) by
    rcases evidence with run | ⟨paths, _⟩
    · exact (entry.projected laws wf formal first oldCap oldVal run.1 run.2).assembled before actual there mix agree
    obtain ⟨_, plan⟩ := CallCuts.of_paths range paths
    exact before.assembled laws actual there (named_closed _ _ _) laid mix plan agree
  rcases edge with eq | next
  · subst input
    have eqVer := Option.some.inj (last.symm.trans first)
    subst prev
    rw [oldVal] at now
    intro e mem cat param cut z path
    have left : o.at? cut = ownedAt a.store z := now.agrees e mem cat param cut z path
    have right := agrees_entry a.store e c cut z path
    rw [actual] at right
    change x.at? cut = ownedAt a.store z at right
    exact (mix.at_same (left.trans right.symm)).trans left
  have part := (partial_list formed formal written (by
    intro b hb eq
    exact Bool.eq_false_iff.mpr (List.any_eq_false.mp partial_ b.2
      (List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨hb, beq_iff_eq.mpr eq⟩, rfl⟩)))).1
  obtain ⟨y, finish⟩ := Option.isSome_iff_exists.mp (now.present tracked)
  rw [finish] at now
  have change := backedge_differs laws wf shares.wf formed kept next cover part first last type oldVal finish
  rw [projection_mode formal] at change
  have listed := (backedge_listed kept next part first last).1
  obtain ⟨takes, room⟩ := overlay_takes laws listed d.mode.isSome o x ty
  intro e mem cat param cut z path
  have right := agrees_entry a.store e c cut z path
  rw [actual] at right
  change x.at? cut = ownedAt a.store z at right
  have reach : m.at? cut = x.at? cut ∨
      (StateProof.Reaches m cut ∧ StateProof.Reaches x cut) := by
    rcases evidence with run | ⟨_, reach⟩
    · exact .inr ((entry.projected laws wf formal first oldCap oldVal run.1 run.2).reaches actual mix path)
    exact reach next e mem cat param cut z path
  rcases reach with same | reach
  · exact same.trans right
  exact (now.agrees e mem cat param).header_cut path right (named_closed _ _ _) change laid takes room mix
    reach.1 reach.2

/-- The transfer quantifies over the valuation chosen by FromHeader.
Only a back edge needs a separate entering version. -/
theorem values_header (derives : State σ → Obligation → Bool)
    (laws : StateLaws σ) (wf : entering.WellFormed = true)
    (all : ∀ st ∈ nexts, st.WellFormed = true) (formed : h.formedIn entering nexts = true)
    (edge : input = entering ∨ input ∈ nexts) (kept : h.keptByNexts entering nexts = true)
    {out : SValuation → Prop} (incoming : ValuesUnder row alive input a out)
    (base : input ∈ nexts → ∀ u, out u → CoversUnder σ input a u →
      ∃ b initial, HeaderStart row alive entering u b initial)
    (facts : ∀ u, out u → CoversUnder σ input a u → HeaderCuts row alive entering input h nexts a u) :
    ValuesUnder row alive (header σ derives entering h).readMeasures a (FromHeader entering input h a out) := by
  rintro u ⟨v, prior_, raw, keeps, _, own⟩ _
  have current := incoming v prior_ raw
  have entry : ∃ b initial, HeaderStart row alive entering v b initial := by
    rcases edge with eq | next
    · subst input
      exact ⟨a, v, raw, fun _ _ => rfl, current⟩
    exact base next v prior_ raw
  obtain ⟨_, _, start⟩ := entry
  exact AtFormals.headerEdges derives laws wf all formed edge kept keeps own raw start current (facts v prior_ raw)

def nextStates (code : SrcCode σ) (derives : State σ → Obligation → Bool) (q : SPt) :=
  (SymCode.nextInputs code q).filterMap fun (p, acts) => (stateAt code derives p).map (·.applyAll acts)

structure HeaderSupport (row : List RowEntry) (alive : String → Prop) (entering input : State σ) (h : HeaderInfo)
    (nexts : List (State σ)) (a : ArrivalAt σ) (out : SValuation → Prop) : Prop where
  base : input ∈ nexts → ∀ u, out u → CoversUnder σ input a u →
    ∃ b initial, HeaderStart row alive entering u b initial
  facts : ∀ u, out u → CoversUnder σ input a u → HeaderCuts row alive entering input h nexts a u

theorem header_at_transfer {code : SrcCode σ} {derives : State σ → Obligation → Bool}
    (laws : StateLaws σ) (formed : CodeFormed σ code derives)
    (wf : ∀ p st, stateAt code derives p = some st → st.WellFormed = true)
    {p q e : SPt} {acts eacts : List (Act σ)} {st est T : State σ} {out : SValuation → Prop}
    (state : stateAt code derives q = some T) (into : SymCode.into code q = .header e eacts h)
    (at_ : stateAt code derives p = some st) (enter : stateAt code derives e = some est)
    (edge : (e, eacts) = (p, acts) ∨ (p, acts) ∈ SymCode.nextInputs code q)
    (incoming : ValuesUnder row alive (st.applyAll acts) a out)
    (support : HeaderSupport row alive (est.applyAll eacts) (st.applyAll acts) h (nextStates code derives q) a out) :
    ValuesUnder row alive (header σ derives (est.applyAll eacts) h).readMeasures a
      (FromHeader (est.applyAll eacts) (st.applyAll acts) h a out) := by
  obtain ⟨back, _⟩ := formed_into formed state
  have here := formed.2 q (DescribeProof.Formed.states_fed code derives q T state).1
  simp only [SymCode.formedAt, Bool.and_eq_true] at here
  have atHeader : Into.formedIn derives (stateAt code derives) (nextStates code derives q)
      (SymCode.into code q) = true := here.2
  rw [into] at atHeader
  simp only [Into.formedIn, enter, Option.map_some, Option.getD_some, Bool.and_eq_true] at atHeader
  have all : ∀ t ∈ nextStates code derives q, t.WellFormed = true := by
    intro t mem
    obtain ⟨⟨b, xs⟩, next, eq⟩ := List.mem_filterMap.mp mem
    change (stateAt code derives b).map (·.applyAll xs) = some t at eq
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp eq
    exact (Grows.acts laws (wf b u hu) (back b xs next u hu)).two
  refine values_header derives laws (Grows.acts laws (wf e est enter) atHeader.1.1.1).two
    all atHeader.1.1.2 ?_ atHeader.2.2 incoming support.base support.facts
  rcases edge with eq | next
  · cases eq
    cases enter.symm.trans at_
    exact .inl rfl
  · refine .inr (List.mem_filterMap.mpr ⟨(p, acts), next, ?_⟩)
    change (stateAt code derives p).map (·.applyAll acts) = _
    rw [at_]
    rfl

end Kernel.ReferentVersions
