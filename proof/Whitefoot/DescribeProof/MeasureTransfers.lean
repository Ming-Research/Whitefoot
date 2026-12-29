import Whitefoot.DescribeProof.Forms.Held
import Whitefoot.StateProof.Header.Backedge
import Whitefoot.StateProof.Header.Invariants
import Whitefoot.StateProof.Header.Overlaid
import Whitefoot.StateProof.Header.Iterations
import Whitefoot.StateProof.Header.Summaries
import Whitefoot.StateProof.Identities
import Whitefoot.StateProof.MeasureInputs
import Whitefoot.StateProof.Untouched

/-!
# The inputs of completed transfers before measure closure

Use the actual valuation chosen at the preceding point. Ordinary roots
agree with the whole stored value at the raw successor. A formal root
has only observational agreement there.
-/

namespace Kernel.StateProof

variable {σ : StateSetting} {st : State σ} {a b : ArrivalAt σ} {v : SValuation}
  {prior out : SValuation → Prop}

/-- An ordinary version has exactly the stored content, including absence. -/
theorem ordinary_at (cover : CoversUnder σ st a v) {r ver : String} {ty : σ.Ty}
    (plain : st.formal? r = none) (root : st.rootVer r = some ver) (type : st.tyOf ver = some ty) :
    ∃ p, a.place r = some p ∧ a.store.get? p = contentIn (evalAll σ v st) ver ∧
      ∀ h, a.store.get? p = some h → typedHeld σ h ty = true := by
  obtain ⟨p, placed, agreed⟩ := cover.2.2.2.1 (r, ver) (mem_of_lookup _ root)
  unfold RootAgreement at agreed
  dsimp only at agreed
  rw [plain] at agreed
  exact ⟨p, placed, agreed.1, fun h held => agreed.2.1 h ty held type⟩

theorem ordinary_read_at (laws : StateLaws σ)
    (after : st.WellFormed = true ∧ CoversUnder σ st a v)
    {r ver y : String} {ty : σ.Ty} {path : SPath} {x : Owned}
    (plain : st.formal? r = none) (root : st.rootVer r = some ver) (type : st.tyOf ver = some ty)
    (read : Bounds.ReadsAt st ver path y) (value : contentIn (evalAll σ v st) y = some (.owned x)) :
    ∃ target, Holds1 st v y x target ∧ typedHeld σ (.owned x) target = true := by
  obtain ⟨_, _, same, typed⟩ := ordinary_at after.2 plain root type
  refine reads_at_typed laws after.1 read type (fun z hz => ?_) value
  have held := typed _ (same.trans (Growing.contentValue_some hz))
  simp only [typedHeld, Bool.and_eq_true] at held
  exact held.2

/-- The actual batches, store edits and resulting choices in order.
The trace stops before the next act, including within an edge. -/
inductive ActInputs (σ : StateSetting) : State σ → List (Act σ) → ArrivalAt σ → ArrivalAt σ →
    SValuation → SValuation → Prop
  | nil (s a v) : ActInputs σ s [] a a v v
  | cons {s : State σ} {act acts a b c} {v u w : SValuation} {batch : List (String × Option Held)} :
      (∀ n ∈ s.nodes, List.lookup n.name batch = none) →
      ActTaken σ s (v.supply batch) a b act → ActOutput s act (v.supply batch) u →
      CoversUnder σ (s.perform act) b u →
      ActInputs σ (s.perform act) acts b c u w → ActInputs σ s (act :: acts) a c v w

theorem acts_inputs {acts : List (Act σ)} (laws : StateLaws σ)
    (taken : ActsTaken σ st acts a b prior out) (wf : st.WellFormed = true)
    (formed : st.actsFormed acts = true) (input : prior v) (cover : CoversUnder σ st a v) :
    ∃ w, out w ∧ KeepsInputs st v w ∧
      ((st.applyAll acts).WellFormed = true ∧ CoversUnder σ (st.applyAll acts) b w) ∧
      ActInputs σ st acts a b v w := by
  induction taken generalizing v with
  | nil => exact ⟨v, input, fun _ _ => rfl, ⟨wf, cover⟩, .nil _ _ _⟩
  | cons s act acts a b c prior out here rest ih =>
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    obtain ⟨batch, fresh, one⟩ := here v input cover
    obtain ⟨u, raw, output⟩ := FormsProof.act_covered laws wf formed.1
      (coversUnder_supply batch fresh cover) one
    obtain ⟨sub, next⟩ := Identities.perform_ok laws wf formed.1
    obtain ⟨w, done, kept, after, steps⟩ := ih next formed.2
      (show FromAct s act a b prior u from ⟨v, batch, input, cover, fresh, one, output⟩) raw
    refine ⟨w, done, ?_, after, .cons fresh one output raw steps⟩
    intro n hn
    have eq := output.1 n hn
    rw [evalAll_supply v s batch fresh] at eq
    exact eq.trans (Identities.keeps_down wf next sub kept n hn)
  | known s act acts a b c prior x h out isVal here rest ih =>
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    obtain ⟨batch, fresh, one, knows⟩ := here v input cover
    obtain ⟨u, raw, output⟩ := FormsProof.act_covered laws wf formed.1
      (coversUnder_supply batch fresh cover) one
    obtain ⟨sub, next⟩ := Identities.perform_ok laws wf formed.1
    obtain ⟨w, done, kept, after, steps⟩ := ih next formed.2
      (show FromKnown s act a b prior x h u from
        ⟨⟨v, batch, input, cover, fresh, one, output⟩, (output.2 x isVal).symm.trans knows⟩) raw
    refine ⟨w, done, ?_, after, .cons fresh one output raw steps⟩
    intro n hn
    have eq := output.1 n hn
    rw [evalAll_supply v s batch fresh] at eq
    exact eq.trans (Identities.keeps_down wf next sub kept n hn)

/-- Changing the physical store off the observed places keeps the symbolic
values at the same valuation, even for a partially observed formal. -/
theorem untouched_inputs (laws : StateLaws σ) (wf : st.WellFormed = true)
    (cover : CoversUnder σ st a v) (carried : CarriedHold σ st v a.entry a.store a.history)
    (entry : b.entry = a.entry) (place : b.place = a.place) (took : b.took = a.took)
    (away : Untouched σ st v a b) :
    CoversUnder σ st b v ∧ CarriedHold σ st v b.entry b.store b.history ∧
      ∀ r ver ty path y x, st.formal? r = none → st.rootVer r = some ver → st.tyOf ver = some ty →
        Bounds.ReadsAt st ver path y → contentIn (evalAll σ v st) y = some (.owned x) →
        ∃ target, Holds1 st v y x target ∧ typedHeld σ (.owned x) target = true := by
  obtain ⟨raw, facts⟩ := untouchedKeepsCovered σ st a b v laws wf cover carried entry place took away
  exact ⟨raw, facts, fun _ _ _ _ _ _ plain root type read value =>
    ordinary_read_at laws ⟨wf, raw⟩ plain root type read value⟩

open HeaderInvariants PointValues

/-- The summary valuation, binder valuation and final valuation are linked
by the actual input. On a back edge only the entering inputs are retained.
The selected values need complete bases only at the binder valuation. -/
theorem header_inputs {derives : State σ → Obligation → Bool} {h : HeaderInfo}
    {nexts : List (State σ)} {s : State σ} (sound : DerivesSound σ derives)
    (arrived : ArrivesAtHeader σ st h nexts s a v)
    (apart : (headerValues σ derives st h).bindingsApart (clauseNames h) = true)
    (accepted : headerRejection derives h st nexts = none) (input : prior v)
    (available : ReadsAvailable σ (headerValues σ derives st h) a h.stated (FromHeader st s h a prior)) :
    ∃ u w, FromHeader st s h a prior w ∧ CoversUnder σ (header σ derives st h) a w ∧
      CoversUnder σ (headerSummaries st h) a u ∧ KeepsHeaderValues σ st h u w ∧
      HeaderInputs σ st h a v u ∧ SummaryFrom σ st s h v u a ∧
      ∃ mid, let t := headerValues σ derives st h
             let m := (t.valuesFor (clauseNames h) (fun _ => none) (some (h.stated.flatMap Stated.readUses))).2
             CoversUnder σ t a mid ∧ FromHeader st s h a prior mid ∧ KeepsHeaderValues σ st h u mid ∧
               KeepsInputs t mid w ∧ w = mid.supply (m.batch σ (pointFrame σ t mid a)) ∧
               (∀ use ∈ h.stated.flatMap Stated.readUses, ∀ b y,
                 use.selection = some b → use.mapped m = some y → m.length use.root = none →
                 SelectedBases t mid use.root → ∃ x ty, Holds1 (header σ derives st h) w y x ty ∧ typedHeld σ (.owned x) ty = true) := by
  obtain ⟨u, summaries, kept, fromSummary, roots⟩ :=
    headerSummaries_covered headerExtends headerIterationsKept headerSummariesAgree arrived
  obtain ⟨mid, values, same⟩ := headerBinderCovered σ derives st h nexts s a v u sound arrived kept summaries
  have names := (headerSummariesAgree σ st h nexts s a v arrived).1
  have carry : ∀ {z w}, CoversUnder σ z a w → KeepsHeaderValues σ st h u w →
      FromHeader st s h a prior w := by
    intro z w raw eq
    refine ⟨v, input, headerArrival_covers arrived.2.2.2.2, ?_,
      summaryFrom_of_values (raw.1.trans summaries.1.symm) (raw.2.1.trans summaries.2.1.symm)
        eq names fromSummary, fun x hx => (eq.2.2 _ (rootValues_has arrived.2.1 x hx)).trans (roots x hx)⟩
    intro n hn
    rw [eq.1]
    exact kept n hn
  have earlier := carry values same
  obtain ⟨raw, latest, inputs, selected⟩ := header_invariant_inputs σ derives st h nexts s a v mid prior
    sound arrived apart accepted available earlier values
  have all : KeepsHeaderValues σ st h u
      (mid.supply (((headerValues σ derives st h).valuesFor (clauseNames h) (fun _ => none)
        (some (h.stated.flatMap Stated.readUses))).2.batch σ (pointFrame σ (headerValues σ derives st h) mid a))) :=
    ⟨latest.1.trans same.1, latest.2.1.trans same.2.1, fun x hx => (latest.2.2 x hx).trans (same.2.2 x hx)⟩
  exact ⟨u, _, carry raw all, raw, summaries, all, ⟨kept, summaries.1, summaries.2.1, roots⟩, fromSummary,
    mid, values, earlier, same, inputs, rfl, selected⟩

open HeaderPlaces

-- A partial version at the actual input, before overlaying from the store.
theorem header_input_differs {h : HeaderInfo} {nexts : List (State σ)} {s : State σ} {r old now : String}
    {ty : σ.Ty} {x y : Owned} (arrived : ArrivesAtHeader σ st h nexts s a v)
    (kept : h.keptByNexts st nexts = true) (part : h.takesPart r = true)
    (first : st.rootVer r = some old) (last : s.rootVer r = some now) (type : st.tyOf old = some ty)
    (start : contentValue (evalAll σ v st) old = some x)
    (finish : contentValue (evalAll σ v s) now = some y) :
    DiffersAt (namedAt σ (h.placesOf r) (st.projectionOf r).isSome ty)
      (roomsAt σ (h.placesOf r) (st.projectionOf r).isSome ty) x y := by
    obtain ⟨laws, wf, all, formed, edge⟩ := arrived
    cases edge with
    | base =>
      have eq := Option.some.inj (first.symm.trans last)
      subst now
      have same := Option.some.inj (start.symm.trans finish)
      subst y
      exact .same x
    | next _ _ _ _ _ _ _ member raw _ _ _ _ _ _ _ _ _ =>
      exact backedge_differs laws wf (all _ member) formed kept member raw part first last type start finish

/-- The overlay fold keeps its original left operand as a source for
retained parts, even when a later pattern crosses an earlier one. -/
theorem header_overlay_mix (projected : Bool) (old actual : Owned) (ty : σ.Ty)
    (patterns : List ChangedPlace) :
    Mix old actual (headerOverlay σ projected old actual ty patterns) := by
  induction patterns generalizing old with
  | nil => exact .left _ _
  | cons c cs ih =>
    exact (ih (overlayPlace σ projected old actual ty c)).trans (overlayPlace_mix projected old actual ty c)

open Iterations Growing
open HeaderSummary (versionName)

/-- The right operand here is the physical value selected by rootContent.
In particular the difference lemma for the incoming symbolic version
alone does not give a difference lemma for this operand. -/
theorem header_overlay_at {h : HeaderInfo} {nexts : List (State σ)} {s : State σ}
    {r old : String} {ty : σ.Ty} {x z : Owned} {u : SValuation}
    (arrived : ArrivesAtHeader σ st h nexts s a v) (inputs : HeaderInputs σ st h a v u)
    (overlay : r ∈ h.overlayRoots) (first : st.rootVer r = some old) (type : st.tyOf old = some ty)
    (node : (⟨versionName h r, .ver (.header old (h.placesOf r) (st.projectionOf r).isSome), ty⟩ :
      SNode σ) ∈ (headerSummaries st h).nodes)
    (part : (h.placesOf r).any ChangedPlace.whole = false)
    (listed : (h.placesOf r).any ChangedPlace.everyValue = false)
    (start : contentValue (evalAll σ v st) old = some x)
    (physical : rootContent st a r = some (.owned z)) :
    let pj := (st.projectionOf r).isSome
    let names := namedAt σ (h.placesOf r) pj ty
    let rooms := roomsAt σ (h.placesOf r) pj ty
    ∃ y, contentIn (evalAll σ u (headerSummaries st h)) (versionName h r) = some (.owned y) ∧
      DiffersAt names rooms x y ∧ TakesAt names y z ∧ Roomy rooms y z ∧ Mix x z y := by
  obtain ⟨laws, wf, _, formed, _⟩ := arrived
  have ok := (headerExtends σ (fun _ _ => false) laws st h nexts wf formed).2.1
  have sub := (header_grows ((headerParts_of laws formed).avoids old)).nodes
  have has := has_of_tyOf type
  have before : contentValue (evalAll σ u (headerSummaries st h)) old = some x := by
    rw [contentValue_cases u wf ok sub (.inl has)]
    obtain ⟨n, hn, rfl⟩ := node_of_has has
    unfold contentValue at start ⊢
    rw [← inputs.1 n hn, start]
  have actual : u.own (versionName h r) = rootContent st a r := own_value inputs.2.2.2 overlay first
  have value := header_over ok u node (Bool.eq_false_iff.1 part) before
    ((tyOf_cases wf ok sub (.inl has)).trans type) (actual.trans physical)
  obtain ⟨takes, room⟩ := overlay_takes laws listed (st.projectionOf r).isSome x z ty
  exact ⟨_, value, overlay_differs _ _ _ _ _, takes, room, header_overlay_mix _ _ _ _ _⟩

end Kernel.StateProof
