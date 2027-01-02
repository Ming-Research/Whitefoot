module

public import Whitefoot.DescribeProof.ReferentVersions.UseBindings
public import Whitefoot.DescribeProof.Forms.Leaving
public import Whitefoot.StateProof.CallWrites.Roots

/-! # Physical events before a direct parameter use (#2263) -/

@[expose] public section


namespace Kernel.ReferentVersions

open DescribeProof DescribeProof.KnownReferents StateProof

/-- A write to another symbolic root cannot replace the parameter binding.
This uses the ordinary root of the holder, even when its referent exposes
only some of its fields to the caller. -/
theorem BindingAt.away {σ : StateSetting} {S : State σ} {a : ArrivalAt σ}
    {x root : String} {q p : Place} {h : Held}
    (binding : BindingAt S a x q h) (plain : S.formal? x = none)
    (apart : PlaceApart S a root p) (other : root ≠ x) : q ≠ p := by
  obtain ⟨ver, mem⟩ := binding.root
  have off := CallWrites.placeApart_ordinary apart mem other plain binding.place
  intro eq
  subst p
  simp [Place.overlaps, ov_covers_refl] at off

/-- What remains to check about the captured reference at one edit.
A through-write needs only the selected target. A fresh placement
needs only the keys, which may lie outside the referent's root. -/
def CaptureSpared {σ : StateSetting} (S : State σ) (a b : ArrivalAt σ)
    (v : SValuation) (h : Held) : Act σ → Prop
  | .write root path wk _ => ∀ p, placeUnder σ S v root path = some p →
      h.endedBy (wk.event p) = false
  | .through ref path wk _ => ∀ t ∈ S.targetsOf S.nodes.length ref,
      t.selected v (evalAll σ v S) = true → ∀ p, throughPlace σ S v a.store ref t path = some p →
        h.endedBy (wk.event p) = false
  | .declare _ root _ _ => ∀ p, b.place root = some p → ∀ z ∈ h.selectors, p.covers z = false
  | .leave root => ∀ z : Place, z ∈ h.targets.getD [] ∨ z ∈ h.support.places → z.root ∉ a.leaving root
  | _ => True

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt}
  {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
  {st : State (R.setting src)} {a : ArrivalAt (R.setting src)}
  {inputs : SValuation → Prop} {pre post : List (Act (R.setting src))}
  {r : String} {d : FormalReads}

/-- Each comparison uses the holder found under that prefix's valuation. -/
def CaptureEvents (f : Frame SourcePt) (st : State (R.setting src)) (a : ArrivalAt (R.setting src))
    (inputs : SValuation → Prop) (pre : List (Act (R.setting src))) (d : FormalReads) : Prop :=
  ∀ before act after, pre = before ++ act :: after →
  ∀ c e out, ActsTaken (R.setting src) st before a c inputs out →
  ∀ u, out u → CoversUnder (R.setting src) (st.applyAll before) c u →
  ∀ batch : List (String × Option Held), (∀ n ∈ (st.applyAll before).nodes, batch.lookup n.name = none) →
  ActTaken (R.setting src) (st.applyAll before) (u.supply batch) c e act →
  ∀ h, a.capture d = some h →
  BindingAt (st.applyAll before) c d.parameter (Place.binding f.readAct d.parameter) h →
  CaptureSpared (st.applyAll before) c e (u.supply batch) h act

/-- Read the original holder again at each independent prefix. The source
excludes a direct assignment to that holder and clears it from every
possible target of an indirect assignment. -/
theorem FixedUse.events (use : FixedUse (R := R) (src := src) st pre r d)
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (edge : EdgeFrom R src m prior s f st a inputs)
    (listed : (SPt.of f.point, some st, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src))
    (source : SourceUse R src (SPt.of f.point) r)
    (safe : CaptureEvents (R := R) (src := src) f st a inputs pre d) :
    EventsSpare (R := R) (src := src) st a inputs pre d (Place.binding f.readAct d.parameter) := by
  obtain ⟨fn, member, name, holder, points⟩ := source
  intro before act after split c e out taken u given cover batch fresh one h cap
  have binding := (use.prefix_binding accepts reads laws edge listed split taken given cover cap).1
  have spare := safe before act after split c e out taken u given cover batch fresh one h cap binding
  have sound := source_sound accepts reads laws
  obtain ⟨⟨wf, good⟩, walk⟩ := walked_along (G := sourceFixes (R.params src) (R.source src) (R.stateParams src))
    accepts reads laws sound (source_walks R src accepts reads laws) member _ _ _ before
    ((act :: after) ++ post) listed name (by rw [split, List.append_assoc])
  obtain ⟨formal, _, plain⟩ := use.roots before _ split
  rw [formal_known wf, good.known] at formal
  have passed := (sound fn member).passes holder r d points (mem_of_lookup _ formal)
  have whole := (sound fn member).whole _ passed
  have inside : act ∈ pre := by
    rw [split]
    exact List.mem_append_right _ List.mem_cons_self
  cases act with
  | write root path wk ver =>
    have calm := walk.writes (List.mem_append_left post inside)
    have other : root ≠ d.parameter := by
      intro eq
      subst root
      exact (show _ ∧ _ from calm).1 whole
    obtain ⟨p, _, _, found, _, _, _, _, apart, _⟩ := one
    intro z atZ
    cases Option.some.inj (found.symm.trans atZ)
    exact ⟨binding.away plain apart other, spare p found⟩
  | through ref path wk ver =>
    have selected := one
    obtain ⟨t, p, _, mem, active, _, _, found, _, _, _, _, apart, _⟩ := selected
    have other : t.root ≠ d.parameter := by
      intro eq
      apply targetsOf_clear good.clear t mem
      rw [eq]
      exact whole
    exact spare_selected one ⟨t, mem, active, p, found, binding.away plain apart other,
      spare t mem active p found⟩
  | declare =>
    exact use.spare_declaration accepts reads laws edge listed split taken given cover one cap spare
  | leave =>
    refine spare_leave passed.1 walk inside ?_
    apply Bool.eq_false_iff.mpr
    intro ended
    obtain ⟨z, mem, gone⟩ := FormsProof.ended_scope.mp ended
    exact spare z mem gone
  | _ => exact trivial

/-- Once the trace and the captured reference are safe, source
correspondence and preservation of the binding follow on every
evaluating frame. Neither step uses a valuation of the future use. -/
theorem uses_of_events (covered : RunsCovered) (formed : AcceptedCodeFormed) :
    EveryDescribed fun R src env start m prior =>
      (∀ s f, EvaluatingFrame m s f →
        ∀ st a inputs, EdgeFrom R src m prior s f st a inputs →
        ∀ pre post : List (Act (R.setting src)),
        (SPt.of f.point, some st, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src) →
        ∀ act ∈ post, ∀ r path, act.place? = some ⟨.root r, path⟩ →
        ∀ d, (st.applyAll pre).formal? r = some d →
        SourceUse R src (SPt.of f.point) r → FixedUse (R := R) (src := src) st pre r d →
          (∀ t, OriginTrace R src m s f st t → Kernel.refValid t (.binding f.readAct d.parameter) = true) ∧
          CaptureEvents (R := R) (src := src) f st a inputs pre d) →
      UsesChecked R src env start m prior := by
  intro reader w permits prog env start received h free machine past so safe strand frame evaluating
    initial first vals edge before after listed act mem root path place desc formal
  obtain ⟨dest, fixed⟩ := fixed_direct covered formed reader w permits prog env start received h free
    machine past so strand frame initial first vals edge before after listed act mem root path place desc formal
  have source := dest.use (FormalsApart.runsKnown covered formed h.static) h.accepts listed formal
  obtain ⟨live, events⟩ := safe strand frame evaluating initial first vals edge before after listed
    act mem root path place desc formal source fixed
  exact ⟨dest, live, fixed.events h.accepts h.reads h.laws edge listed source events⟩

end Kernel.ReferentVersions
