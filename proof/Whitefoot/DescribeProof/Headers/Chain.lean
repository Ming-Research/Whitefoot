module

public import Whitefoot.DescribeProof.Executed
public import Whitefoot.DescribeProof.ClauseReads.RootsCounter
public import Whitefoot.DescribeProof.VersionsKept
public import Whitefoot.StateProof.Header.Iterations
public import Whitefoot.StateProof.Untouched

/-!
# Each arrival at a loop's header, from the one on entering the loop (part L8, #2020)

`UnwrittenKept` compares an arrival at a header with the one before it, and what the loop leaves holds
between any two of them (`FromFirst`). A run comes to a header by the entering edge, by the edge of a
further iteration, or by what other sources do while the activation stands there, and each of the three keeps
the comparison with the arrival on entering the loop (`run_from_first`). So the versions of the header's state
follow the store at every arrival (`Iterations.kept_from`).
-/

@[expose] public section


namespace Kernel
namespace DescribeProof.Headers

open StateProof StateProof.Iterations

variable {σ : StateSetting}

/-- What a step of another source leaves untouched is what the comparison with
the arrival on entering the loop is of. The valuation `w` covers the header's
state before the step and after it. The comparison is of any valuation `u`: it
asks of `u` the values of the entering state alone. -/
theorem fromFirst_untouched (laws : StateLaws σ) {entering T : State σ} {h : HeaderInfo} {nexts : List (State σ)}
    (wf : entering.WellFormed = true) (wfT : T.WellFormed = true) (keeps : RootsLive.RootsKept entering T)
    (parts : HeaderParts entering h nexts) {a0 a a' : ArrivalAt σ} {v0 u w : SValuation}
    (F : FromFirst entering h a0 v0 a u) (before : CoversUnder σ T a w) (after : CoversUnder σ T a' w)
    (entry : a'.entry = a.entry) (place : a'.place = a.place) (same : Untouched σ T w a a') :
    FromFirst entering h a0 v0 a' u := by
  have formal : ∀ r, T.formal? r = entering.formal? r := fun r => by
    rw [formal?_known wfT, formal?_known wf, keeps.known]
  have rooted : ∀ rv ∈ entering.roots, ∃ ver, (rv.1, ver) ∈ T.roots := by
    intro rv mem
    have there : (entering.rootVer rv.1).isSome = true := by
      unfold State.rootVer
      cases found : entering.roots.lookup rv.1 with
      | some _ => rfl
      | none =>
        obtain ⟨r, ver⟩ := rv
        have absent := List.lookup_eq_none_iff.1 found (r, ver) mem
        simp at absent
    obtain ⟨ver, found⟩ := Option.isSome_iff_exists.1 (keeps.roots rv.1 there)
    exact ⟨ver, mem_of_lookup _ found⟩
  refine ⟨F.covers, F.inputs, fun r hr => (congrFun place r).trans (F.place r hr), entry.trans F.entry,
    fun r hr hs hf p hp => ?_, fun r hr hs d hf p ty c hp ht hc => ?_⟩
  · have stays : a'.store.get? p = a.store.get? p := by
      obtain ⟨ver, mem⟩ := rooted r hr
      obtain ⟨p1, at1, agree1⟩ := before.2.2.2.1 (r.1, ver) mem
      obtain ⟨p2, at2, agree2⟩ := after.2.2.2.1 (r.1, ver) mem
      have here : a.place r.1 = some p := (F.place r.1 ⟨r.2, hr⟩).trans hp
      have e1 : p1 = p := Option.some.inj ((show a.place r.1 = some p1 from at1).symm.trans here)
      have e2 : p2 = p := by
        have there : a'.place r.1 = some p2 := at2
        rw [place, here] at there
        exact (Option.some.inj there).symm
      subst e1
      subst e2
      unfold RootAgreement at agree1 agree2
      dsimp only at agree1 agree2
      rw [formal, hf] at agree1 agree2
      exact agree2.1.trans agree1.1.symm
    rw [stays]
    exact F.owned r hr hs hf p hp
  · have stays : captureContents a'.store c = captureContents a.store c := by
      obtain ⟨ver, mem⟩ := rooted r hr
      obtain ⟨p1, _, agree⟩ := before.2.2.2.1 (r.1, ver) mem
      unfold RootAgreement at agree
      dsimp only at agree
      rw [formal, hf] at agree
      obtain ⟨c', ty', A⟩ := formalParts_of laws agree
      obtain ⟨param, plain, _⟩ := parts.params _ (Growing.known_of_formal hf) d.parameter List.mem_cons_self
      obtain ⟨pv, pmem⟩ := param
      obtain ⟨pv', pmem'⟩ := rooted (d.parameter, pv) pmem
      have held := entry_held before pmem' ((formal _).trans plain) (has_of_content A.parameter)
      have captured : a.capture d = some c' := held.symm.trans A.parameter
      have first : a.capture d = a0.capture d := capture_of_places (F.place _ ⟨pv, pmem⟩) F.entry
      have e : c' = c := Option.some.inj (captured.symm.trans (first.trans hc))
      subst e
      refine (captureContents_agree c' fun q hq => ?_).symm
      refine sameHeld_eq (List.all_eq_true.1 same.1 q ?_)
      unfold coverPlaces
      refine List.mem_flatMap.2 ⟨(r.1, ver), mem, ?_⟩
      dsimp only
      rw [formal, hf]
      dsimp only
      rw [A.capture]
      exact hq
    rw [stays]
    exact F.formal r hr hs d hf p ty c hp ht hc

/-- Under every valuation the run admits, an arrival at a loop's header keeps
what an arrival the entering state covers had. -/
theorem runs_from_first {P C : Type} [BEq P] [LawfulBEq P] [SymCode C P σ] {c : C}
    {derives : State σ → Obligation → Bool} {good : P → ArrivalAt σ → (SValuation → Prop) → Prop}
    (covered : StepStaysCovered) (laws : StateLaws σ)
    (sound : DerivesSound σ derives) (headers : HeadersAccepted σ c derives) (code : CodeFormed σ c derives) {q e : P}
    {eacts : List (Act σ)} {h : HeaderInfo} {est : State σ} {nexts : List (State σ)}
    (into : SymCode.into c q = .header e eacts h) (stateE : stateAt c derives e = some est)
    (stateT : stateAt c derives q = some (header σ derives (est.applyAll eacts) h).readMeasures)
    (wf : (est.applyAll eacts).WellFormed = true) (formed : h.formedIn (est.applyAll eacts) nexts = true)
    {p : P} {a : ArrivalAt σ} {inputs : SValuation → Prop} (run : SymRun σ c derives good p a inputs) :
    p = q → ∀ u, inputs u → ∃ a0 v0, FromFirst (est.applyAll eacts) h a0 v0 a u ∧
      SummaryInputs σ (est.applyAll eacts) (est.applyAll eacts) h v0 a0 ∧
      ReadsHeld σ (est.applyAll eacts) a0 ((est.applyAll eacts).valueReads h.endpoints) := by
  have parts := headerParts_of laws formed
  have wfT := (FormsProof.header_made laws derives wf formed).wf
  have keeps := (RootsLive.header_keeps laws derives wf formed).1
  have rooted : ∀ x ∈ (est.applyAll eacts).known, ∀ y ∈ x.2.parameter :: x.2.params,
      ∃ ver, (y, ver) ∈ (est.applyAll eacts).roots := fun x hx y hy => (parts.params x hx y hy).1
  have there : ∀ {b : ArrivalAt σ} {ins : SValuation → Prop}, SymRun σ c derives good q b ins →
      ∃ u, ins u ∧ CoversUnder σ (header σ derives (est.applyAll eacts) h).readMeasures b u ∧
        CarriedHold σ (header σ derives (est.applyAll eacts) h).readMeasures u b.entry b.store b.history := by
    intro b ins ran
    obtain ⟨st, u, state, admits, covers, carried⟩ := covered σ c derives q b ins laws sound headers code ran
    obtain rfl := Option.some.inj (stateT.symm.trans state)
    exact ⟨u, admits, covers, carried⟩
  induction run with
  | entry p sig a at_ arrival =>
    intro same
    rw [same, into] at at_
    cases at_
  | step p q' acts st a a' prior out at_ state run taken ih =>
    intro same
    rw [same, into] at at_
    cases at_
  | join q' j fork ins i p acts st a a' prior out at_ found state run taken ih =>
    intro same
    rw [same, into] at at_
    cases at_
  | continuation q' p before after info st a a1 a2 a' prior args out params result at_ state run acts returned entry
      post inv rest ih =>
    intro same
    rw [same, into] at at_
    cases at_
  | invariant q' p acts inv site st a a' prior out at_ state run taken apart avail held _ ih =>
    intro same
    rw [same, into] at at_
    cases at_
  | headerEnter q' p acts h' st a a' prior out at_ state run taken binder sums apart avail ends reads sources _ ih =>
    rintro rfl u ⟨v, outs, first, inputs', _⟩
    rw [into] at at_
    cases at_
    obtain rfl := Option.some.inj (stateE.symm.trans state)
    exact ⟨a', v, (FromFirst.first _ first).under inputs', sums v outs first, ends⟩
  | headerNext q' p e' acts eacts' h' st est' prev a a' last prior out at_ next stateE' state before run taken
      unwritten binder counts took avail sums held sources _ ihPrev ih =>
    rintro rfl u ⟨v, outs, here, inputs', _⟩
    rw [into] at at_
    cases at_
    obtain rfl := Option.some.inj (stateE.symm.trans stateE')
    obtain ⟨_, w, admitted, _, again⟩ := sums v outs here
    obtain ⟨a0, v0, F, base⟩ := ihPrev rfl w admitted
    exact ⟨a0, v0, (F.next rooted again unwritten).under inputs', base⟩
  | others p a a' ins run entry place took untouched ih =>
    rintro rfl u admits
    obtain ⟨a0, v0, F, base⟩ := ih rfl u admits
    obtain ⟨w, admitted, covers, carried⟩ := there run
    have un := untouched _ stateT w admitted covers
    obtain ⟨after, _⟩ := untouchedKeepsCovered σ _ a a' w laws wfT covers carried entry place took un
    exact ⟨a0, v0, fromFirst_untouched laws wf wfT keeps parts F covers after entry place un, base⟩

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}

/-- What `runs_from_first` gives of an accepted program's run. -/
theorem run_from_first (covered : StepStaysCovered) {w : Witness R} {permits : HostPermits}
    (h : StaticPremises w permits src env start received) {q e : SPt} {eacts : List (Act (R.setting src))} {i : HeaderInfo}
    {est : State (R.setting src)} {nexts : List (State (R.setting src))}
    (into : SymCode.into (R.symbolic src) q = .header e eacts i) (stateE : R.stateAt src e = some est)
    (wf : (est.applyAll eacts).WellFormed = true) (formed : i.formedIn (est.applyAll eacts) nexts = true)
    {a : ArrivalAt (R.setting src)} {inputs : SValuation → Prop} (run : R.Run src q a inputs) {u : SValuation}
    (admits : inputs u) : ∃ a0 v0, FromFirst (est.applyAll eacts) i a0 v0 a u ∧
      SummaryInputs (R.setting src) (est.applyAll eacts) (est.applyAll eacts) i v0 a0 ∧
      ReadsHeld (R.setting src) (est.applyAll eacts) a0 ((est.applyAll eacts).valueReads i.endpoints) := by
  have code := acceptedCodeFormed R src h.accepts h.reads
  obtain ⟨st, _, state, _⟩ := covered (R.setting src) (R.symbolic src) (R.derives src) q a inputs h.laws h.sound
    h.accepts.headers code run
  obtain ⟨est', stateE', made⟩ := RootsLive.header_made h.static into (S := st) state
  obtain rfl := Option.some.inj ((show R.stateAt src e = some est' from stateE').symm.trans stateE)
  subst made
  exact runs_from_first covered h.laws h.sound h.accepts.headers code into stateE state wf formed run rfl u admits

end DescribeProof.Headers
end Kernel
