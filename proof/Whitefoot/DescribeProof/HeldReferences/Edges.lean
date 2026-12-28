import Whitefoot.DescribeProof.FormalsApart
import Whitefoot.DescribeProof.HeldReferences.Acts
import Whitefoot.DescribeProof.HeldReferences.Runs
import Whitefoot.DescribeProof.HeldReferences.Settle
import Whitefoot.DescribeProof.VersionsKept

/-!
# The edges between two points

What acceptance says of the acts of an edge (`State.temporariesKept`) is what they are
followed by (`actsKept_of`, `edge_kept`). A point whose state adds values and facts to
that of the edge keeps each reference its target (`lasts_measured`), and so does a change
others make while the activation stands at a point (`lasts_settled`).
-/

namespace Kernel
namespace DescribeProof
namespace HeldReferences

open StateProof StateProof.Growing StateProof.Extend ReferencesSelect

variable {σ : StateSetting}

/-! ## What the code says of an edge -/

theorem coded_of {S : State σ} {act : Act σ} (h : S.edgeAct act = true) : Coded S act := by
  cases act with
  | write root place w ver =>
    cases w with
    | effect => exact (Bool.false_ne_true h).elim
    | value _ => exact ⟨(fun e => nomatch e), fun e => nomatch e⟩
    | consumed =>
      have h : (place.isEmpty && (S.formal? root).isNone) = true := h
      obtain ⟨empty, own⟩ := Bool.and_eq_true_iff.1 h
      exact ⟨(fun e => nomatch e), fun _ => ⟨List.isEmpty_iff.1 empty, Option.isNone_iff_eq_none.1 own⟩⟩
  | through ref place w ver =>
    cases w with
    | effect => exact (Bool.false_ne_true h).elim
    | value _ => exact ⟨(fun e => nomatch e), fun e => nomatch e⟩
    | consumed => exact (Bool.false_ne_true h).elim
  | constant name c => exact (Bool.false_ne_true h).elim
  | leave root => exact Option.isNone_iff_eq_none.1 h
  | declare x root y ver => exact Option.isNone_iff_eq_none.1 h
  | refPart name ref path ty =>
    have h : ((S.targetsOf S.nodes.length ref).all fun t =>
        t.writable && !(t.capture.isRun && ((S.tyOf (S.canon ref)).bind σ.referent).any fun ty =>
          σ.entriesLength ty (path.canonical S.canon))) = true := h
    refine fun t mem => ?_
    have one := Bool.and_eq_true_iff.1 (List.all_eq_true.1 h t mem)
    exact ⟨one.1, by simpa only [Bool.not_eq_true'] using one.2⟩
  | _ => trivial

theorem actsKept_of : ∀ {acts : List (Act σ)} {S : State σ} {made : List String}, S.actsFormed acts = true →
    S.temporariesKept made acts = true → ActsKept S made acts
  | [], _, _, _, _ => trivial
  | act :: acts, S, made, formed, kept => by
    have formed := Bool.and_eq_true_iff.1 formed
    simp only [State.temporariesKept, Bool.and_eq_true] at kept
    obtain ⟨⟨⟨binds, divides⟩, whole, edge⟩, rest⟩ := kept
    refine ⟨formed.1, coded_of edge, ⟨fun x eq refers => ?_, fun x eq refers => ?_, whole⟩, actsKept_of formed.2 rest⟩
    · rw [eq] at binds
      have one : (!((S.tyOf (S.canon x)).bind σ.referent).isSome || made.contains (S.canon x)) = true := binds
      rw [refers] at one
      exact List.contains_iff_mem.1 one
    · rw [eq] at divides
      have one : (!((S.tyOf (S.canon x)).bind σ.referent).isSome || !(S.holdersOf x).isEmpty ||
          made.contains (S.canon x)) = true := divides
      rw [refers] at one
      have one : (!(S.holdersOf x).isEmpty || made.contains (S.canon x)) = true := one
      rcases Bool.or_eq_true_iff.1 one with one | one
      · refine .inl fun nil => ?_
        rw [nil] at one
        exact Bool.false_ne_true one
      · exact .inr (List.contains_iff_mem.1 one)

variable {c : SrcCode σ} {derives : State σ → Obligation → Bool}

/-- The acts of an edge into a point that has a state, and of a next-header input. -/
theorem edge_kept (formed : CodeFormed σ c derives) {p q : SPt} {T st : State σ} {acts : List (Act σ)}
    (state : stateAt c derives q = some T)
    (edge : (p, acts) ∈ (SymCode.into c q : Into σ SPt).edges ++ SymCode.nextInputs c q)
    (at_ : stateAt c derives p = some st) (ok : st.actsFormed acts = true) : ActsKept st [] acts := by
  have here := formed.2 q (Formed.states_fed c derives q T state).1
  simp only [SymCode.formedAt, SymCode.temporariesKept, Bool.and_eq_true] at here
  have one := List.all_eq_true.1 here.1.2.1.1 (p, acts) edge
  change (stateAt c derives p).all (·.temporariesKept [] acts) = true at one
  rw [at_] at one
  exact actsKept_of ok one

/-- The acts after a call's return, where the call's result is a reference made. -/
theorem after_kept (formed : CodeFormed σ c derives) {p q : SPt} {T st : State σ} {before after : List (Act σ)}
    {info : CallInfo σ} (state : stateAt c derives q = some T)
    (into : SymCode.into c q = .continuation p before info after) (at_ : stateAt c derives p = some st)
    (ok : (callContinuation σ (st.applyAll before) info).actsFormed after = true) :
    ActsKept (callContinuation σ (st.applyAll before) info)
      [(callContinuation σ (st.applyAll before) info).canon info.result] after := by
  have here := formed.2 q (Formed.states_fed c derives q T state).1
  simp only [SymCode.formedAt, SymCode.temporariesKept, Bool.and_eq_true] at here
  have one := here.1.2.1.2
  rw [into] at one
  change ((stateAt c derives p).all fun st => (callContinuation σ (st.applyAll before) info).temporariesKept
    [(callContinuation σ (st.applyAll before) info).canon info.result] after) = true at one
  rw [at_] at one
  exact actsKept_of ok one

theorem rooted_at (formed : CodeFormed σ c derives) {q : SPt} {T : State σ} (state : stateAt c derives q = some T) :
    T.formalsRooted = true := by
  have here := formed.2 q (Formed.states_fed c derives q T state).1
  simp only [SymCode.formedAt, Bool.and_eq_true] at here
  have one := here.1.2.2
  change (stateAt c derives q).all (·.formalsRooted) = true at one
  rw [state] at one
  exact one

/-! ## A point that adds values and facts -/

theorem lasts_quiet {S T : State σ} (wS : S.WellFormed = true) (wT : T.WellFormed = true) (quiet : Quiet S T)
    {u w : SValuation} (keeps : KeepsInputs S u w) {a : ArrivalAt σ} (coverS : CoversUnder σ S a u)
    (coverT : CoversUnder σ T a w) {made : List String} (was : Lasts σ S u a made) : Lasts σ T w a made := by
  obtain ⟨A, al, follows⟩ := was
  have took : w.took = u.took := coverT.1.trans coverS.1.symm
  have place : w.place = u.place := coverT.2.1.trans coverS.2.1.symm
  exact ⟨A, alive_same wS wT quiet.adds.nodes quiet.roots quiet.formal? keeps took place coverS al, fun x mem =>
    ⟨⟨quiet.adds.kept.has (follows x mem).1.1,
        present_move wS wT quiet.adds.nodes keeps (follows x mem).1.1 (follows x mem).1.2⟩,
      (carried_same wS wT quiet.adds.nodes quiet.roots quiet.formal? keeps took place a A).tracked x (follows x mem).1.1
        (fun _ _ => trivial) (follows x mem).2⟩⟩

theorem lasts_measured (laws : StateLaws σ) {S T : State σ} (wS : S.WellFormed = true) (quiet : Quiet S T)
    (wT : T.WellFormed = true) {u w : SValuation} (keeps : KeepsInputs S u w) {a : ArrivalAt σ}
    (coverS : CoversUnder σ S a u) (coverT : CoversUnder σ T.readMeasures a w) {made : List String}
    (was : Lasts σ S u a made) : Lasts σ T.readMeasures w a made :=
  have more := readMeasures_more laws (wellFormed_iff.1 wT)
  lasts_quiet wS more.wf.wellFormed (quiet.trans more.quiet) keeps coverS coverT was

/-! ## A change others make -/

section Runs

variable {R : Reader} {src : SourceProgram}

/-- Recover the same valuation at the earlier arrival. The witness that
the trace supplies for coverage may have used a different valuation. -/
theorem settled_from (know : FormalsApart.RunsKnown R src) {s : StrandId} {act : ActId} {ms : List (Machine SourcePt)}
    {p : SPt} {a b : ArrivalAt (R.setting src)} {inputs : SValuation → Prop} (trace : R.Traced src s act ms p a inputs)
    (settled : Settles (R.symbolic src) (R.derives src) p inputs a b) (valid : R.ValidFrom src act p a b)
    (took : b.took = a.took) (read : ∃ m prior f, f.readAct = act ∧ b = R.reading src m prior s f)
    {st : State (R.setting src)} (state : R.stateAt src p = some st) {v : SValuation}
    (cover : CoversUnder (R.setting src) st b v) :
    CoversUnder (R.setting src) st a v ∧ Shared (coverPlaces (R.setting src) st v a) a.store b.store ∧
    ∀ r ver q, (r, ver) ∈ st.roots → referentBinding r = none → a.place r = some q →
      (R.setting src).refValid b.history q.root = true → (R.setting src).refValid a.history q.root = true := by
  obtain ⟨entry, place, kept⟩ := settled
  obtain ⟨st', v0, state', holds0, cover0⟩ := know.covered p a inputs (traced_run trace)
  rw [state] at state'
  cases state'
  obtain ⟨before, same⟩ := covers_before (know.states p st state) (rooted_at know.formed state) entry place took cover0
    (kept st state v0 holds0 cover0) cover
  refine ⟨before, same, ?_⟩
  intro r ver q mem own at_ still
  obtain ⟨m, prior, f, rfl, rfl⟩ := read
  have here : (R.reading src m prior s f).place r = some (Place.binding f.readAct r) := by
    show placesAt _ _ _ _ r = _
    unfold placesAt
    rw [own]
  rw [place, at_] at here
  obtain rfl := Option.some.inj here
  exact valid st state (r, ver) mem still

theorem lasts_settled (know : FormalsApart.RunsKnown R src) {s : StrandId} {act : ActId} {ms : List (Machine SourcePt)}
    {p : SPt} {a b : ArrivalAt (R.setting src)} {inputs : SValuation → Prop} (trace : R.Traced src s act ms p a inputs)
    (settled : Settles (R.symbolic src) (R.derives src) p inputs a b) (valid : R.ValidFrom src act p a b)
    (took : b.took = a.took) (read : ∃ m prior f, f.readAct = act ∧ b = R.reading src m prior s f)
    (was : HoldsInState R src (fun st v a => Lasts (R.setting src) st v a []) p a inputs) :
    HoldsInState R src (fun st v a => Lasts (R.setting src) st v a []) p b inputs := by
  intro st state v holds cover
  obtain ⟨before, same, prior⟩ := settled_from know trace settled valid took read state cover
  obtain ⟨A, al, _⟩ := was st state v holds before
  exact ⟨A, alive_settled cover settled.1 settled.2.1 same prior al, fun x mem => by cases mem⟩

end Runs

end HeldReferences
end DescribeProof
end Kernel
