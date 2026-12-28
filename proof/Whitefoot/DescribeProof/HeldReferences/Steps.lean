import Whitefoot.DescribeProof.HeldReferences.Points

/-!
# The arrival at the end of a transfer

A join and a loop header take the valuation of one actual input.
For the back edge, the entering state supplies only static information.
-/

namespace Kernel.DescribeProof.HeldReferences

open StateProof StateProof.Growing StateProof.Extend

variable {R : Reader} {src : SourceProgram}

/-- The roots present together at a join, for each input taken. -/
def JoinRoots (R : Reader) (src : SourceProgram) : Prop :=
  ∀ q j f ins, SymCode.into (R.symbolic src) q = .join j f ins →
    ∀ sts, ins.mapM (fun (p, acts) => (R.stateAt src p).map (·.applyAll acts)) = some sts →
    ∀ s ∈ sts, basisContradictory (R.setting src) s = false →
      ∀ r ver, (r, ver) ∈ s.roots → ∀ t ∈ liveInputs (R.setting src) sts, (t.2.rootVer r).isSome = true

/-- Whole bindings at loop entry use value versions for direct assignments. -/
def HeaderVersions (R : Reader) (src : SourceProgram) : Prop :=
  ∀ q e acts h, SymCode.into (R.symbolic src) q = .header e acts h →
    ∀ S, R.stateAt src e = some S → S.actsFormed acts = true →
    ∀ r ver n old y, (r, ver) ∈ (S.applyAll acts).roots →
      (S.applyAll acts).node? ver = some n → n.kind ≠ .ver (.write old [] (.value y))

theorem step_points {P : Prop} (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src)
    (types : P → TypesStep R src) (common : JoinRoots R src) (plain : HeaderVersions R src)
    {p q : SPt} {a b : ArrivalAt (R.setting src)} {prior after : SValuation → Prop}
    (step : SymStep (R.symbolic src) (R.derives src) p a prior q b after)
    (apart : ∀ st, R.stateAt src p = some st → FormalsApart.Separate st a)
    (start : HoldsInState R src (AtPoint P) p a prior) : HoldsInState R src (AtPoint P) q b after := by
  intro T state w from_ covers
  have laws := know.laws
  have formed := know.formed
  have wf : ∀ p st, stateAt (R.symbolic src) (R.derives src) p = some st → st.WellFormed = true := know.states
  obtain ⟨rule, made, eq⟩ := Option.map_eq_some_iff.1 (FormsProof.state_made formed.1 state)
  obtain ⟨back, _⟩ := FormsProof.formed_into formed state
  obtain ⟨nexts, among, formedIn⟩ := FormsProof.formed_nexts formed state
  subst eq
  cases step with
  | step _ _ acts st _ _ _ _ into at_ taken =>
    rw [into] at made formedIn
    simp only [transferRule, at_, Option.map_some, Option.some.injEq] at made
    simp only [Into.formedIn, at_, Option.map_some, Option.getD_some] at formedIn
    subst made
    have grown := (Identities.acts_ok laws acts st (wf _ _ at_) formedIn).2
    have more := readMeasures_more laws (wellFormed_iff.1 grown)
    have before := FormsProof.covers_down laws grown covers
    exact AtPoint.quiet grown more.wf.wellFormed more.quiet (fun _ _ => rfl) before covers
      (incoming_points know accepts types (q := q) (.step into) at_ taken start w from_ before)
  | join _ j fork inputs i _ acts st _ a' _ out into input at_ taken =>
    rw [into] at made formedIn
    simp only [transferRule] at made
    simp only [Into.formedIn, Bool.and_eq_true] at formedIn
    obtain ⟨each, joined⟩ := formedIn
    split at made
    case h_2 => cases made
    case h_1 fs sts hf hs =>
      rw [hf, hs] at joined
      replace joined : joinFormed j fs sts = true :=
        (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 joined).1).1
      rw [Option.some.injEq] at made
      subst made
      have wfs : ∀ s ∈ sts, s.WellFormed = true := by
        intro s hs'
        obtain ⟨y, hy, eq⟩ := FormsProof.mapM_from inputs sts hs s hs'
        obtain ⟨s0, h0, rfl⟩ := Option.map_eq_some_iff.1 eq
        have one := List.all_eq_true.1 each y hy
        change ((stateAt (R.symbolic src) (R.derives src) y.1).map (·.actsFormed y.2)).getD true = true at one
        rw [h0] at one
        exact (Identities.acts_ok laws y.2 s0 (wf _ _ h0) one).2
      obtain ⟨t, eq, place⟩ := FormsProof.mapM_get inputs sts hs i _ input
      replace eq : (stateAt (R.symbolic src) (R.derives src) p).map (·.applyAll acts) = some t := eq
      rw [at_, Option.map_some, Option.some.injEq] at eq
      subst eq
      have possible := FormsProof.input_possible laws joined wfs place covers (by simp)
      obtain ⟨u, hu, prev, rfl⟩ := from_
      have old := incoming_points know accepts types (q := q) (.join j fork inputs i into input) at_ taken start u hu prev
      have roots := common q j fork inputs into sts hs _ (List.mem_of_getElem? place) possible
      obtain ⟨A, al, _⟩ := lasts_join laws joined wfs place roots prev old.lasts covers
      exact ⟨⟨A, al⟩, fun hp => typed_join laws joined wfs place (old.2 hp) covers⟩
  | headerEnter _ _ acts info st _ _ _ out into at_ taken =>
    rw [into] at made formedIn
    simp only [transferRule, at_, Option.map_some, Option.some.injEq] at made
    simp only [Into.formedIn, at_, Option.map_some, Option.getD_some, Bool.and_eq_true] at formedIn
    subst made
    obtain ⟨⟨⟨ok, formedH⟩, _⟩, ⟨_, own, _, describes⟩, stay⟩ := formedIn
    have some_ : ∃ u, out u := by
      obtain ⟨u, hu, _⟩ := from_
      exact ⟨u, hu⟩
    have sep := (FormalsApart.acts_apart laws taken (wf _ _ at_) ok some_).2 (apart st at_)
    have grown := (Identities.acts_ok laws acts st (wf _ _ at_) ok).2
    exact entering_header laws (R.derives src) grown formedH own (List.all_eq_true.1 describes _ List.mem_cons_self)
      stay sep (incoming_points know accepts types (q := q) (.headerEnter info into) at_ taken start) from_ covers
  | headerNext _ _ e acts eacts info st est _ _ _ out into next entering at_ taken =>
    rw [into] at made formedIn
    simp only [transferRule, entering, Option.map_some, Option.some.injEq] at made
    simp only [Into.formedIn, entering, Option.map_some, Option.getD_some, Bool.and_eq_true] at formedIn
    subst made
    obtain ⟨⟨⟨ok, formedH⟩, _⟩, ⟨_, own, kept, describes⟩, stay⟩ := formedIn
    have mem := among p acts st next at_
    have some_ : ∃ u, out u := by
      obtain ⟨u, hu, _⟩ := from_
      exact ⟨u, hu⟩
    have good := back _ _ next st at_
    have sep := (FormalsApart.acts_apart laws taken (wf _ _ at_) good some_).2 (apart st at_)
    have origin := (point_entry know e est entering).acts laws ok
    have grown := (Identities.acts_ok laws acts st (wf _ _ at_) good).2
    exact returning_header laws (R.derives src) origin grown formedH own mem (List.all_eq_true.1 kept _ mem)
      (List.all_eq_true.1 describes _ (List.mem_cons_of_mem _ mem)) stay (plain q e eacts info into est entering ok)
      sep (incoming_points know accepts types (q := q) (.headerNext e eacts info into next) at_ taken start) from_ covers
  | invariant _ _ acts inv site st _ _ _ out into at_ taken =>
    rw [into] at made formedIn
    simp only [transferRule, at_, Option.map_some, Option.some.injEq] at made
    simp only [Into.formedIn, at_, Option.map_some, Option.getD_some, Bool.and_eq_true] at formedIn
    subst made
    obtain ⟨u, hu, prev, kept⟩ := from_
    have grown := (Identities.acts_ok laws acts st (wf _ _ at_) formedIn.1.1).2
    obtain ⟨quiet, well⟩ := FormsProof.invariant_quiet laws (R.derives src) _ inv site grown
    have more := readMeasures_more laws (wellFormed_iff.1 well)
    exact AtPoint.quiet grown more.wf.wellFormed (quiet.trans more.quiet) kept prev covers
      (incoming_points know accepts types (q := q) (.invariant inv site into) at_ taken start u hu prev)

end Kernel.DescribeProof.HeldReferences
