module

public import Whitefoot.DescribeProof.ReferentVersions.PointOperands
public import Whitefoot.DescribeProof.ReferentVersions.RunSupport
public import Whitefoot.DescribeProof.HeldReferences.Steps

/-! # Reference operands along the symbolic run

The induction uses the place map and join choices, even for a step by
another strand. A store agreement is used only at a predecessor supplied
by the definition of the input predicate. -/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof StateProof.Extend StateProof.Growing DescribeProof
  DescribeProof.HeldReferences DescribeProof.ReferencesSelect

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
  {env : Env} {start : EntryStart} {received : start.Formed} {g : SourceFn}
  {p q : SPt} {S : State (R.setting src)} {a b : ArrivalAt (R.setting src)}
  {prior out : SValuation → Prop} {acts : List (Act (R.setting src))}

def OperandsAt {σ : StateSetting} (st : State σ) (a : ArrivalAt σ) (inputs : SValuation → Prop) : Prop :=
  ∀ v, inputs v → v.took = a.took → v.place = a.place → v.choosesIn st → ReadyOperands st v []

theorem OperandsAt.measured {σ : StateSetting} {st : State σ} {a : ArrivalAt σ}
    (was : OperandsAt st a prior) (laws : StateLaws σ) (wf : WF st) :
    OperandsAt st.readMeasures a prior := by
  intro v hv took place choice
  have more := readMeasures_more laws wf
  have before : v.choosesIn st := by
    unfold SValuation.choosesIn at choice
    rw [more.quiet.adds.joins] at choice
    exact choice
  exact (was v hv took place before).quiet wf more.wf more.quiet (fun _ _ => rfl) rfl rfl

theorem prefix_operands {tail : List (Act (R.setting src))} (h : StaticPremises w permits src env start received)
    (hg : g ∈ (R.source src).fns) (name : p.fn = g.name)
    (mem : (p, some S, acts ++ tail) ∈ (R.symbolic src).transfers (R.derives src))
    (taken : ActsTaken (R.setting src) S acts a b prior out) (was : OperandsAt S a prior)
    (v : SValuation) (hv : out v) (took : v.took = b.took) (place : v.place = b.place)
    (choice : v.choosesIn (S.applyAll acts)) :
    (∃ names, ReadyOperands (S.applyAll acts) v names ∧ (S.applyAll acts).temporariesKept names tail = true) ∧
    ∀ pre one post x, acts = pre ++ one :: post → one.makesReference? = some x →
      OperandName (S.applyAll acts) v (((S.applyAll pre).perform one).canon x) := by
  obtain ⟨formed, begins⟩ := transfers_start R src h.accepts h.reads p S (acts ++ tail) mem
  obtain ⟨made, kept, init⟩ : ∃ made, S.temporariesKept made (acts ++ tail) = true ∧
      ∀ u, ReadyOperands S u [] → ReadyOperands S u made := by
    rcases begins with ⟨_, ok⟩ | ⟨T, before, info, state, ok, call, rfl, kept⟩
    · exact ⟨[], ok, fun _ ready => ready⟩
    have wf := Formed.accepted_wellFormed R src h.accepts h.reads h.laws _ _ state
    obtain ⟨has, unknown⟩ := result_unknown h.laws (Identities.acts_ok h.laws before T wf ok).2 call
    refine ⟨_, kept, fun u ready => ⟨ready.plain, ready.parameters, ready.bindings, ?_⟩⟩
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    refine ⟨has, fun _ _ _ _ known => ?_⟩
    rw [unknown] at known
    cases known
  have first := known_along_static (pre := []) (post := acts ++ tail) h hg mem name
  have along : ∀ pre post, acts = pre ++ post → (S.applyAll pre).known = S.known := by
    intro pre post eq
    subst acts
    rw [List.append_assoc] at mem
    exact (known_along_static (pre := pre) (post := post ++ tail) h hg mem name).2.trans first.2.symm
  rw [FormsProof.actsFormed_append, Bool.and_eq_true] at formed
  obtain ⟨prefixKept, suffixKept⟩ := kept_prefix kept
  obtain ⟨u, hu, before, _, advance⟩ := edge_operands h.laws taken first.1 formed.1 prefixKept along hv took place
  have ready : ReadyOperands S u [] := by
    rcases before with cover | ⟨rfl, rfl, rfl⟩
    · exact was u hu cover.1 cover.2.1 cover.2.2.1
    · exact was _ hu took place choice
  obtain ⟨last, names⟩ := advance (init u ready)
  exact ⟨⟨_, last, suffixKept⟩, names⟩

theorem transfer_operands (h : StaticPremises w permits src env start received)
    (hg : g ∈ (R.source src).fns) (name : p.fn = g.name)
    (mem : (p, some S, acts) ∈ (R.symbolic src).transfers (R.derives src))
    (taken : ActsTaken (R.setting src) S acts a b prior out) (was : OperandsAt S a prior)
    (v : SValuation) (hv : out v) (took : v.took = b.took) (place : v.place = b.place)
    (choice : v.choosesIn (S.applyAll acts)) :
    ReadyOperands (S.applyAll acts) v [] ∧
    ∀ pre one post x, acts = pre ++ one :: post → one.makesReference? = some x →
      OperandName (S.applyAll acts) v (((S.applyAll pre).perform one).canon x) := by
  obtain ⟨⟨_, last, _⟩, names⟩ := prefix_operands (tail := []) h hg name
    (by rw [List.append_nil]; exact mem) taken was v hv took place choice
  exact ⟨last.restart, names⟩

theorem incoming_operands (h : StaticPremises w permits src env start received)
    (hg : g ∈ (R.source src).fns) (name : p.fn = g.name)
    (into : Formed.TransfersInto (R.symbolic src) p acts q) (state : R.stateAt src p = some S)
    (taken : ActsTaken (R.setting src) S acts a b prior out) (was : OperandsAt S a prior) :
    OperandsAt (S.applyAll acts) b out := by
  rcases Formed.enters_transfer (R.derives src) into with ⟨_, rfl⟩ | mem
  · cases taken
    exact was
  change (p, R.stateAt src p, acts) ∈ _ at mem
  rw [state] at mem
  exact fun v hv took place choice => (transfer_operands h hg name mem taken was v hv took place choice).1

theorem run_operands (h : StaticPremises w permits src env start received)
    (hg : g ∈ (R.source src).fns) (run : R.Run src p a prior) :
    p.fn = g.name → ∀ T, R.stateAt src p = some T → OperandsAt T a prior := by
  have laws := h.laws
  have formed := acceptedCodeFormed R src h.accepts h.reads
  have wf := Formed.accepted_wellFormed R src h.accepts h.reads laws
  induction run with
  | entry p sig a into arrival =>
    intro _ T state
    obtain ⟨rule, made, eq⟩ := Option.map_eq_some_iff.mp (FormsProof.state_made formed.1 state)
    rw [into] at made
    simp only [transferRule, Option.some.injEq] at made
    subst made
    subst eq
    exact fun _ _ _ _ _ => ReadyOperands.entry laws arrival.1
  | step p q acts st a b prior out into at_ _ taken ih =>
    intro fn T state
    obtain ⟨rule, made, eq⟩ := Option.map_eq_some_iff.mp (FormsProof.state_made formed.1 state)
    obtain ⟨nexts, among, formedIn⟩ := FormsProof.formed_nexts formed state
    subst eq
    have same : p.fn = q.fn := incoming_fn h.reads (by rw [into]; exact List.mem_cons_self)
    have name := same.trans fn
    have acted := incoming_operands h hg name (q := q) (.step into) at_ taken (ih name st at_)
    rw [into] at made formedIn
    simp only [transferRule, at_, Option.map_some, Option.some.injEq] at made
    simp only [Into.formedIn, at_, Option.map_some, Option.getD_some] at formedIn
    subst made
    have grown := (Identities.acts_ok laws acts st (wf _ _ at_) formedIn).2
    exact acted.measured laws (wellFormed_iff.mp grown)
  | join q j fork inputs i p acts st a b prior out into input at_ _ taken ih =>
    intro fn T state
    obtain ⟨rule, made, eq⟩ := Option.map_eq_some_iff.mp (FormsProof.state_made formed.1 state)
    obtain ⟨nexts, among, formedIn⟩ := FormsProof.formed_nexts formed state
    subst eq
    have same : p.fn = q.fn := incoming_fn h.reads (by
      rw [into]; exact List.mem_map_of_mem (f := Prod.fst) (List.mem_of_getElem? input))
    have name := same.trans fn
    have acted := incoming_operands h hg name (q := q) (.join j fork inputs i into input) at_ taken (ih name st at_)
    rw [into] at made formedIn
    simp only [transferRule] at made
    simp only [Into.formedIn, Bool.and_eq_true] at formedIn
    obtain ⟨each, joined⟩ := formedIn
    split at made
    case h_2 => cases made
    case h_1 fs sts hf hs =>
      rw [hf, hs] at joined
      replace joined : (joinFormed j fs sts && sts.all (·.knownRooted) &&
        sts.all (·.sameRoots (join _ j fs sts))) = true := joined
      obtain ⟨joined, same⟩ := Bool.and_eq_true_iff.1 joined
      replace joined : joinFormed j fs sts = true := (Bool.and_eq_true_iff.1 joined).1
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
      intro w from_ _ _ choice
      obtain ⟨u, hu, prev, rfl⟩ := from_
      exact (acted u hu prev.1 prev.2.1 prev.2.2.1).atJoin laws joined wfs place choice
  | headerEnter q p acts info st a b prior out into at_ _ taken _ _ _ _ _ _ _ _ ih =>
    intro fn T state
    obtain ⟨rule, made, eq⟩ := Option.map_eq_some_iff.mp (FormsProof.state_made formed.1 state)
    obtain ⟨nexts, among, formedIn⟩ := FormsProof.formed_nexts formed state
    subst eq
    have same : p.fn = q.fn := incoming_fn h.reads (by rw [into]; exact List.mem_cons_self)
    have name := same.trans fn
    have acted := incoming_operands h hg name (q := q) (.headerEnter info into) at_ taken (ih name st at_)
    rw [into] at made formedIn
    simp only [transferRule, at_, Option.map_some, Option.some.injEq] at made
    simp only [Into.formedIn, at_, Option.map_some, Option.getD_some, Bool.and_eq_true] at formedIn
    subst made
    obtain ⟨⟨⟨ok, formedH⟩, _⟩, ⟨_, own, _, describes⟩, stay⟩ := formedIn
    have grown := (Identities.acts_ok laws acts st (wf _ _ at_) ok).2
    intro w from_ took place _
    obtain ⟨u, hu, prev, keeps, summary, _⟩ := from_
    exact (acted u hu prev.1 prev.2.1 prev.2.2.1).atHeader laws (R.derives src)
      (ClauseReads.Arrived.self grown info) formedH own stay (.inl rfl) prev keeps summary.1 took place
  | headerNext q p e acts eacts info st est prev a b last prior out into next entering at_ _ _ taken _ _ _ _ _ _ _ _ _ _ ih =>
    intro fn T state
    obtain ⟨rule, made, eq⟩ := Option.map_eq_some_iff.mp (FormsProof.state_made formed.1 state)
    obtain ⟨nexts, among, formedIn⟩ := FormsProof.formed_nexts formed state
    subst eq
    obtain ⟨back, _⟩ := FormsProof.formed_into formed state
    have same : p.fn = q.fn := next_fn h.reads next
    have name := same.trans fn
    have acted := incoming_operands h hg name (q := q) (.headerNext e eacts info into next) at_ taken (ih name st at_)
    rw [into] at made formedIn
    simp only [transferRule, entering, Option.map_some, Option.some.injEq] at made
    simp only [Into.formedIn, entering, Option.map_some, Option.getD_some, Bool.and_eq_true] at formedIn
    subst made
    obtain ⟨⟨⟨ok, formedH⟩, _⟩, ⟨_, own, kept, describes⟩, stay⟩ := formedIn
    have mem := among p acts st next at_
    have we := (Identities.acts_ok laws eacts est (wf _ _ entering) ok).2
    have wi := (Identities.acts_ok laws acts st (wf _ _ at_) (back _ _ next st at_)).2
    have retained := List.all_eq_true.mp kept _ mem
    have arrived := ClauseReads.Arrived.next laws we wi formedH mem retained stay
    intro w from_ took place _
    obtain ⟨u, hu, cov, keeps, summary, _⟩ := from_
    exact (acted u hu cov.1 cov.2.1 cov.2.2.1).atHeader laws (R.derives src)
      arrived formedH own stay (.inr retained) cov keeps summary.1 took place
  | invariant q p acts inv site st a b prior out into at_ _ taken _ _ _ _ ih =>
    intro fn T state
    obtain ⟨rule, made, eq⟩ := Option.map_eq_some_iff.mp (FormsProof.state_made formed.1 state)
    obtain ⟨nexts, among, formedIn⟩ := FormsProof.formed_nexts formed state
    subst eq
    have same : p.fn = q.fn := incoming_fn h.reads (by rw [into]; exact List.mem_cons_self)
    have name := same.trans fn
    have acted := incoming_operands h hg name (q := q) (.invariant inv site into) at_ taken (ih name st at_)
    rw [into] at made formedIn
    simp only [transferRule, at_, Option.map_some, Option.some.injEq] at made
    simp only [Into.formedIn, at_, Option.map_some, Option.getD_some, Bool.and_eq_true] at formedIn
    subst made
    intro w from_ took place _
    obtain ⟨u, hu, prev, kept⟩ := from_
    have grown := (Identities.acts_ok laws acts st (wf _ _ at_) formedIn.1.1).2
    obtain ⟨quiet, well⟩ := FormsProof.invariant_quiet laws (R.derives src) _ inv site grown
    have more := readMeasures_more laws (wellFormed_iff.mp well)
    exact (acted u hu prev.1 prev.2.1 prev.2.2.1).quiet (wellFormed_iff.mp grown) more.wf
      (quiet.trans more.quiet) kept (took.trans prev.1.symm) (place.trans prev.2.1.symm)
  | continuation q p a b c d prior args out _ back ih =>
    cases back with
    | mk _ _ pre post info st _ _ _ _ _ _ _ params result _ into at_ taken ret _ _ _ rest =>
      intro fn T state
      obtain ⟨rule, made, eq⟩ := Option.map_eq_some_iff.mp (FormsProof.state_made formed.1 state)
      obtain ⟨nexts, among, formedIn⟩ := FormsProof.formed_nexts formed state
      subst eq
      rw [into] at made formedIn
      simp only [transferRule, at_, Option.map_some, Option.some.injEq] at made
      simp only [Into.formedIn, at_, Option.map_some, Option.getD_some, Bool.and_eq_true] at formedIn
      subst made
      have same : p.fn = q.fn := incoming_fn h.reads (by rw [into]; exact List.mem_cons_self)
      have name := same.trans fn
      have first := (call_transfer h.accepts h.reads into at_).1
      have grown := (Identities.acts_ok laws pre st (wf _ _ at_) formedIn.1.1).2
      have called := (callContinuation_wf laws (wellFormed_iff.mp grown) formedIn.1.2).2
      have last := (Identities.acts_ok laws post _ called.wellFormed formedIn.2).2
      have resumed : OperandsAt (callContinuation (R.setting src) (st.applyAll pre) info) c
          (FromCall (st.applyAll pre) info b c result.held args) := by
        intro v from_ took place _
        obtain ⟨u, hu, cov, keeps⟩ := from_.1
        have old := (transfer_operands h hg name first taken (ih name st at_) u hu cov.1 cov.2.1 cov.2.2.1).1
        have same := (ret u hu cov).1.1
        exact (old.returned laws (wellFormed_iff.mp grown) formedIn.1.2 keeps
          ((took.trans same.2.2.1).trans cov.1.symm) ((place.trans same.2.1).trans cov.2.1.symm)).restart
      refine OperandsAt.measured ?_ laws (wellFormed_iff.mp last)
      exact fun v hv took place choice =>
        (transfer_operands h hg name (post_listed into at_) rest resumed v hv took place choice).1
  | others p a b inputs _ _ place took _ ih =>
    intro fn T state v hv choices at_ selected
    exact ih fn T state v hv (choices.trans took) (at_.trans place) selected

end Kernel.ReferentVersions
