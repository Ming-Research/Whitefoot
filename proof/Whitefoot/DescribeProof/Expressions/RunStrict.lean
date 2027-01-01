module

public import Whitefoot.DescribeProof.Expressions.RunLive

/-! # Range elements through a transfer (#2272)

A prefix ends at the valuation of the actual projection. Each preceding
action supplies its input valuation. A continuation starts a new list
of temporaries with the call result, whose targets are unknown.
-/

@[expose] public section

namespace Kernel.DescribeProof

open FormsProof StateProof StateProof.Extend StateProof.Growing HeldReferences ReferentVersions

section
variable {σ : StateSetting} {S : State σ} {a b : ArrivalAt σ}
  {prior out : SValuation → Prop} {v w : SValuation} {made : List String}
  {acts : List (Act σ)}

/-- The fresh assignments of a taken action do not change any earlier
version or temporary. -/
theorem StrictReady.supply (ready : StrictReady S v made) (wf : WF S)
    {batch : List (String × Option Held)} (fresh : ∀ n ∈ S.nodes, batch.lookup n.name = none) :
    StrictReady S (v.supply batch) made := by
  have keeps : KeepsInputs S v (v.supply batch) := fun n _ => by rw [evalAll_supply v S batch fresh]
  refine ⟨ready.plain, ready.bindings.quiet wf wf (Quiet.refl S) keeps, ?_⟩
  intro x mem
  obtain ⟨has, strict⟩ := ready.temps x mem
  exact ⟨has, strict.move wf wf (fun _ h => h) keeps has⟩

theorem StrictReady.along (laws : StateLaws σ) (wf : WF S)
    (formed : S.actsFormed acts = true) (kept : S.temporariesKept made acts = true)
    (taken : ActsTaken σ S acts a b prior out)
    (start : ∀ u, prior u → CoversUnder σ S a u → StrictReady S u made)
    (holds : out w) (cover : CoversUnder σ (S.applyAll acts) b w) :
    StrictReady (S.applyAll acts) w (madeAfter S made acts) := by
  revert holds cover
  induction acts generalizing S a prior made with
  | nil =>
    intro holds cover
    cases taken
    exact start w holds cover
  | cons act acts ih =>
    intro holds cover
    obtain ⟨_, _, first, rest⟩ := taken_cons taken
    obtain ⟨ok, tail⟩ := Bool.and_eq_true_iff.mp formed
    obtain ⟨head, edge, more⟩ := ReferentVersions.kept_head kept
    refine ih (perform_addsWF laws wf act ok).2 tail more rest ?_ holds cover
    intro u input _
    obtain ⟨v, batch, hv, before, fresh, step, output⟩ := first u input
    exact ((start v hv before).supply wf fresh).advance laws wf ok edge head step output

/-- The call may replace a version, but the replacement then has
unknown targets. Only a retained version can supply a known parent. -/
theorem StrictBindings.returned (was : StrictBindings S v) (laws : StateLaws σ) (wf : WF S)
    {info : CallInfo σ} (call : info.formedIn S = true) (keeps : KeepsInputs S v w) :
    StrictBindings (callContinuation σ S info) w := by
  obtain ⟨adds, wt⟩ := callContinuation_wf laws wf call
  intro r x t ty mem typed ref known g content
  rcases call_root_version laws wf.wellFormed call mem with root | ⟨_, unknown, _⟩
  · have old : StrictName S v x := fun t ty => was r x t ty root
    exact old.move wf wt adds.nodes keeps (has_of_isVer (wf_rootVer wf.wellFormed _ root))
      t ty typed ref known g content
  · rw [unknown] at known
    cases known

def StrictAt (S : State σ) (a : ArrivalAt σ) (prior : SValuation → Prop) : Prop :=
  ∀ v, prior v → CoversUnder σ S a v → StrictBindings S v

theorem StrictAt.measured (was : StrictAt S a prior) (laws : StateLaws σ) (wf : WF S) :
    StrictAt S.readMeasures a prior := by
  intro u hu cv
  have more := readMeasures_more laws wf
  exact (was u hu (FormsProof.covers_down laws wf.wellFormed cv)).quiet wf more.wf
    more.quiet (fun _ _ => rfl)

end

section
variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {p : SPt} {S : State (R.setting src)}
  {a b : ArrivalAt (R.setting src)} {prior out : SValuation → Prop}
  {acts tail : List (Act (R.setting src))}

theorem StrictAt.prefix (was : StrictAt S a prior) (h : StaticPremises w permits src env start received)
    (wf : WF S) (plain : OperandsAt S a prior)
    (listed : (p, some S, acts ++ tail) ∈ (R.symbolic src).transfers (R.derives src))
    (taken : ActsTaken (R.setting src) S acts a b prior out) :
    StrictAt (S.applyAll acts) b out := by
  obtain ⟨formed, begins⟩ := transfers_start R src h.accepts h.reads p S (acts ++ tail) listed
  obtain ⟨made, kept, init⟩ : ∃ made, S.temporariesKept made (acts ++ tail) = true ∧
      ∀ v, prior v → CoversUnder (R.setting src) S a v → StrictReady S v made := by
    rcases begins with ⟨_, ok⟩ | ⟨T, before, info, state, ok, call, rfl, kept⟩
    · exact ⟨[], ok, fun v hv cv =>
        ⟨(plain v hv cv.1 cv.2.1 cv.2.2.1).plain, was v hv cv, by simp⟩⟩
    have well := Formed.accepted_wellFormed R src h.accepts h.reads h.laws _ _ state
    obtain ⟨has, unknown⟩ := result_unknown h.laws (Identities.acts_ok h.laws before T well ok).2 call
    refine ⟨_, kept, fun v hv cv =>
      ⟨(plain v hv cv.1 cv.2.1 cv.2.2.1).plain, was v hv cv, ?_⟩⟩
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    refine ⟨has, fun _ _ _ _ known => ?_⟩
    rw [unknown] at known
    cases known
  intro v hv cv
  exact (StrictReady.along h.laws wf (RootTypes.formed_append formed).1
    (kept_prefix kept).1 taken init hv cv).bindings

theorem StrictAt.transfer (was : StrictAt S a prior) (h : StaticPremises w permits src env start received)
    (wf : WF S) (plain : OperandsAt S a prior)
    (listed : (p, some S, acts) ∈ (R.symbolic src).transfers (R.derives src))
    (taken : ActsTaken (R.setting src) S acts a b prior out) :
    StrictAt (S.applyAll acts) b out :=
  was.prefix (p := p) (tail := []) h wf plain (by rw [List.append_nil]; exact listed) taken

theorem StrictAt.incoming (was : StrictAt S a prior) (h : StaticPremises w permits src env start received)
    {q : SPt} (into : Formed.TransfersInto (R.symbolic src) p acts q)
    (state : R.stateAt src p = some S) (plain : OperandsAt S a prior)
    (taken : ActsTaken (R.setting src) S acts a b prior out) :
    StrictAt (S.applyAll acts) b out := by
  rcases Formed.enters_transfer (R.derives src) into with ⟨_, rfl⟩ | mem
  · cases taken
    exact was
  change (p, R.stateAt src p, acts) ∈ _ at mem
  rw [state] at mem
  have well := Formed.accepted_wellFormed R src h.accepts h.reads h.laws _ _ state
  exact was.transfer h (wellFormed_iff.mp well) plain mem taken

end

section
variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt} {Q : Type} {E : Prop}
  {K : Walking (R.setting src) Q f.readAct E} {fn : SourceFn} {rd : ActReads (R.setting src)} {q : SPos}
  {written : Tree → Tree}

def StrictPoint (R : Reader) (src : SourceProgram) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) (s : StrandId) (f : Frame SourcePt) : Prop :=
  ∀ S inputs, R.stateAt src (SPt.of f.point) = some S →
    R.Standing src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs →
    StrictAt S (R.reading src m prior s f) inputs

/-- On a continuation the argument transfer precedes the call's version
changes. Recover its own covered valuation before walking the suffix. -/
theorem OperandPremises.strict_at (given : OperandPremises env start received m prior s f K fn rd q written)
    (point : StrictPoint R src m prior s f)
    {st : State (R.setting src)} {a : ArrivalAt (R.setting src)} {inputs : SValuation → Prop}
    {acts : List (Act (R.setting src))} (edge : Kernel.OnEdge R src m prior s f acts st a inputs) :
    StrictAt st a inputs := by
  obtain ⟨_, _, h⟩ := given.premises
  have hg : fn ∈ (R.source src).fns := List.mem_of_find?_eq_some given.fn_
  have name : (SPt.of f.point).fn = fn.name := (RootTypes.named_fn given.fn_).symm
  obtain ⟨S, b, pre, tail, priorVals, listed, rfl, origin, taken⟩ := edge
  rw [List.append_assoc] at listed
  have wf := (origin.formals h.accepts h.reads h.laws).1
  have was : StrictAt S b priorVals ∧ OperandsAt S b priorVals := by
    cases origin with
    | point _ _ state stands =>
      exact ⟨point _ _ state stands, ReferentVersions.run_operands h hg (standing_run stands) name _ state⟩
    | called _ before _ info initial _ _ _ _ _ _ into state stands first _ _ _ =>
      obtain ⟨call, transfer⟩ := CallWriteApart.call_formed h.accepts h.reads into state
      have well := Formed.accepted_wellFormed R src h.accepts h.reads h.laws _ _ state
      have ok := transfers_formed R src h.accepts h.reads _ initial before transfer
      have grown := (Identities.acts_ok h.laws before initial well ok).2
      have ready := ReferentVersions.run_operands h hg (standing_run stands) name _ state
      constructor
      · intro w from_ _
        obtain ⟨u, hu, cov, keeps⟩ := from_.1
        have old := (point _ _ state stands).transfer h (wellFormed_iff.mp well) ready transfer first
        exact (old u hu cov).returned h.laws (wellFormed_iff.mp grown) call keeps
      · intro w from_ took place _
        obtain ⟨u, hu, cov, keeps⟩ := from_.1
        have old := (transfer_operands h hg name transfer first ready u hu cov.1 cov.2.1 cov.2.2.1).1
        exact (old.returned h.laws (wellFormed_iff.mp grown) call keeps
          (took.trans cov.1.symm) (place.trans cov.2.1.symm)).restart
  exact was.1.prefix h (wellFormed_iff.mp wf) was.2 listed taken

end

end Kernel.DescribeProof
