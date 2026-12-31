module

public import Whitefoot.DescribeProof.CallWriteApart
public import Whitefoot.DescribeProof.Forms.Following
public import Whitefoot.DescribeProof.ReturnVersions
public import Whitefoot.DescribeProof.WritesFollow
public import Whitefoot.DescribeProof.EntryRows

/-!
# From the caller's versions to the returned versions (part L8, #2187)

The caller can consume bindings while preparing arguments. Their acts
are a transfer of the caller's point, so the ordinary row proof gives
agreement up to the call. The callee then writes its declared regions.
-/

@[expose] public section


namespace Kernel.DescribeProof.ReturnVersions

open FormsProof StateProof FormalsApart
open _root_.Kernel.DescribeProof.Formed (ArgumentActs)

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env}
  {entry : EntryStart} {received : entry.Formed} {m made atEnd : Machine SourcePt}
  {prior earlier : List (Machine SourcePt)} {s : StrandId} {g : Frame SourcePt} {act : ActId}
  {strand : Strand SourcePt} {store : Store} {events : List RowEvent} {c : Control SourcePt}
  {start : SPt} {before after : List (Act (R.setting src))}
  {info : CallInfo (R.setting src)} {st : State (R.setting src)} {inputs args : SValuation → Prop}
  {a1 a2 : ArrivalAt (R.setting src)} {params : List (RootEntry (R.setting src).toRelSetting)}
  {result : RootEntry (R.setting src).toRelSetting}

/-- Where a call's arguments are evaluated, no root of the caller but a
referent's is under a place its reference parameters refer to. -/
theorem arguments_separate (h : DescribePremises w permits src env entry received)
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed)
    (free : RaceFreeRuns (R.started src entry received) env)
    (so : DescribedSoFar (R := R) src env entry received m prior)
    (row : CallRow R src prior s act made earlier g strand store events c)
    (at_ : ArgumentsAt R src made earlier s g start before info after st inputs a1 args)
    {v : SValuation} (hv : args v) : Separate (st.applyAll before) a1 := by
  have known := runsKnown covered formed h.static
  have then_ := soFar_before so row.before
  have landed := h.lands free then_.execution
  have out := EntryRecords.reading_outside landed (EntryRows.noTransfer_before landed covered then_)
    then_.execution row.ready
  obtain ⟨_, listed⟩ := CallWriteApart.call_formed h.accepts h.reads at_.into at_.state
  exact (acts_apart h.laws at_.taken (known.states _ _ at_.state)
    (transfers_formed R src h.accepts h.reads (SPt.of g.point) st before listed) ⟨v, hv⟩).2
    (traced_apart known at_.traced out st at_.state)

theorem arguments_follow (h : DescribePremises w permits src env entry received)
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed)
    (free : RaceFreeRuns (R.started src entry received) env)
    (so : DescribedSoFar (R := R) src env entry received m prior)
    (row : CallRow R src prior s act made earlier g strand store events c)
    (at_ : ArgumentsAt R src made earlier s g start before info after st inputs a1 args)
    (acts : ArgumentActs before)
    (initial : VersionsFollowStore (R.symbolic src) (R.derives src) (SPt.of g.point)
      (R.reading src made earlier s g) inputs)
    (given : ∀ v, args v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
      ReturnArgs (R.setting src) (st.applyAll before) info v params)
    (windows : ∀ v, args v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
      WindowsHeld (R.setting src) (st.applyAll before) info v a1.store)
    {view : (R.setting src).History}
    (returned : ∀ v, args v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
      CallReturned (R.setting src) (st.applyAll before) info v a1 { a2 with history := view } params result)
    (u : SValuation) (input : FromCall (st.applyAll before) info a1 a2 result.held args u)
    (cover : CoversUnder (R.setting src) (callContinuation (R.setting src) (st.applyAll before) info) a2 u) :
    versionsFollow (R.setting src) (callContinuation (R.setting src) (st.applyAll before) info) u a2 = true := by
  have known := runsKnown covered formed h.static
  have wf := known.states _ _ at_.state
  have then_ := soFar_before so row.before
  have landed := h.lands free then_.execution
  have out := EntryRecords.reading_outside landed (EntryRows.noTransfer_before landed covered then_)
    then_.execution row.ready
  obtain ⟨call, listed⟩ := CallWriteApart.call_formed h.accepts h.reads at_.into at_.state
  have all := transfers_formed R src h.accepts h.reads (SPt.of g.point) st
  have ok := all before listed
  have well := acts_wellFormed h.laws wf ok
  obtain ⟨v, hv, cov, _⟩ := input.1
  have separate := arguments_separate h covered formed free so row at_ hv
  refine body_follows h.laws well call
    (separate.beside h.laws well cov (CallWrites.call_rooted call)) given windows returned ?_ input cover
  have within := acts.rootless.within
  refine more_follow h.laws (fun _ changes => writes_follow covered formed h.static out changes)
    at_.state wf all ⟨_, at_.traced, .inl rfl⟩ before [] (.nil _ _ _) (initial st at_.state) at_.taken
    ⟨[], by simpa using listed⟩ ?_ ?_ ?_
  · intro x hx
    have no := acts.rootless x hx
    cases x <;> first | rfl | exact no
  · intro x hx cross
    rw [within x hx] at cross
    cases cross
  · intro pre root post eq
    have mem : Act.leave root ∈ before := by rw [eq]; simp
    have no := within _ mem
    cases no

end Kernel.DescribeProof.ReturnVersions
