import Whitefoot.DescribeProof.ReferentVersions.MeasureEdits
import Whitefoot.DescribeProof.Returns.ObservationPassage

/-! # An isolated descriptor through the actual call interval (#2263) -/

namespace Kernel.ReferentVersions

open DescribeProof ClauseReads StateProof

/-- The argument prefix still owes agreement with the machine that
started the call. Recover the window address in the declaring frame,
then compare the actual machines independently of the returned valuation. -/
theorem RowStart.measures_at_call {R : Reader} {src : SourceProgram} {w : Witness R} {permits : HostPermits}
    {env : Env} {start : EntryStart} {received : start.Formed}
    {m now made atEnd : Machine SourcePt} {prior past earlier : List (Machine SourcePt)}
    {s : StrandId} {act : ActId} {g : SourceFn} {body : Body R.BodyTy}
    {f : Frame SourcePt} {strand : Strand SourcePt} {store : Store} {events : List RowEvent}
    {ctl : Control SourcePt} {params : List (RootEntry (R.setting src).toRelSetting)}
    {q : SPt} {pre post : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {st : State (R.setting src)} {a : ArrivalAt (R.setting src)} {v : SValuation}
    (h : DescribePremises w permits src env start received) (covered : StepStaysCovered)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (row : FnRow R w src g body) (hg : g ∈ (R.source src).fns) (name : (SPt.of f.point).fn = g.name)
    (history : (now :: past) <:+ (m :: prior))
    (call : CallRow R src past s act made earlier f strand store events ctl)
    (ends : CallEnds R src (now :: past) s made earlier f store events params atEnd ctl)
    (into : SymCode.into (R.symbolic src) q = .continuation (SPt.of f.point) pre info post)
    (formed : info.argumentsFormed (st.applyAll pre) = true)
    (passed : ReturnArgs (R.setting src) (st.applyAll pre) info v params)
    (S : RowStart (knownOf R src g) body act (st.applyAll pre) a)
    (entry : a.entry = (R.reading src made earlier s f).entry)
    (windows : ∀ r d z keys, (st.applyAll pre).formal? r = some d → a.capture d = some (.ref z keys) →
      ∀ e ∈ body.row, e.cat = .writes → e.path.param = d.parameter →
      (∃ i, RowStep.measure i ∈ e.path.steps) →
      (∀ other ∈ body.row, other.cat = .writes → other.path.param = d.parameter →
        other.path.below <+: e.path.below → other.path.below = e.path.below) →
      ∃ c : Place, ∃ j t, z.below e.path.below = c.below [j] ∧ j ≠ Layout.slots ∧
        (d.parameter, t, .ref) ∈ body.params ∧ (∀ x, z.root ≠ .constant x) ∧
        (∀ rt, RowEdit.addressTy (R.cells src) a.entry rt z = some t →
          FitsBelow (R.cells src) a.entry rt z →
          ∃ b u, RowEdit.addressTy (R.cells src) a.entry rt c = some b ∧ (R.cells src).elem b = some u) ∧
        ownedAt a.store (c.below [j]) = ownedAt made.store (c.below [j])) :
    MeasuresKeptAtReturn body.row (st.applyAll pre) info v a atEnd.store := by
  intro r d z keys formal cap e mem write param measured isolated p listed below
  have refs : info.refs ≠ [] := by
    intro empty
    rw [InPlaceCalls.places_none (st := st.applyAll pre) empty] at listed
    cases listed
  obtain ⟨c, j, t, word, slot, parameter, fixed, address, kept⟩ :=
    windows r d z keys formal cap e mem write param measured isolated
  have tail : past <:+ prior := List.suffix_of_suffix_length_le
    ((List.suffix_cons _ _).trans history) (List.suffix_cons _ _) (by
      have := history.length_le
      simpa only [List.length_cons, Nat.succ_le_succ_iff] using this)
  have lands := h.lands free so.execution
  have root := (S.saved r d (S.formal formal)).trans cap
  rw [entry] at root
  obtain ⟨W, first, before, begins, saved, rfl, rfl, origin, _, _⟩ :=
    origin_at_call lands covered so history call root
  have atCall := call.before.trans tail
  have same := origin.body_eq h covered free so atCall begins call.ready call.own hg name row
  subst body
  have runs := lands.earlier so.execution (begins.sub.trans atCall)
  have apart := S.apart
  rw [saved] at root
  rw [entry, saved] at address apart
  have binding := origin.written_address runs.source runs.owned.2.agree (CountRows.cells_lawful runs.source)
    parameter mem param write root fixed
  obtain ⟨b, u, addr, elem⟩ := address _ binding.1 binding.2
  have eqRoot : z.root = c.root := congrArg Place.root word
  have window : SupportWindow W c j b := by
    refine ⟨by rw [← eqRoot]; exact origin.old, ?_, ⟨u, elem⟩, slot⟩
    intro y chosen
    exact isolated_parent (keys := keys) (e := e) (z := z) apart (by rw [param]; exact root) mem word
      (fun f hf cat name => isolated f hf cat (name.trans param))
      ⟨y, origin.chosen y chosen, ov_covers_refl y⟩
  have sameWord := support_machine_end (lands.suffix so.execution history)
    (execution_suffix _ now past so.execution history)
    (fun k l seg => direct_before lands covered so k l (seg.trans tail))
    (so.calls made ((atCall.trans (List.suffix_cons _ _)).subset List.mem_cons_self))
    origin window (fun x => by rw [← eqRoot]; exact fixed x) addr call ends into formed passed refs
  rw [word] at below
  obtain ⟨suffix, rfl⟩ := covers_split below
  rw [ownedAt_suffix, ownedAt_suffix, sameWord, kept]

end Kernel.ReferentVersions
