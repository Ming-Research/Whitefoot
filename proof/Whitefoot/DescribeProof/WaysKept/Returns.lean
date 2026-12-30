import Whitefoot.ConcurrencyProof.MemberPlaceFrame
import Whitefoot.DescribeProof.WaysKept.Callers
import Whitefoot.DescribeProof.WaysKept.CallActs
import Whitefoot.DescribeProof.WaysKept.Operands
import Whitefoot.DescribeProof.WaysKept.Paths
import Whitefoot.DescribeProof.WaysKept.Returned
import Whitefoot.DescribeProof.ClauseReads.Joined
import Whitefoot.DescribeProof.ClauseReads.Return
import Whitefoot.DescribeProof.EdgeBegins
import Whitefoot.DescribeProof.InPlaceCalls
import Whitefoot.StateRowsProof

/-!
# What a call leaves of the ways of its caller's references (#2136)

The arrival after a call that ran a body has, at each place the call writes,
what the machine in which it ended holds, and elsewhere what the arrival before
it had. So the head of a value above a place a reference holds is told by two
readings: where a written place covers the value, by the machine that made the
call and the one in which it ended, between which no such value changes its head
while the reference stays valid (`called_heads`); elsewhere by `head_unwritten`.
A call that passes no reference writes no place (`unwritten_heads`).
-/

namespace Kernel
namespace WaysKept

open DescribeProof DescribeProof.Formed StateProof.Extend StepHeads

/-! ## The places a reference holds -/

/-- The places a value holds are its targets, where it has any place. -/
theorem held_targets {h : Held} {z : Place} (mem : z ∈ heldPlaces h ++ h.support.places) : h.targets = some (heldPlaces h) := by
  cases h with
  | owned w => cases mem
  | ref _ _ => rfl
  | range _ _ _ => rfl

/-- A place that covers another is above it. -/
theorem covers_lt {d z : Place} (above : d.covers z = true) (ne : d ≠ z) : d.path.length < z.path.length := by
  obtain ⟨root, pre⟩ := ov_covers_iff.mp above
  rcases Nat.lt_or_ge d.path.length z.path.length with lt | ge
  · exact lt
  · refine absurd ?_ ne
    have same := pre.eq_of_length_le ge
    cases d
    cases z
    simp only at root same
    subst root same
    rfl

/-- What two stores hold at a place they hold at each place below it. -/
theorem get_below {s t : Store} {w d : Place} (same : t.get? w = s.get? w) (above : w.covers d = true) :
    t.get? d = s.get? d := by
  obtain ⟨root, rest, path⟩ := ov_covers_iff.mp above
  have at_ : d = ⟨w.root, w.path ++ rest⟩ := by
    cases d
    simp only at root path
    rw [root, path]
  rw [at_]
  exact PlaceFrame.get?_below (r := w.root) (l := w.path) same rest

/-! ## A call that passes no reference -/

theorem unwritten_heads {σ : StateSetting} {st : State σ} {info : CallInfo σ} {v : SValuation} {a a' : ArrivalAt σ}
    {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}
    (returned : CallReturned σ st info v a a' params result) (none_ : info.refs = []) {held : Held} :
    HeadsKept a.store a'.store held := by
  intro _ d _ _
  apply head_unwritten returned
  intro w mem
  unfold callPlaces at mem
  rw [writes_none none_] at mem
  cases mem

/-! ## A call that ran a body -/

section Body

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits}

/-- The comparison with the actual end store also holds above a
written place. CallLeaves alone only gives equality below it. -/
theorem body_machine_heads (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    {ms prior : List (Machine SourcePt)} (ex : Execution (R.started src start received) env ms)
    (sub : prior <:+ ms) {s : StrandId}
    {act : ActId} {made : Machine SourcePt} {earlier : List (Machine SourcePt)} {g : Frame SourcePt}
    {strand : Strand SourcePt} {store : Store} {events : List RowEvent} {entry resume : SourcePt}
    {passed : List (String × Held)} {dests : List Place}
    (row : CallRow R src prior s act made earlier g strand store events (.call entry passed dests resume))
    {top : Frame SourcePt} {rs : List Owned} {atEnd : Machine SourcePt}
    (ends : CalleeEnds R src prior s act earlier top rs atEnd)
    {a a1 a2 : ArrivalAt (R.setting src)} (from_ : a.store = made.store)
    {st : State (R.setting src)} {before : List (Act (R.setting src))}
    {inputs args : SValuation → Prop} (taken : ActsTaken (R.setting src) st before a a1 inputs args)
    (wf : WF st) (formed : st.actsFormed before = true) (reads : ArgumentActs before)
    {v : SValuation} (admits : args v) (covers : CoversUnder (R.setting src) (st.applyAll before) a1 v)
    (history : a2.history = R.history src atEnd.trace)
    {root ver : String} {held : Held} (mem : (root, ver) ∈ (st.applyAll before).roots)
    (place : a1.place root = some (.binding act root)) (holds : a1.store.get? (.binding act root) = some held)
    (valid1 : (R.setting src).refValid a1.history (.binding act root) = true)
    (valid2 : (R.setting src).refValid a2.history (.binding act root) = true)
    : HeadsKept a1.store atEnd.store held := by
  intro z d above at_
  have mem' : z ∈ heldPlaces held ++ held.support.places := List.mem_append.mpr (at_.imp_left And.left)
  have refers := held_targets mem'
  obtain ⟨before_, _, heads⟩ := binding_before h.laws taken wf formed reads ⟨v, admits, covers⟩
    mem place holds refers valid1
  rw [from_] at before_ heads
  have atRoot : made.store.root? (.binding act root) = some held := before_
  have still : refValid atEnd.trace (.binding act root) = true := by
    rw [← (h.validity atEnd.trace _).1, ← history]
    exact valid2
  have ended := called_heads h free ex sub row ends atRoot refers still above
    (at_.imp_left fun ⟨hz, ne⟩ => ⟨hz, covers_lt above ne⟩)
  exact (heads z mem' d above).symm.trans ended

/-- The value above each target, and at or above each range base and
selecting set, keeps its head across a call that ran a body. -/
theorem body_heads (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    {ms prior : List (Machine SourcePt)} (ex : Execution (R.started src start received) env ms)
    (sub : prior <:+ ms) {s : StrandId}
    {act : ActId} {made : Machine SourcePt} {earlier : List (Machine SourcePt)} {g : Frame SourcePt}
    {strand : Strand SourcePt} {store : Store} {events : List RowEvent} {entry resume : SourcePt}
    {passed : List (String × Held)} {dests : List Place}
    (row : CallRow R src prior s act made earlier g strand store events (.call entry passed dests resume))
    {top : Frame SourcePt} {rs : List Owned} {atEnd : Machine SourcePt}
    (ends : CalleeEnds R src prior s act earlier top rs atEnd)
    {a a1 a2 : ArrivalAt (R.setting src)} (from_ : a.store = made.store)
    {st : State (R.setting src)} {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {inputs args : SValuation → Prop} (taken : ActsTaken (R.setting src) st before a a1 inputs args)
    (wf : WF st) (formed : st.actsFormed before = true) (reads : ArgumentActs before)
    {v : SValuation} (admits : args v) (covers : CoversUnder (R.setting src) (st.applyAll before) a1 v)
    {params : List (RootEntry (R.setting src).toRelSetting)} {result : RootEntry (R.setting src).toRelSetting}
    {view : (R.setting src).History}
    (returned : CallReturned (R.setting src) (st.applyAll before) info v a1 { a2 with history := view } params result)
    (history : a2.history = R.history src atEnd.trace)
    (written : ∀ x ∈ callPlaces (R.setting src) (st.applyAll before) info v a1.store,
      a2.store.get? x.2 = atEnd.store.get? x.2)
    {root ver : String} {held : Held} (mem : (root, ver) ∈ (st.applyAll before).roots)
    (place : a1.place root = some (.binding act root)) (holds : a1.store.get? (.binding act root) = some held)
    (valid1 : (R.setting src).refValid a1.history (.binding act root) = true)
    (valid2 : (R.setting src).refValid a2.history (.binding act root) = true)
    {z d : Place} (above : d.covers z = true) (at_ : (z ∈ heldPlaces held ∧ d ≠ z) ∨ z ∈ held.support.places) :
    RowKept.SameHead (a1.store.get? d) (a2.store.get? d) := by
  by_cases over : ∃ x ∈ callPlaces (R.setting src) (st.applyAll before) info v a1.store, x.2.covers d = true
  · obtain ⟨x, hx, cover⟩ := over
    rw [get_below (written x hx) cover]
    exact body_machine_heads h free ex sub row ends (a2 := a2) from_ taken wf formed reads admits covers history
      mem place holds valid1 valid2 z d above at_
  · exact head_unwritten returned fun x hx => Bool.eq_false_iff.2 fun cover => over ⟨x, hx, cover⟩

end Body

end WaysKept
end Kernel
