import Whitefoot.SafetyProof.SelectedPrefix
import Whitefoot.OwnProofs.Arrivals
import Whitefoot.OwnProofs.WholeRuns
import Whitefoot.DescribeProof.Prefix

/-! # The ownership evidence of a Reader execution

A suffix of the newest-first list identifies an earlier turn, including
its own prior list. The last turn has arrived but need not have run a row.
-/

namespace Kernel

open PrefixInduction ReadyArrivalsProof DescribeProof

namespace SelectedPrefix

variable {P : Type} {ms : Nat → Machine P} {m : Machine P} {xs : List (Machine P)} {n : Nat}

theorem strictSuffix (sub : (m :: xs) <:+ prior ms n) :
    ∃ i < n, m = ms i ∧ xs = prior ms i := by
  induction n with
  | zero => have := sub.length_le; simp [prior] at this
  | succ n ih =>
    rw [prior] at sub
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · obtain ⟨a,b⟩ := List.cons.inj eq
      exact ⟨n, Nat.lt_succ_self _, a, b⟩
    · obtain ⟨i,lt,a,b⟩ := ih shorter
      exact ⟨i, Nat.lt_succ_of_lt lt, a, b⟩

theorem suffix (sub : (m :: xs) <:+ ms n :: prior ms n) :
    ∃ i ≤ n, m = ms i ∧ xs = prior ms i := by
  rcases List.suffix_cons_iff.mp sub with eq | shorter
  · exact ⟨n, Nat.le_refl _, List.cons.inj eq⟩
  · obtain ⟨i,lt,a,b⟩ := strictSuffix shorter
    exact ⟨i, Nat.le_of_lt lt, a, b⟩

end SelectedPrefix

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env}
  {start : EntryStart} {received : start.Formed} {ms : Nat → Machine SourcePt} {ss : Nat → StepSource}
  {n i : Nat} {m : Machine SourcePt} {xs : List (Machine SourcePt)}

/-- The two readings share one assignment. This does not change the
reader, any layout or the targets supplied by the witness. -/
def Witness.withValues (w : Witness R) (v : Machine SourcePt → Frame SourcePt → Valuation) : Witness R :=
  { w with ownVal := v, callVal := v }

theorem Witness.chooseOn (w : Witness R) (path : SelectedPrefix (R.started src start received) env ms ss n)
    (values : Nat → Frame SourcePt → Valuation) :
    ∃ v, ∀ i ≤ n, ((w.withValues v).realized src env start received).val (ms i) = values i ∧
      ((w.withValues v).realization src).val (ms i) = values i := by
  obtain ⟨v, atTurn⟩ := ArrivalValues.oneRun path.run values
  exact ⟨v, fun i le => ⟨atTurn i le, atTurn i le⟩⟩

/-- An edge of the chosen prefix, including its actual source. -/
def SelectedPrefix.Edge {P : Type} (ms : Nat → Machine P) (ss : Nat → StepSource) (n : Nat)
    (u : Machine P) (src : StepSource) (v : Machine P) : Prop :=
  ∃ j < n, u = ms j ∧ src = ss j ∧ v = ms (j + 1)

end Kernel

namespace Kernel.Realized

variable {C P T : Type} [Code C P] {Q : Realized C P T}
  {ms : Nat → Machine P} {ss : Nat → StepSource} {n i j : Nat}
  {u v : Machine P} {src : StepSource}

/-- The machine's own activation order and points, with just the
edges of this particular prefix available to the ownership induction. -/
def selected (Q : Realized C P T) (ms : Nat → Machine P) (ss : Nat → StepSource) (n : Nat) :
    SeqRun C P T :=
  { Q.run with Goes := SelectedPrefix.Edge ms ss n }

namespace Selected

variable (path : SelectedPrefix Q.code Q.env ms ss n)
include path

theorem actual (edge : (Q.selected ms ss n).Goes u src v) :
    stepAt Q.code Q.env u src = some v := by
  obtain ⟨k, lt, rfl, rfl, rfl⟩ := edge
  exact path.taken k lt

theorem sound : (Q.selected ms ss n).Sound := by
  refine ⟨⟨⟨fun _ _ _ lt _ => lt⟩, ⟨fun _ _ no => (by cases no), fun _ no => (by cases no), rfl,
    fun _ no => (by cases no)⟩, fun _ _ _ _ _ _ _ _ _ _ _ _ same _ _ _ _ _ _ => same⟩, ?_⟩
  intro m _
  exact ⟨⟨fun _ _ => rfl, .inl (fun _ _ _ _ _ => rfl)⟩, fun _ _ goes => .honest (actual path goes)⟩

theorem reaches (here : (Q.selected ms ss n).At u) : Q.run.At u := by
  apply run_at.mpr
  have chain : StepPath (SelectedPrefix.Edge ms ss n) (Machine.start Q.code) u := here.2
  clear here
  generalize Machine.start Q.code = a at chain ⊢
  induction chain with
  | refl => exact .refl _
  | step _ _ _ s first _ ih => exact .step _ _ _ s (actual path first) ih

theorem atTurn (le : i ≤ n) : (Q.selected ms ss n).At (ms i) := by
  induction i with
  | zero =>
    rw [path.start]
    exact ⟨sound path, .refl _⟩
  | succ i ih => exact (ih (Nat.le_of_lt le)).tail (src := ss i) ⟨i, le, rfl, rfl, rfl⟩

/-- A path ending at turn i can only have started at an earlier or equal
turn. In the step case both indices of the intermediate machine agree. -/
theorem before (le : i ≤ n) (rest : (Q.selected ms ss n).Passes u (ms i)) :
    ∃ k ≤ i, u = ms k := by
  change StepPath (SelectedPrefix.Edge ms ss n) u (ms i) at rest
  generalize eq : ms i = b at rest
  induction rest with
  | refl => exact ⟨i, Nat.le_refl _, eq.symm⟩
  | step a b d s first _ ih =>
    obtain ⟨j, lt, rfl, rfl, rfl⟩ := first
    obtain ⟨k, hk, same⟩ := ih eq
    have pos := ArrivalValues.index_eq path.run (Nat.le_trans hk le) lt same
    exact ⟨j, by omega, rfl⟩

theorem crossed (le : i ≤ n) (h : (Q.selected ms ss n).Crossed (ms i) u src v) :
    SelectedPrefix.Edge ms ss i u src v := by
  obtain ⟨_, ⟨j, lt, rfl, rfl, rfl⟩, rest⟩ := h
  obtain ⟨k, hk, same⟩ := before path le rest
  have pos := ArrivalValues.index_eq path.run (Nat.le_trans hk le) lt same
  exact ⟨j, by omega, rfl, rfl, rfl⟩

theorem segment (lo : j ≤ i) (hi : i ≤ n) : (Q.selected ms ss n).Passes (ms j) (ms i) := by
  induction i with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero lo
    exact .refl _
  | succ i ih =>
    rcases Nat.lt_or_eq_of_le lo with lt | rfl
    · exact StepPath.tail (src := ss i) (ih (Nat.le_of_lt_succ lt) (Nat.le_of_lt hi)) ⟨i, hi, rfl, rfl, rfl⟩
    · exact .refl _

theorem crossed_iff (le : i ≤ n) :
    (Q.selected ms ss n).Crossed (ms i) u src v ↔ SelectedPrefix.Edge ms ss i u src v := by
  refine ⟨crossed path le, ?_⟩
  rintro ⟨j, lt, rfl, rfl, rfl⟩
  have hj := Nat.lt_of_lt_of_le lt le
  exact ⟨atTurn path (Nat.le_of_lt hj), ⟨j, hj, rfl, rfl, rfl⟩, segment path lt le⟩

theorem strict (le : i ≤ n) (h : (Q.selected ms ss n).StrictlyBefore (ms i) u) :
    ∃ j < i, u = ms j := by
  obtain ⟨here, v, s, first, rest⟩ := h
  obtain ⟨j, lt, eq, _⟩ := crossed path le (src := s) (v := v) ⟨here, first, rest⟩
  exact ⟨j, lt, eq⟩

theorem running {s : StrandId} {st : Strand P} {f : Frame P}
    (h : (Q.selected ms ss n).Running u s st f) : Q.run.Running u s st f :=
  ⟨⟨reaches path h.1.1, rfl, run_calm⟩, h.2⟩

variable [PointReading P] [DecidableEq T]

theorem row (free : Q.MemberFree)
    (rows : RowsRealizeAt Q.code Q.env Q.tc Q.pr Q.prog Q.nodeOf Q.val u)
    (walks : CreationsWalkAt Q.code Q.env Q.tc Q.prog Q.nodeOf u)
    (host : HostValuesFitAt Q.code Q.env Q.tc Q.pr Q.prog Q.nodeOf Q.val u) :
    (Q.selected ms ss n).RealizesAt u := by
  have h := run_realizesAt free rows walks host
  exact ⟨fun s st f r => h.rows s st f (running path r),
    fun s st f a b c d e g k r => h.walks s st f a b c d e g k (running path r),
    fun s st f a b c d e g k r => h.values s st f a b c d e g k (running path r)⟩

theorem carries (free : Q.MemberFree)
    (kept : CapturesKeptOn Q.code Q.env Q.tc Q.pr Q.prog Q.nodeOf Q.val u v src) :
    (Q.selected ms ss n).Carries u src v :=
  fun t t' st st' g g' here active edge =>
    run_capturesKeptOn free kept t t' st st' g g' (reaches path here) active (actual path edge)

end Selected
end Kernel.Realized
