import Whitefoot.SafetyProof.SelectedPrefix
import Whitefoot.OwnProofs.Arrivals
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

namespace Realized

variable {C P T : Type} [Code C P] [DecidableEq T] {Q : Realized C P T}
  {ms : Nat → Machine P} {ss : Nat → StepSource} {n i : Nat}

structure LandedOn (Q : Realized C P T) (ms : Nat → Machine P) (ss : Nat → StepSource) (n : Nat) : Prop where
  arrived : Q.ArrivedOn ms ss n
  facts : ∀ j, j < n → Q.SourceFacts (ms j)
  arrivals : ∀ j, j ≤ n → Q.Arrival (ms j)
  entries : ∀ j, j ≤ n → Q.EntryNodes (ms j)

theorem LandedOn.cut (h : Q.LandedOn ms ss n) (le : i ≤ n) : Q.LandedOn ms ss i :=
  ⟨h.arrived.cut le, fun _ lt => h.facts _ (Nat.lt_of_lt_of_le lt le),
    fun _ upto => h.arrivals _ (Nat.le_trans upto le), fun _ upto => h.entries _ (Nat.le_trans upto le)⟩

theorem LandedOn.count (h : Q.LandedOn ms ss n) (live : (ms n).ended = none) :
    StrandCount.Count Q (fun _ => 0) (ms n) := by
  rcases (h.arrivals n (Nat.le_refl _)).balance with count | done
  · exact count
  · simp [live] at done

end Realized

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

/-- Launch freedom reads no valuation. Range counts are separate from
the handle counts supplied by the ownership arrivals. -/
structure LandsOn (w : Witness R) (permits : HostPermits) (src : SourceProgram) (env : Env)
    (start : EntryStart) (received : start.Formed) (ms : Nat → Machine SourcePt)
    (ss : Nat → StepSource) (n : Nat) : Prop extends StaticPremises w permits src env start received where
  landed : (w.realized src env start received).LandedOn ms ss n
  launchFree : PlainPoints.LaunchFree (R.started src start received) env (ms n)
  counted : ∀ i, i ≤ n → ∀ p h, (ms i).store.get? p = some h → h.counted

namespace LandsOn

variable (h : LandsOn w permits src env start received ms ss n)
include h

theorem cut (le : i ≤ n) : LandsOn w permits src env start received ms ss i := by
  refine ⟨h.toStaticPremises, h.landed.cut le, ?_, fun _ upto => h.counted _ (Nat.le_trans upto le)⟩
  rintro u ⟨reach, v, s, step, rest⟩
  have path : Reaches (R.started src start received) env (ms i) (ms n) :=
    h.landed.arrived.path.run.reaches le (Nat.le_refl _)
  exact h.launchFree u ⟨reach, v, s, step, rest.trans path⟩

theorem earlier (sub : (m :: xs) <:+ prior ms n) :
    ∃ i < n, m = ms i ∧ xs = prior ms i ∧ LandsOn w permits src env start received ms ss i ∧
      (w.realized src env start received).RealizesAt m ∧ (w.realized src env start received).SourceFacts m ∧
      (w.realized src env start received).Carries m (ss i) (ms (i + 1)) := by
  obtain ⟨i,lt,rfl,rfl⟩ := SelectedPrefix.strictSuffix sub
  exact ⟨i, lt, rfl, rfl, h.cut (Nat.le_of_lt lt), h.landed.arrived.rows i lt, h.landed.facts i lt,
    h.landed.arrived.edges i lt⟩

theorem suffix (sub : (m :: xs) <:+ ms n :: prior ms n) :
    ∃ i ≤ n, m = ms i ∧ xs = prior ms i ∧ LandsOn w permits src env start received ms ss i := by
  obtain ⟨i,le,rfl,rfl⟩ := SelectedPrefix.suffix sub
  exact ⟨i, le, rfl, rfl, h.cut le⟩

theorem source : ∀ s act made earlier g strand store events c,
    CallRow R src (prior ms n) s act made earlier g strand store events c → R.InSource src g.point := by
  intro s act made earlier g strand store events c row
  obtain ⟨i, _, eq, _, atRow, realized, _, _⟩ := h.earlier row.before
  subst made
  obtain ⟨live, st, found, _, pending, mode, rest⟩ := row.ready
  apply SiteCode.has_of_ran h.contexts.sites _ row.row
  exact plainPoints_running (c := R.started src start received) (sourceJudged h.accepts) h.contexts.sites
    (sitesFollow_of_formed h.contexts.sites) h.rows.texts h.rows.once atRow.launchFree
    (PlainPoints.launchFreeAt_of_rows realized.rows) (s := s) (st := st)
    ⟨atRow.landed.arrived.path.reaches, live, found, pending, mode, rest⟩

theorem stored : ∀ u ∈ ms n :: prior ms n, ∀ p x, u.store.get? p = some x → x.counted := by
  intro u mem
  obtain ⟨_, _, eq⟩ := List.append_of_mem mem
  obtain ⟨i, le, rfl, _, _⟩ := h.suffix ⟨_, eq.symm⟩
  exact h.counted i le

end LandsOn

end Kernel
