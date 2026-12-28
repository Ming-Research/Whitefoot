import Whitefoot.DescribeProof.Entries
import Whitefoot.DescribeProof.Headers.Whole
import Whitefoot.DescribeProof.Rows

/-! # Description at one execution prefix

Histories are newest first. Keep the actual tail when consulting an earlier
call, even when several executions reach the same machine. -/

namespace Kernel.DescribeProof

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
    {m : Machine SourcePt} {prior : List (Machine SourcePt)}

/-- Restrict the strict predecessor hypothesis to actual, nonempty tails. -/
theorem earlier_history {C : Type} [Code C SourcePt] {c : C}
    {X : Machine SourcePt → List (Machine SourcePt) → Prop}
    (ex : Execution c env (m :: prior))
    (past : ∀ u v from_, Reaches c env (Machine.start c) u →
      stepAt c env u from_ = some v → Reaches c env v m → ∀ ys, Execution c env (u :: ys) → X u ys) :
    ∀ u ys, (u :: ys) <:+ prior → X u ys := by
  induction prior generalizing m with
  | nil =>
    intro u ys sub
    cases List.suffix_nil.mp sub
  | cons n rest ih =>
    obtain ⟨⟨from_, step⟩, tail⟩ : (∃ from_, stepAt c env n from_ = some m) ∧
        Execution c env (n :: rest) := ex
    intro u ys sub
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      exact past _ _ _ (newest_reached tail) step (.refl _) _ tail
    · exact ih tail (fun a b fromA reach first path =>
        past a b fromA reach first (path.tail step)) u ys shorter

/-- Earlier descriptions and argument transfers are used at the exact same suffix. -/
theorem prefix_inputs (ex : Execution (R.started src start received) env (m :: prior)) (order : NoneTaken m)
    (past : ∀ u v from_, Reaches (R.started src start received) env (Machine.start (R.started src start received)) u →
      stepAt (R.started src start received) env u from_ = some v →
      Reaches (R.started src start received) env v m → ∀ ys, Execution (R.started src start received) env (u :: ys) →
        R.Described src env start (u :: ys) ∧ CallsTake R src env start u ys) :
    DescribedSoFar (R := R) src env start received m prior ∧
      ∀ n later, (n :: later) <:+ prior → CallsTake R src env start n later := by
  have earlier := earlier_history (X := fun u ys =>
    R.Described src env start (u :: ys) ∧ CallsTake R src env start u ys) ex past
  refine ⟨⟨ex, order, ?_⟩, fun n later sub => (earlier n later sub).2⟩
  intro ms sub
  cases ms with
  | nil => exact True.intro
  | cons n later => exact (earlier n later sub).1

/-- No outgoing row of the newest machine is needed to establish its input. -/
theorem prefix_description (known : CodeKnown R src) (reads : R.Reads src)
    (validity : ReadsTrace (R.setting src) (R.history src))
    (so : DescribedSoFar (R := R) src env start received m prior)
    (calls : ∀ n later, (n :: later) <:+ prior → CallsTake R src env start n later)
    (source : ∀ s act made earlier g strand store events c,
      CallRow R src prior s act made earlier g strand store events c → R.InSource src g.point)
    (counted : ∀ n ∈ m :: prior, ∀ p h, n.store.get? p = some h → h.counted)
    (localReturns : ReturnReadsOf R src (fun callee => R.declaration src callee = none) m prior)
    (externalReturns : ReturnReadsOf R src (fun callee => (R.declaration src callee).isSome = true) m prior)
    (invariants : InvariantReads R src m prior)
    (entries : EntryDescribed R src env start m prior) (store : ReturnKeepsStore R src env start m prior)
    (guarantees : ReturnGivesGuarantees R src env start m prior)
    (inPlace : InPlaceCallDescribed R src env start m prior) (host : HostCallDescribed R src env start m prior)
    (entry : JoinsEnter R src m prior) (further : IterationKeeps R src m prior)
    (back : ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f → ∀ t ends, R.Moment src m prior s f t ends →
      ∀ state : State (R.setting src), ∀ x, BindingBack m f t ends state x)
    (others : OthersKeep R src env m prior) (incoming : ArrivalsReached R src env start m prior)
    (objects : R.ObjectStatesHold src env start (m :: prior)) (sites : SiteStepsTake R src env start m prior) :
    R.DescribedBefore src env start (m :: prior) := by
  have available := readsAtPrefix reads known.laws so.execution counted localReturns externalReturns invariants
  have enters := entersAndReturns source known so available (fun p a inputs run => by
    obtain ⟨st, _, state, _⟩ := known.covered p a inputs run
    exact ⟨st, state⟩) calls entries store guarantees inPlace host
  intro ms sub
  rcases List.suffix_cons_iff.mp sub with rfl | shorter
  · exact describe_incoming known so others incoming objects available enters (joinsTake_of entry further)
      (fun s f ready arrives t ends moment _ valid =>
        moment_from_at validity (back s f ready arrives t ends moment) valid) sites
  · exact so.before ms shorter

end Kernel.DescribeProof
