module

public import Whitefoot.SafetyProof.PrefixInduction
public import Whitefoot.SafetyProof.WalkPath

/-! # What the edges to a machine's arrivals give, one machine after the other

`EdgeFacts` is what the last machine of one history says of the edges on the way to its
arrivals. An induction over the strict predecessors has it at each earlier
machine of the same history, so a walk that ends at the newest machine is a
path of edges with their own evidence (`EdgeFacts.path`). -/

@[expose] public section


namespace Kernel.PrefixInduction
open ReadyArrivalsProof

variable {C P : Type} [Code C P] {c : C} {env : Env} {ms : Nat → Machine P} {n : Nat}

theorem range_prior (ms : Nat → Machine P) (n : Nat) : (List.range n).reverse.map ms = prior ms n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.reverse_append, List.map_append, ih]; rfl

theorem run_reaches (run : RunTo c env ms n) (i : Nat) : ∀ d, i + d ≤ n → Reaches c env (ms i) (ms (i + d))
  | 0, _ => .refl _
  | d + 1, le => by
    obtain ⟨_, step⟩ := run.2 (i + d) (by omega)
    exact (run_reaches run i d (by omega)).tail step

/-- What every strict predecessor has on each of its histories, an earlier
machine of a sequence has on the sequence itself. -/
theorem Before.along {X : Machine P → List (Machine P) → Prop} (run : RunTo c env ms n)
    (past : Before c env (Histories c env X) (ms n)) {k : Nat} (lt : k < n) : X (ms k) (prior ms k) := by
  have short : RunTo c env ms k := ⟨run.1, fun i less => run.2 i (Nat.lt_trans less lt)⟩
  obtain ⟨src, step⟩ := run.2 k lt
  have rest := run_reaches run (k + 1) (n - (k + 1)) (by omega)
  rw [show k + 1 + (n - (k + 1)) = n by omega] at rest
  exact past (ms k) (ms (k + 1)) src (execution_reaches (actual short) _ _ (fromStart_last _ _)) step rest _
    (actual short)

end Kernel.PrefixInduction

namespace Kernel.StateProof
open DescribeProof ReferentVersions PrefixInduction ReadyArrivalsProof

variable {R : Reader} {src : SourceProgram}

variable {track : ActId → FormalTracking}

/-- View each machine of a prefix independently. Only the original
machines are used for reachability, the selected edge and permission. -/
def ViewedEdges (R : Reader) (src : SourceProgram) (track : ActId → FormalTracking)
    (view : Machine SourcePt → Machine SourcePt) (m : Machine SourcePt) (xs : List (Machine SourcePt)) : Prop :=
  EdgeFacts R src track (view m) (xs.map view)

/-- A walk that ends at a machine is a path of edges, from what each strictly
earlier machine of its history gives and what this one does. -/
theorem EdgeFacts.pathIn (view : Machine SourcePt → Machine SourcePt)
    (rules : MeasureRules R src) {start : EntryStart} {received : start.Formed} {env : Env}
    {m : Machine SourcePt} {xs : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: xs)) (none_ : NoneTaken m)
    (past : Before (R.started src start received) env
      (Histories (R.started src start received) env (ViewedEdges R src track view)) m)
    (now : ViewedEdges R src track view m xs) {s : StrandId} {act : ActId} {p : SPt} {a : ArrivalAt (R.setting src)}
    {cond : SValuation → Prop} (walk : R.Walked src s act (view m :: xs.map view) p a cond) :
    ∃ inside, StatePath (R.symbolic src) (R.derives src) (track act).row act ((track act).live a) inside p a cond := by
  obtain ⟨n, ms, run, last, hist⟩ : ∃ n ms, RunTo (R.started src start received) env ms n ∧ ms n = m ∧
      prior ms n = xs := ⟨_, indexed ex⟩
  subst last hist
  let x : MeasureHistory R src := ⟨start, received, env, ms, n, run, none_, s, act⟩
  have facts : ∀ k ≤ x.n, EdgeFacts R src track (view (x.ms k)) ((x.past k).map view) := by
    intro k le
    change EdgeFacts R src track (view (ms k)) (((List.range k).reverse.map ms).map view)
    rw [range_prior]
    rcases Nat.lt_or_eq_of_le le with lt | eq
    · exact past.along run lt
    · obtain rfl : k = n := eq
      exact now
  refine walkPath (x := x) view facts rules ?_
  change R.Walked src s act (view (ms n) :: ((List.range n).reverse.map ms).map view) p a cond
  rw [range_prior]
  exact walk

/-- Specialization for a prefix already in statement names. -/
theorem EdgeFacts.path (rules : MeasureRules R src) {start : EntryStart} {received : start.Formed} {env : Env}
    {m : Machine SourcePt} {xs : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: xs)) (none_ : NoneTaken m)
    (past : Before (R.started src start received) env
      (Histories (R.started src start received) env (EdgeFacts R src track)) m)
    (now : EdgeFacts R src track m xs) {s : StrandId} {act : ActId} {p : SPt} {a : ArrivalAt (R.setting src)}
    {cond : SValuation → Prop} (walk : R.Walked src s act (m :: xs) p a cond) :
    ∃ inside, StatePath (R.symbolic src) (R.derives src) (track act).row act ((track act).live a) inside p a cond := by
  refine EdgeFacts.pathIn (track := track) (s := s) (act := act) id rules ex none_ ?_ ?_ ?_
  · intro u v source reach step rest ys run
    simpa only [ViewedEdges, List.map_id, id_eq] using past u v source reach step rest ys run
  · simpa only [ViewedEdges, List.map_id, id_eq] using now
  · simpa only [List.map_id, id_eq] using walk

end Kernel.StateProof
