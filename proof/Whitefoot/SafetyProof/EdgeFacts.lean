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

/-- Each machine of a history with its own past, from the strict predecessors of
the newest and the newest. -/
theorem ViewedEdges.everywhere {view : Machine SourcePt → Machine SourcePt} {start : EntryStart}
    {received : start.Formed} {env : Env} {m : Machine SourcePt} {xs : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: xs))
    (past : Before (R.started src start received) env
      (Histories (R.started src start received) env (ViewedEdges R src track view)) m)
    (now : ViewedEdges R src track view m xs) :
    ∀ u ys, (u :: ys) <:+ m :: xs → ViewedEdges R src track view u ys := by
  obtain ⟨n, ms, run, last, hist⟩ : ∃ n ms, RunTo (R.started src start received) env ms n ∧ ms n = m ∧
      prior ms n = xs := ⟨_, indexed ex⟩
  subst last hist
  intro u ys sub
  obtain ⟨k, le, rfl, rfl⟩ := SelectedPrefix.suffix sub
  rcases Nat.lt_or_eq_of_le le with lt | rfl
  · exact past.along run lt
  · exact now

/-- A walk that ends at a machine is a path of edges, from what each machine of
its history gives. -/
theorem EdgeFacts.pathOn (view : Machine SourcePt → Machine SourcePt)
    (rules : MeasureRules R src) {start : EntryStart} {received : start.Formed} {env : Env}
    {m : Machine SourcePt} {xs : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: xs)) (none_ : NoneTaken m)
    (each : ∀ u ys, (u :: ys) <:+ m :: xs → ViewedEdges R src track view u ys)
    {s : StrandId} {act : ActId} {p : SPt} {a : ArrivalAt (R.setting src)}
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
    exact each _ _ (prior_suffix ms le)
  refine walkPath (x := x) view facts rules ?_
  change R.Walked src s act (view (ms n) :: ((List.range n).reverse.map ms).map view) p a cond
  rw [range_prior]
  exact walk

/-- `EdgeFacts.pathOn`, from what each strictly earlier machine gives on each of
its histories. -/
theorem EdgeFacts.pathIn (view : Machine SourcePt → Machine SourcePt)
    (rules : MeasureRules R src) {start : EntryStart} {received : start.Formed} {env : Env}
    {m : Machine SourcePt} {xs : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: xs)) (none_ : NoneTaken m)
    (past : Before (R.started src start received) env
      (Histories (R.started src start received) env (ViewedEdges R src track view)) m)
    (now : ViewedEdges R src track view m xs) {s : StrandId} {act : ActId} {p : SPt} {a : ArrivalAt (R.setting src)}
    {cond : SValuation → Prop} (walk : R.Walked src s act (view m :: xs.map view) p a cond) :
    ∃ inside, StatePath (R.symbolic src) (R.derives src) (track act).row act ((track act).live a) inside p a cond :=
  EdgeFacts.pathOn view rules ex none_ (ViewedEdges.everywhere ex past now) walk

/-- The edges to the newest machine's arrivals keep what a run keeps
(`EdgesSeen`). A walk that ends where an edge begins is a path, and the edge
goes on with its own evidence, so the state at the arrival it reaches covers it.
Nothing here says so beforehand, of that arrival or of a run to it. -/
theorem EdgeFacts.seenOn (view : Machine SourcePt → Machine SourcePt)
    (rules : MeasureRules R src) (sound : DerivesSound (R.setting src) (R.derives src)) {start : EntryStart}
    {received : start.Formed} {env : Env} {m : Machine SourcePt} {xs : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: xs)) (none_ : NoneTaken m)
    (each : ∀ u ys, (u :: ys) <:+ m :: xs → ViewedEdges R src track view u ys) :
    EdgesSeen R src (view m) (xs.map view) := by
  intro s f ready arrives p q a b before after walk step way run
  obtain ⟨t, atQ, _⟩ := (acceptedTransfersFormed R src rules.accepts rules.reads rules.laws).state q b after run
  obtain ⟨n, ms, run, last, hist⟩ : ∃ n ms, RunTo (R.started src start received) env ms n ∧ ms n = m ∧
      prior ms n = xs := ⟨_, indexed ex⟩
  subst last hist
  let x : MeasureHistory R src := ⟨start, received, env, ms, n, run, none_, s, f.readAct⟩
  have hist : x.past x.n = prior ms n := range_prior ms n
  have facts : ∀ k ≤ x.n, EdgeFacts R src track (view (x.ms k)) ((x.past k).map view) := by
    intro k le
    change EdgeFacts R src track (view (ms k)) (((List.range k).reverse.map ms).map view)
    rw [range_prior]
    exact each _ _ (prior_suffix ms le)
  obtain ⟨_, path⟩ := walkPath_edge (x := x) view facts rules (by rw [hist]; exact walk) (f := f) ready
    (by rw [hist]; exact arrives) rfl step (by rw [hist]; exact way) atQ
  obtain ⟨st, v, record⟩ := path.record (rules.code sound)
  exact ⟨st, v, record.lookup, record.measured⟩

/-- `EdgeFacts.seenOn`, from what each strictly earlier machine gives on each of
its histories. -/
theorem EdgeFacts.seen (view : Machine SourcePt → Machine SourcePt)
    (rules : MeasureRules R src) (sound : DerivesSound (R.setting src) (R.derives src)) {start : EntryStart}
    {received : start.Formed} {env : Env} {m : Machine SourcePt} {xs : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: xs)) (none_ : NoneTaken m)
    (past : Before (R.started src start received) env
      (Histories (R.started src start received) env (ViewedEdges R src track view)) m)
    (now : ViewedEdges R src track view m xs) : EdgesSeen R src (view m) (xs.map view) :=
  EdgeFacts.seenOn view rules sound ex none_ (ViewedEdges.everywhere ex past now)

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
