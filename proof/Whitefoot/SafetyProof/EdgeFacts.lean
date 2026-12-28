import Whitefoot.SafetyProof.PrefixInduction
import Whitefoot.SafetyProof.WalkPath

/-! # What the edges to a machine's arrivals give, one machine after the other

`EdgeFacts` is what the last machine of one history says of the edges on the way to its
arrivals. An induction over the strict predecessors has it at each earlier
machine of the same history, so a walk that ends at the newest machine is a
path of edges with their own evidence (`EdgeFacts.path`). -/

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

/-- What `MeasureSteps` takes at one turn, of every activation, where `row`
gives the effect row of each. -/
structure EdgeFacts (R : Reader) (src : SourceProgram) (row : ActId → List RowEntry) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) : Prop where
  reads : InvariantReads R src m prior
  joins : JoinsEnter R src m prior
  iterates : IterationKeeps R src m prior
  acts : ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f → ∀ p a before st, R.stateAt src p = some st →
    ∀ acts mid out, ActsTaken (R.setting src) st acts a mid before out →
    ∀ q b after, FormsProof.Arriving (R.symbolic src) (R.derives src) p acts st mid out q b after →
      R.OnTheWay src m prior s f p a before q b after → ActsSupport (row f.readAct) f.readAct st acts a before
  enterCuts : ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f → ∀ p a before st, R.stateAt src p = some st →
    ∀ acts mid out, ActsTaken (R.setting src) st acts a mid before out →
    ∀ q h, SymCode.into (R.symbolic src) q = .header p acts h →
      R.OnTheWay src m prior s f p a before q mid (FromHeader (st.applyAll acts) (st.applyAll acts) h mid out) →
      ∀ u, out u → CoversUnder (R.setting src) (st.applyAll acts) mid u →
        HeaderCuts (row f.readAct) (st.applyAll acts) (st.applyAll acts) h (MeasuredPoint.loopStates R src q) mid u
  nextCuts : ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f → ∀ p a before st, R.stateAt src p = some st →
    ∀ acts mid out, ActsTaken (R.setting src) st acts a mid before out →
    ∀ q e eacts h est, SymCode.into (R.symbolic src) q = .header e eacts h →
      (p, acts) ∈ SymCode.nextInputs (R.symbolic src) q → R.stateAt src e = some est →
      R.OnTheWay src m prior s f p a before q mid (FromHeader (est.applyAll eacts) (st.applyAll acts) h mid out) →
      ∀ u, out u → CoversUnder (R.setting src) (st.applyAll acts) mid u →
        HeaderCuts (row f.readAct) (est.applyAll eacts) (st.applyAll acts) h (MeasuredPoint.loopStates R src q) mid u
  returned : ∀ s act p a before st, R.Walked src s act (m :: prior) p a before →
    stateAt (R.symbolic src) (R.derives src) p = some st →
    ∀ a1 args a2 q b out, SymReturn (R.symbolic src) (R.derives src) p a before a1 args a2 q b out →
      R.CallEnded src s act (m :: prior) p q a a1 args a2 →
    ∀ pre info post, SymCode.into (R.symbolic src) q = .continuation p pre info post →
      ActsSupport (row act) act st pre a before ∧
      ∀ u params result, args u → CoversUnder (R.setting src) (st.applyAll pre) a1 u →
        CallReturned (R.setting src) (st.applyAll pre) info u a1 a2 params result →
        ReturnCuts (row act) (st.applyAll pre) info u a1 a2 ∧
        ActsSupport (row act) act (callContinuation (R.setting src) (st.applyAll pre) info) post a2
          (FromCall (st.applyAll pre) info a1 a2 result.held args)

variable {row : ActId → List RowEntry}

theorem EdgeFacts.steps {x : MeasureHistory R src} (facts : ∀ k ≤ x.n, EdgeFacts R src row (x.ms k) (x.past k)) :
    MeasureSteps x (row x.act) where
  reads k le := (facts k le).reads
  joins k le := (facts k le).joins
  iterates k le := (facts k le).iterates
  acts := by
    intro k le f ready arrives same
    have h := (facts k le).acts _ f ready arrives
    rw [same] at h
    exact h
  enterCuts := by
    intro k le f ready arrives same
    have h := (facts k le).enterCuts _ f ready arrives
    rw [same] at h
    exact h
  nextCuts := by
    intro k le f ready arrives same
    have h := (facts k le).nextCuts _ f ready arrives
    rw [same] at h
    exact h
  returned k le := (facts k le).returned x.strand x.act

/-- A walk that ends at a machine is a path of edges, from what each strictly
earlier machine of its history gives and what this one does. -/
theorem EdgeFacts.path (rules : MeasureRules R src) {start : EntryStart} {received : start.Formed} {env : Env}
    {m : Machine SourcePt} {xs : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: xs)) (none_ : NoneTaken m)
    (past : Before (R.started src start received) env
      (Histories (R.started src start received) env (EdgeFacts R src row)) m)
    (now : EdgeFacts R src row m xs) {s : StrandId} {act : ActId} {p : SPt} {a : ArrivalAt (R.setting src)}
    {cond : SValuation → Prop} (walk : R.Walked src s act (m :: xs) p a cond) :
    ∃ inside, StatePath (R.symbolic src) (R.derives src) (row act) act inside p a cond := by
  obtain ⟨n, ms, run, last, hist⟩ : ∃ n ms, RunTo (R.started src start received) env ms n ∧ ms n = m ∧
      prior ms n = xs := ⟨_, indexed ex⟩
  subst last hist
  let x : MeasureHistory R src := ⟨start, received, env, ms, n, run, none_, s, act⟩
  have facts : ∀ k ≤ x.n, EdgeFacts R src row (x.ms k) (x.past k) := by
    intro k le
    change EdgeFacts R src row (ms k) ((List.range k).reverse.map ms)
    rw [range_prior]
    rcases Nat.lt_or_eq_of_le le with lt | eq
    · exact past.along run lt
    · obtain rfl : k = n := eq
      exact now
  refine (EdgeFacts.steps facts).path rules ?_
  change R.Walked src s act (ms n :: (List.range n).reverse.map ms) p a cond
  rw [range_prior]
  exact walk

end Kernel.StateProof
