module

public import Whitefoot.CallProof.HandBackAccess
public import Whitefoot.HandBack

/-!
# A member writing a binding of its starter

The beginning relates the starter's earlier step to the child's later
access. Node coverage also requires the node to run for the activation
whose row is being checked. That relation goes down the launch chain.
-/

@[expose] public section


namespace Kernel.CallProof

variable {C P T K : Type} [Code C P] {c : C} {env : Env} {ms : Nat → Machine P}
  {prog : Prog T K} {r : Realization T P} {p j t : Nat} {x d : ActId}
  {s : StrandId} {st : Strand P} {g : Frame P}

/-- Every frame running a node for an activation descends from it. -/
theorem runsFor_begun (runs : RunsFor c env prog r ms p x d) :
    BegunFrom c env ms p x d := by
  induction runs with
  | self => exact .self
  | member _ begins lt _ _ ih => exact .step ih begins lt

/-- At the actual launch the starter satisfies the earlier-beginning
case of Executing. Its node cannot serve as the child's own node.
The child's access to that binding is local at the starter. -/
theorem handBack_starter (run : RunTo c env ms p) (lt : t < p)
    (begins : BeginsAt c env (ms j) s st g (ms (j + 1)) x) (early : j < t)
    {q : Place} {key : String} (target : q.root = .binding g.act key)
    (plain : ¬ CopyRoot q.root) (strand : StrandId) :
    PassedTo c env r ms p x t q ∧
    ¬ PassedTo c env r ms p g.act t q ∧
    Executing c env ms p g.act j s st g t strand x ∧
    ¬ RunsFor c env prog r ms p x g.act := by
  have outside : ¬ BegunFrom c env ms p x g.act := fun below =>
    begun_after run begins (Nat.lt_trans early lt) below (running_allocated begins.running)
  exact ⟨⟨plain, .inl ⟨_, _, target, outside⟩⟩, fun h => h.not_own target .self,
    .inr ⟨early, .inl ⟨x, begins, .self⟩⟩, fun h => outside (runsFor_begun h)⟩

section Steps

variable {owner : String → ActId} {reach : StrandReach} {names : List String}
  {initial final : Store} {acc evs : List RowEvent} {a : Access} {key : String}

private theorem more_records (steps : HandBack.Steps x owner reach names initial acc final evs) :
    ∃ tail, evs = acc ++ tail := by
  induction steps with
  | done => exact ⟨[], (List.append_nil _).symm⟩
  | skip _ _ _ _ ih =>
    obtain ⟨tail, rfl⟩ := ih
    exact ⟨_, List.append_assoc _ _ _⟩
  | put _ _ _ _ _ ih =>
    obtain ⟨tail, rfl⟩ := ih
    rw [List.append_assoc, List.append_assoc]
    exact ⟨_, rfl⟩

/-- For plain steps, an indexed access to a different activation's
binding can only be the put for this name. Preserve the complete
records so a later binding event does not shift the access index. -/
theorem handBack_put_at (steps : HandBack.Steps x owner reach names initial acc final evs)
    {n : Nat} (lower : (RowEvent.accesses acc).length ≤ n)
    (hit : (RowEvent.accesses evs)[n]? = some a)
    (target : a.place.root = .binding d key) (other : x ≠ d) :
    key ∈ names ∧ owner key = d ∧ a = HandBack.write d key ∧
      ∃ pre tail v, HandBack.departing x v = false ∧
        n = (RowEvent.accesses pre).length + 1 ∧
        evs = pre ++ [.access (HandBack.read x key) none] ++
          RowEvent.ofWrite a a.place v ++ tail := by
  induction steps with
  | done =>
    exact False.elim (Nat.not_lt_of_ge lower (List.getElem?_eq_some_iff.mp hit).1)
  | @skip k ns u prev last es v _ _ _ rest ih =>
    obtain ⟨tail, eq⟩ := more_records rest
    by_cases first : n = (RowEvent.accesses prev).length
    · rw [eq, RowEvent.accesses_append, RowEvent.accesses_append, List.append_assoc,
        List.getElem?_append_right lower, first, Nat.sub_self] at hit
      have same : HandBack.read x k = a := Option.some.inj hit
      subst a
      change Root.binding x k = .binding d key at target
      exact (other (Root.binding.inj target).1).elim
    have next : (RowEvent.accesses (prev ++ [.access (HandBack.read x k) none])).length ≤ n := by
      rw [RowEvent.accesses_append, List.length_append]
      change (RowEvent.accesses prev).length + 1 ≤ n
      omega
    obtain ⟨mem, evidence⟩ := ih next hit
    exact ⟨List.mem_cons_of_mem _ mem, evidence⟩
  | @put k ns u prev last es v _ _ stays _ rest ih =>
    obtain ⟨tail, eq⟩ := more_records rest
    have one : RowEvent.accesses (RowEvent.ofWrite (HandBack.write (owner k) k)
        (Place.binding (owner k) k) v) = [HandBack.write (owner k) k] := by
      unfold RowEvent.ofWrite
      split <;> rfl
    have events := congrArg RowEvent.accesses eq
    rw [RowEvent.accesses_append, RowEvent.accesses_append, RowEvent.accesses_append,
      one, List.append_assoc, List.append_assoc] at events
    by_cases first : n = (RowEvent.accesses prev).length
    · rw [events, List.getElem?_append_right lower, first, Nat.sub_self] at hit
      have same : HandBack.read x k = a := Option.some.inj hit
      subst a
      change Root.binding x k = .binding d key at target
      exact (other (Root.binding.inj target).1).elim
    by_cases second : n = (RowEvent.accesses prev).length + 1
    · rw [events, List.getElem?_append_right lower,
        show n - (RowEvent.accesses prev).length = 1 by omega] at hit
      have same : HandBack.write (owner k) k = a := Option.some.inj hit
      subst a
      change Root.binding (owner k) k = .binding d key at target
      obtain ⟨dest, sameKey⟩ := Root.binding.inj target
      subst key
      subst d
      exact ⟨List.mem_cons_self, rfl, rfl, prev, tail, v, stays, second, eq⟩
    have next : (RowEvent.accesses (prev ++ [.access (HandBack.read x k) none] ++
        RowEvent.ofWrite (HandBack.write (owner k) k) (Place.binding (owner k) k) v)).length ≤ n := by
      rw [RowEvent.accesses_append, RowEvent.accesses_append, one, List.length_append,
        List.length_append]
      change (RowEvent.accesses prev).length + 1 + 1 ≤ n
      omega
    obtain ⟨mem, evidence⟩ := ih next hit
    exact ⟨List.mem_cons_of_mem _ mem, evidence⟩

/-- Apply the direct-receiver test to the successful end row. The
launch supplies the path edge. The actual put supplies the owner. -/
theorem handBack_to_starter (run : RunTo c env ms p) (lt : t < p)
    (begins : BeginsAt c env (ms j) s st g (ms (j + 1)) x) (early : j < t)
    {members cells next} (site : AtSite c (ms j) st g members cells next)
    (plain : reach.redirect = [])
    (trace : execRow reach (Row.handBackEach (P := P) x owner names) (ms t).store [] =
      .ok final evs (.ret []))
    {n : Nat} (hit : (RowEvent.accesses evs)[n]? = some a)
    (target : a.place.root = .binding g.act key) :
    key ∈ names ∧ owner key = g.act ∧ a = HandBack.write g.act key ∧
      HandBackPath c env ms t (owner key) x ∧
      ∃ pre tail v, HandBack.departing x v = false ∧
        n = (RowEvent.accesses pre).length + 1 ∧
        evs = pre ++ [.access (HandBack.read x key) none] ++
          RowEvent.ofWrite a a.place v ++ tail := by
  have different : x ≠ g.act := by
    intro eq
    have above : BegunFrom c env ms p x g.act := by rw [eq]; exact .self
    exact begun_after run begins (Nat.lt_trans early lt) above (running_allocated begins.running)
  have steps := (HandBack.stepsOfRun plain trace).2
  obtain ⟨mem, dest, write, records⟩ :=
    handBack_put_at steps (Nat.zero_le _) hit target different
  refine ⟨mem, dest, write, ?_, records⟩
  rw [dest]
  exact .launch .self begins site early

end Steps

#print axioms handBack_starter
#print axioms handBack_put_at
#print axioms handBack_to_starter

end Kernel.CallProof
