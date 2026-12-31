module

public import Whitefoot.CleanupTransfers
public import Whitefoot.ConcurrencyProof.MemberPending
public import Whitefoot.Walk

/-!
# An owed cleanup step is defined

What `CleanupTransfers` takes of the code (`CleanupPremises`) says which
handles each cleanup of a frozen or one-word object ends. With the count of
handles this gives the step itself, which the parts of `CleanupTransfers`
(`CleanupMachines.lean`) and `TakenReordersToSerial` (#1870) need.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine for part L12's simulation.
-/

@[expose] public section


namespace Kernel

variable {C P : Type} [Code C P] {c : C} {env : Env} {m : Machine P}

/-- With every order open, the cleanup step a strand owes is a step of the
execution. -/
theorem CleanupPremises.defined (premises : CleanupPremises c env)
    (reached : Reaches c env.unordered (Machine.start c) m) (live : m.ended = none)
    {s : StrandId} (cleans : m.cleansNext s = true) :
    ∃ m', stepAt c env.unordered m (.strand s) = some m' := by
  unfold Machine.cleansNext at cleans
  cases look : m.strand? s with
  | none => simp [look] at cleans
  | some st =>
    simp only [look, Bool.and_eq_true, Bool.not_eq_true'] at cleans
    obtain ⟨active, head⟩ := cleans
    cases owes : st.pending with
    | nil => simp [owes] at head
    | cons x rest =>
      have entry : m.cleanupEntry x = true := by simpa [owes] using head
      have r := (premises.owned m reached).queued st (List.mem_of_find?_eq_some look) x
        (by rw [owes]; exact List.mem_cons_self) entry
      unfold MemberResources at r
      have runs : ∃ n e, pendingStep m { st with steps := st.steps + 1, pending := rest } x = .next n e := by
        cases x with
        | drop a => simp [Machine.cleanupEntry] at entry
        | endOfLife o r' =>
          obtain ⟨_, rfl, ob, walk, found, alive, _, walks, _⟩ := r
          exact PendingStep.lifeRuns found alive walks
        | release p walk =>
          obtain ⟨handles, perm, root⟩ := r
          cases clean : m.cleanupObject? p with
          | none => simp [Machine.cleanupEntry, clean] at entry
          | some o =>
            obtain ⟨ob, found, dead, _, rfl⟩ := ReplayCleanup.cleanup_some clean
            cases value : m.store.root? (ob.kind.root o) with
            | none => exact absurd value (root o ob found dead rfl)
            | some held =>
              have get : m.store.get? ⟨ob.kind.root o, []⟩ = some held := (Store.get?_root _ _).trans value
              refine HandleCount.releaseRuns get (Store.put_root _ _ _) fun v eq o' => ?_
              subst eq
              exact PendingStep.walkBound (Reachability.reached reached).1.1 handles (premises.counted m reached) get
                (Store.put_root _ _ _) (perm v get) o'
      obtain ⟨n, e, step⟩ := runs
      have noHost : Effect.host ∉ e := by
        intro mem
        cases x with
        | drop a =>
          simp [Machine.cleanupEntry] at entry
        | endOfLife o r' =>
          cases life : endOfLife m st.id o r' with
          | error _ => simp [pendingStep, life] at step
          | ok z =>
            simp only [pendingStep, life, StrandStep.next.injEq] at step
            rw [← step.2] at mem
            cases mem
        | release p walk =>
          cases freed : release walk m st.id p with
          | error _ => simp [pendingStep, freed] at step
          | ok z =>
            simp only [pendingStep, freed, StrandStep.next.injEq] at step
            rw [← step.2] at mem
            split at mem <;> simp at mem
      have turn : stepInTurn env.unordered m s e = true := by
        unfold stepInTurn
        rw [List.all_eq_true]
        intro i _
        split
        · next y hy =>
          refine inTurn_unordered env m s _ y fun h => ?_
          subst h
          exact absurd (List.mem_of_getElem? hy) noHost
        · rfl
      have strand : stepStrand c env.unordered m s = .next n e :=
        (stepStrand_pending live look active exhausted_unordered owes).trans step
      exact ⟨commit n e, by simp only [stepAt, stepBy, strand, turn, ↓reduceIte]⟩

end Kernel
