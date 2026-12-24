import Whitefoot.CleanupTransfers
import Whitefoot.ConcurrencyProof.MemberPending
import Whitefoot.Walk

/-!
# Block M2b of part L12's proofs (#1870)

Proves `TakenReordersToSerial`, piece 2, by `Confluence.Exchanges.rearrange`
through `drainedExchanges_of`, as `x_of (h₁ : S₁) … : X` with `X` left open in
`theorems.txt`. May take as premises: `CleanupTransfers`, `OrdersReadBack`, the
frame statements, `PermissionSeparates`, `ChapterTwelveRaceFree`, the
invariants (`research/investigations/spec-redesign/LEAN-L12-PROOF.md`, section
7). Its proof takes the shared statements of `ConcurrencyLemmas.lean` and
`CleanupTransfers.lean` as premises and splits no step function by cases; the
host's two steps come to it as cases of an induction over `Reaches`
(`StepSource`).

`cleanupPremises_of` gives what `CleanupTransfers` takes of an execution from
what the pieces take (`TakenFaithful`), so that the three blocks fit.
-/

namespace Kernel

variable {C P : Type} [Code C P] {c : C} {env : Env} {m : Machine P}

/-- With every order open, the cleanup step a strand owes is a step of the
execution where the strand owns what the cleanup releases (`MemberResources`)
and the handles are counted. -/
theorem cleanupStep_defined (reached : Reaches c env.unordered (Machine.start c) m) (live : m.ended = none)
    (counted : HandlesCountedIn m)
    (owed : ∀ st ∈ m.strands, ∀ (x : Pending) (rest : List Pending), st.pending = x :: rest →
      m.cleanupEntry x = true → MemberResources m st)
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
      have r := owed st (List.mem_of_find?_eq_some look) x rest owes entry
      unfold MemberResources at r
      rw [owes] at r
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
              refine PendingStep.releaseRuns get (Store.put_root _ _ _) fun v eq o' => ?_
              subst eq
              exact PendingStep.walkBound (Reachability.reached reached).1.1 handles counted get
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

/-- What the pieces take of an execution (`TakenFaithful`) gives what the
statements of the moved cleanup take (`CleanupPremises`), of every order of
its effects: `ChapterTwelveRaceFree` the absence of races, `ChoiceFaithful`
the counts of handles and the places the steps name, and `HandlesFaithful`
that no frozen or one-word object holds a shared handle and that the cleanup a
strand owes is defined. -/
theorem cleanupPremises_of (hRace : ChapterTwelveRaceFree) {Q : Type} {J : Judges Q}
    {T : Place → Owned → Prop} (facts : ChoiceFaithful (P := P) c env J T)
    (handles : HandlesFaithful (P := P) c env) : CleanupPremises (P := P) c env := by
  have quiet : NoExhaustion env := by
    obtain ⟨_, _, h⟩ := facts env (Machine.start c) (.refl env) (.refl _)
    exact h.inexhaustible
  have within : env.unordered.Within env := Env.Within.unordered quiet
  have counted : ∀ m : Machine P, Reaches c env.unordered (Machine.start c) m → HandlesCountedIn m := by
    intro m r
    obtain ⟨_, _, h⟩ := facts _ m within r
    exact h.faithful.counted m ⟨r, .refl _⟩
  refine ⟨fun m r => ?_, counted, fun m r => ?_, fun m r => (handles _ m within r).frozen,
    fun m s r live cleans =>
      cleanupStep_defined r live (counted m r) (handles _ m within r).owed cleans⟩
  · obtain ⟨V, den, h⟩ := facts _ m within r
    exact hRace C P Q c _ J V den m h.separation h.permitted h.values r h.faithful
  · obtain ⟨_, _, h⟩ := facts _ m within r
    exact h.faithful.stayLocal

end Kernel
