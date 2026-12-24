import Whitefoot.ConcurrencyProof.CleanupSteps

/-!
# Block M2b of part L12's proofs (#1870)

Proves `TakenReordersToSerial`, piece 2, by `Confluence.Exchanges.rearrange`
through `drainedExchanges_of`, as `x_of (h₁ : S₁) … : X` with `X` left open in
`theorems.txt`. May take as premises: `CleanupTransfers`, `MemberStepsApart`,
`MemberStepsSpare`, `OrdersReadBack`, the frame statements, `PermissionSeparates`, `ChapterTwelveRaceFree`, the
invariants (`research/investigations/spec-redesign/LEAN-L12-PROOF.md`, section
7). Its proof takes the shared statements of `ConcurrencyLemmas.lean` and
`CleanupTransfers.lean` as premises and splits no step function by cases; the
host's two steps come to it as cases of an induction over `Reaches`
(`StepSource`).

`cleanupPremises_of` gives what `CleanupTransfers` takes of an execution from
what the pieces take (`TakenFaithful`), so that the three blocks fit.
-/

namespace Kernel

variable {C P : Type} [Code C P] {c : C} {env : Env}

/-- What the pieces take of an execution (`TakenFaithful`) gives what the
statements of the moved cleanup take (`CleanupPremises`), of every order of
its effects: `ChapterTwelveRaceFree` the absence of races, `ChoiceFaithful`
the counts of handles and the places the steps name, and `HandlesFaithful`
that no frozen or one-word object holds a shared handle and that each cleanup
of one ends the handles its value holds. -/
theorem cleanupPremises_of (hRace : ChapterTwelveRaceFree) {Q : Type} {J : Judges Q}
    {T : Place → Owned → Prop} (facts : ChoiceFaithful (P := P) c env J T)
    (handles : HandlesFaithful (P := P) c env) : CleanupPremises (P := P) c env := by
  have quiet : NoExhaustion env := by
    obtain ⟨⟨_, _, h⟩, _⟩ := facts env (Machine.start c) (.refl env) (.refl _)
    exact h.inexhaustible
  have within : env.unordered.Within env := Env.Within.unordered quiet
  have counted : ∀ m : Machine P, Reaches c env.unordered (Machine.start c) m → HandlesCountedIn m := by
    intro m r
    obtain ⟨⟨_, _, h⟩, _⟩ := facts _ m within r
    exact h.faithful.counted m ⟨r, .refl _⟩
  refine ⟨fun m r => ?_, counted, fun m r => ?_, fun m r => (handles _ m within r).frozen,
    fun m r => (handles _ m within r).owed⟩
  · obtain ⟨⟨V, den, h⟩, _⟩ := facts _ m within r
    exact hRace C P Q c _ J V den m h.separation h.permitted h.values r h.faithful
  · obtain ⟨⟨_, _, h⟩, _⟩ := facts _ m within r
    exact h.faithful.stayLocal

end Kernel
