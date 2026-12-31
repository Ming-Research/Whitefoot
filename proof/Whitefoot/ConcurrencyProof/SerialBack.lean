module

public import Whitefoot.ConcurrencyProof.SerialRows
public import Whitefoot.ConcurrencyProof.SerialCalls
public import Whitefoot.ConcurrencyProof.SerialPending
public import Whitefoot.ConcurrencyProof.SerialLaunch
public import Whitefoot.ConcurrencyProof.SerialJoin
public import Whitefoot.ConcurrencyProof.SerialOthers

/-!
# From a level to the one above, and the ends of executions

`SerialBack` says that the level above takes the steps of the one below, and
what two related machines share where one of them takes no more. A step of the
level below is of the strand whose member has the turn, so the level above
first takes the joins that are ready (`SerialJoin`) and then the step of the
same source, which the other parts match below. That step is not stuck, since
no strand is where the choice is faithful (`ChoiceFaithful`). None of the six
parts takes this one.
-/

@[expose] public section


namespace Kernel

/-- Each serial step of the level below is matched by serial steps of the
level above; an execution that ends there leaves no differing site ready to be
joined, since after the end no join executes [EXEC-8]. Where the level below
is final and every member returned, the level above comes by serial steps to a
final machine with the same store. Where the level above has no serial step
left, neither has the level below; an object no strand holds above is held by
none below and has the same state, and the stores are the same where the
machine above is settled (`Machine.Settled`). -/
def SerialBack : Prop :=
  SerialRows → SerialCalls → SerialPending → SerialLaunch → SerialJoin → SerialOthers →
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q)
    (T : CellDomain) (L : Nat) (m n : Machine P),
    ChoiceFaithful (P := P) c env J T → LevelPair c env T L m n →
    (∀ (s : StepSource) (m' : Machine P), ¬ AfterIncomplete m (m.originOf s.concerns) →
      stepAt c (env.below L) m s = some m' →
      ∃ n', SerialReaches c (env.below (L + 1)) n n' ∧ LevelRelated c env T L m' n' ∧
        (n'.ended ≠ none → ∀ t, ¬ SiteReady L n' t)) ∧
    (Final c (env.below L) m → MembersReturned m → (n.ended ≠ none → ∀ t, ¬ SiteReady L n t) →
      ∃ n', SerialReaches c (env.below (L + 1)) n n' ∧ LevelRelated c env T L m n' ∧
        Final c (env.below (L + 1)) n' ∧ MembersReturned n' ∧ SameStore m.store n'.store) ∧
    (NoSerialStep c (env.below (L + 1)) n n →
      NoSerialStep c (env.below L) m m ∧
      (∀ o, (∀ st ∈ n.strands, o ∉ st.holding) →
        (∀ st ∈ m.strands, o ∉ st.holding) ∧ m.store.root? (.state o) = n.store.root? (.state o)) ∧
      (n.Settled → m.Settled ∧ SameStore m.store n.store))

end Kernel
