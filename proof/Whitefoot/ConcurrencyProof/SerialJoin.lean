import Whitefoot.ConcurrencyProof.SerialLevels

/-!
# Joins between two adjacent levels

`SerialJoin` says what a join does to a pair of related machines. At a site
that the level below executes in order that level takes no step: the join
reduces the copies `Machine.lower` has already reduced and drops the
activations it has already dropped. Every other join is a step of both.
-/

namespace Kernel

variable {P : Type}

/-- Strand `s` waits at the join of a site that has members and that an
origin of length `L` reached, and every member has completed. -/
def SiteReady (L : Nat) (n : Machine P) (s : StrandId) : Prop :=
  ∃ st ids cells next, n.strand? s = some st ∧ st.completed = false ∧ st.pending = [] ∧
    st.mode = .joining ids cells next ∧ (∃ z ∈ ids, n.levelMember L z = true) ∧ waitingAtJoin n ids = none

/-- A ready join of a site that differs between the levels takes a step, a
serial one, and the machine below stays related without a step. Any other
join matches one step of the level below; a site with no member may have
joined there before. -/
def SerialJoin : Prop :=
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (T : Place → Owned → Prop) (L : Nat) (m n : Machine P),
    ChoiceFaithful (P := P) c env J V den T → LevelPair c env T L m n →
    (∀ s, SiteReady L n s → n.ended = none →
      ¬ AfterIncomplete n (n.originOf s) ∧
        ∃ n', stepAt c (env.below (L + 1)) n (.strand s) = some n' ∧ LevelRelated c env T L m n') ∧
    ∀ (s : StepSource) (n' : Machine P), ¬ AfterIncomplete n (n.originOf s.concerns) →
      serialKind c n s = .join → stepAt c (env.below (L + 1)) n s = some n' →
      LevelRelated c env T L m n' ∨
        ∃ (s' : StepSource) (m' : Machine P), ¬ AfterIncomplete m (m.originOf s'.concerns) ∧
          stepAt c (env.below L) m s' = some m' ∧ LevelRelated c env T L m' n'

end Kernel
