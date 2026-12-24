import Whitefoot.ConcurrencyProof.SerialLevels

/-!
# Joins between two adjacent levels

`SerialJoin` says what a join does to a pair of related machines. At a site
that the level below executes in order that level takes no step: the join
reduces the copies `LevelSite.lower` has already reduced and drops the
activations it has already dropped. Every other join is a step of both. The
strand below tells the two apart: it waits at the join too or it does not.
-/

namespace Kernel

variable {P : Type}

/-- Strand `s` waits at the join of a site that has members and that an
origin of length `L` reached, and every member has completed. -/
def SiteReady (L : Nat) (n : Machine P) (s : StrandId) : Prop :=
  ∃ st ids cells next, n.strand? s = some st ∧ st.completed = false ∧ st.pending = [] ∧
    st.mode = .joining ids cells next ∧ (∃ z ∈ ids, n.levelMember L z = true) ∧ waitingAtJoin n ids = none

/-- Strand `s` waits at a join. -/
def Machine.AtJoin (m : Machine P) (s : StrandId) : Prop :=
  ∃ st ids cells next, m.strand? s = some st ∧ st.mode = .joining ids cells next

/-- Strand `s` waits at a join whose joined strands all completed, of which
there may be none, and the execution has not ended: nothing stops the join. -/
def Machine.JoinReady (n : Machine P) (s : StrandId) : Prop :=
  n.ended = none ∧ ∃ st ids cells next, n.strand? s = some st ∧ st.completed = false ∧ st.pending = [] ∧
    st.mode = .joining ids cells next ∧ waitingAtJoin n ids = none

/-- Where the same strand waits at no join below, a ready join takes a step, a
serial one, and the machine below stays related without a step: the site
differs between the levels, or it has no member and was joined there before.
Where it waits at a join there too, it takes the matching step. -/
def SerialJoin : Prop :=
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q)
    (T : Place → Owned → Prop) (L : Nat) (m n : Machine P),
    ChoiceFaithful (P := P) c env J T → LevelPair c env T L m n →
    (∀ s, n.JoinReady s → ¬ m.AtJoin s →
      ¬ AfterIncomplete n (n.originOf s) ∧
        ∃ n', stepAt c (env.below (L + 1)) n (.strand s) = some n' ∧ LevelRelated c env T L m n') ∧
    ∀ (s : StrandId) (n' : Machine P), ¬ AfterIncomplete n (n.originOf s) →
      serialKind c n (.strand s) = .join → stepAt c (env.below (L + 1)) n (.strand s) = some n' → m.AtJoin s →
      ¬ AfterIncomplete m (m.originOf s) ∧
        ∃ m', stepAt c (env.below L) m (.strand s) = some m' ∧ LevelRelated c env T L m' n'

end Kernel
