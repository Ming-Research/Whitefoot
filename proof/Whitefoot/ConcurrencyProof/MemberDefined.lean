import Whitefoot.ConcurrencyLemmas

/-! # Defined steps of taken members (#917)

The prefix comparison accounts for steps already taken. The final step
need not have an event or be in turn. A starter with unfinished children
has a defined wait, independently of whether they ever finish.
-/

namespace Kernel

theorem takenMemberStepsDefined_of (places : MemberPlacesStable)
    (ordinary : MemberStepTransfers) (join : MemberJoinTransfers)
    (prefixes : MemberPrefixesMatch) : TakenMemberStepsDefined := by
  intro C P Q _ c env J V den T m facts y k member taken
  cases ended : m.ended with
  | some _ => simp [stepStrand, ended]
  | none =>
    cases current : m.strand? y with
    | none => simp [stepStrand, ended, current]
    | some st =>
      cases done : st.completed with
      | true => simp [stepStrand, ended, current, done]
      | false =>
        have stable := places C P Q c env J V den T m facts y k st member taken ended done
        rcases prefixes C P Q c env J V den T m facts y k st member taken ended current done with
          ⟨start, n, pos⟩ | ⟨b, ids, n, wait⟩
        · exact (ordinary C P Q c env J V den T m facts y k st start n member taken ended
            pos done (stable.1 start n pos)).defined
        · cases ready : waitingForMember m ids with
          | none =>
            exact (join C P Q c env J V den T m facts y k st b ids n member taken ended
              wait done ready (stable.2 b ids n wait)).defined
          | some child =>
            unfold waitingForMember at ready
            cases exhausted : m.exhausted env <;>
              simp [stepStrand, ended, current, done, exhausted, wait.pending, wait.waiting, ready]

end Kernel
