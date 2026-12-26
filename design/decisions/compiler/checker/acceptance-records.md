# Acceptance records

How the checker decides that a function is accepted: the obligation records it forms and the answers the entailment engine gives them.

### decision every-obligation-is-a-checker-record
The checker forms each mandatory obligation of a function as one record with its rule and site, and accepts the function only when the engine discharged every record.
- replaced: acceptance that listed the engine's outcome lists for each family by hand was on main; the owner changed it, because a family the listing or the walk missed was accepted silently, and each family was mapped to its rule a second time.
- rejected: an agent proposed that the engine form the records as its walk judges them; the owner rejected it, because an obligation the walk never judged would leave no record and be accepted, while a checker record with no answer rejects.
- rejected: an agent proposed keeping the lists for each family with a test that every list is in the listing; the owner rejected it, because the test guards the listing but not the mapping to rules, and each family must still be listed by hand.

### decision draft-only-obligations-come-from-one-table
The new checker forms, before its walk, a record of its own for each draft obligation the shared list lacks, from the checked function and the contract table; one left unanswered is never accepted.
- rejected: an agent proposed that the active checker also form these records, marked as read only by the new checker; the owner rejected it, because acceptance would gain records it does not count, a mechanism deleted with the active checker, and forming and answering records more work and review.
- rejected: an agent proposed that the new checker not judge these kinds before the switch; the owner rejected it, because the side-by-side comparison would miss them, and their defects, such as a shift amount out of range or a read of an absent element, would all surface at the switch.
- replaced: Letting the walk form such an obligation where it met one, for the kinds one list named, was on main; the architect changed it for the owner, because an obligation the walk never met left no record and the function was accepted.
