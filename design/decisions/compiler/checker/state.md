# State

The new checker's state: places to values over the IR's analysis phase.

### decision new-checker-facts-are-about-values
The new checker's state maps places to values over the IR's analysis phase and keeps facts on values, beside the active checker.
- rejected: the owner proposed keeping facts on place names and carrying them at each transfer of a value; the owner rejected it, because 7 of 27 fixed soundness defects were missed invalidations and 4 conflated two things (data: `research/investigations/specification-studies/checker-soundness.md`).

### decision subscript-only-overlap-reads
A read differing from a write only in element or page subscripts keeps its old value where they differ; where they agree it holds the written one, or a new one past a page; another key renews it.
- rejected: the owner proposed renewing every path a write may overlap, a read at another subscript included; the owner rejected it, because one element write would lose every other element's facts, and the new checker would refuse programs the active one accepts.
- rejected: an agent proposed asking the derivation at the write whether the subscripts differ, keeping the old value only where it proves so; the owner rejected it, because the table would wait on the derivation, and every subscripted write would need a proof even when no read uses the element.

### decision a-read-beside-a-literal-write-is-the-older-value
In the draft, a read is one value with the older read where literal positions alone keep a write off it, for a range as for one position; a case only a fact settles is left to the derivation.
- rejected: an agent proposed settling only single positions so and leaving ranges to proofs; the overseer rejected it for the owner, because the two would follow different rules, and a write of any other byte of its array would make a map key a new one.

### decision run-reference-length-is-a-reference-value
A run reference's length is a value of the reference, by its type, which no write of storage renews; a window's and a direct page read's lengths stay storage paths.
- replaced: reading a run reference's length at the storage path it names, kept across writes only where the path ended in a range step, was on main; the architect changed it for the owner, because REF-4 and MSR-1 make the length the reference's own, no place a write changes.

### decision joined-reference-access-is-decided-by-arm
In the new checker, a write or read through a reference that may name several places is decided by the arm that chose the place, so each place is written or kept whole.
- replaced: renewing every place such a reference may name, and giving a read through it no value, was on main; the architect changed it for the owner, because the draft makes such a write conditional on each place, and a program it accepts was refused.

### decision loop-reference-places-computed-in-the-state
The new checker computes by the draft's own rule which places a reference may name at a loop's header; it judges a reference's validity only where the active checker leaves that to a proof.
- rejected: an agent proposed converting the summaries the active checker computes for its loops; the architect rejected it for the owner, because the new checker would rest on the active one's internal result, and each unknown position would need a conversion to a value.

### decision reads-through-references-stop-at-the-atoms-ceiling
In the new checker, a read through the reference just written is defined as the written value; one of it, moved elements or a joined value's part naming more values than DER-2 allows atoms is over it.
- replaced: reading each place by itself against each place of a write, and counting after merging equal values, was on main; the architect changed it for the owner, because the work grew about 4 times per two-way choice (data: `research/investigations/shared-reference-targets/README.md`).
- rejected: an agent proposed making the value read back the written value itself; the architect rejected it for the owner, because the judgment that opens no definition would call a condition redundant that it leaves open, and a program the rules accept would be refused.
- rejected: an agent proposed merging equal values level by level and counting the distinct ones; the architect rejected it for the owner, because it keeps a second way to compute a read, counts otherwise than the draft, and still misses some equal values.
- rejected: an agent proposed leaving a read unopened until a proof reaches it, then opening it level by level; the architect rejected it for the owner, because the steps between are further atoms and put some problems over the ceiling that are within it today.
- rejected: an agent proposed that a rule reading an interval take the written value's for a value read back, so that a product of it is proved; the architect rejected it for the owner, because the draft's rule for intervals, which opens no definition, would have to change.

### decision reference-places-have-no-ceiling
The new checker puts no limit of its own on how many places a reference may name.
- rejected: an agent proposed a ceiling past which a reference's places count as unknown; the architect rejected it for the owner, because it would refuse programs the draft accepts, and growth belongs to a language rule, not the checker.
