# State

The new checker's state: places to values over the IR's analysis phase.

### decision new-checker-facts-are-about-values
The new checker's state maps places to values over the IR's analysis phase and keeps facts on values, beside the active checker.
- rejected: the owner proposed keeping facts on place names and carrying them at each transfer of a value; the owner rejected it, because 7 of 27 fixed soundness defects were missed invalidations and 4 conflated two things (data: `research/investigations/specification-studies/checker-soundness.md`).

### decision subscript-only-overlap-reads
A read differing from a written path only in integer element subscripts holds the written value where a condition on them holds, else its old value; a key or page subscript renews it.
- rejected: the owner proposed renewing every path a write may overlap, a read at another subscript included; the owner rejected it, because one element write would lose every other element's facts, and the new checker would refuse programs the active one accepts.
- rejected: an agent proposed asking the derivation at the write whether the subscripts differ, keeping the old value only where it proves so; the owner rejected it, because the table would wait on the derivation, and every subscripted write would need a proof even when no read uses the element.

### decision run-reference-length-is-a-reference-value
A run reference's length is a value of the reference, by its type, which no write of storage renews; a window's and a direct page read's lengths stay storage paths.
- replaced: reading a run reference's length at the storage path it names, kept across writes only where the path ended in a range step, was on main; the architect changed it for the owner, because REF-4 and MSR-1 make the length the reference's own, no place a write changes.

### decision joined-reference-access-is-decided-by-arm
In the new checker, a write or read through a reference that may name several places is decided by the arm that chose the place, so each place is written or kept whole.
- replaced: renewing every place such a reference may name, and giving a read through it no value, was on main; the architect changed it for the owner, because the draft makes such a write conditional on each place, and a program it accepts was refused.

### decision loop-reference-places-computed-in-the-state
The new checker computes by the draft's own rule which places a reference may name at a loop's header; whether a reference is valid is still the active checker's judgment.
- rejected: an agent proposed converting the summaries the active checker computes for its loops; the architect rejected it for the owner, because the new checker would rest on the active one's internal result, and each unknown position would need a conversion to a value.

### decision reads-through-references-stop-at-the-atoms-ceiling
In the new checker, a read through the reference just written is defined as the written value; any other read that names more values than DER-2 allows atoms is over that ceiling.
- replaced: reading each place by itself against each place of a write, and counting after merging equal values, was on main; the architect changed it for the owner, because the work grew about 4 times per two-way choice (data: `research/investigations/shared-reference-targets/README.md`).
- rejected: an agent proposed making the value read back the written value itself; the architect rejected it for the owner, because the judgment that opens no definition would call a condition redundant that it leaves open, and a program the rules accept would be refused.
- rejected: an agent proposed merging equal values level by level and counting the distinct ones; the architect rejected it for the owner, because it keeps a second way to compute a read, counts otherwise than the draft, and still misses some equal values.
- rejected: an agent proposed leaving a read unopened until a proof reaches it, then opening it level by level; the architect rejected it for the owner, because the steps between are further atoms and put some problems over the ceiling that are within it today.
- rejected: an agent proposed that a rule reading an interval take the written value's for a value read back, so that a product of it is proved; the architect rejected it for the owner, because the draft's rule for intervals, which opens no definition, would have to change.

### decision reference-places-have-no-ceiling
The new checker puts no limit of its own on how many places a reference may name.
- rejected: an agent proposed a ceiling past which a reference's places count as unknown; the architect rejected it for the owner, because it would refuse programs the draft accepts, and growth belongs to a language rule, not the checker.

### decision references-are-compared-on-one-graph-of-places
The new checker's overlap permission and its loop writes compare the places references may name on one shared graph, one position at a time, and list no path.
- replaced: listing every path a reference may name and comparing each pair was on main; the overseer changed it for the owner, because the paths double at each two-way choice (data: `research/investigations/shared-reference-targets/README.md`).
- rejected: an agent proposed one ceiling at every join, past which the places become a common prefix with unknown steps below; the overseer rejected it for the owner, because one more branch could then reject a program without a loop, and the draft's join rule and its proofs would change.
- replaced: posing the conditions of all positions of two paths as one problem was on main; the architect changed it for the owner, because it separates more than the draft's OWN-7 does and needs whole paths, which the graph does not list.
