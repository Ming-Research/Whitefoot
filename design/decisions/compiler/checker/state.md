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
- replaced: reading a run reference's length at the storage path it names, kept across writes only where the path ended in a range step, was on main; the owner changed it, because a page reference shares its path with the direct page read a write must renew, and a loop cursor names no path.
- rejected: an agent proposed exempting from renewal every length whose measured storage is a run by type; the owner rejected it, because it accepts a stale direct page length after a removal and does not reach a loop cursor.
