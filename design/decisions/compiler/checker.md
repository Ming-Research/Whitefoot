# Checker

The structural checker, the entailment engine and the new checker: what they share.

### decision references-are-compared-on-one-graph-of-places
The structural checker and the new checker's overlap permission and loop writes compare the places references may name on one shared graph, and list paths only for a reader that takes lists.
- replaced: listing every path a reference may name and comparing each pair was on main; the overseer changed it for the owner, because the paths double at each two-way choice (data: `research/investigations/shared-reference-targets/README.md`).
- replaced: the structural checker listing every path for its judgments was on main; the architect changed it for the owner, because checking work doubled or worse per level (data: `research/investigations/shared-reference-targets/README.md`).
- rejected: an agent proposed one ceiling at every join, past which the places become a common prefix with unknown steps below; the overseer rejected it for the owner, because one more branch could then reject a program without a loop, and the draft's join rule and its proofs would change.
- replaced: posing the conditions of all positions of two paths as one problem was on main; the architect changed it for the owner, because it separates more than the draft's OWN-7 does and needs whole paths, which the graph does not list.

### decision relation-values-are-shared
The new checker forms each `define` once, holds the application or subscript offset it forms once however often it is used, and copies, compares and evaluates each once.
- rejected: an agent proposed forming each `define` once without sharing the formed values; the architect rejected it, because `+wrap` and subscript chains would still double with each `define`, against decision `checking-work-never-grows-exponentially`.
- rejected: an agent proposed one table of terms for the whole compilation; an agent rejected it, because only the values within one formed relation repeat, and a table would change every reader of a relation's reads.
