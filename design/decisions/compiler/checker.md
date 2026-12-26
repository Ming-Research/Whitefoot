# Checker

The structural checker, the entailment engine and the new checker: what they share.

### decision references-are-compared-on-one-graph-of-places
The structural checker and the new checker's separations, overlap permission and loop writes compare the places references may name on one graph; only a reader that takes lists has paths listed.
- replaced: listing every path a reference may name and comparing each pair was on main; the overseer changed it for the owner, because the paths double at each two-way choice (data: `research/investigations/shared-reference-targets/README.md`).
- replaced: the structural checker listing every path for its judgments was on main; the architect changed it for the owner, because checking work doubled or worse per level (data: `research/investigations/shared-reference-targets/README.md`).
- rejected: an agent proposed one ceiling at every join, past which the places become a common prefix with unknown steps below; the overseer rejected it for the owner, because one more branch could then reject a program without a loop, and the draft's join rule and its proofs would change.
- replaced: posing the conditions of all positions of two paths as one problem was on main; the architect changed it for the owner, because it separates more than the draft's OWN-7 does and needs whole paths, which the graph does not list.

### decision relation-values-are-shared
The new checker forms each `define` at most twice, for a relation and for an operation's operand, and holds, compares and evaluates once each application or subscript offset it forms.
- rejected: an agent proposed forming each `define` once without sharing the formed values; the architect rejected it for the owner, because `+wrap` and subscript chains would still double with each `define`, against decision `checking-work-never-grows-exponentially`.
