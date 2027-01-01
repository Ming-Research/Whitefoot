# Permission judgment

How the checker decides that adjacent statements of one block may overlap: by the paths each one reads and writes.

### decision overlap-is-judged-on-statement-pairs
Overlap is judged on a pair of adjacent statements of one block, and a run of statements may all overlap only when every pair in it may.
- replaced: A window of call members, with the statements between them classified apart, was on main; the owner changed it, because every statement is judged by the paths it reads and writes, so a statement between two calls is a judged member, not a form that ends a group by its syntax.

### decision overlap-uses-the-ordinary-path-judgment
Each statement's writes must be disjoint from the other's reads and writes under the ordinary path-overlap judgment, a by-value consumption counting as a write.
- rejected: an agent proposed a separate aliasing model for parallel permission, by reliance edges, schedule-parametric ownership, exclusive borrows read as writes, or a weakened overlap rule; the owner rejected it, because each one duplicates the ordinary judgment or weakens it.

### decision both-paths-read-in-the-first-state
Both statements' paths and each member's obligations, not counting a local invariant's proof, are read in the state before the run's first member; the first's ensures map the second's indices into it.
- replaced: counting a local invariant's proof as an obligation of its member was on main; the owner changed it, because an added proof could cost statements their permission (data: `research/investigations/overlap-judged-alone/README.md`).
- rejected: an agent proposed comparing the two paths in different entry states; the owner rejected it, because an index known only after an append must not look distinct from the append slot it names.
- rejected: an agent proposed that no proof block, header invariants of inner loops and `apart` certificates included; the owner rejected it, because a loop with `apart` could lose its own overlap for that of two statements outside it (data: `research/investigations/overlap-judged-alone/README.md`).

### decision an-unresolved-path-overlaps-all
An overlap not proved disjoint denies permission, and a path the implementation cannot resolve overlaps every path.
- rejected: an agent proposed defaulting an unclassified statement or an unresolved path to an empty footprint; the owner rejected it, because permission would then be granted by omission.

### decision a-call-overlaps-by-its-declared-row
A call's accesses are those its declared row states, and a row wider than its body's writes is judged as written.
- rejected: an agent proposed judging a call by what its callee's body writes; the owner rejected it, because an edit inside a function would then silently change whether its callers run in parallel, and no downstream loop gains from it.
- rejected: an agent proposed that passing a reference for a parameter the row does not name count as a read of what it refers to; the architect rejected it for the owner, because a contract is erased, so what it reads counts for nothing in permission.
- rejected: an agent proposed that a call read each place its callee's contract reads; the architect rejected it for the owner, because a contract is erased, and a call that requires `i < w^.len` could no longer overlap an append to `w`.

### decision nested-joins-count-where-members-contribute
A nested join's accesses count in the enclosing member, and an operation join on elements combines only contributing copies and touches only elements with contributions.
- rejected: a reviewer agent proposed counting every potential target at launch; the owner rejected it, because an update guarded by the outer index could then lose a parallel layer even when only one outer iteration touches the target.
