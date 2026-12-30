# Contracts

How generic code receives behavior such as hashing and comparison, and the callable boundary an interface member's row and contract set.

### decision behavior-as-function-kind-arguments
A container receives hash, equality and comparison as explicit function-kind arguments, with interface and binding groups that abbreviate their signatures and arguments.
- rejected: an agent proposed runtime dictionaries or callable values for container behavior; the owner rejected it, because the map and the queue need calls specialized to the selected behavior, with no runtime storage or dispatch.

### decision formal-member-sets-the-boundary
A formal member's row and contract are the callable boundary; an actual may refine it with a subset row, a weaker `requires` and a stronger `ensures` that read only places the formal names.
- replaced: accepting a refining clause that reads any place was on main; the overseer changed it for the owner, because calls compare only what the formal names, so an actual's clause could state a fact that a run made false.
- rejected: an agent proposed refusing only such postconditions; the overseer rejected it for the owner, because the rule would treat the two kinds of clause apart and the Lean soundness statement would need another premise for requirements.
- rejected: an agent proposed accepting both kinds with an exception in the safety statement; the overseer rejected it for the owner, because the exception is hard to read and its harmlessness needs a proof over two runs that Lean lacks.
- rejected: an agent proposed requiring the actual's row to equal the formal's; the owner rejected it, because an actual that touches only a declared subfield fits the caller's contract with no dummy reads or runtime adapter.
- rejected: an agent proposed deriving the caller's boundary from the selected body; the owner rejected it, because a generic caller must keep one written boundary it can read without knowing which implementation was selected.
- rejected: an agent proposed an implication solver or search to decide that an actual's `requires` is weaker and its `ensures` stronger; the owner rejected it, because a refinement admitted at a binding must be decided by a fixed finite check, not a search whose success selects acceptance.
- replaced: Requiring an owned result of a function formal to be fresh was on main; the owner changed it, because it rested on the removed history of owned values and kept ordinary functions that return ownership out of the common callable boundary.

### decision frame-discharges-unwritten-places
A binding is judged as one call of the actual, so any place the actual does not write keeps its value and proves what the formal promises of it.
- replaced: comparing the two contracts clause by clause, with a special case for one integer's equality, was on main; the owner changed it, because it refused correct bindings such as a pure actual for `slot^ >= entry(slot)^`.
- replaced: Requiring the actual to state each such equality in its own `ensures` was on main; the owner changed it, because Halo's host call writes the stack while keeping its length, and a pure Stop implementation keeps that length with no entry clause it may write.
- rejected: an agent proposed letting implementations declare wider rows than their bodies show; the owner rejected it, because it weakens exact effects for every function only to express a guarantee the absence of writes already gives.
- rejected: an agent proposed making stubs perform a dummy write; the owner rejected it, because a conforming program would then change runtime state only to justify an erased frame guarantee.
- rejected: an agent proposed discharging frame equalities only for actuals that write nothing; the owner rejected it, because Halo's reads-only host function writes its environment and could not restate the guarantee, since an entry clause is admitted only for written parameters.

### decision frame-aliasing-judged-at-each-call
Aliasing between a framed place and another parameter's write is left to each call through the formal, whose contract-read footprint must separate the framed place from the other writes.
- rejected: an agent proposed requiring, at the binding, a formal access covering the framed place whenever the actual writes through another parameter; the owner rejected it, because each call's footprint already separates that place, so the condition only refused bindings no call could misuse.

### decision member-calls-use-the-formal
A call to a member uses the instantiated formal signature, row and contracts, while the selected actual is checked on its own.
- rejected: an agent proposed bringing an actual body's smaller row or stronger inferred facts into its callers; the owner rejected it, because a container's written boundary must not vary with which implementation is selected.

### decision supplied-behavior-has-no-laws
Supplied behavior carries no assumed equality, comparison or hashing laws.
- rejected: an agent proposed using an unchecked law as a safety premise; the owner rejected it, because hostile behavior must still keep ownership and proved bounds even when the container holds unexpected contents.

### decision member-references-through-effect-paths
A formal member relates references to its caller through substituted effect paths, with no heap region, loan lifetime or store brand.
- rejected: an agent proposed attaching runtime region identities or storage brands to reference types; the owner rejected it, because references stay local path names in one heap.

### decision no-contract-requires-a-held-state
A caller can pass a reference to the whole state of one object. A user function cannot require by contract that the caller holds that object in an atomic statement.
- replaced: A `requires held` clause naming references protected by one caller-held atomic statement was on main; the owner changed it, because retiring snapshot export left no host function using that guarantee and keeping it would require separate language rules, checks and proofs.
