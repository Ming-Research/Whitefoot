# Checked places

How the structural check represents places and reference origins, tracks validity through loops and prepares the function for analysis.

### decision checked-places-share-one-root-and-step-form
Checked places use one typed root-and-step form for reference resolution, effects, proof support and invalidation, keeping every possible target through joins.
- rejected: an agent proposed separate place identities for fields, contracts and references; the owner rejected it, because these consumers must agree on the target, and sharing one reading saves rebuilding it from the expression layout.
- rejected: an agent proposed reducing a joined reference to its first target, or taking a containing prefix as the exact target; the owner rejected it, because safety checks must cover every possible member, and overlap does not show that targets are equal.

### decision captured-offsets-have-stable-occurrence-identities
A captured offset pairs a term class with a stable occurrence identity: its offset syntax node, a finite loop-carried identity, or a call and position for an erased contract position.
- rejected: an agent proposed reading the mutable source binding again; the owner rejected it, because the checker must not equate values from different dynamic iterations.
- rejected: an agent proposed a new identity on every checker visit; the owner rejected it, because a repeated visit must recognize one position.
- rejected: an agent proposed a separate solver for contract positions; the owner rejected it, because contract-read separation must reuse the ordinary proof families without evaluating proof syntax or publishing caller facts.

### decision loop-header-identities-are-keyed-by-the-path-to-the-selector
A loop header's identity of a rebound offset is keyed by loop, holder, root, the kinds of the steps down to the step that holds it, and endpoint, so a holder's alternatives share it.
- replaced: a key of the candidate path's ordinal and a count of the captured values along it was on main; the owner changed it, because a program's verdict depended on the order of its candidate paths (data: `compiler/src/semantic/tests/references.rs`).

### decision projected-offsets-use-interned-place-ids
Projected offsets use `CapturedPlaceId` for root-and-step proof paths and `FormalOffsetId` for parameter-relative suffixes, in one interned table of the compilation.
- rejected: an agent proposed reducing a projected offset to its root binding; the owner rejected it, because that would conflate a field with its sibling and a captured value with a later read.
- rejected: an agent proposed embedding recursive paths in each capture; the owner rejected it, because compact copyable ids let parallel checking and contract substitution share structural identity and complete support.
- rejected: an agent proposed separate identity and support tables for each consumer; the owner rejected it, because one shared table gives every consumer the same identity and complete support.

### decision reference-preservation-is-judged-at-the-use
Destructive writes add preservation questions to the reference-validity lattice. Only a use of the reference submits them, and the derivation judges them at the writes.
- rejected: an agent proposed demanding separation at every write that could invalidate a reference; the owner rejected it, because a reference may legally become invalid when no later use depends on it.
- rejected: an agent proposed a separation cache for the whole function; the owner rejected it, because a proof about immutable captures holds only in the flow context that made it, which a sibling arm or a zero-trip loop cannot inherit.
- rejected: an agent proposed checking every structural body again after entailment; the owner rejected it, because ordinary functions need no replay, and the existing replay ends before the whole function inventory is analyzed.
- rejected: an agent proposed proving preservation at the reference use; the owner rejected it, because a later guard or postcondition cannot restore a validity fact an earlier write removed.
- replaced: invalidating every window reference at any call that writes the window's length, end or filled part was on main; the owner changed it, because the specification keeps a reference valid while its formation bounds hold.

### decision loop-headers-grow-path-summaries
The typed structural walk grows finite loop-header path summaries and restarts on a strict summary change before it publishes its checked result.
- rejected: an agent proposed a second path interpreter over syntax alone; the owner rejected it, because reusing place resolution keeps effects, invalidation and aliases on one semantic path.
- rejected: an agent proposed a pass budget on acceptance; the owner rejected it, because finite roots with shortening prefixes bound convergence.

### decision the-structural-checker-publishes-reference-origins
The structural checker publishes the places it resolved for each reference holder in its final traversal, as nodes of the shared graph, as a function-wide origin inventory that place summaries read.
- rejected: an agent proposed rebuilding origins from the spellings of checked expressions; the owner rejected it, because an incoming parameter root names entry storage even after the parameter is rebound.
- rejected: an agent proposed a depth limit on reference expansion; the owner rejected it, because replaying assignments as path equations can invent unbounded recursive descent, while the walk's resolved paths are finite.

### decision reference-places-carry-their-exact-path
A write through a reference variable keeps the exact path resolved at that occurrence for the analysis phase's written roots.
- rejected: an agent proposed resolving the path through the origin inventory when a term is interned; the owner rejected it, because that inventory is not point-current, and only the structural walk knows the path at the occurrence.

### decision ranges-have-their-own-checked-data
A range has its own checked formation and length data and a typed element place keeping every suffix; its measure is the captured endpoint difference.
- rejected: an agent proposed treating a range as an owned Array; the owner rejected it, because a pointer-and-count reference has no owned container descriptor.

### decision call-overlap-questions-go-to-the-derivation
The structural checker records effect coverage, path substitution and call-site overlap questions. The derivation proves index and range separation in the call's state.
- rejected: an agent proposed judging the substituted rows again in the flow; the owner rejected it, because the checker has the source modes and reference validity, while the flow has the arithmetic facts.
- rejected: an agent proposed a function-wide memo of separation proofs; the owner rejected it, because a proof about immutable captures holds only in the flow context that made it, which a sibling arm or a zero-trip loop cannot inherit.

### decision lowering-keeps-declared-whole-state-coverage
Lowering records the declared whole-state read and write coverage of reference formals apart from their having no writes, and uses it only for scoped-access metadata.
- rejected: an agent proposed letting the backend infer full separation of physical accesses from readonly status; the owner rejected it, because a partial row and readonly status do not cover every descriptor access the compiler generates.

### decision boundary-clauses-keep-ordinals-and-paths
Boundary clauses keep parameter and result ordinals with their complete projection paths; a call substitutes its actuals, while the body reads its own bindings.
- rejected: an agent proposed rebuilding clauses from rendered source; the owner rejected it, because declaration templates must survive without a caller's binding identities, and a result projection must continue below its destination.

### decision allocation-is-a-checked-program-bit
Allocation is a separate checked-program bit, propagated to a least fixed point over the call graph from allocating declarations.
- rejected: an agent proposed deriving allocation from a writes row, from signature snapshots in source order or from the postcondition schedule; the owner rejected it, because effect rows have no allocation category, and forward calls, recursion and bound actuals still need the fact.

### decision symbolic-constants-keep-their-declared-type
Symbolic integer constants keep their declaration identity and exact declared integer type.
- rejected: an agent proposed giving every checked extent and captured-index constant a copied type; the owner rejected it, because a copy would be a different constant whose facts no longer meet the original's.

### decision checked-matches-mark-their-selector
Checked matches tell an enum selector from an integer selector, and each arm carries an explicit variant, integer value or remaining-alternatives selection.
- rejected: an agent proposed giving integer arms synthetic enum tags; the owner rejected it, because the consumers must not mistake an integer command code for a payload tag.
- rejected: an agent proposed a second statement walk for integer matches; the owner rejected it, because the body, ownership and value-delivery paths can stay shared.

### decision rebinding-prescan-walks-the-control-graph
The reference-rebinding pre-scan builds the finite source control graph before binding allocation and walks predecessors back from the target iteration header.
- rejected: an agent proposed keeping rebindings only when a nested construct's ordinary suffix reaches the header; the owner rejected it, because a labeled continue can reach an outer header through a nested loop whose ordinary successor returns.

### decision loops-keep-their-normal-continuation
The checked ordinary-loop node keeps the normal-continuation result its resolved break transfers give, for proof reachability and lowering.
- rejected: an agent proposed finding loop exits again from label spellings; the owner rejected it, because these consumers must agree with function completion and statement reachability, even for breaks in nested loops.
