# Compiler

The compiler: front end, checker, diagnostics, the IR, lowering, incremental builds, the command line.

### decision one-safe-rust-crate-with-persistent-results
The compiler is one safe-Rust crate with private interfaces, and it keeps compiler-version-private query results across runs through the same checker.
- replaced: A compiler that kept no checked work between runs, under a rule that refused every artifact format, was on main; the owner changed it, because the modular-compilation design gives retained verification and optimized objects a real consumer, with no stable artifact ABI or proof replay.
- rejected: an agent proposed a product-grade toolchain with stable crate boundaries, serialized checked artifacts and replay; the owner rejected it, because it multiplied crates and gates before a resolver or backend existed and imposed protocols that had no consumer.
- rejected: an agent proposed a separate incremental checker beside the clean checker; the owner rejected it, because cache state may change which computation is reused, never which rules decide acceptance.
- rejected: an agent proposed hardening the front end against hostile input and checking a previous stage's result again in the trusted path; the owner rejected it, because this compiler exists to iterate the language and will be replaced by a self-hosted one, so defense in depth here buys nothing.

### decision acceptance-follows-numbered-rules
Acceptance and proof discharge follow only the active specification's numbered rules, through one semantic path naming each rule and first missing fact; the draft's rules are judged beside it.
- rejected: an agent proposed special cases that match the shape of a function, a project or the corpus in hand; the owner rejected it, because a capability made by recognizing a particular program is a special case the language does not have.
- rejected: an agent proposed letting conformance cases, staging plans or profiles select acceptance; the owner rejected it, because it would let tests and corpora define the language in place of the specification.
- replaced: Keeping superseded system-inventory states behind compile-time switches for differential tests was on main; the owner changed it, because the compiler implements one specification, the active one, so such a switch has no consumer and only adds code paths.

### decision draft-shared-state-rules-run-beside-the-active-ones
Only tests build by the draft: the new checker's verdict, conditions and type invariants too, stands if it answers every goal and no loop has `apart`; else the active rules', except on a clause they stop at.
- rejected: an agent proposed keeping the draft's verdicts on the active checker and comparing the new checker's conclusions with the targets in a test; the owner rejected it, because the ledger check would not guard the matched cases and downstream programs would get no verdict of the new checker.
- rejected: an agent proposed bringing the draft's shared-state rules to the front end, lowering, emitter and runtime in one work, as pull request 523 did; the owner rejected it, because six to seven thousand lines across four modules take long to review and to hold the merge order.
- rejected: an agent proposed merging only the research record and bringing the one-object statement with its lowering after the new checker's state table, derivation and invariants; the owner rejected it, because its lowering would be rewritten and the ledger would have no checker until then.
- rejected: an agent proposed building the relation block's rejection with its payload and repair, unprinted until the switch; the owner rejected it, because the existing pair, rejection-text and ledger checks would not reach it, and a second set would be dropped at the switch.

### decision active-copy-walk-keeps-runtime-arrays-out-of-bindings
The active copy walk gives a runtime-capacity Array no copy, and the type property comparison excuses that one answer where the draft's table gives it its element's copy.
- rejected: an agent proposed giving it its element's copy, with a TYPE-9 check at each binding and in each generic instance's body and an active-spec amendment naming where it is reported; the owner rejected it, because the work would grow and the new checker deletes that code at the switch.
- rejected: an agent proposed a draft in which a runtime-capacity form has no copy; the owner rejected it, because it changes the language: such an Array could never meet a copy bound, even read only through a reference, and copying one cell's content over another's would go.

### decision unimplemented-source-stops-as-unsupported
Valid source that the compiler has not implemented stops as an explicit unsupported capability and is never reported as invalid source.
- rejected: an agent proposed reporting valid source the compiler has not implemented as invalid source; the owner rejected it, because a compiler gap reported as a language rejection rewrites the language from the implementation side.

### decision rejections-are-deterministic-and-cite-rules
A rejection names its numbered rule and location, one compiler rejects the same source the same way every time, and no acceptance depends on time, budget or hash order.
- rejected: an agent proposed a portable order for the first violation found after name resolution; the owner rejected it, because two correct semantic checkers may meet different first violations.
- rejected: an agent proposed checking under a timeout, fuel or work budget; the owner rejected it, because acceptance that depends on time, budget or iteration order is acceptance by accident.

### decision ownership-and-permission-proofs-share-one-ledger
The range separations [OWN-7] asks for and a counted loop's range sign goals [PAR-2] are proved in the flow ProofContext and kept as roots of its one ledger.
- rejected: an agent proposed a second range solver in the structural checker; the owner rejected it, because structural loan formation comes before the arithmetic facts it needs, and ownership and overlap must use the same captured endpoint values.
- rejected: an agent proposed a target-side overlap test; the owner rejected it, because ownership and overlap must use the same captured endpoint values.
- rejected: an agent proposed a record of retained results private to the parallel permission; the owner rejected it, because one ledger is what lets the permission read a proof the ownership check has already discharged.

### decision linked-bodies-share-the-callable-abi
WF and linked bodies with one signature share a callable ABI and permission path, a native engine inside the call; only the draft's lock choice names a host function, `release_map_reserve`.
- replaced: A hand-checked native qualification version that gated source acceptance was on main; the owner changed it, because ordinary declarations and link-selected implementations have no separate system domain to qualify.
- replaced: A source staged-loop permission chosen by a native operation or suspension classification was on main; the owner changed it, because ordinary call and loan boundaries must apply equally to source and linked bodies.
- rejected: an agent proposed special emission for system calls; the owner rejected it, because choosing a native implementation cannot change source acceptance, effect overlap or reference validity [REF-2].
- replaced: Refusing every lowering that names a host function, the draft's `release_map_reserve` included, was on main; the owner changed it, because that one's direct call then waits for no statement, and acceptance, overlap and reference validity stay as they are.
- rejected: an agent proposed ending source references early at a native call; the owner rejected it, because choosing a native implementation cannot change source acceptance, effect overlap or reference validity [REF-2].

### decision runtime-hashing-uses-maintained-sha256
The compiler's cache digests use the maintained `sha2` crate through its safe API, with locked dependencies provided before offline checks.
- rejected: an agent proposed keeping platform-specific hash intrinsics in the compiler; the owner rejected it, because the maintained safe implementation already gave lower entry-edit compile time with the same digest bytes (data: `research/experiments/modular-build-cost/RESULTS.md`).
- rejected: an agent proposed weakening complete-key and checksum validation; the owner rejected it, because the cost was scalar hashing of large retained records, which the maintained implementation cut with the same digests (data: `research/experiments/modular-build-cost/RESULTS.md`).
