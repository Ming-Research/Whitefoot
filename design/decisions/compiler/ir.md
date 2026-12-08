# IR

The compiler's one IR in `compiler/src/ir.rs`, its phases, its validator, and the rewrites between its phases, compared with lowering's output.

### decision the-ir-has-an-analysis-phase
The IR in `compiler/src/ir.rs` has an analysis phase, built and validated from each checked function before its fresh proof analysis, symbolic instances included; rewrites of it are never emitted.
- rejected: an agent proposed a separate value form between the checked tree and today's IR, which lowering would translate; the owner rejected it, because what is proved must be what is compiled, run speed comes before compiler work, old structure is not kept for itself, and nothing is said twice.

### decision the-ir-validator-runs-in-every-debug-assertion-build
The IR validator checks each analysis-phase function and each rewrite step's output in every build with debug assertions, the released gate-profile compiler included.
- replaced: Checking no stage's result again in the trusted path, as decision one-safe-rust-crate-with-persistent-results records, was on main; the owner changed it, because every real downstream check then validates the analysis phase, and its cost criterion reads what they pay.
- rejected: an agent proposed running the validator only in builds with a Cargo feature the gate's tests and the downstream timing turn on; the owner rejected it, because the tested and released compilers would differ, and a build without the feature would skip the validator silently.

### decision debug-assertion-builds-compare-the-rewrites-with-lowering
Every build with debug assertions also rewrites each lowered function from its analysis phase and stops with an internal lowering failure where the result differs from lowering's.
- rejected: an agent proposed comparing only in builds that ask for it, as the gate's tests and the conformance adapter would and downstream builds would not; the owner rejected it, because a build path that forgot to ask would compare nothing silently, and downstream builds would go unchecked.

### decision the-run-phase-is-rewritten-in-steps
The rewrites take the analysis phase to the run phase in place, each step checked by the validator: attach, expand into placeholders, represent with target types, complete chunks, order blocks.
- rejected: an agent proposed one pass from the analysis phase that expands, represents and lowers types as it emits blocks in today's order; the owner rejected it, because no checkable state would stand between the phases, and it would be another translation, not the one IR rewritten step by step.
- rejected: an agent proposed the same steps with no step that orders blocks, the different order kept as a known difference; the owner rejected it, because loop depths and split work estimates read block order, so nearly every function with a branch would lose its block-by-block comparison.
