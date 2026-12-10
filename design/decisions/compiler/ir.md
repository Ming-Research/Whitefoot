# IR

The compiler's one IR in `compiler/src/ir.rs`, its phases, its validator, and the rewrites between its phases, whose output is the code the compiler emits.

### decision the-ir-has-an-analysis-phase
The IR in `compiler/src/ir.rs` has an analysis phase, built and validated from each checked function before its fresh proof analysis, symbolic instances included; the compiler emits its rewrites.
- rejected: an agent proposed a separate value form between the checked tree and today's IR, which lowering would translate; the owner rejected it, because what is proved must be what is compiled, run speed comes before compiler work, old structure is not kept for itself, and nothing is said twice.
- replaced: Generating code by a direct walk of the checked statements, with the rewrites only compared with it in builds with debug assertions, was on main; the owner changed it, because the value form was still built by two translators, not once.

### decision generation-builds-the-analysis-phase-again
Code generation builds each function's analysis phase again from its checked function, apart from the one the checker builds and validates.
- rejected: an agent proposed handing generation the checker's analysis phase; the owner rejected it, because a cross-module handoff, whole-program function numbers and every phase kept in memory would save 0.1 s of Firn's 12.4 s check (data: `research/investigations/ir-analysis-phase/DESIGN.md`).

### decision the-ir-validator-runs-in-every-debug-assertion-build
The IR validator checks each analysis-phase function and each rewrite step's output in every build with debug assertions, the released gate-profile compiler included.
- replaced: Checking no stage's result again in the trusted path, as decision one-safe-rust-crate-with-persistent-results records, was on main; the owner changed it, because every real downstream check then validates the analysis phase, and its cost criterion reads what they pay.
- rejected: an agent proposed running the validator only in builds with a Cargo feature the gate's tests and the downstream timing turn on; the owner rejected it, because the tested and released compilers would differ, and a build without the feature would skip the validator silently.

### decision the-run-phase-is-rewritten-in-steps
The rewrites take the analysis phase to the run phase in place, each step validated (attach, expand, represent and complete, order blocks), and the finish numbers values in definition order.
- rejected: an agent proposed one pass from the analysis phase that expands, represents and lowers types as it emits blocks in today's order; the owner rejected it, because no checkable state would stand between the phases, and it would be another translation, not the one IR rewritten step by step.
- rejected: an agent proposed the same steps with no step that orders blocks, the different order kept as a known difference; the owner rejected it, because loop depths and split work estimates read block order, so nearly every function with a branch would lose its block-by-block comparison.
- rejected: an agent proposed emitting the rewrites' own value ids, unused slots included; the owner rejected it, because the backend orders slots and parameters by id and walks every slot's type, so images would differ from main's for two causes with no version to check byte for byte.
- rejected: an agent proposed making the backend order slots, dispatch parameters and walked types by definition instead of by id; the owner rejected it, because it changes the images as much as the numbering does, in several places of the backend instead of one.
