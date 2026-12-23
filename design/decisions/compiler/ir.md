# IR

The compiler's one IR in `compiler/src/ir.rs`, its phases, its validator, and the rewrites between its phases, whose output is the code the compiler emits.

### decision the-ir-has-an-analysis-phase
The compiler builds the IR's analysis phase before fresh proof analysis of each checked body, including symbolic instances, and generates code from rewrites of that phase.
- rejected: an agent proposed a separate value form between the checked tree and today's IR, which lowering would translate; the owner rejected it, because what is proved must be what is compiled, run speed comes before compiler work, old structure is not kept for itself, and nothing is said twice.

### decision generation-builds-the-analysis-phase-again
Generation rebuilds the analysis phase from the checked function using the same builder as the checker.
- rejected: an agent proposed passing the checker's analysis phase to generation; the architect rejected it for the owner, because retaining all forms and remapping function ids across modules would save about 0.1 s on Firn (data: `research/investigations/ir-analysis-phase/DESIGN.md`).

### decision the-ir-validator-runs-in-every-debug-assertion-build
The IR validator checks each analysis-phase function and each rewrite step's output in every build with debug assertions, the released gate-profile compiler included.
- replaced: Checking no stage's result again in the trusted path, as decision one-safe-rust-crate-with-persistent-results records, was on main; the owner changed it, because every real downstream check then validates the analysis phase, and its cost criterion reads what they pay.
- rejected: an agent proposed running the validator only in builds with a Cargo feature the gate's tests and the downstream timing turn on; the owner rejected it, because the tested and released compilers would differ, and a build without the feature would skip the validator silently.

### decision the-run-phase-is-rewritten-in-steps
Rewrites run in place in four steps (attach, expand, represent and complete, order blocks), then the program finish numbers values in definition order.
- rejected: an agent proposed one pass from the analysis phase that expands, represents and lowers types as it emits blocks in today's order; the owner rejected it, because no checkable state would stand between the phases, and it would be another translation, not the one IR rewritten step by step.
- rejected: an agent proposed the same steps with no step that orders blocks, the different order kept as a known difference; the owner rejected it, because loop depths and split work estimates read block order, so nearly every function with a branch would lose its block-by-block comparison.
- rejected: an agent proposed emitting the rewrites' value ids with unused slots; the architect rejected it for the owner, because the backend orders slots and parameters by id and reads every slot type, so the effects of numbering and switching paths could not be checked separately.
- rejected: an agent proposed ordering slots, dispatch parameters and types by definition in the backend; the architect rejected it for the owner, because that changes the same images and needs edits throughout the backend where one numbering pass suffices.
