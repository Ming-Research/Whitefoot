# IR

The compiler's one IR in `compiler/src/ir.rs`, its phases and its validator.

### decision the-ir-has-an-analysis-phase
The IR in `compiler/src/ir.rs` has an analysis phase, built and validated from each checked function before its fresh proof analysis, symbolic instances included, and never lowered.
- rejected: an agent proposed a separate value form between the checked tree and today's IR, which lowering would translate; the owner rejected it, because what is proved must be what is compiled, run speed comes before compiler work, old structure is not kept for itself, and nothing is said twice.

### decision the-ir-validator-runs-in-every-debug-assertion-build
The IR validator checks each analysis-phase function in every build with debug assertions, the released gate-profile compiler included.
- replaced: Checking no stage's result again in the trusted path, as decision one-safe-rust-crate-with-persistent-results records, was on main; the owner changed it for the analysis phase, because every real downstream check then validates it, and its cost criterion reads what they pay.
- rejected: an agent proposed running the validator only in builds with a Cargo feature the gate's tests and the downstream timing turn on; the owner rejected it, because the tested and released compilers would differ, and a build without the feature would skip the validator silently.
