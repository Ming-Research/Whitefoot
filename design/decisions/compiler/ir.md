# IR

The compiler's one IR in `compiler/src/ir.rs`, its phases and its validator.

### decision the-ir-has-an-analysis-phase
The IR in `compiler/src/ir.rs` has an analysis phase, built and validated from each checked function before its fresh proof analysis, symbolic instances included, and never lowered.
- rejected: an agent proposed a separate value form between the checked tree and today's IR, which lowering would translate; the owner rejected it, because what is proved must be what is compiled, run speed comes before compiler work, old structure is not kept for itself, and nothing is said twice.
