# Inlining

What the compiler tells LLVM about inlining the functions it emits.

### decision every-emitted-definition-carries-the-inline-hint
Every definition the compiler emits carries LLVM's `inlinehint`; the C runtime and `ordinary_values.ll` keep LLVM's defaults, and LLVM prices each call not marked `noinline` or `alwaysinline`.
- replaced: LLVM's ordinary inline threshold for every definition was on main; the architect changed it for the owner, because the hint makes hash-map remove-insert 5% to 8% and Halo's `fib` 8% faster for 5.2% more Halo code (data: `research/investigations/inline-policy/DESIGN.md`).
- rejected: an agent proposed an inline threshold of 325 for the whole build; the architect rejected it for the owner, because it covers the C runtime too, grows the corpus's code by 7.3% and must reach every compile and link (data: `research/investigations/inline-policy/DESIGN.md`).
- rejected: an agent proposed adding branch padding to the hint; the architect rejected it for the owner, because every x86 program would carry it for one older processor family, and iterating 1,000 pairs was 1% to 10% slower (data: `research/investigations/inline-policy/DESIGN.md`).
