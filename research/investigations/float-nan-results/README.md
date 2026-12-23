# The bits of a NaN that an accepted program reads

Question (#1780): does one accepted program read different NaN bits on
different machines, and how many instructions does each way of fixing the bits
add to the generated code?

The rule chosen is that a float type has one NaN [OP-8]. This record gives the
two facts the choice rests on, as they were before that rule. Both come from one run of a temporary workflow
on commit e8ae3ceb4
(<https://github.com/Ming-Research/Whitefoot/actions/runs/51208142952>), on
2026-12-22: `ubuntu-24.04` (x86-64, clang 22.1.8) and `macos-15` (AArch64,
Apple clang 17.0.0).

## The bits differ

The program `nan_bits.wf`, kept at that commit, makes NaNs in seven ways and
returns one bit for each; the conformance case `op8-pos-one-nan` now holds its
checks. The compiler accepts it. "Run" operands depend on the argument count, so the
optimizer cannot compute them.

| Question | x86-64 | AArch64 |
| --- | --- | --- |
| run `inf - inf` has its sign set | yes | no |
| constant `inf - inf` has its sign set | no | no |
| run `0 * inf` has its sign set | yes | no |
| run `sqrt(-1)` has its sign set | yes | no |
| a sum keeps the payload of its NaN operand | yes | yes |
| `frem(1, 0)` has its sign set | yes | no |
| `frem(inf, 1)` has its sign set | yes | no |
| exit code | 125 | 16 |

On x86-64 the constant and the run `inf - inf` differ in one program, so the
result also depends on what the optimizer computes at compile time.

## The instructions each way adds

*Every result*: each operation that can make a NaN is followed by a test and a
select of the canonical quiet NaN. *Every reader*: the arithmetic is left
alone, and the test and select stand where a program reads a NaN's bits, at
`reinterpret` from a float and at `fcopysign`'s sign operand.

One operation at `-O2`, returns left out:

| Operation | x86-64 plain | x86-64 fixed | AArch64 plain | AArch64 fixed |
| --- | --- | --- | --- | --- |
| `fadd`, every result | 1 | 8 | 1 | 5 |
| `reinterpret::<f64, u64>`, every reader | 1 | 4 | 1 | 5 |
| `fcopysign`, every reader | 3 | 6 | not compared | not compared |

The AArch64 `reinterpret` count includes one instruction the test's wrong NaN
constant (`0x7FF8000000001400`) needed and the right one does not.

Whole modules, instructions in the assembly at `-O2`. The programs' LLVM text
was rewritten and compiled for each target:

| Program | x86-64 plain | every result | every reader | AArch64 plain | every result | every reader |
| --- | --- | --- | --- | --- | --- | --- |
| `mandelbrot_grid` | 155 | 163 | 155 | 127 | 123 | 127 |
| `adaptive_quadrature` | 520 | 903 | 523 | 481 | 673 | 484 |
| `fir_filter` | 238 | 244 | 238 | 239 | 174 | 239 |
| `geometry_vectors` | 38 | 109 | 38 | 39 | 67 | 39 |
| `feedback_controller` | 119 | 299 | 119 | 105 | 177 | 105 |
| `par_layout` | 1579 | 2323 | 1584 | 1042 | 1397 | 1046 |
| `compute/mandelbrot` | 316 | 386 | 316 | 249 | 311 | 249 |
| `compute/quadrature` | 209 | 501 | 209 | 205 | 353 | 205 |
| `compute/stencil` | 558 | 670 | 592 | 481 | 517 | 497 |
| `compute/fir` | 270 | 249 | 270 | 253 | 227 | 253 |

## Limits

These are counts of instructions, not times. A lower count is not faster code:
it can come from a loop that is no longer unrolled or vectorized (a guess, not
checked). *Every result* here tests after each operation. A compiler could test
only where a result is stored, passed, returned or read, which would add less;
that form was not built.

## Who reads the bits

In the compiler at 05b45f10a, found by searching the emitter and the runtime's
C source: `reinterpret` from a float, `fcopysign`'s sign operand, and the
snapshot encoder, which copies a scalar's stored bytes
(`compiler/src/backend/completion/snapshot_export.c`). No other reader was
found.

Halo-wf, read on 2026-12-22 at its main line's 6be1efed8478, reads them.
`lib/halo/number/format.wf` prints a NaN's sign, taken through
`reinterpret::<f64, u64>`, and its oracle test
`tests/halo-oracle/expected/lua-core/nonfinite.txt` expects `tostring(0/0)` to
be `-nan`, the reply of Redis on x86-64. With one NaN read as
`0x7FF8000000000000`, the same source prints `nan` and that test fails (read
from the source, not run). Printing `-nan` for every NaN restores that reply;
`tostring(-(0/0))`, which is `nan` in the reference, then prints `-nan`.
The expected replies of `math-mod` and `math-powers` hold no NaN. Halo's other
files, Firn-wf and Snowghost-wf were not searched.
