# Termination and atomic progress

This investigation tests the second step selected in #1219. It studies a
termination contract for ordinary loops and recursive functions, the
propagation of a may-not-return declaration, and finite execution of each
atomic guard evaluation and block execution.

## Current compiler observations

The [Linux CI run](https://github.com/Ming-Research/Whitefoot/actions/runs/49774017915)
on `2e8a544a0dd1008f2b061d008ac10376052bbb32` passed both
[native probes](https://github.com/Ming-Research/Whitefoot/blob/2e8a544a0dd1008f2b061d008ac10376052bbb32/compiler/tests/programs/heap.rs).
Each probe compiled and linked one program with a bounded control and a
second mode selected by an invocation argument. Both controls returned
status zero under the same process settings as their second modes.

- **R5, a loop in an atomic block.** The witness writes the bound object
  before the loop, giving the target a use under SHARE-2. In the looping
  mode, the test ended the child at the 200 ms observation deadline. Once
  the source enters the empty ordinary loop, no edge leaves it. Under
  SHARE-3 the block therefore never finishes its access to the object. In
  an execution where a second context has begun an unguarded statement on
  the same object and the first context keeps stepping in this loop, the
  premise of WAIT-2 fails. The native probe ran the holder by itself.
- **R6, descent into a fresh child.** The unbounded mode reached the runtime
  heap-exhaustion record under a 1,342,177,280 byte process address-space
  ceiling. The watchdog allowed two seconds for that observation. At each
  recursive transfer, the body replaces the current cell's content with a
  branch and passes its newly allocated left leaf. Given available resources,
  the next activation again starts at a leaf and the same argument applies.
  Each call chooses a proper descendant of the tree after the write. The
  child is absent from that activation's entry tree. `musttail` keeps the
  source transfer from accumulating stack frames.

The active [WAIT-2 and SHARE-2 rules](../../../spec/kernel-spec.md) allow
these forms. R5's timeout is a finite observation. R6 has an external
resource stop in the observed run. Their source arguments describe the
executions without those external stops.

The original R5 sketch left its target unnamed. The first
[R6 probe](https://github.com/Ming-Research/Whitefoot/actions/runs/49772137974)
also chose `grow`, which the active prelude already declares. The probe above
uses `grow_branch` and records the heap outcome first observed in the
[rerun after renaming](https://github.com/Ming-Research/Whitefoot/actions/runs/49773399645).
