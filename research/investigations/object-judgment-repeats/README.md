# SHARE-1 object judgments judged again

## Question

The checker judges [SHARE-1]'s two object rules, that a shared object's
linear state holds no handle to itself and that a frozen object's content
has no part that changes, over every instance of the selected view after
every pass that may intern an instance. On 2026-12-02 the owner measured
Firn's `firn-test` rebuild after a one-line change with the compiler Firn
pins (`63b7cbb03820`): 1,403,432 shared-state judgments and 79.48 processor
seconds. A copy of that compiler that kept an accepted judgment once the
instance's types were complete judged 565 times and took 59.68 s, with the
same LLVM text and program.

This investigation asks whether the same change on main, keeping each
instance either judgment accepts once every nominal it reaches is complete
and outside a postcondition's context, gives the same saving on the same
build with the same output.

## Arms and measure

- Base: `whitefootc` built with the `gate` profile at the merge base of the
  work's branch with main.
- Changed: the same at the branch head, which adds the kept set.
- Count builds: each arm again, with a measurement-only patch, applied in the
  temporary workflow and never merged, that prints one line per judgment with
  the check it belongs to and the instance's id. A `NominalId` is local to
  one check, so an instance is a pair of check and id, and the instance count
  of a build is the sum over its checks.
- Workload: Firn-wf `a4963ed` (main on 2026-12-02, pinned to
  `wf-63b7cbb03820`), Firn's `firn-test` command, `--par --par-call-grain off
  --graph firn/modules.wfg --entry firn --cache <dir> -o <out>`, from Firn's
  root. Each arm builds once from nothing into its own cache. Each round then
  copies that cache, applies req-a (`firn/server/promoted.wf`:
  `if held_bytes > 1073741824_u64 {` becomes
  `if 1073741824_u64 < held_bytes {`, the owner's change) and rebuilds.
- Host and timing: the self-hosted 14900K runner, every compiler process
  pinned to CPU 2, processor seconds (user and system of the compiler and the
  clang and linker it waits for) read with `getrusage(RUSAGE_CHILDREN)`.
  Three rounds alternate the arms' order. The runner runs other jobs at the
  same time, so wall seconds are reported beside and not judged.
- Output: the two arms' programs from the same round, and their
  `--emit-llvm` texts after req-a, compared with `cmp`.

If main's compiler refuses Firn-wf `a4963ed`, the same comparison runs
between the pin and the pin with this change applied, which is the owner's
build exactly; the in-repository `apps/firn` then checks the count bound and
byte identity on main but cannot show the time, since it has three shared
handle types and no frozen object.

## Predictions and criterion

Written before the first run.

- Base, after req-a: about 79 to 80 processor seconds, about 1.40 million
  shared-state judgments.
- Changed, after req-a: about 60 s, shared-state judgments in the hundreds.
- Frozen-content judgments: no earlier figure. Predicted to fall from about
  the number of passes times the frozen instances to about the number of
  frozen instances, with a time effect under 1 s.
- The two arms' programs and LLVM texts are byte-identical.

The change is rejected if, in any round, the changed arm's rebuild saves
less than 10 processor seconds against the base arm; if either judgment's
count in the changed arm is more than 10 times its instance count; or if the
programs or LLVM texts differ in any byte.

## What guards the kept set

Each condition under which an instance is kept was dropped in a commit of
its own, then reverted at once, and the three tests of
`compiler/src/semantic/tests/object_judgments.rs` and the SHARE-1
conformance cases were run on it through the fast workflow on 2026-12-03.

| Commit | What it does | Run | What turned red |
|---|---|---|---|
| 147172d59 | the code before the change, with the tests | 47028044893 | the count test: `Shared<State>` judged 215 times for 1 |
| 32fdae493 | judges no object instance | 47026795196 | the three `share1-neg-*-own-handle` cases (accepted), both mid-completion tests, the count test; the other 110 SHARE-1 cases stay green |
| 90b35394f | keeps a shared instance whose state reaches an incomplete nominal | 47026807561 | the `Node` mid-completion test (accepted); the four own-handle cases stay green |
| 43bcffc63 | keeps a frozen instance whose content reaches an incomplete nominal | 47026801302 | the `Data` mid-completion test (accepted); six frozen reject cases stay green |
| 7aac17322 | keeps a shared instance inside a postcondition's context | 47026822615 | nothing: every conformance case and both mid-completion tests pass |

The completeness condition is needed today. A struct's fields are formed one
after another, and a `Box` field's referent runs both judgments while the
struct still has no fields, so an instance reached through it is first
judged and accepted against an empty struct. Without the condition that
early acceptance is kept and the program is accepted.

With no object instance judged, every frozen-content reject case of the
conformance corpus is still rejected. Read from the code, not run apart: the
same judgment is also made where a type argument of a frozen-content
parameter is formed (`check/generics.rs`), which `frozen_new::<T>` and a
written `Frozen<T>` both reach. The judgment over instances is the one that
rejects only when the content's type was still incomplete at that point, as
in the frozen mid-completion test, and no conformance case has that shape.

No input observes the postcondition condition. The bound of a type parameter
is found at a group application, which lies outside any postcondition, so
the postcondition's own records give the same answer; the condition is kept
because the judgment reads its context, and costs one more judgment per
instance in a postcondition's context.

## Results

### Main's compiler and Firn-wf a4963ed

The first run (47028357919, the temporary workflow at f0aea0d3c) stopped at
the base arm's first build: main's compiler refuses Firn-wf `a4963ed` with
MOD-4, because Firn's alias `OrderedNode` names
`std::collections::ordered_map::OrderedNode`, which main's library no longer
lets other modules reach. The comparison therefore ran as planned for that
case, on two pairs:

- pin: `63b7cbb03820` against the same with this change applied (the diff of
  `check.rs` and `nominal_instances.rs` from the merge base, which applies
  cleanly), on Firn-wf `a4963ed` with req-a: the owner's build;
- main: the merge base `872162440` against the branch head `ccb777fc9`, on
  the repository's `apps/firn`, with `if idle != 0_u64 {` in
  `apps/firn/server/server.wf` written `if 0_u64 != idle {`.

### Times and counts

Run 47029143688, the temporary workflow at `ccb777fc9`, 2026-12-03, host
MBSDESKTOP (i9-14900K), every compiler process on CPU 2. Processor seconds of
the rebuild after the one-line change, the clang and link it waits for
included. The one-minute load average was 1.18 to 2.29 at the start of
each rebuild and 6.18 at the start of the first build from nothing.

| Pair | Round | Base | Changed | Saved |
|---|---|---|---|---|
| pin | 1 (base first) | 77.67 | 57.82 | 19.85 |
| pin | 2 (changed first) | 82.07 | 58.57 | 23.50 |
| pin | 3 (base first) | 79.76 | 58.20 | 21.56 |
| main | 1 | 10.30 | 10.19 | 0.11 |
| main | 2 | 10.27 | 10.19 | 0.08 |
| main | 3 | 10.25 | 10.12 | 0.13 |

Builds from nothing: pin 99.80 against 76.94 s, main 15.44 against 15.18 s.

Judgments in the same rebuild, from the count builds; an instance is one
check's instance, summed over the build's two checks:

| Pair and arm | Shared-state judged | Instances | Frozen-content judged | Instances |
|---|---|---|---|---|
| pin, base | 1,403,432 | 40 | 194,160 | 6 |
| pin, changed | 40 | 40 | 6 | 6 |
| main, base | 56,109 | 28 | 3,266 | 4 |
| main, changed | 28 | 28 | 4 | 4 |

The base arm reproduces the owner's count exactly (1,403,432) and the time
within 2.6 s of the owner's 79.48. The changed arm judges every instance once
and saves 19.85 to 23.50 s in every round, against the 10 s criterion and the
owner's 19.80. `apps/firn` holds too few instances for its time to show the
change. The frozen-content judgment, which the owner's copy left as it was,
fell from 194,160 judgments to 6.

### Output

The `--emit-llvm` texts of the two arms are byte-identical in both pairs
(39,572,725 bytes for Firn, 6,236,481 for `apps/firn`). The linked programs
differed in every round of both pairs. Each arm had built in its own cache
directory and written its own output path, so run 47032177231 (the temporary
workflow at `a32998d94`, after main's `24c550ff1` was merged) built each
arm's program again from nothing and then after the change, both arms at the
same cache and output paths, with one control: the base compiler again at
another cache path.

| Comparison | Bytes that differ | Strings that differ |
|---|---|---|
| pin, base against changed, same paths | 24 | `/tmp/whitefootc-3684456-0/concurrent_map.c` against `-3698059-` |
| pin, base against base at another cache path | 25 | the same path, `-3684456-` against `-3709955-`, and the build-id beside the interpreter path |
| main, base against changed, same paths | 24 | `/tmp/whitefootc-3739211-0/concurrent_map.c` against `-3741816-` |
| main, base against base at another cache path | 24 | the same path, `-3739211-` against `-3744417-` |

Each count is the number of digits in which the two process ids differ (4,
5, 4 and 4) plus 20, the length of a SHA-1 build-id. The runtime's
`concurrent_map.c` is written to a directory named by the id of the
compiler process that builds it and its path is compiled into the program;
the other 20 bytes, by their number and by their place beside the
interpreter's path, are the build-id the linker computes over the result. So two programs built by the same
compiler differ in the same bytes, and the programs of the two arms differ in
nothing else.

Against the criterion written above, which asked for byte-identical
programs, this result fails, and so would any two builds of any compiler:
the comparison of linked programs cannot tell a change that alters code from
one that does not. What it does show is that the two arms' programs differ
only where the control's do. The owner's earlier comparison found equal
programs, most likely because both of its arms were one compiler binary with
a switch and rebuilt from copies of one cache, so they shared one compiled
runtime; that was not checked here.

The criterion above stays as it was written. The work's acceptance replaced
its program half afterwards with a comparison against the control: the LLVM
texts byte-identical, and the two arms' programs, built at the same paths,
differing in no more bytes than the control's two builds and only in the
embedded runtime source path and the build-id. This result meets that.

## The temporary workflow

`.github/workflows/tmp-share1-kept.yml` ran on the 14900K for a pushed head
whose commit message held `[measure]`, and was removed in `252194877`:

- `f0aea0d3c`, run 47028357919: main against branch on Firn-wf, stopped at
  MOD-4;
- `ccb777fc9`, run 47029143688: the times and counts above, with the count
  patch the file holds;
- `a32998d94`, run 47032177231: the programs built at the same paths.
