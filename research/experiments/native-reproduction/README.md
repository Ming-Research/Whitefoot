# Native build reproducibility

Does the invocation-specific runtime directory explain differences in the
linked image, including the machine code of function fragments? Compare
cold builds of the same source with one compiler and output basename on
Linux. Use lock_on_use from the differing controls in
[the type collection study](../type-collections-once/RESULTS.md).
Keep a copy of each staging directory. Repeat with its name held fixed,
then vary cache or source root separately. Compare emitted LLVM, staged
fragment texts, runtime and program objects, ThinLTO products, executable
and .text. Reject a directory-only explanation for any difference that
persists with the directory fixed. A change in emitted wait descriptions
must be accounted for independently of runtime C paths. No timing claim.

## Linux controls on 2026-12-29

The temporary workflows at the linked runs contain the complete commands
and print the compiler edits. Ubuntu 24.04, clang 18.1.3, gate compiler,
absolute source and output arguments, same output basename. The trace
printed differences without failing on them. Read the comparisons, not
the job status. Object groups below compare sorted content digests, not
cache filenames or a mapping from names to contents.

[Directory control](https://github.com/Ming-Research/Whitefoot/actions/runs/52687191729)
at 511a12eb31 retained staged inputs and allowed a fixed directory for
serial controls. First differing byte from cmp, counted from one, in
image / extracted .text, with a dash for equal bytes:

| Link | Normal staging, two processes | Fixed staging, two processes | Fixed staging, source a to b |
| --- | --- | --- | --- |
| Plain | 929 / – | – / – | 929 / – |
| Cached whole | 929 / – | – / – | 929 / – |
| Full LTO | 813 / 3845 | – / – | 813 / 3785 |
| Function ThinLTO | 41 / 4663 | – / – | 41 / 1342 |

Changing the cache root alone under fixed staging produced no difference
in either cached mode. Plain and full LTO take no cache. With normal
staging the runtime object group changed in both cached modes. The
function build kept all 23 fragment texts and program objects equal as
groups, but the ThinLTO products differed. The staged concurrent_map.c
path appeared in the image. Changing source root alone changed the
wait description in LLVM and the fragment and program object groups.

[Relative inputs](https://github.com/Ming-Research/Whitefoot/actions/runs/52688798696)
at 1f0f02bd2a kept separate process directories and passed relative runtime
inputs and object names from each directory. Repeats were byte-identical
in all four modes. Moving the source still changed all four images and
the two LTO text sections. This isolates the effect of staging names as a
group, not which individual use of a path changed instruction selection.

[Wait control](https://github.com/Ming-Research/Whitefoot/actions/runs/52690306928)
at 6b94132847 additionally rendered logical paths in the wait constants.
Moving source and cache together gave identical images in each mode.
For deadlock_loop_join.wf with one shared cache the first build compiled
15 objects, the second reused all 15. Both stopped with status 134 and
reported the guard at 3:5, join at 25:3 and spawn at 24:5. Both named
input0.wf, the synthetic absolute-input identity. This proves the byte
control but loses the actual filename. A production rendering needs to
distinguish the inputs and preserve useful filenames.

These controls do not identify the cause of the historical Firn difference.
[The original comparison](../redis-compat/README.md) compared gate with
release and found 21 bytes in one function. Its two gate images matched.

## Cache sizes

[The pinned Firn run](https://github.com/Ming-Research/Whitefoot/actions/runs/52688812328)
stopped in base preparation with EFF-1 at halo/vm/module.wfm:113:64.
There is no Firn size result. The wait control above also built a single
module with function fragments, changing its exit code from 1 through 10
and checking each executable. File lengths in bytes, excluding directory
and filesystem overhead:

| Family | First build | Tenth build |
| --- | ---: | ---: |
| entry-modules | 6399 | 6401 |
| module-verdicts | 154140 | 403118 |
| program-objects | 9212 | 9212 |
| proof-receipts | 1909 | 19092 |
| record-meanings | 1253 | 2864 |
| runtime-objects | 478111 | 478111 |
| thinlto | 123872 | 217616 |

No composition-verdicts directory appeared in this build workload.
This sample cannot size a large program or a check-only workload.
