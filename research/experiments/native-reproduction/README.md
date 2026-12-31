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

The earlier [Firn ten-builds measurement](../measure-firn-first-run/README.md)
in [run 47958571932](https://github.com/Ming-Research/Whitefoot/actions/runs/47958571932)
reported 208,776,661 bytes in the build cache after one cold build and nine
constant edits. That workload built without fragments, so it created no
ThinLTO cache. The older [cache-slot experiment](../cache-slots/README.md)
measured a different quantity, the whole work state under the old retention
policy. It grew from 543.9 MB on the first request to 1,084.8 MB after ten
more requests. Emitted modules grew from 98.0 to 587.8 MB and program objects
from 10.0 to 60.0 MB. The totals have different scopes and request counts.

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
The pinned Firn and Halo revisions need to accept that workload on both sides
before another comparison can give a ten-builds result. One whole-program
slot per logical program and mode remains the storage policy. Its full input
validation handles same-named source bundles sharing a cache. Separate cache
directories preserve independent histories. The inactive cache directory is
caller-owned and can be removed as a unit. A size limit or a linker pruning
policy still needs per-family evidence from the fragmented workload.

### File counts for build and check edits

[Family counts](https://github.com/Ming-Research/Whitefoot/actions/runs/52994764627)
at 5a1fed7c2f, Ubuntu 24.04, gate compiler: the same one-module graph, its
exit code edited from 1 through 10. After each edit it was built with
function fragments, checked with its entry and checked without one, each in
its own cache. Every built program returned its exit code. Entries are file
count / bytes after the first and the tenth edit.

| Family | Build | Check with entry | Check without entry |
| --- | --- | --- | --- |
| entry-modules | 1 / 6399, 1 / 6401 | none | none |
| program-objects | 4 / 9212, 4 / 9212 | none | none |
| runtime-objects | 14 / 480987, 14 / 480987 | none | none |
| module-verdicts | 17 / 154140, 35 / 403118 | 17 / 154140, 35 / 403118 | 7 / 58717, 25 / 307695 |
| proof-receipts | 2 / 1909, 20 / 19092 | 2 / 1909, 20 / 19092 | 1 / 1718, 10 / 17182 |
| record-meanings | 7 / 1253, 16 / 2864 | 7 / 1253, 16 / 2864 | 2 / 358, 11 / 1969 |
| thinlto | 19 / 123872, 55 / 217616 | none | none |
| composition-verdicts | none | 2 / 29509, 20 / 295091 | none |

The first three families keep their slots. The other five add records for
each distinct edit and nothing removes them: module-verdicts about 28 kB,
composition-verdicts about 30 kB, thinlto about 10 kB, proof-receipts about
2 kB and record-meanings under 200 bytes per edit in this program. These
rates belong to this program only. The treatment for all five is the one
above: the cache is the caller's, and an inactive cache directory can be
removed as a unit. This answers the check-only workload for a small program,
not for a large one.

## The historical x86-64 AddressSanitizer crash

This is a record of earlier evidence, not a new reproduction. Item 238's
unmerged branch emitted dispatch calls with `preserve_nonecc` and the
`no_callee_saved_registers` attribute. With the host LLVM 22 on x86-64, in
check run 45865199275, the program of
`programs::heap::owned_link_cursors_walk_edit_and_reset_lists_and_trees`
built under AddressSanitizer ended on SIGSEGV with the instruction pointer
equal to a data address. The calling function had a realigned frame
(`andq $-32, %rsp`) and saved RBP around the attributed call. Commit
0e3f19dc0f on that branch avoided the shape with an entry function. Two small
programs did not reproduce the crash: a direct attributed call from a
function with an over-aligned local, and a read of the stack pointer at the
first instruction of the called part. There is therefore no minimal witness,
and whether it is an LLVM defect is not established.

The current emitter writes `preserve_nonecc` calls without that attribute.
`preserve_none_dispatch_has_no_conflicting_callee_saved_register_contract`
keeps the combination out of generated dispatch. It does not show that the
combination was the cause.

## Runtime storage boundaries

The concurrent map retains spare cell arrays only after the last table user
leaves. Existing sanitizer cases exercise mapped and pooled arrays, keeping
old readers valid and checking reuse and a report after retirement into the
spare. Retired tables keep their old readers until `detach_retired_locked`
detaches them. A detached table is immediately released or its cells become
the existing spare, so it has no intermediate period to mark separately.

Returned small nodes remain mapped in the map's entry chunks. The return
happens at removal under the cell lock after readers drain, or during
exclusive map access. The free-list link remains readable while the returned
payload is marked. Reuse clears the mark before filling the node, and chunk
teardown clears shadow state before unmapping. The large-node pool owns its
own return boundary. The new map test holds and releases a valid entry
reader, then exercises both the returned payload access and reuse of the
same slot.
[The sanitizer run](https://github.com/Ming-Research/Whitefoot/actions/runs/52992989849)
passed the map test under AddressSanitizer and ThreadSanitizer on Linux and
reported use-after-poison for the returned entry read. With the marking
removed, that read returned the old value and the check failed.

Linux io_uring maps its submission, completion and request-entry areas as
shared kernel mappings. Their teardown releases the mappings rather than
returning suballocations to a compiler-owned free list. The map's marking
policy therefore adds no access transition to the ring. The snapshot
sources `fork_capsule.c` and `snapshot_export.c` are absent from the current
runtime tree.

## Focused regressions and whole checks

| Original check | Partition or shared evidence |
| --- | --- |
| Native conformance and reverse receipt adapter walks | The ordinary source case is selectable as `conformance/<id>`. The reverse walk still tests shared receipts across source paths and the complete population. |
| State, derivation, permissions, named accumulations, sources and redundancy corpus checks | The full tests consume one shared recording and assert coverage, totals or cross-case properties over it. A plain conformance case exercises its source verdict but does not certify those aggregate properties. |
| Pinned repairs and rejection-kind coverage | The full tests share actual rejected and repaired programs and compare the set of reached kinds with the compiler's complete enumeration. |
| Documentation-string differential | The independent cases are named by the edited record or group of string forms. The long mixed code-and-doc walk stays together because each operation reuses or replaces the slot left by the previous operation. |
| Guarded and invariant chain growth | Each compares runs at multiple lengths to check a growth ratio. A single length cannot establish the bound. |
| Blocked compute | Prefix and histogram each have sequential and parallel tests that run the same independent oracle. |
| Directory enumeration | The three malformed record forms, the self/parent batch followed by entries, and the final self/parent batch are separately selectable. |
| Deterministic I/O | Read failure, clean read, short write and full write are separate. Each keeps its original status and trace assertions. |
| Container ownership | Owned hash-map pairs and indexed membership have separate tests for each lowering mode. Each keeps its source oracle and allocation ledger. |
| Documentation examples | README, guide and manual examples have separate discovery checks. A multi-file example is checked as one program. |
| Receipt coverage and decided conditions | The receipt check compares a reused population over host spellings. The decided-condition scan filters runnable cases by the conditions their compiler actually decides and checks the resulting population. Its focused tests still cover individual edge rules. |

[A fast run of the selections](https://github.com/Ming-Research/Whitefoot/actions/runs/52992060107)
ran 73 and skipped three by their earlier recorded times: the mid-stream read
failure, the forced short write and the self/parent batch followed by
entries. The indivisible checks remain in the full suite.
