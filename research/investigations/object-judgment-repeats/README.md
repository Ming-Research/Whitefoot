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

## Results

Not measured yet.
