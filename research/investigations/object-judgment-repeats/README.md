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

Not measured yet.
