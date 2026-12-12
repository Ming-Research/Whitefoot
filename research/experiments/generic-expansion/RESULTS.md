# Generic expansion measurements

The [comparison and rejection criteria](../../investigations/generic-expansion/README.md)
were recorded in `d38b44bb56906d0fd625c1ee55912a8528bc30fa`. The first
pilot checks the evidence reader and whether CI can deliver its data.

## Negative controls

On 2026-12-12 the manual `firn-check-time` request with
`arguments=generic-expansion=pilot` ran the script from
`58b768300884502041892ef924dba0ed8ae4c6a3` in the base checkout
`0c6b1d3161bc3e87c86fc2b66d347f817c199a98`. Preparation in Actions run
`48990813112`, job `150684675260`, exited with status 1 before timing.
Its 17 diagnostics came from deliberately altered readings in
[negative_controls](evidence.py). The run produced no compiler measurements.

| Altered observation | Errors detected |
| --- | --- |
| Requests | Lost second site for the same instance, spurious third site |
| Origins and vectors | Unrelated eligible source, lost origin, lost vector, enlarged union |
| Decisions | Wrong B and C minima, duplicate witness vector, pending work on completion |
| Callback | Missing component edge, changed caller verdict, spurious execution edge |
| Other readings | Extra step key, duplicated shared child, missed terminal error, missing proof root field |

The self-test keeps these inputs. Each must fail at its intended comparison
and the unaltered input must pass. This checks the reader alone.

## Delivery pilot

In [pilot.wf](pilot.wf) two different call sites request the same leaf.
Expect one emitted entry each for the fork and the leaf. Count public LLVM
entries separately from any internal `.body` definitions, following
[the backend tests](../../../compiler/src/backend/tests/generics.rs).
An emitted entry cannot establish how many times a body was checked.

Each side prepares the same source, runs the self-test and checks the
source with its own stock compiler. The preparation also runs
`--emit-llvm` separately. Its step summary carries the self-test results,
input and output hashes, verdict, emission status, bytes and definitions.
The timed command checks only the pilot source on one core without a
program cache. Use a relative resolution of 0.2 for this first sample to
inspect the spread of short checks. No speed comparison rests on it.

## Existing controls

Fast CI run `48991822208`, job `150687922212`, passed all 12 requested
tests at `cb4d25c1e01d0fdd0c1fa25ee672c8210ce30c8c`. The expectations
come from the [active manifest](../../../tests/conformance/manifest.jsonl)
and the [draft ledger](../../../tests/conformance/next/ledger/t4.jsonl).

| Cases | Expected result verified by the existing tests |
| --- | --- |
| `fn6-pos-closed-term-callback-cycle` | Exit 0 |
| `fn6-neg-caller-parameter-in-cycle`, `fn6-neg-permuted-cycle`, `fn6-neg-growing-function-argument` | Reject under FN-6 |
| `const1-pos-operation-value-inside-parameter-range`, `const1-neg-operation-value-outside-parameter-range` | Exit 0 and reject under CONST-1, respectively |
| `stor8-pos-uncalled-supplied-actual`, `stor8-neg-called-allocating-actual` | Accept and reject under STOR-8 in the active cases, accept and reject under MOD-17 in the ledger |
| `fn9-pos-recursive-cross-module-written` | Accept |
| [Hash map program](../../../compiler/tests/programs/containers.rs) | Owned pairs preserved in both lowering modes |

The two STOR-8 cases keep the generic function in the caller's own module.
The [cross-module control](callback/common/modules.wfg) puts it in a
separate module as in the FN-9 case. Copy `callback/common` into fresh
scratch for each variant. Install [uncalled.wf](callback/uncalled.wf) or
[called.wf](callback/called.wf) as `relay/relay.wf` in that copy.
All other files are identical. The following are independent predictions
for this pair. The 12 tests above do not check them.

| Observation | Uncalled | Called |
| --- | --- | --- |
| Caller verdict under MOD-8 | Accept | Accept |
| Component edge from main to allocate under FN-9 and draft CALL-6 | Present | Present |
| Execution path from main through forward to allocate | Absent | Present |
| Entry small under STOR-8 and draft MOD-17 | Accept | Reject at allocate |

## Small input oracles

These expectations apply to concrete instances. Keep canonical symbolic
seeds separate when comparing these projections, and include them again
in the full checking context.

- In [sources.wf](small/sources.wf), the two closed sites in main are s
  and t. The only implicit target is leaf. The two open calls from s
  forward u8 and u16. The call from t forwards u8. Changing just t to
  supply u32 raises the union size from two to three. It leaves the
  largest per-origin count at two. At K = 1 only C on the first input
  can finish. At K = 2 both B and C can finish on both inputs.
- In [reset.wf](small/reset.wf), each call replaces one position with
  u16 and forwards the other. Both edges stay open as written. From
  (u8, u8) the implicit arrivals are (u16, u8), (u8, u16) and
  (u16, u16). The last vector is reached in both orders. The three
  vectors and the original seed make four distinct reset instances.
- In [repeated.wf](small/repeated.wf), the start, middle and leaf
  functions have one concrete instance each. The two distinct Pair
  applications each store two links to one child. Fully expanding the
  leaf's argument in text would print u8 four times.

Combine [circuit.wf](small/circuit.wf) with exactly one of
[unsatisfiable.wf](small/unsatisfiable.wf) and [one-error.wf](small/one-error.wf).
The variants differ in one binder use. The truth table gives the values
delivered to terminal in source order.

| x | y | x × (1 − x) | x × (1 − y) |
| --- | --- | --- | --- |
| 0 | 0 | 0 | 0 |
| 0 | 1 | 0 | 0 |
| 1 | 1 | 0 | 0 |
| 1 | 0 | 0 | 1 |

For zero, the argument to get is 255. For one it is 256, so CONST-1
must reject that application to a u8 parameter. A traversal that stops
at a structural limit before reaching it cannot confirm this prediction.
