# Facts one iteration of a loop does not have

Item #1769 asks why the compiler let two iterations of an `apart` loop
overlap although both write one element, and what else rests on the same
mistake. The rules are [RANGE-5] and [PAR-2] of the active specification,
amended by the [log](../../../spec/log.md)'s entry of 2026-12-22, "one
iteration's certificate and permission use no fact of the iterations before
it".

## Question and criterion

Does the compiler use, for two iterations judged as overlapping, a fact that
holds only because earlier iterations completed? A program shows it when it
is accepted and its loop permitted, and the same source gives another result,
a ThreadSanitizer report or a memory fault with `--par` that it does not give
in order. A cause is confirmed when removing it removes the permission or the
acceptance.

## Programs and results

Runs of 2026-12-22 on GitHub's `ubuntu-24.04` machines with four workers. The
first is main's compiler at `87badabee` (run 51207770008), the second the
amended one (run 51207771168). "Wrong" is five runs of five.

| program in `probes/` | main, in order | main, `--par` | amended |
|---|---|---|---|
| `inner-invariant.wf`, the item's program | right | wrong; ThreadSanitizer reports races | rejected, RANGE-5 |
| `local-invariant.wf`, one local invariant and no inner loop | right | wrong; ThreadSanitizer reports races | rejected, RANGE-5 |
| `inner-no-invariant.wf`, the first without its inner invariant | rejected, RANGE-5 | rejected | rejected, RANGE-5 |
| `inner-invariant-no-certificate.wf`, the first without `apart` | right | right, loop not permitted | the same |
| `diverging/range-obligation.wf`, never ends in order | runs until stopped | dumps core, three runs of three | loop not permitted, runs until stopped |

The last program reads `data` at an index that only the range header
invariant bounds. An iteration that starts before the ones ahead of it end
reads past the array.

`compiler/src/semantic/tests/apart_alone.rs` holds the further shapes, each
judged and none executed: an operand interval, what a call ensures where its
requirement rests on the header invariant, a certificate of a loop inside,
the separation of two statements of the body, and a construction whose range
type invariant the header's proves. `apart_alone_sources.rs` beside it holds
the partial operations: exact `-` and `%`, an exact `cvt`, the length of
`&s^[a..b]` and `take_back`, each defined only through the header invariant.

## Cause

1. The certificate starts each execution in the loop's entry state, where the
   loop's header invariant need not hold, but took the body's invariants, what
   its calls ensure and the recorded operand intervals as facts. They were
   proved in order, where the header invariant holds. With `done` still 0 and `y <= done`, the branch
   on `0 < y` is contradictory, and a contradictory state separates any two
   writes. A partial operation did the same without any stated fact: the walk
   held `done - k` as the number `0 - k`, whose type says it is not negative,
   so `k` was 0 in both executions.
2. The permission counted only affine header invariants as facts of other
   iterations, not range ones.
3. It looked only at the body's obligations, not at the separations and
   certificates by which parts of the body overlap in turn, nor at a range
   type invariant owed where a struct is built.

## Approaches that do not work

- Staying in the in-order state and only forgetting what earlier iterations
  wrote: the header invariant then stays a fact, and it is false in an
  iteration that starts before one that never ends.
- Asking which facts the proof of a body invariant used: a fact often has
  several proofs, so the verdict would depend on which one was found.

Using no body invariant at all is sound and refuses more loops, such as one
whose inner `y <= r` one iteration proves alone.

## Limits

A body invariant, and what a call or a partial operation requires, is proved
again by [RANGE-3]'s derivation, which is weaker than ordinary entailment on
products of two variables. An `apart` loop that has a header invariant and
needs such a fact is rejected although its writes may be apart; removing the
header invariant or `apart` admits it. So is one where such a proof reaches a
ceiling of [RANGE-3], whether the certificate needs that fact or not; moving
the invariant or the statement ahead of the reads that crowd the proof admits
it.

## The new checker

It judges permissions in the compiler's tests only, so none of its answers
lets a program overlap. The answers below are those of #1753's branch at
`c2b8aaf39` on the programs of `apart_alone.rs` (run 51211608020).

| program | its answer | agrees with the amended rules |
|---|---|---|
| `INNER_AFFINE`, `LOCAL`, `OPERATION_INTERVAL` | certificate rejected, loop not permitted | yes |
| `KEPT_INNER`, `RANGE_KEPT`, `CONSTRUCTED_ALONE` | permitted | yes |
| `NESTED_PAIR` | the pair is not permitted, the outer loop is | yes, while adjacent statements are judged without the function's facts |
| `NESTED_CERTIFICATE` | outer and inner loop both permitted | no |
| `RANGE_OBLIGATION`, `CONSTRUCTED` | loop permitted | no |
| `CONSTRUCTED_AFTER` | the call and the construction permitted | no |

#1767 then had it judge what a counted loop's iteration owes with no fact of
the iterations before, nested loops together (run 51426173734). Of
`NESTED_CERTIFICATE` only the inner loop is permitted now, and the loops of
`RANGE_OBLIGATION` and `CONSTRUCTED` are not.

Adjacent statements are still compared by their accesses alone, in a state
without the function's facts, so two kinds of permission are wrong until #480
judges them in a state that has those facts and lacks what the statement before
establishes:

- `CONSTRUCTED_AFTER`: the later statement's own obligation is derived only from
  what the earlier one ensures, and the pair is permitted.
- An outer loop whose `apart` holds by what a call in the iteration ensures: the
  loop is permitted, and so are that call and the statement after it (run
  51302255196).

## Programs that lose a permission

None of those compared. The permission ledgers before and after are byte for
byte the same:

| program | commit | permitted loops | SHA-256 of the ledger |
|---|---|---|---|
| Firn, `firn` | `97b419016c67` | 280 | `18cdf4b20d0d...` |
| Halo, `test` of `tests/halo-e2e` | `555dac4f918a` | 141 | `d68dca13cdbc...` |
| Snowghost, `layout_oracle` | `d807aa7831a5` | 362 | `2228ac54b0b1...` |

## A body that never returns to its header (#1836)

In order such a loop runs only its first iteration, and main's compiler
(`19b7abfbe`) keeps `k = lower` as a fact of the body. Iterations that overlap
do not have it. Question and criterion are those above. The programs are in
`probes/no-second-iteration/`; each ends in no order, so its results are a
fault, a sanitizer report or a stop at the time limit. Runs of 2026-12-23
on GitHub's `ubuntu-24.04` machines with four workers: 51311394217,
51313225606 and 51317326553 for main's compiler, 51318112995 for one that
forgets the binder's facts at every counted header.

| program | main, loops outermost first | main with `--par` | binder forgotten |
|---|---|---|---|
| `once.wf`, reads `data^[k]` with only `1 <= data^.len` | permitted | memory fault | rejected, OP-4 |
| `once-near.wf`, the same with work before the read and 1,000 iterations | permitted | AddressSanitizer: heap-buffer-overflow | not run |
| `branches.wf`, each branch ends in its own endless loop | permitted | memory fault | rejected, OP-4 |
| `ends-in-call.wf`, ends in a call that never returns | rejected, OP-4 | | rejected, OP-4 |
| `apart-stated.wf`, `apart` holds through `invariant first: k <= 0_u64` | permitted | ThreadSanitizer: data race | rejected, INV-1 |
| `apart-interval.wf`, `apart` holds and a bound is proved through `k = 0` | permitted | memory fault with AddressSanitizer's build, no report | rejected, OP-4 |
| `inner-once.wf`, the loop inside another | both permitted | no fault seen | rejected, OP-4 |
| `outer-once.wf`, another loop inside, whose read needs the outer `k = 0` | both permitted | no fault seen | rejected, OP-4 |
| `outer-once-either.wf`, the inner loop's invariant proves the read too | both permitted | no fault seen | rejected, INV-1 |
| `pair.wf`, two calls write `[k]` and `[1]` of the iteration's own array | loop permitted, pair not | no fault seen | the same |
| `once-kept.wf`, `count <= data^.len` | permitted | no fault seen | permitted |

A call has a normal continuation whatever it does, so a body that ends in one
returns to its header and has no such fact.

With the binder forgotten, all 4,354 library tests pass and 227 of the 230
corpus tests that ran; the other three stopped at their time limit in that run
and pass alone (run 51317323987). None of these tests rests on the fact. The
ledgers of the same downstream commits as above are the same line for line:
Firn 281 permitted loops, Halo 142, Snowghost 372.

The owner chose the last column's rule for both specifications: in the body
the binder is any value of its range, whether or not the body reaches the
next iteration (ENT-5, 2026-12-23).

With that rule in the compiler, run 51390266780 gives the last column's
verdicts, `once-near.wf` is rejected by OP-4 like `once.wf`, and the three
downstream ledgers are again the same line for line as those of main at
`195835a91`.
