# Results: payload bounds at joins (item 1754)

Measured on 2026-12-22. The question, the arms and the criterion are in
[README.md](README.md), written before each run.

## Answer

Arm Fixed meets the whole criterion, and it is the only arm that also accepts
every `struct-*` and `relative-*` probe the active checker accepts. It bounds
the integers a joined value holds through struct fields and at most one enum's
payload, the payload's under the condition that the value holds the variant,
by constants and by values that no join made. All and Fields meet the
criterion with fewer programs. Forms and Parts fail criterion 4.

## Runs

| Run | Commit | What it gives |
| --- | --- | --- |
| [51155254170](https://github.com/Ming-Research/Whitefoot/actions/runs/51155254170) | `378ae26af` | Off, Named, All |
| [51168501137](https://github.com/Ming-Research/Whitefoot/actions/runs/51168501137) | `59c996de4` | Fields and Forms without the skip below |
| [51176627834](https://github.com/Ming-Research/Whitefoot/actions/runs/51176627834) | `a669a9d13` | all five arms with the skip, the probe table, the chains |
| [51178758373](https://github.com/Ming-Research/Whitefoot/actions/runs/51178758373) | `f30d2a8f2` | Fields, Parts, Fixed |

The prototypes are on no branch. The probe verdicts of the first two runs are
not used: the prototype kept its arm per thread while the checker judges
functions on threads of its own, so Off and Named read the default arm for
some functions. The studies judge on one thread and stand. From the third run
the arm is the process's.

**The skip.** Fields forms a place for every integer of every joined struct:
35,707 on Halo, for 30 recorded bounds. A value that no literal of an input
names except its type's range has the end of that range as its supremum, and
STATE-4 records nothing there. Leaving such a form without a theory call
changed no answer and brought Fields on Halo from 1,244,967 literals to
908,146, against 906,242 for Off.

## Probes

`yes` is accepted; otherwise the rule that refuses. Every `neg-*` probe is
refused in every arm. Named answers as All does.

One control shows nothing: `neg-bound-of-another-variant` is refused by FN-9
because no normal exit holds the variant its postcondition names, under the
active rules too, so it never asks whether one variant's bound is used for
another. The implementation needs a control that does.

| Probe | Active | Off | All | Fields | Forms | Parts | Fixed |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `join-both-joined`, `join-constructed-both`, `join-inner-join-checked`, `join-sequential-joins` | yes | REL-6 | yes | yes | yes | yes | yes |
| `join-product-of-joined-payload` | yes | OP-17 | yes | yes | yes | yes | yes |
| `pos-absent-beside-joined`, `pos-constructed-at-the-bound`, `pos-match-after-two-joins`, `pos-replaced-in-branches`, `pos-three-joins` | yes | REL-6 | yes | yes | yes | yes | yes |
| `pos-product-after-two-joins`, `constructed-product-after-one-join` | yes | OP-17 | yes | yes | yes | yes | yes |
| `struct-product-after-one-join` | yes | OP-17 | OP-17 | yes | yes | yes | yes |
| `struct-two-joined-inputs` | yes | REL-6 | REL-6 | yes | yes | yes | yes |
| `in-struct-field` | FN-9 | REL-6 | REL-6 | yes | yes | yes | yes |
| `relative-two-joined-inputs` | yes | REL-6 | REL-6 | REL-6 | yes | yes | yes |
| `relative-integers-two-joined-inputs` | FN-9 | REL-6 | REL-6 | REL-6 | yes | REL-6 | REL-6 |
| `join-constructed-sequential`, `join-product-invariant`, `join-sequential-through-match`, `relative-one-join` | yes | yes | yes | yes | yes | yes | yes |
| `join-integers-both` | FN-9 | yes | yes | yes | yes | yes | yes |
| `struct-integers-product-after-one-join` | OP-2 | yes | yes | yes | yes | yes | yes |
| `test-after-match`, `test-after-match-no-join`, `written-test-of-a-lower-bound` | OP-5 | OP-5 | OP-5 | OP-5 | OP-5 | OP-5 | OP-5 |

The first two rows are the five programs of criterion 1.

With the bounds in place no two-join probe turns on what DER-1 leaves unsaid
about a fact that depends on two joins: each is proved from the bound the inner
join records.

## Suites

For All, Fields, Parts and Fixed, with the arm as the process's default:
the `semantic::` tests (2,441), `driver::draft_rules` (106), the whole ledger
walk, and `kernel_corpus`, `redundancy_corpus` and `relation_formation` (37),
which include that no obligation the active checker refutes is proved. All
pass.

## Growth

The greatest growth of the literals per doubling, over 8, 16 and 32 joins (or
variants for `q-enum-wide`); at most 5 is allowed.

| Chain | Off | Fields | Forms | Parts | Fixed |
| --- | --- | --- | --- | --- | --- |
| `q-steps` | 3.89 | 3.89 | **13.43** | 3.89 | 3.89 |
| `q-guarded` | 3.57 | 3.57 | **7.77** | not run | not run |
| `q-chainsym` | 3.56 | 3.56 | **7.38** | not run | not run |
| `q-flagchain` | 3.89 | 3.89 | **7.09** | not run | not run |
| `q-enum` | 3.33 | 3.80 | 3.80 | 3.80 | 3.80 |
| `q-enum-goals` | 3.87 | 3.94 | 3.94 | 3.94 | 3.94 |
| `q-enum-wide` | 3.75 | 1.98 | 1.98 | 1.98 | 1.98 |
| `q-struct` | 3.84 | 3.70 | 3.68 | 3.68 | 3.68 |
| `q-enum-relative` | 3.76 | 3.83 | not run | 3.64 | 3.64 |
| `q-ladder` | 2.80 | 3.62 | not run | **6.04** | 3.48 |

All equals Fields on every chain it ran except `q-struct`, where it equals
Off. The chains not run for Parts and Fixed as a report are existing tests
that hold the 5 and passed with those arms. In `q-ladder` each joined field is
related to every older one, so Parts carries every pair; Fixed carries none of
them.

## Downstream programs

Literals handed to the theory step and the derivation's seconds, each over Off
of its own run and host. Fields and Fixed are from the fourth run, All and
Forms from the third. Seconds are the least of several rounds in one process.

| Program | All | Fields | Fixed | Forms |
| --- | --- | --- | --- | --- |
| Firn, literals | -0.23% | -0.06% | +0.34% | +8.1% |
| Firn, seconds | +1.9% | +3.5% | +4.6% | +17.5% |
| Halo, literals | -0.00% | +0.21% | +0.77% | +14.8% |
| Halo, seconds | +1.6% | +3.1% | +3.6% | +21.6% |
| Snowghost, literals | -0.19% | -0.18% | +0.08% | +2.0% |
| Snowghost, seconds | +0.2% | +0.6% | +1.7% | +4.3% |

Bounds recorded: 30, 30 and 6 for All and Fields; 42, 43 and 28 for Fixed.

No answer, written certificate or branch condition changes in All, Fields,
Parts or Fixed, so the bounds close none of the obligations these programs
have open today. Forms proves two more obligations of `move_results`, and
finds a branch condition always true in `gray_push`, `push_frame`,
`intern_text` and `class_restyle`, conditions OP-5 would then refuse.

## What Fixed leaves

- A part bounded by a value that a join itself made, such as a count chosen by
  an `if`, gets no such bound at the next join. From the rule, a program that
  joins such a payload twice is refused by the draft's rules; by the active
  checker's reading of facts by name it is likely accepted. Not run.
- Truth values in payloads and fields get no bound. Not run.
- Integers bound by another value through two joins,
  `relative-integers-two-joined-inputs`, stay refused, as they are today.
