# Results: payload bounds at joins (item 1754)

Measured on 2026-12-22. The question, the arms and the criterion are in
[README.md](README.md), written before each run but
that of arm Pairs.

## Answer

Arm Early meets the whole criterion and accepts every probe the active checker
accepts but one, `joined-count-two-joins`. It bounds the integers a joined
value holds through struct fields and at most one enum's payload, the payload's
under the condition that the value holds the variant: by constants, by values
that no join made, and by other parts of the same joined value. All, Fields and
Fixed accept fewer programs. Forms and Parts fail criterion 4, and Pairs, which
has Early's bounds and more places, exceeds the 5% of criterion 5 on Firn in
one run of two.

The owner chose bounds of payload integers by constants (#1654), which is arm
All. The overseer chose Fixed's wider range for the owner (#1754,
`bounds-scope`); the owner has not agreed to it. The relations between two
parts go beyond both choices.

## Runs

| Run | Commit | What it gives |
| --- | --- | --- |
| [51155254170](https://github.com/Ming-Research/Whitefoot/actions/runs/51155254170) | `378ae26af` | Off, Named, All |
| [51168501137](https://github.com/Ming-Research/Whitefoot/actions/runs/51168501137) | `59c996de4` | Fields and Forms without the skip below |
| [51176627834](https://github.com/Ming-Research/Whitefoot/actions/runs/51176627834) | `a669a9d13` | all five arms with the skip, the probe table, the chains |
| [51178758373](https://github.com/Ming-Research/Whitefoot/actions/runs/51178758373) | `f30d2a8f2` | Fields, Parts, Fixed |
| [51204213109](https://github.com/Ming-Research/Whitefoot/actions/runs/51204213109) | `22ade15b2` | Pairs, beside Fields and Fixed |
| [51206308739](https://github.com/Ming-Research/Whitefoot/actions/runs/51206308739) | `58a5d50dc` | Early, beside Pairs and Fixed |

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

## Relations between two parts, and fewer places

The fifth and sixth runs. Early answers every probe as Pairs does.

| Probe | Active | Off | Fixed | Pairs, Early |
| --- | --- | --- | --- | --- |
| `pair-struct-two-joins`, `pair-payload-two-joins`, `pair-payload-beside-absent` | yes | REL-6 | REL-6 | yes |
| `pair-difference-after-two-joins`, `pair-type-invariant-two-joins` | yes | OP-17 | OP-17 | yes |
| `pair-struct-one-join` | yes | yes | yes | yes |
| `pair-payload-beside-field` | OP-2 | yes | yes | yes |
| `neg-pair-one-input-unordered`, `neg-pair-payload-one-input-unordered`, `neg-pair-strict` | FN-9 | REL-6 | REL-6 | REL-6 |
| `joined-count-two-joins` | yes | REL-6 | REL-6 | REL-6 |

`pair-payload-beside-field` is accepted with no bound at all, so it does not
show that a payload's part is related to a field outside the payload.

The suites listed above pass with Pairs and with Early as the default. The
literals' greatest growth per doubling with Early is 3.96, on `q-pair-wide`,
two joins of a struct of k fields each at most the next; it is 3.63 on
`q-pair`, a chain of joins of a struct of two ordered fields, and as in Fixed
on the chains of the table above that were run again.

Against Off of the same run and host:

| Program | Fixed, fifth run | Pairs, fifth run | Fixed, sixth run | Pairs, sixth run | Early, sixth run |
| --- | --- | --- | --- | --- | --- |
| Firn, literals | +0.34% | +0.35% | +0.34% | +0.35% | +0.10% |
| Firn, seconds | +4.9% | +5.1% | +4.8% | +4.7% | +2.8% |
| Halo, literals | +0.77% | +0.79% | +0.77% | +0.79% | +0.42% |
| Halo, seconds | +4.5% | +4.4% | +5.0% | +5.0% | +3.3% |
| Snowghost, literals | +0.08% | +0.09% | +0.08% | +0.09% | -0.17% |
| Snowghost, seconds | +1.6% | +1.6% | +1.6% | +1.6% | +0.9% |

Early forms 5,126, 4,316 and 1,330 places where Pairs forms 49,591, 35,707 and
8,736, and records as many bounds: 42, 43 and 28. No answer, certificate or
branch condition changes in any arm.

Early as run is not exactly the rule: it also drops a part that one input
relates to another value and another input passes with no fact. The rule may
record such a relation at the range's end less the other value's least one. The
implementation has to keep those parts; what that costs was not run.

## What stays without a bound

- A part bounded by a value that a join itself made, such as a count chosen by
  an `if`, gets no such bound at the next join: `joined-count-two-joins` is
  accepted by the active rules and refused by the draft's in every arm run.
- Truth values in payloads and fields get no bound. Not run.
- Integers bound by another value through two joins,
  `relative-integers-two-joined-inputs`, stay refused, as they are today.
