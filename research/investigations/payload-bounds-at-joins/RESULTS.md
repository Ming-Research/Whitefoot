# Results: payload bounds at joins (item 1754)

Measured on 2026-12-22. The question, the arms and the criterion are in
[README.md](README.md), written before each run but
that of arm Pairs.

## Answer

Arm Own accepts every probe the active checker accepts but one,
`joined-count-two-joins`, passes every suite, and proves nine obligations of
Firn that are open without it. It bounds the integers and lengths a joined value
holds, itself or through struct fields, `Box` contents and at most one enum's
payload, the payload's under the condition that the value holds the variant: by
constants, by values that no join made, and by other parts of the same joined
value. It is over the 5% of criterion 5 on two programs: the derivation takes
7.0% longer on Snowghost and 5.2% longer on Halo. The prototype missed bounds that
STATE-4 states; the implementation, which records them, costs more ("The
implementation" below).

Most of that is of lengths outside payloads, which STATE-4 already bounds and
the checker does not. Arm Narrow, which has those lengths as STATE-4 states them
and payload integers by constants, takes 6.0% and 4.5% longer, and proves the
same nine obligations. Arm Early, which has no length below a joined value, meets
the whole criterion and refuses eight programs the active checker accepts. All,
Fields and Fixed accept fewer programs. Forms and Parts fail criterion 4, and
Pairs, which has Early's bounds and more places, exceeds the 5% of criterion 5
on Firn in one run of two.

The owner chose bounds of payload integers by constants (#1654), which is arm
All, and then Fixed's wider range (#1754, `bounds-scope`). That option speaks of
integers alone. So the relations between two parts, payload lengths, `Box`
integers, and the bounds of a length by another value or part go beyond both
choices; the overseer took them for the owner (#1754, `field-relations` and
`lengths-and-boxes`). The other bounds of lengths outside payloads need no choice: STATE-4 states them.

## Runs

| Run | Commit | What it gives |
| --- | --- | --- |
| [51155254170](https://github.com/Ming-Research/Whitefoot/actions/runs/51155254170) | `378ae26af` | Off, Named, All |
| [51168501137](https://github.com/Ming-Research/Whitefoot/actions/runs/51168501137) | `59c996de4` | Fields and Forms without the skip below |
| [51176627834](https://github.com/Ming-Research/Whitefoot/actions/runs/51176627834) | `a669a9d13` | all five arms with the skip, the probe table, the chains |
| [51178758373](https://github.com/Ming-Research/Whitefoot/actions/runs/51178758373) | `f30d2a8f2` | Fields, Parts, Fixed |
| [51204213109](https://github.com/Ming-Research/Whitefoot/actions/runs/51204213109) | `22ade15b2` | Pairs, beside Fields and Fixed |
| [51206308739](https://github.com/Ming-Research/Whitefoot/actions/runs/51206308739) | `58a5d50dc` | Early, beside Pairs and Fixed |
| [51209902524](https://github.com/Ming-Research/Whitefoot/actions/runs/51209902524) | `7edfd6c35` | first Paths; failed the ledger walk and tests |
| [51212070273](https://github.com/Ming-Research/Whitefoot/actions/runs/51212070273) | `3767e762f` | Paths corrected, and Flat; one ledger entry and two tests failed |
| [51215793433](https://github.com/Ming-Research/Whitefoot/actions/runs/51215793433) | `a6dc754c9` | answers nothing: no arm formed a part |
| [51217916591](https://github.com/Ming-Research/Whitefoot/actions/runs/51217916591) | `52e2b5d28` | Measured, Paths, Flat; every job passed |
| [51220745544](https://github.com/Ming-Research/Whitefoot/actions/runs/51220745544) | `a788dbd3a` | Narrow, Paths, Own; the chains did not build and one place was not formed |
| [51222805637](https://github.com/Ming-Research/Whitefoot/actions/runs/51222805637) | `35f037ba7` | Narrow, Paths, Own corrected; every job passed |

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
implementation has to keep those parts, as arm Paths below does.

## Lengths and `Box` contents

The seventh to tenth runs. Every number here is of the tenth, on main at
`e0ff08a2d`.

| Probe | Active | Off, Early | Measured | Paths, Flat |
| --- | --- | --- | --- | --- |
| `measure-struct-field-two-joins`, `measure-box-two-joins`, `measure-index-below-length-two-joins`, `measure-not-shrunk-by-branches` | yes | REL-6 | yes | yes |
| `measure-payload-two-joins`, `box-integer-two-joins` | yes | REL-6 | REL-6 | yes |
| `box-integer-product-after-one-join` | yes | OP-17 | OP-17 | yes |
| `pair-one-value-in-two-fields`, `pair-payload-beside-field-both-joined` | yes | Off refuses, Early yes | yes | yes |

Every `neg-*` probe is refused in every arm. README.md expected Flat to refuse
`measure-not-shrunk-by-branches`; it accepts it, so that probe does not show
what Flat loses. Firn does.

`pair-payload-beside-field-both-joined` is the program the fifth run lacked: a
payload's integer below a field outside the payload, both joined twice.

The suites pass with each of the three arms as the default: `semantic::`
(2,468), `driver::draft_rules` (140), the ledger walk, and the three corpus
groups (37). The three failures of the eighth run are gone, so taking a joined
reference for a struct was their cause.

The literals' greatest growth per doubling is 3.96, on `q-pair-wide`, in all
three arms.

| Over Off | Measured | Paths | Flat |
| --- | --- | --- | --- |
| Firn, literals | -22.3% | -22.3% | -9.4% |
| Firn, seconds | -0.5% | -0.3% | +0.5% |
| Halo, literals | -0.1% | -0.1% | -2.5% |
| Halo, seconds | +4.7% | +4.8% | +3.2% |
| Snowghost, literals | +3.3% | +3.3% | +1.4% |
| Snowghost, seconds | **+7.1%** | **+7.1%** | +3.6% |
| Firn, obligations proved (Off 10,703 of 10,719) | 10,712 | 10,712 | 10,708 |

Bounds recorded: 42, 43 and 28 in each arm. No answer of Halo or Snowghost
changes, and no answer of Firn goes from proved to open. The nine obligations of
Firn are of `record_effects` (two), `expire_meta`, `set_meta`, `incr_log`,
`getex_meta`, `zmpop_meta`, `stream_write_meta` and `stream_log_rewritten`; Flat
leaves those of the first three open. `record_effects` appends to a log in two
branches and promises that the log's length has not shrunk.

Of Snowghost's 254,027 further literals under Paths, 193,845 are of one
function, `stack_flow`.

Flat is not taken: it needs STATE-4 to give fewer forms than it states now, and
loses four of the nine.

Paths finds its parts from what the inputs' facts name and what their
constructions build. It also keeps a part that one input relates to another
value while another input knows only its type, which Early dropped, and the
parts of a named constant.

## A container's own length, and the narrow scope

The eleventh and twelfth runs. Every number here is of the twelfth, on main at
`2093f7496`.

The eleventh run refused `own-measure-below-parameter-two-joins` in Own too. The
container there is delivered by a value `if`, so no binding holds it at the
join, and the prototype took parts only of values of a declared type. The
twelfth forms that place in Narrow, Paths and Own, and the probe is accepted.
Main has the same gap: it refuses even a constant bound of such a length.

| Probe | Active | Off | Narrow | Paths | Own |
| --- | --- | --- | --- | --- | --- |
| `own-measure-below-constant-two-joins` | yes | REL-6 | yes | yes | yes |
| `own-measure-below-parameter-two-joins` | yes | REL-6 | REL-6 | REL-6 | yes |
| `own-measure-not-shrunk-by-branches` | yes | yes | yes | yes | yes |
| `neg-own-measure-one-wider`, `neg-own-measure-one-past-parameter` | FN-9 | REL-6 | REL-6 | REL-6 | REL-6 |
| `measure-struct-field-two-joins`, `measure-box-two-joins`, `measure-not-shrunk-by-branches` | yes | REL-6 | yes | yes | yes |
| `measure-index-below-length-two-joins`, `measure-payload-two-joins`, `box-integer-two-joins` | yes | REL-6 | REL-6 | yes | yes |

Own answers every other probe as Paths does, and no arm accepts a `neg-*` probe.

The suites pass with Narrow and with Own as the default: `semantic::` (2,496),
`driver::draft_rules` (140), the ledger walk (5) and the corpus groups (37).

The literals' greatest growth per doubling:

| Chain | Off | Narrow | Paths | Own |
| --- | --- | --- | --- | --- |
| `q-own` | 3.89 | 3.86 | 3.86 | 3.51 |
| `q-own-ladder` | 2.77 | 2.74 | 2.74 | 3.48 |
| `q-own-steps` | 3.81 | 3.81 | 3.81 | 3.91 |
| `q-box` | 3.89 | 3.88 | 3.52 | 3.52 |
| `q-box-ladder` | 2.77 | 2.76 | 3.51 | 3.51 |
| `q-box-steps` | 3.73 | 3.81 | 3.90 | 3.90 |

Over all chains it is 3.96 with Own, on `q-pair-wide`. Own proves the goal of
`q-own-ladder`, which Paths leaves open.

| Over Off | Narrow | Paths | Own |
| --- | --- | --- | --- |
| Firn, literals | -23.3% | -22.3% | -21.9% |
| Firn, seconds | -0.9% | -0.5% | -0.4% |
| Halo, literals | -1.6% | -0.1% | +0.4% |
| Halo, seconds | +4.5% | +4.8% | **+5.2%** |
| Snowghost, literals | +2.6% | +3.3% | +3.3% |
| Snowghost, seconds | **+6.0%** | **+7.0%** | **+7.0%** |
| Firn, obligations proved (Off 10,703 of 10,719) | 10,712 | 10,712 | 10,712 |

Over Paths, Own adds at most 0.5% of the literals and 0.3% of the seconds, and
changes no answer. So Own keeps to its criterion and is taken: a container's own
length gets the forms every other length gets.

The nine obligations Narrow proves are the nine listed above, by name. So the
scope chosen in #1654 with the lengths STATE-4 already bounds is enough for
Firn. All that Own has beyond Narrow costs at most 2.0% of the literals and 0.9%
of the seconds.

## The implementation

Arm Own is built in the new checker, in `derive/join.rs` and
`derive/join/parts.rs`. The numbers here are of [run
51471445034](https://github.com/Ming-Research/Whitefoot/actions/runs/51471445034),
scratch commit `4d0e633c1` over `970798e3d`, unless another run is named. The
scratch commits alone have the switches named here. The build bounds the first
512 integers and measures of each joined value's type, as STATE-4 now says.

One process ran each program with main's bounds, with the lengths STATE-4 already
bounds, and with every layer. Main gained the lengths of parts that a fact names
with the range clauses (#1664), so its bounds are more than in the runs above:

| | Literals: main, lengths, all | Seconds: main, lengths, all | All over main | All over lengths, seconds |
| --- | --- | --- | --- | --- |
| Firn | 2,882,657, 2,979,651, 3,077,960 | 14.17, 14.35, 14.58 | literals +6.8%, seconds +2.9% | +1.6% |
| Halo | 1,023,560, 1,032,755, 1,084,872 | 11.73, 11.77, 11.90 | literals +6.0%, seconds +1.5% | +1.1% |
| Snowghost | 3,157,199, 3,231,414, 3,324,730 | 6.04, 6.30, 6.46 | literals +5.3%, seconds +7.0% | +2.4% |

This is the first build over main's windows whose length after a storage row is a
sum of what the call was given (#1886). The build before it, the first over
main's joins that leave contradictory inputs out (#1704), added 6.2%, 5.0% and
4.7% of the literals and 3.6%, 2.0% and 6.5% of the seconds (run 51463101350).
The runs were on processors of different models, so seconds compare only within
a row. Before #1704, the literals were +3.7%, +3.4% and +5.3% in three builds, and
the seconds +4.1%, +2.6% and +7.2% before the ceiling (run 51350125602), +4.5%,
+3.5% and +7.2% before main's joins that stop at the atoms' ceiling (#1775, run
51383513047), and +4.1%, +4.7% and +7.7% after them (run 51424790960).

Before #1664 every layer added 2.5%, 8.2% and 12.4% of the seconds over no bound
of a part (run 51317212391). The limits are 10% over main's bounds on each
program, and 5% for the layers beyond the lengths over the lengths alone. Both
are met.

A run before #1664 split Snowghost's seconds by phase and by function ([run
51307883785](https://github.com/Ming-Research/Whitefoot/actions/runs/51307883785),
scratch commit `60df756a4`): 14.90 s with no new bound, 16.73 s with every layer,
+12.3%. One function, `stack_flow`, has 1.07 of the 1.83 further seconds. It goes
from 1.59 to 2.66 s and from 333,243 to 582,522 literals, with the same 106
obligations proved. The other 3,842 functions together take 5.7% more. No other
function takes more than 0.04 s more.

| Further seconds | All functions | `stack_flow` |
| --- | --- | --- |
| the search of the whole problem | 0.51 | 0.34 |
| the state's facts | 0.39 | 0.13 |
| forming the problem, and the connected part | 0.02 | 0.01 |
| outside these phases | 0.91 | 0.58 |

The joins' work, 0.71 s more over all functions, is in the second and the last
row. The rest is what later obligations spend on the facts the joins record.
That is inferred: no run removed those facts and kept the joins' work.

No answer, certificate or branch condition differs between main and every layer.
Main now proves 10,791 answers of Firn and 16,331 of Snowghost. Before #1664
it proved neither these nine of Firn nor 68 more of Snowghost, and the lengths
alone proved every obligation that all layers prove:

- the nine of Firn: the two of `record_effects`, and those of
  `stream_log_rewritten`, `incr_log`, `expire_meta`, `stream_write_meta`,
  `getex_meta`, `zmpop_meta` and `set_meta`;
- 68 of Snowghost, open before, in functions that add an element to a container
  they reach through a reference: 26 in instances of `append_group`, 21 of
  `put`, the rest in `push_*` functions, `insert_open_at`, `insert_afe_at`,
  `append_byte`, `add_own` and `emit`.

A part is formed only where the search finds it, and then only where some input
says more of it than its type. To test both steps, the scratch commit lists
every integer and measure below each joined value from its type, takes a measure
where STATE-4 does, where some input reads it, leaves nothing out, and compares
the recorded and carried bounds, under the same ceiling. They are the same at all
12,893 joins of the three programs, at the 1,800 of the ledger walk, and at the
42,074 of `kernel_corpus`, the chains and the other suites below. The bounds of
each join are also computed with no ceiling: they are the same at every join of
the three programs, and differ at 1 join of the ledger walk, the one of the
case past the ceiling, and at 14 of the suites. Three of these are in the two
tests that lower the ceiling (run 51388113547). The other 11 came after that run
and are taken to be of the tests that pass place 512 on purpose
(`join_part_places.rs`); no run names them. Running the search twice also gives
the same bounds. The tests of nested structs, and those that count the work of a
join stopped at the atoms' ceiling, are left out here, since the listing itself
takes work exponential in their declarations.

An earlier comparison (run 51269404211) switched off only the second step and
found no difference. The full listing then showed four faults in the search, and
review of the merged code a fifth, all now corrected:

- it did not look at the parts of a value that a write changed or a loop header
  gave, so a length each branch grows by `place_back` had no bound. This alone
  gives Snowghost's 68 obligations, and adds 4.0% to its seconds (run
  51276252486);
- it looked for a part only in the facts of the input that passes it, so a
  length that one branch tests before it replaces the container was missed;
- it missed the parts of a value that is itself below a subscript, such as one
  row of a table;
- it bounded reads below a subscript of a joined value, which are no parts;
- it found no part of a value read back through a reference that may name
  several places, did not count such a value as one of the fork, and did not
  leave it out where the value written there is of another variant. Main gained
  these reads (#1764) after the listing had run, so the listing could not show
  it. Four accept cases fail without the correction (runs 51315523849 and
  51321804206). As many obligations of the three programs are proved as before
  the correction, and the listing above includes it.

Tests of nested structs then showed a sixth: the search walked every integer of
the type of a loop header's value and of one read back. A struct type of `n`
declarations, each with two fields of the one before, has `2^n` of them. The
parts resolved grew 31-fold from 5 declarations to 10 (run 51330910877). The
search now walks down from the joined value and enters only what the inputs speak
of, each joined value once, and stays within the five-fold limit.

Rewriting it so first lost bounds, which the listing showed: at 7 joins where an
earlier join's part lies below a value built or written there (run 51338084002),
and at 4 where an earlier join has one value for the part (run 51342389178). Both
are corrected. A bound that an earlier join recorded is now looked for below the
value passed by asking, input by input, whether the earlier part can be a part of
what that input passed.

Main then let a join stop at the atoms' ceiling (#1775), and the search knew no
part of such a value. It now takes the parts from what each input passes, as for
any other join. Two tests fail where the search leaves such joins out,
`a_part_past_the_ceiling_keeps_the_bound_its_join_records` and
`a_value_read_over_the_ceiling_has_parts_and_exists_at_the_fork` ([run
51424787244](https://github.com/Ming-Research/Whitefoot/actions/runs/51424787244)).

After #1704 the listing found one more, at a join of Firn (run 51459688793). The
search skipped a length that no fact of an input names, though it is at most the
capacity of its window [STATE-2]. So a payload `Slots<u8, 24>` lost `len <= 24`
where the other input's facts bound the length. The search now asks for the
capacity too. `state4-pos-a-payload-s-length-is-within-its-capacity-after-a-join`
is refused without that (run 51463098011) and accepted with it (run 51463097446).

What STATE-4 prescribes can itself be exponential, and constants alone suffice.
Take `n` struct declarations, each with two fields of the one before, and `n`
inputs whose integers are all 1 or 2, where input `k` chooses between them by
the field entered at level `k` alone. The source grows with the square of `n`,
yet the integers differ from each other in what the inputs pass, so all but the
first and the last of the `2^n` are parts with a bound above and one below. With
the inputs joined one after another (run 51359325163, scratch commit
`f148a86bd`):

| Declarations | Source bytes | Bounds at the last join | Theory calls at all joins | Time of all joins | Time of the test's whole check of the program before them |
| --- | --- | --- | --- | --- | --- |
| 2 | 521 | 4 | 10 | 0.15 ms | 0.07 s |
| 3 | 927 | 12 | 36 | 0.53 ms | 0.21 s |
| 4 | 1,394 | 28 | 94 | 1.2 ms | 2.8 s |
| 5 | 1,922 | 60 | 216 | 3.0 ms | 57 s |

The bounds are `2^(n+1) - 4`. A larger size was not reached, because the whole
check, which the test runs first and which runs the active checker, took too
long. What in it takes the time was not measured here. The search enters each joined
value once, which does not help here, since the joined values all differ. That
went against decision `checking-work-never-grows-exponentially`.

STATE-4 now bounds only the first 512 integers and measures of a joined value's
type, which ends that growth. The overseer chose this ceiling for the owner
(#1754, `parts-ceiling`).
`semantic::tests::kernel_derive::a_join_bounds_no_more_parts_than_the_ceiling`
judges the family with the ceiling lowered to 8: 12 bounds at 3 declarations and
at most 16 at 4, where 28 are recorded without it. The places are counted for
each type once, so a type with `2^40` integers costs a few times one with `2^20`
(`finding_the_bounded_parts_grows_at_most_five_fold_when_the_declarations_double`
in `state/type_parts.rs`). Both fail with the ceiling removed. How large the
ceiling can be follows from [DER-2]: every fact at a point is in the problem of each obligation
there, so each part that a join bounds is one atom of every later problem, once
for each join, whether or not the obligation has to do with it. The probe is a
flat struct of 1,024 `u64` fields, chosen by one `if` after another, each input
with another constant in every field, and then `invariant goal1: x <= 2000_u64`
about a parameter with `x <= 1000_u64`. The ceiling is emulated: the scratch
build bounds the first so many parts of each joined value, all of which differ
here (run 51374679994, scratch commit `d6bdf73c6`; the times are of the new
checker's whole judgment of the function, one reading each):

| Parts bounded for each value | Atoms after 1 join | after 4 | after 7 | after 8 | Joins with the goal still proved | Theory calls at 7 joins | Time at 7 joins |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 0 | 3 | 9 | 15 | 17 | 2,047 by the formula below | 14 | 0.03 s |
| 128 | 131 | 521 | 911 | 1,041 | 31 (4,031 atoms, 256 fields) | 3,598 | 0.21 s |
| 256 | 259 | 1,033 | 1,807 | 2,065 | 15 (3,871 atoms, 256 fields) | 7,182 | 0.65 s |
| 512 | 515 | 2,057 | 3,599 | 4,113, over | 7 | 14,350 | 2.5 s |
| 1,024 | 1,027 | 4,105, over | 7,183, over | 8,209, over | 3 | 28,686 | 11.9 s |

With `P` parts and `J` joins the goal's problem has `(P + 2) * J + 1` atoms: a part
is one atom, though it has a bound above and one below.

The same run gives the greatest counts in the programs:

| | Firn | Halo | Snowghost |
| --- | --- | --- | --- |
| Integers and measures of a joined value's type | 169 | 166 | 339 |
| Joined values whose type has over 256 of them, and over 512 | 0, 0 | 0, 0 | 7, 0 |
| Parts of one joined value that the search takes as places | 7 | 5 | 6 |
| Such places at all joins of one function | 45 | 45 | 72 |
| Atoms of one problem | 291 | 291 | 218 |

An earlier run of these counts, 51366115360, read the atoms of problems with a
range clause alone and is not used.

A build with the ceiling removed fails each of the five tests made for it and the
check of the repair pairs, and main's compiler refuses the case at place 512 and accepts the row's (run
51383509886).

Defects put in the checker one at a time, over the 74 cases kept. The row of the
input built as another variant is of run 51321808863, before the search was
rewritten:

| Defect | Cases that catch it |
| --- | --- |
| the least of the inputs' suprema in place of the greatest | 16 reject cases |
| a payload's bound recorded without its variant | 1 reject case, `state4-neg-a-payload-bound-says-nothing-without-its-variant` |
| an input with no supremum skipped | 3 reject cases |
| a relative form's other value taken from another comparison | 7 reject cases |
| a container's own lengths without the relative forms | 10 accept cases |
| the lengths of a delivered container not formed | 2 accept cases |
| a value at the fork counted only where a fact there names it or a binding holds it | 3 accept cases |
| the parts of a written value and a loop header's not searched | 6 accept cases |
| each input's facts searched only for the value it passes | 1 accept case |
| an input built as another variant not left out | 2 accept cases |
| no ceiling | 1 reject case, `state4-neg-the-first-integer-past-the-bounded-ones` |
| a ceiling of 511 | 1 accept case, `state4-pos-the-last-bounded-integer-of-a-wide-value` |
| no measure below a subscript | 1 accept case, `state4-pos-a-row-s-length-is-kept-over-two-joins` |

Without a defect no case is caught. `kernel_corpus`, `redundancy_corpus`,
`relation_formation`, `driver::draft_rules` and `semantic::` pass (3,155 tests),
and so does the ledger walk.

The first build counted a value as one of the fork only where a fact there named
it or a binding held it, so `at < limits.max` was lost where `limits` is a local
struct whose contract does not speak of `max`. It now counts every value defined
on every path to the fork, and those read below them. In run 51269404211 that
adds 1.8% of the literals on Firn, 1.1% on Halo and 0.5% on Snowghost, at most
0.5% of the seconds, and changes no answer. A chain of payloads below such a
field passes the five-fold test.

## What stays without a bound

- A part bounded by a value that a join itself made, such as a count chosen by
  an `if`, gets no such bound at the next join: `joined-count-two-joins` is
  accepted by the active rules and refused by the draft's in every arm run.
- An integer or a measure after the first 512 of its joined value's type. The
  active rules accept `state4-neg-the-first-integer-past-the-bounded-ones`, and
  the draft's refuse it. No joined value of the three programs has so many. A
  binding of its own given its value in each branch is bounded.
- Truth values in payloads and fields get no bound. Not run.
- Integers bound by another value through two joins,
  `relative-integers-two-joined-inputs`, stay refused, as they are today.
- An integer below a subscript of a joined value gets no bound. Not probed. A
  length there, such as that of one row of a table, is bounded where an input's
  fact names it and its subscripts exist at the fork, on main since #1664:
  `driver::draft_rules::tests::range_clauses::a_join_bounds_the_length_of_one_row`
  passes at `e478578ec` (run 51367886541), and fails with those lengths left out
  (run 51367892774, scratch commit `b1ee4dd1a`).
- An integer inside a second enum's payload, below a first, gets no bound. Not
  probed.
