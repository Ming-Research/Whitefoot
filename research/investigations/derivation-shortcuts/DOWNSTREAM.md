# The shortcut on the downstream programs (item #790)

Measured on 2026-12-21 on GitHub-hosted runners. The questions, the rejection
criteria (the closure's fixed before any run) and the method are in the
[README](README.md), section "The shortcut on the downstream programs (item
#790)". The instrument at the commits below was the ignored test
`driver::tests::shortcut_study::shortcut_study_over_downstream`, run by
`.github/workflows/tmp-shortcut-{firn,halo,snowghost}.yml`. The later manual
workflow `.github/workflows/downstream-compare.yml` is at `2137ff44ed`.

Two runs of the study's three programs are cited. Run B is complete and gives
every answer; run A gives a second measurement of the seconds.

| | commit | firn | halo | snowghost |
| --- | --- | --- | --- | --- |
| run A | `caaf35d85` | 50797794747 | 50797794816 | 50797794546 |
| run B | `c6951218` | 50801861113 | 50801860901 | 50801860879 |

The programs are the commits of `.github/measure-programs.pin`: Firn's
`firn-test` (graph `firn/modules.wfg`), Halo's end-to-end program
(`tests/halo-e2e/modules.wfg`) and Snowghost's renderer
(`renderer/modules.wfg`, entry `layout_oracle`). Run A's check job of Firn and
its compare job of Halo reached the 1300 s limit of their step, before the
study was sharded and its recording lightened, and are not cited; its other
jobs passed.

## Answer 1: the shortcut changes no answer

Each function's fact sources are judged with the shortcut on and off, in the
`gate` profile with debug assertions, where every shortcut proof is decided
again by the whole search (`derive::decide_formed`) and a difference is an
internal failure. Run B, three shards for Firn and Halo, one for Snowghost:

| program | functions | obligations | differing answers | internal failures |
| --- | --- | --- | --- | --- |
| firn | 2364 | 8922 | 0 | 0 |
| halo | 1081 | 5653 | 0 | 0 |
| snowghost | 3843 | 14621 | 0 | 0 |

Every function of each program was judged (the shards partition the functions
by a hash of the name, and their counts sum to the program's), so no program is
a zero-obligation case. The study prints one `unsupported: <reason>` row for
each reason a function's state could not be formed or judged in both settings;
no such row is in any log of run B, so no function is left out. The answers are proved or open; open means the
derivation did not prove the obligation, which both settings agree on:

| program | proved | open | open by kind |
| --- | --- | --- | --- |
| firn | 8880 | 42 | Postcondition 21, Bounds 7, CallRequirement 6, HeaderInvariant 6, IntegerDomain 2 |
| halo | 5241 | 12 | HeaderInvariant 4, Bounds 2, CallRequirement 2, IntegerDomain 2, Postcondition 2 |
| snowghost | 14422 | 199 | CallRequirement 186, IntegerDomain 4, LocalInvariant 3, Bounds 2, HeaderInvariant 2, RangeFormation 2 |

(Each column sums the `answers <kind>/proved` and `answers <kind>/open` rows of
the program's check shards; proved and open add up to the program's
obligations.)

## Answer 3: the new and the active checker

`compare_old_new` over run B (`WHITEFOOT_SHORTCUT_MODE=compare`, release
profile), the comparison of
`no_obligation_the_old_checker_refutes_is_proved_by_the_new`:

| | firn | halo | snowghost |
| --- | --- | --- | --- |
| records both checkers answered | 6612 | 4159 | 12310 |
| functions the new checker gave no judgment | 0 | 0 | 0 |
| records the new checker left unanswered | 1708 | 901 | 1668 |
| refuted by the active checker and proved by the new | **0** | **0** | **0** |
| only the active checker discharges | 30 | 5 | 86 |
| only the new checker proves | 0 | 0 | 0 |

The active-only records by kind are Firn: Postcondition 17, Bounds 6,
CallRequirement 3, HeaderInvariant 3, IntegerDomain 1. Halo: one each of
Bounds, CallRequirement, HeaderInvariant, IntegerDomain and Postcondition.
Snowghost: CallRequirement 73, IntegerDomain 4, LocalInvariant 3, Bounds 2,
HeaderInvariant 2, RangeFormation 2. No record is proved by the new checker
alone (a row `only the new checker proves <kind>` is printed for each kind that
has one, and none is in any log), and an unanswered record (the new checker's derivation does not pose it
yet) is counted, not failed, as the README's criterion says. The 30, 5 and 86
records are the gap in what the new checker proves on these programs and are
for the item that moves the checker over, not for this one.

## Answer 2: the derivation's seconds

One core (`taskset -c 0`), release profile, five rounds alternating the two
settings, the fastest round of each function and setting kept; seconds of the
derivation of the fact sources of every function, summed over the shards of
the program. The shards ran on different hosts (the last column).

| program | run | on | off | saved | on/off | shard CPUs |
| --- | --- | --- | --- | --- | --- | --- |
| firn | A | 16.76 | 23.34 | 6.58 s, 28.2% | 0.718 | EPYC 9V74, Xeon 6975P-C ×2 |
| firn | B | 17.30 | 23.90 | 6.60 s, 27.6% | 0.724 | EPYC 9V74 ×2, Xeon 6975P-C |
| halo | A | 14.49 | 21.70 | 7.22 s, 33.2% | 0.668 | EPYC 9V74 ×3 |
| halo | B | 14.80 | 22.07 | 7.26 s, 32.9% | 0.671 | EPYC 9V74 ×2, EPYC 7763 |
| snowghost | A | 12.62 | 13.52 | 0.90 s, 6.6% | 0.934 | Xeon 6975P-C |
| snowghost | B | 10.81 | 11.58 | 0.77 s, 6.7% | 0.933 | EPYC 9V45 |

The ratio repeats within 0.007 between the runs while the seconds of
Snowghost move by 14% with the host, so the ratio is the finding and the
seconds are of their runners. The saving is in the large functions: Firn's
shard with the largest functions takes 12.7 s of the 17.3 s with the shortcut
on and 18.9 s with it off (0.672), and its other two shards save 7% and 8%;
Halo's likewise (11.9 s on against 18.9 s off in one shard, 8% in each of the
others). That is what W761 saw on `tests/programs`, larger functions saving
more, here on real programs.

Where the seconds go, run B, shortcut on (seconds; off in the last column for
the phases that differ):

| phase | firn | halo | snowghost | off, firn / halo / snowghost |
| --- | --- | --- | --- | --- |
| the state's facts | 6.27 | 5.05 | 0.91 | 6.28 / 5.04 / 0.91 |
| forming the problem and its ceilings | 0.365 | 0.284 | 0.330 | 0.366 / 0.282 / 0.332 |
| taking the connected part | 0.032 | 0.021 | 0.049 | none |
| deciding the connected part | 0.064 | 0.048 | 0.178 | none |
| the search of the whole problem | 2.97 | 2.92 | 4.40 | 9.64 / 10.16 / 5.34 |
| outside the timed phases | 7.65 | 6.66 | 5.01 | 7.60 / 6.69 / 5.00 |

The shortcut takes the search's seconds down by 6.7 s (Firn), 7.2 s (Halo) and
0.9 s (Snowghost); less the seconds its own taking and deciding of the part
add (0.10, 0.07 and 0.23 s), that is the saving of the table above, and the
other phases do not move between the settings. The facts and the seconds
outside the timed phases, which the instrument does not attribute (inferred
to be the walk that forms the state and the decisions that pose no goal part,
which the shortcut does not take), take 78% to 80% of Firn's and Halo's
seconds with the shortcut on, and 54% of Snowghost's. The shortcut's own
decisions on the connected part take 0.4%, 0.3% and 1.6% of the derivation. A shortcut
proved 8737, 5602 and 14521 of the 8996, 5751 and 15075 parts it tried; the
rest fell through to the whole search, which answers as before.

The derivation's probe count, with the shortcut on against off: Firn 5060 against
5518, Halo 3313 against 3675, Snowghost 13542 against 13614.

## The references: a check and a build from nothing

`whitefootc --check` three times and a build from nothing twice on one core, by
the compiler of the commit, on the reference job's runner (seconds, the mean):

| program | run | check | build from nothing | runner CPU |
| --- | --- | --- | --- | --- |
| firn | A | 34.0 | 72.5 | EPYC 9V45 |
| firn | B | 47.9 | 89.3 | Xeon 6975P-C |
| halo | A | 27.7 | 49.5 | Xeon 8573C |
| halo | B | 23.5 | 41.2 | EPYC 9V74 |
| snowghost | A | 48.0 | 64.0 | EPYC 9V74 |
| snowghost | B | 38.3 | 55.2 | EPYC 9V45 |

One program's reference moved by 20% between two runs of the same compiler
only because of the host (Firn, 72.5 against 89.3). A build today runs no
derivation (`whitefootc` does not run it), so a build after the switch is
estimated as the build plus the derivation, and the references of one run are
read against the derivation of the same run, from other hosts. Taking run B:

| program | derivation on / (build + derivation on) | the shortcut's saving / (build + derivation on) | run A's |
| --- | --- | --- | --- |
| firn | 16.2% | 6.2% | 18.8%, 7.4% |
| halo | 26.4% | 13.0% | 22.6%, 11.3% |
| snowghost | 16.4% | 1.2% | 16.5%, 1.2% |

These are an order of magnitude: the two figures of a cell come from hosts of
different speeds. They are larger than W761's estimate for Firn, a saving of
about 3% of a build from a derivation of 7.5% of it (`RESULTS.md`, "Against the
study's build time"), which was made on `apps/firn`: 486 functions, a 15.13 s
build, and a prototype that posed nothing there for want of fact sources
("`apps/firn`"). The pinned `firn-test` has 2364 functions, a build of 72 to 89
s and 8922 obligations posed, so the two are not the same program or the same
derivation and W761's figures are no measurement of this one.

## Answer 4: the difference closure is not added

The criterion of the README, evaluated on run B and on run A:

| program | (i) decisions on the connected part, share of the derivation (needs ≥ 50%) | (ii) S, the most the closure could save | 1% of build + derivation on | S as a share |
| --- | --- | --- | --- | --- |
| firn | 0.37% (A 0.35%) | 0.034 s (A 0.028) | 1.07 s (A 0.89) | 0.03% |
| halo | 0.33% (A 0.30%) | 0.028 s (A 0.024) | 0.56 s (A 0.64) | 0.05% |
| snowghost | 1.64% (A 1.70%) | 0.125 s (A 0.160) | 0.66 s (A 0.77) | 0.19% (A 0.21%) |

Both conditions fail on every program, by a factor of 30 or more on (i) and 5
or more on (ii). The README's reading puts the closure where the decision on
the connected part is, which is all it can replace.

A wider reading was recorded after the first Snowghost run, and the criterion
above was not changed for it: the closure in front of the forming of the
problem could save the forming, taking and deciding of the part as well, the
seconds of those phases summed. Run B gives 0.461 s (Firn), 0.352 s (Halo) and
0.557 s (Snowghost), which are 0.43%, 0.63% and 0.84% of the build and the
derivation (run A: 0.48%, 0.50%, 0.87%). They are upper bounds, since they
take the closure to cost nothing and to prove every obligation the shortcut
proved. The widest reading is below the 1% line on each program; Snowghost,
the closest, is 0.16 percentage points below it, with references that moved by
16% between the two runs. So the closure is not added. Only a reading in which the
closure also saves the facts or the seconds outside the timed phases (78% to
80% of two programs' derivation together) would add it, and those are not the
closure's seconds: its input is the problem the forming builds.

What the remaining derivation spends its seconds on is, in Firn and Halo, the
facts of the state, which come before the problem is formed, and the
unattributed remainder (78% to 80% together with the shortcut on);
in Snowghost it is the whole-problem decisions the shortcut did not prove
(4.4 s of 10.8 s). The item's text asks for the closure when the time left is
mainly before the theory step, but the closure shortens the decision on the
connected part and not what precedes the part, so it is judged by the seconds
it could take from the decision (and, widest, from forming the problem), which
are under 1%.

## Limitations

- The runners are shared and differ in CPU: the study's own finding is the
  ratio of the two settings inside one process, alternated, which the two runs
  repeat to 0.007; the share of a build is an order of magnitude.
- The derivation is judged in a test under the active rules, on the fact
  sources of each function the active checker builds an analysis for, because
  the draft front end rejects the pinned Firn at SHARE-2 before the derivation
  runs. The new checker has no command-line path, so the seconds here are an
  estimate of what switching the checker over would add to a build; the
  switch (#480) measures them again on the command line's path.
- One core, so the derivation's `in_parallel` ran no worker; a build with
  `--par` shortens both settings' wall time alike.
- The phase timers run in three extra rounds of the test build and the
  seconds outside the timed phases are the difference, not a measurement of a
  named phase.
- The `compare` rows count records both checkers answer; the 1708, 901 and
  1668 the new checker leaves unanswered are obligations its derivation does
  not pose yet, and are not judged here.

## The log lines of run B

The answers above are read from these lines, copied as the jobs of run B print
them (the `check` jobs print the `functions=` line of their shard, the `compare`
jobs the rest), so that they are kept where the logs are not.

```
SHORTCUT STUDY firn functions=795 obligations=2983 differences=0
SHORTCUT STUDY firn functions=798 obligations=2874 differences=0
SHORTCUT STUDY firn functions=771 obligations=3065 differences=0
SHORTCUT STUDY firn records both checkers answered = 6612
SHORTCUT STUDY firn functions the new checker gave no judgment = 0
SHORTCUT STUDY firn records the new checker left unanswered = 1708
SHORTCUT STUDY firn refuted by the active checker and proved by the new = 0
SHORTCUT STUDY firn only the active checker discharges Bounds = 6
SHORTCUT STUDY firn only the active checker discharges CallRequirement = 3
SHORTCUT STUDY firn only the active checker discharges HeaderInvariant = 3
SHORTCUT STUDY firn only the active checker discharges IntegerDomain = 1
SHORTCUT STUDY firn only the active checker discharges Postcondition = 17
SHORTCUT STUDY halo functions=365 obligations=1964 differences=0
SHORTCUT STUDY halo functions=348 obligations=1822 differences=0
SHORTCUT STUDY halo records both checkers answered = 4159
SHORTCUT STUDY halo functions the new checker gave no judgment = 0
SHORTCUT STUDY halo records the new checker left unanswered = 901
SHORTCUT STUDY halo refuted by the active checker and proved by the new = 0
SHORTCUT STUDY halo only the active checker discharges Bounds = 1
SHORTCUT STUDY halo only the active checker discharges CallRequirement = 1
SHORTCUT STUDY halo only the active checker discharges HeaderInvariant = 1
SHORTCUT STUDY halo only the active checker discharges IntegerDomain = 1
SHORTCUT STUDY halo only the active checker discharges Postcondition = 1
SHORTCUT STUDY halo functions=368 obligations=1867 differences=0
SHORTCUT STUDY snowghost functions=3843 obligations=14621 differences=0
SHORTCUT STUDY snowghost records both checkers answered = 12310
SHORTCUT STUDY snowghost functions the new checker gave no judgment = 0
SHORTCUT STUDY snowghost records the new checker left unanswered = 1668
SHORTCUT STUDY snowghost refuted by the active checker and proved by the new = 0
SHORTCUT STUDY snowghost only the active checker discharges Bounds = 2
SHORTCUT STUDY snowghost only the active checker discharges CallRequirement = 73
SHORTCUT STUDY snowghost only the active checker discharges HeaderInvariant = 2
SHORTCUT STUDY snowghost only the active checker discharges IntegerDomain = 4
SHORTCUT STUDY snowghost only the active checker discharges LocalInvariant = 3
SHORTCUT STUDY snowghost only the active checker discharges RangeFormation = 2
```
