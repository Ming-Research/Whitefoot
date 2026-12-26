# Results: the join rule's revision on long chains

Measurements of 2026-12-07 on the 14900K, through the fast workflow, for the
question, arms and criterion of [README.md](README.md). Every number below is
a test's report on the commit named, read from the run named; each count is
deterministic, and only the wall time varies from run to run.

## Arms and commits

None of these commits is merged; each is built from the change as merged,
with the later changes taken out, except B0 and B1, which are main's join as
PR668 merged it.

| Arm | Commit | Run (16, 32, 64) |
| --- | --- | --- |
| B0 | `ae71759d9f2c` | 47937603866 |
| B1 | `3f73ebeb31ec` | 47937546492 |
| B2 | `ef3434890e15` | 47937571307 |
| B3 | `d4a66f93766e` | 47937588478 |
| B4 | `f8649df7e` over `5dfc6c50c` | 47935251959 |
| B3-drop | `0e00f41893d6` | 47937531228 |

## Chains at 16, 32 and 64

Each cell is probes / theory-step calls / literals handed to the theory step,
the joins' input checks included, and the judgment's wall time.

| Chain | Arm | 16 | 32 | 64 |
| --- | --- | --- | --- | --- |
| q-chainsym | B0 | 166 / 330 / 24097, 1.44 s | 342 / 666 / 91641, 4.58 s | 694 / 1338 / 356521, 14.30 s |
| | B1 | 34 / 198 / 10317, 0.17 s | 66 / 390 / 38525, 0.55 s | 130 / 774 / 148701, 3.78 s |
| | B2 | 34 / 198 / 10319, 0.20 s | 66 / 390 / 38527, 0.56 s | 130 / 774 / 148703, 4.06 s |
| | B3, B4 | 34 / 214 / 8914, 0.21 s | 66 / 422 / 31850, 0.57 s | 130 / 838 / 119962, 3.87 s |
| | B3-drop | 34 / 214 / 8829, 0.16 s | 66 / 422 / 31685, 0.55 s | 130 / 838 / 119637, 3.72 s |
| q-flagchain | B0 | 768 / 1183 / 139419, 0.93 s | 3072 / 4415 / 1081147, 4.03 s | 12288 / 17023 / 8517243, 24.84 s |
| | B1, B2 | 48 / 223 / 15339, 0.16 s | 96 / 447 / 60379, 0.48 s | 192 / 895 / 239547, 3.26 s |
| | B3, B4, B3-drop | 48 / 224 / 14332, 0.19 s | 96 / 448 / 55804, 0.48 s | 192 / 896 / 220156, 3.25 s |
| q-guarded | B0 | 752 / 1401 / 257930, 2.95 s | 3040 / 5105 / 2592718, 19.25 s | 12224 / 19425 / 29934230, 238.02 s |
| | B1 | 32 / 561 / 59990, 0.24 s | 64 / 1633 / 542502, 1.96 s | 128 / 5313 / 6166598, 34.18 s |
| | B2 | 32 / 289 / 17014, 0.21 s | 64 / 577 / 67302, 0.73 s | 128 / 1153 / 267718, 4.25 s |
| | B3, B4 | 32 / 337 / 19419, 0.21 s | 64 / 673 / 69491, 0.75 s | 128 / 1345 / 261027, 5.48 s |
| | B3-drop | 32 / 337 / 18426, 0.19 s | 64 / 673 / 66186, 0.70 s | 128 / 1345 / 249258, 4.78 s |
| q-guarded-goals | B0 | 752 / 1416 / 273580, 3.49 s | 3040 / 5136 / 2707480, 21.77 s | 12224 / 19488 / 30808880, 246.53 s |
| | B1 | 32 / 576 / 66960, 0.34 s | 64 / 1664 / 584352, 2.63 s | 128 / 5376 / 6443840, 40.42 s |
| | B2 | 32 / 304 / 20704, 0.31 s | 64 / 608 / 82368, 1.17 s | 128 / 1216 / 328576, 8.57 s |
| | B3, B4 | 32 / 352 / 35448, 0.36 s | 64 / 704 / 140272, 1.58 s | 128 / 1408 / 558048, 12.28 s |
| | B3-drop | 32 / 352 / 33152, 0.28 s | 64 / 704 / 130816, 1.29 s | 128 / 1408 / 519680, 9.40 s |
| q-steps | B0 | 752 / 960 / 121168, 3.51 s | 3040 / 3456 / 910496, 14.22 s | 12224 / 13056 / 7049536, 97.75 s |
| | B1 | 32 / 240 / 14968, 0.25 s | 64 / 480 / 58864, 1.15 s | 128 / 960 / 233440, 8.70 s |
| | B2 | 32 / 240 / 15000, 0.33 s | 64 / 480 / 58928, 1.22 s | 128 / 960 / 233568, 8.82 s |
| | B3, B4 | 32 / 256 / 18224, 0.28 s | 64 / 512 / 70752, 1.23 s | 128 / 1024 / 278720, 11.09 s |
| | B3-drop | 32 / 256 / 16528, 0.25 s | 64 / 512 / 63776, 1.18 s | 128 / 1024 / 250432, 8.92 s |

The wall times of B3 and B4 are B3's run; B4's run gave the same counts.

Each doubling's factor on the literals, the only count that passed 5 on any
arm (probes at most 4.04, theory-step calls at most 3.86):

| Chain | B0 | B1 | B2 | B3, B4 | B3-drop |
| --- | --- | --- | --- | --- | --- |
| q-chainsym | 3.80, 3.89 | 3.73, 3.86 | 3.73, 3.86 | 3.57, 3.77 | 3.59, 3.78 |
| q-flagchain | **7.75, 7.88** | 3.94, 3.97 | 3.94, 3.97 | 3.89, 3.95 | 3.89, 3.95 |
| q-guarded | **10.05, 11.55** | **9.04, 11.37** | 3.96, 3.98 | 3.58, 3.76 | 3.59, 3.77 |
| q-guarded-goals | **9.90, 11.38** | **8.73, 11.03** | 3.98, 3.99 | 3.96, 3.98 | 3.95, 3.97 |
| q-steps | **7.51, 7.74** | 3.93, 3.97 | 3.93, 3.96 | 3.88, 3.94 | 3.86, 3.93 |

- E1 (B0 to B1) brings q-flagchain and q-steps within 5 and cuts the
  probes at 64 from 694 to 12224 down to 128 to 192; q-guarded's two chains
  stay above 5.
- E4 (B1 to B2) brings q-guarded's two chains within 5, from 6.2 million
  literals at 64 to 0.27 million.
- E3 (B2 to B3) lowers the literals of q-chainsym, q-flagchain and q-guarded
  and raises those of q-guarded-goals (1.7 times at 64) and q-steps (1.2
  times), with up to 17 % more theory-step calls; every factor stays at most
  4. A guess, not measured: the type ranges give every form a supremum, so
  fewer forms stop at an input without one.
- E2 (B3 to B4) changes no count of any chain.
- B3-drop, which by construction records fewer bounds, hands the theory step up to 10 % fewer
  literals than B3 at 64.

## The change at 128 and 256

The chain test at 64, 128 and 256 did not end within the fast check's 600 s
for all its tests (run 47937522645, commit `f63cca6bfc6d`), so the change was
measured at 32, 64 and 128 on `e7777949b595` (run 47942914639) and at 256,
on the three chains that end within it, on `38877522a2d0` (run 47942901760),
and B2 at 32, 64 and 128 on `5ad1bad8bfc5` (run 47942908093). These commits
add a report-only timer of the time the theory step, the state's join of
facts and the joins' bounds take on the test's thread; the joins' bounds
include the theory step they call. The five chains and, on
`e7777949b595`, the corpus ran at once, so these wall times are slower than
the ones above at 32 and 64.

| Chain | Arm | 128 | 256 |
| --- | --- | --- | --- |
| q-chainsym | B2 | 258 / 1542 / 584095, 36.2 s | |
| | B4 | 258 / 1670 / 465146, 43.8 s | 514 / 3334 / 1831354, 278.5 s |
| q-flagchain | B2 | 384 / 1791 / 954235, 33.8 s | |
| | B4 | 384 / 1792 / 874492, 40.3 s | 768 / 3584 / 3485692, 264.0 s |
| q-guarded | B2 | 256 / 2305 / 1067910, 38.6 s | |
| | B4 | 256 / 2689 / 1009667, 53.1 s | 512 / 5377 / 3969219, 353.6 s |
| q-guarded-goals | B2 | 256 / 2432 / 1312512, 99.3 s | |
| | B4 | 256 / 2816 / 2226112, 98.3 s | not run |
| q-steps | B2 | 256 / 1920 / 929984, 99.9 s | |
| | B4 | 256 / 2048 / 1106304, 94.6 s | not run |

On the change, each doubling from 64 multiplies the probes and the calls by
at most 2.0 and the literals by 3.87 to 3.99, and B2's literals by 3.93 to
3.99. q-guarded-goals and q-steps at 256 would take 600 s or more each, by
their growth from 64 to 128, and were not run.

Where the time goes on the change, the same runs:

| Chain | Length | Wall | Theory step | Joins' bounds | State's join |
| --- | --- | --- | --- | --- | --- |
| q-chainsym | 128 | 43.8 s | 39.1 s | 15.0 s | 0.19 s |
| | 256 | 278.5 s | 255.6 s | 90.3 s | 1.00 s |
| q-flagchain | 256 | 264.0 s | 201.1 s | 82.3 s | 1.60 s |
| q-guarded | 256 | 353.6 s | 311.7 s | 155.5 s | 6.85 s |
| q-guarded-goals | 128 | 98.3 s | 88.3 s | 21.0 s | 1.75 s |
| q-steps | 128 | 94.6 s | 89.9 s | 17.8 s | 0.42 s |

The theory step takes 76 to 95 % of the wall time. From 128 to 256 its time
grows 6.2 to 6.8 times while the literals handed to it grow 3.9 to 4.0
times, so its time per literal grows about 1.6 times each time the chain
doubles. The literals per call double: an obligation's problem holds every fact
of the state at its point [DER-1], and a join's supremum reads every
earlier join's bound that names a connected value. That the theory step's
cost per call grows faster than its literals is an inference from these
numbers; no run timed one call.

## Probes

On every arm all 26 probes give the verdicts README.md wrote down for it:
the 21 of #450 as #470 gave them, `q_tie_k4` proved, and the five new probes
as its table says, `q_reread_k2` and `q_reread_two_k2` open on B3-drop alone
(runs as above).

## Each check shown red

| Check | Commit | Run | What it said |
| --- | --- | --- | --- |
| the chain test on B0's code | `ae71759d9f2c` | 47937603866 | the literals of four chains grow past 5 (above); probes and calls stay within it |
| the E1 unit test, the change without E1 | `2d2e06913628` | 47937578769 | the input only a split refutes remains |
| the E2 unit test on B3 and B2 | `d4a66f93766e`, `ef3434890e15` | 47937588478, 47937571307 | `n + m <= 2` is not recorded |
| the E3 unit test on B2 | `ef3434890e15` | 47937571307 | the basis decides `y <= 11` through the first join's bound |
| the E3 unit test, the change with no range clause | `65aada0b9e87` | 47942894957 | `-x <= 0`, which `x`'s type range alone gives, is recorded |
| the E4 unit test, the change without E4 | `a95d1b3e78fe` | 47937595525 | a bound states the kept form; `q_tie_k4` is open there |
| the moved-place soundness test, the margin read in the lowering direction | `fdc3528a3999` | 47937515015 | a carried form fails at a = 4, b = 1 |
| the same, an unrecorded movement bound read as 0 | `745498e6f0ae` | 47937560814 | a carried form fails at a = 2, b = 0 |
| `q_carry_across_paths`, carried forms read with no domination test | `a599198783ad` | 47937613213 | proved, where its goal is false; the moved-place test passes there, its one join having no earlier join to read |

## The corpus

B0, run 47937603866: 8956 functions, 1402 joins, 7074 bounds at block
entries, 25 contradictory blocks, 13836 operand intervals (13833 bounded on
both sides); local invariants 13 proved, 241 open, 5 refuted, 7 not posed;
487 of 814 postconditions posed, at the returns 346 proved, 429 open, 6
refuted; 924 obligations not proved.

The change, run 47942914639: the same counts but 7690 bounds at block
entries, 616 more. The 924 obligations not proved are the same obligations
with the same outcomes, listed case, function and obligation by obligation,
so no obligation's outcome differs between B0 and the change.

The final compiler code, with R-own as the owner kept it in `far-kept-form`,
against main's compiler at `3425a2fd3`, whose join is B0's: the temporary
workflow `tmp-corpus-report.yml` at `06b163d4b`, run 47994800947, listed
each obligation's outcome on both sides over the same corpus and posted the
comparison as annotations. Since then the branch has taken only main's
`818e18ac9`, which changes no compiler source.

- Both sides: 8997 functions, 1402 joins, 25 contradictory blocks, 1080
  obligations (local invariants and postcondition clauses).
- Bounds at block entries: 7074 on main's compiler, 7690 on the change, 616
  more, as at B4.
- The two sorted listings have the same sha256 (`9151fbfeb1bafba4`, its first
  16 digits), and 0 lines differ: no obligation's outcome differs.
- Each side's outcomes, by an obligation's outcome at each of its returns:
  334 not posed, 434 open, 119 proved, 7 refuted, and 186 with several
  returns, the same counts of each combination on both sides.

## Arm R

Measurements of 2026-12-08, through the fast workflow, for README.md's arm R.

- Commits:
  - B4 and R are on main as merged at `054ac2b69`, which brought the derivation's shortcut (PR691). The chains are judged with the shortcut off, as main's chain test judges them.
  - B4 is `93c53ee23`; R is `0c8ca10ad`, reporting through `1dd4f60f8`.
- The red commit `2fac17af2` records `F <= k + m - 1`.

| Chain | Arm | 16 | 32 | 64 | Literal factors |
| --- | --- | --- | --- | --- | --- |
| q-chainsym | B4, R | 34 / 214 / 8914 | 66 / 422 / 31850 | 130 / 838 / 119962 | 3.57, 3.77 |
| q-flagchain | B4, R | 48 / 224 / 14332 | 96 / 448 / 55804 | 192 / 896 / 220156 | 3.89, 3.95 |
| q-steps | B4, R | 32 / 256 / 18224 | 64 / 512 / 70752 | 128 / 1024 / 278720 | 3.88, 3.94 |
| q-guarded | B4 | 32 / 337 / 19419, 0.46 s | 64 / 673 / 69491, 1.36 s | 128 / 1345 / 261027, 9.96 s | 3.58, 3.76 |
| | R | 32 / 337 / 25880, 0.19 s | 64 / 673 / 109792, 1.19 s | 128 / 1345 / 533104, 12.39 s | 4.24, 4.86 |
| q-guarded-goals | B4 | 32 / 352 / 35448, 0.76 s | 64 / 704 / 140272, 2.12 s | 128 / 1408 / 558048, 15.67 s | 3.96, 3.98 |
| | R | 32 / 352 / 48504, 0.29 s | 64 / 704 / 244464, 1.98 s | 128 / 1408 / 1390048, 20.87 s | **5.04, 5.69** |

Runs: B4 47988682723; R 47988672480, and again in the chain test on `0c8ca10ad`, run 47988677552, with the same counts.

What the runs show:

- B4's counts on this base equal those of B4 before the merge (the table above), so the shortcut, which is off in the chains, moves none of them.
- R records every kept form. Each later supremum that reaches the joined value then reads q-guarded's `next_k - i <= 1` forms, about j of them at the j-th join.
- On q-guarded-goals the joins' literals grow 5.08 and 5.74 times per doubling (36864, 187136, 1073664), so R fails item 1 of the criterion there.
- R's probes:
  - `q_reread_kept_k2` and `q_reread_kept_two_k2` are proved on R (run 47988677552) and open on B4 (run 47988682723);
  - the other 26 probes keep their verdicts on R.
- Soundness:
  - The moved-place soundness test and `a_form_carried_through_a_join_that_moves_its_bound_proves_only_what_every_path_holds` pass on R.
  - Both fail on the red commit (run 47988667732): a recorded bound fails at a = 5, b = 0, and `order`, which is false, is proved.

## Arm R-own

R-own is `92d3e8a65`, reporting through `0ceae0691` (runs 47989452189 and
47989455533).

- Counts: on every chain and length, the counts equal B4's in the table of
  arm R above. No chain has a kept form over its join's own values alone, as
  README.md expected.
- Wall times at 64:
  - q-chainsym 5.56 s, q-flagchain 4.83 s, q-guarded 7.37 s,
    q-guarded-goals 15.07 s, q-steps 14.37 s;
  - B4's run gave 5.71, 5.92, 9.96, 15.67 and 14.44 s.
- Probes and soundness:
  - All 28 probes pass, `q_reread_kept_k2` and `q_reread_kept_two_k2` proved.
  - The moved-place soundness test passes, and so does the testing's
    carried-form test.

R-own meets the criterion, and the owner took it in `kept-own-values`;
the probe `q_reread_far` below then refuted the inference that answer rested on,
and the owner kept R-own in `far-kept-form`, `q_reread_far_k3` open. R records every kept form and fails
item 1. B4 records none and leaves the two probes open.

## Probe `q_reread_far`

Measurements of 2026-12-08, for README.md's probe of that name.

| Probe | B0 `4fb1f86e5` | B4 `9fee799c8` | R `3346d04a3` | R-own `5ee8cf1a9` |
| --- | --- | --- | --- | --- |
| `q_reread_far_k2` | proved | proved | proved | proved |
| `q_reread_far_k3` | proved | open | proved | open |

Runs: 47993182365, 47993172146, 47993176931 and 47993187571.

- B4's `q_reread_far_k2` is proved, though README.md expected it open.
  - With two keeping joins, each movement bound names a reached value: `x1` reached through `x0`, and `x2` through `d`.
  - So the chain from `x2` back to `x0` holds with no kept form recorded.
- With three, the middle bound names neither end, as the review traced, and both B4 and R-own leave the goal open.
- So the inference `kept-own-values` option 1 rests on fails from three keeping joins on: that a kept form naming another value is rebuilt through that value.
- R, which records every kept form, proves both. It fails item 1 of the criterion on q-guarded-goals (arm R above).

## Against the criterion

1. On the change every chain's three counts grow at most 3.99 times per
   doubling from 16 to 128, and from 128 to 256 on the three chains run
   there; q-guarded-goals and q-steps were not run at 256.
2. The 21 probes of #450 keep their verdicts and `q_tie_k4` is proved.
3. The five new probes give the verdicts written down, on every arm.
4. The corpus test and the tripwire test pass on the change (run
   47942920797).

E1, E4 and E3 each pass the criterion. E2 changes no count.

After the testing of #787, the four changes as first written (B4) leave
`q_reread_kept_k2` and `q_reread_kept_two_k2` open, though the draft proves
them. R-own proves both and keeps every count (arm R-own). On the final
code, R-own included, the corpus gives every obligation the outcome main's
compiler gives (run 47994800947, above); the corpus test and the tripwire
test run in the full check before the merge.

## Which forms a measure's bound gives

Measurements of 2026-12-25 for #2036, which asked whether the bound a
measure's cell states (`len <= cap`) gives a join its forms [STATE-4]. The
chains are written in `item_2036_measure_choice_work` and
`item_2036_relation_reads_work` of
`compiler/src/semantic/tests/kernel_derive/probes.rs` at `d917ff17c`; two of
them stay there as tests. The counts are the literals handed to the theory
step, with the shortcuts off.

**Every form but a state form (taken).** Each count is the one before the
change, `0799a5719` (run 51884346627), then the one after, `d917ff17c` (run
51884349836). The last column is the largest growth per doubling after it.

| Chain | 8 | 16 | 32 | 64 | Growth |
| --- | --- | --- | --- | --- | --- |
| field, one window, read in the arm | 2150, 2798 | 8382, 10246 | 33134, 38966 | 131790, 151702 | 3.89 |
| field, one window, read before | 2150, 2978 | 8382, 11082 | 33134, 42650 | 131790, 167226 | 3.92 |
| pair, one window, read in the arm | 1994, 3171 | 7210, 10643 | 27242, 38259 | 105706, 144179 | 3.77 |
| pair, one window, read before | 1994, 2977 | 7210, 10097 | 27242, 36625 | 105706, 138833 | 3.79 |
| pair, a window each, read in the arm | 2134, 3379 | 7810, 11891 | 29722, 44275 | 115786, 170483 | 3.85 |
| pair, a window each, read before | 2134, 3451 | 7810, 12035 | 29722, 44563 | 115786, 171059 | 3.84 |
| relations, one window | 1217, 1346 | 3993, 4250 | 14153, 14666 | 52905, 53930 | 3.68 |
| relations, a window each | 2064, 2536 | 7968, 9680 | 31296, 37792 | 124032, 149312 | 3.95 |
| relations, a chosen window | 3019, 3315 | 11803, 12779 | 46651, 50139 | 185467, 198587 | 3.96 |
| q-box-steps | 12491, 16560 | 48747, 63840 | 192299, 250560 | 763563, 992640 | 3.96 |
| q-box-steps, read in the arm | 13343, 17512 | 51863, 67280 | 204167, 263584 | 809831, 1043264 | 3.96 |
| q-box-reads | 12491, 16560 | 48747, 63840 | 192299, 250560 | 763563, 992640 | 3.96 |
| q-own-steps | 8053, 8424 | 31725, 32472 | 125917, 127416 | 501693, 504696 | 3.96 |
| q-own-ladder | 2785, 3144 | 9433, 10160 | 34249, 35712 | 129961, 132896 | 3.72 |

**State forms too.** At `1a773203b` (run 51881933008), before a relation's
reads were counted, q-box-steps and q-box-reads each took 20590, 120462 and
889582 literals at 8, 16 and 32: 5.9 and then 7.4 times per doubling, past the
5 allowed.

**No form at all.** At `e70ba4bb3` (run 51878980879) the work was not
measured. Of the 102 programs tried, two that were accepted were refused: a
length and its capacity set into two fields over three joins, where a branch
chose the window. An invariant in each branch made them accepted again (run
51880162032).

**A read below a payload.** The bound of a head that a routed postcondition
reads (`ensures when Some(value: got): got.head <= 100_u64`), over chains of
calls. The joined chain takes each result or the one before; the separate one
matches each result apart.

| Chain | 8 | 16 | 32 | 64 | Growth | Run |
| --- | --- | --- | --- | --- | --- | --- |
| joined, the bound not stated | 2214 | 7718 | 28710 | | 3.72 | 51891703413 |
| joined, the bound stated | 2323 | 7931 | 29131 | 111467 | 3.83 | 51897110050 |
| separate, no postcondition | 1036 | 3800 | 14512 | 56672 | 3.91 | 51897110050 |
| separate, the bound stated | 1092 | 3912 | 14736 | 57120 | 3.88 | 51897110050 |

The bound adds 109, 213 and 421 literals to the joined chain, and the
postcondition with its bound adds 56, 112, 224 and 448 to the separate one: at
most 2.0 times per doubling. The chains' own growth is there without it.
