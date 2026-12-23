# Results (preliminary)

Counted on 2026-12-23; see [README.md](README.md) for what each number means.
"Corpus" is `conformance`, `next` and `programs`; "downstream" is Firn, Halo
and Snowghost.

## Recommendation

- **k = 2.** Every problem of an existing program that the full search proves
  is proved at level 2 or below; none is above 2 and none is unknown.
- **K = 4**, the least power of two at least twice the greatest number of
  static shapes a reference enters a loop with in an existing program, which
  is 2. The downstream programs carry no reference through a loop's header
  that they rebind, so they set no lower limit of their own.
- **4096 atoms:** no problem of a finished unit is over it, so no program
  needs a rewrite. The largest is 282 (downstream). The two unfinished cases
  are not known.

## Levels

| level | corpus | downstream |
| --- | --- | --- |
| 0 | 22,696 | 32,052 |
| 1 | 2,952 | 2,737 |
| 2 | 5 | 1 |
| above 2 | 0 | 0 |
| unknown | 0 | 0 |
| open, not counted above | 1,475 | 1,191 |

Open problems by target: conformance 697, next 662, programs 116, Firn 222,
Halo 129, Snowghost 840. `data.tsv` lists them by function (`entry` rows named
`open`). Many of the corpus's are obligations of cases that are meant to be
rejected.

**Only nested join choices prove these** (setting B, level 2): 25 entries in
Snowghost, 9 in Firn, 1 in Halo, and one case
(`range2-pos-helper-append-affine-frame`) in both `conformance` and `next`.
The full search and setting A leave them open. The downstream ones are
obligations (`Relation`) such as `push_item` and `append_byte`; with join
values never nested, as answered for #1749, the new checker does not prove
them by this route.

## Greatest values

| quantity | conformance | next | programs | Firn | Halo | Snowghost |
| --- | --- | --- | --- | --- | --- | --- |
| cases examined | 8 | 7 | 4 | 9 | 6 | 1,038 |
| splits | 5 | 6 | 2 | 7 | 5 | 546 |
| open items | 16 | 9 | 26 | 49 | 49 | 44 |
| relation nodes | 27 | 27 | 5 | 7 | 7 | 7 |
| alternatives of one relation | 16 | 16 | 2 | 3 | 3 | 3 |
| literals in them | 32 | 32 | 4 | 5 | 5 | 5 |
| inequalities in one elimination | 127 | 113 | 312 | 660 | 660 | 372 |
| atoms (size) | 68 | 64 | 149 | 282 | 282 | 187 |
| static shapes entering a loop | 2 | 1 | 1 | none | none | none |
| places at an ordinary join | 2 | 2 | 2 | none | none | none |

The 1,038 cases are one problem, `level_index` in Snowghost's renderer.

## Distributions

`value:problems` (`value:relations` for the expansion rows, `value:paths` for
the path rows); a range holds every value in it.

| quantity | group | distribution |
| --- | --- | --- |
| cases examined | corpus | 0:26492 1:310 2:283 3:11 4:22 6:5 7:4 8:1 |
| cases examined | downstream | 0:34995 1:579 2:342 3:26 4:21 5:6 6:7 9:1 12:1 13:1 15:1 1025-2048:1 |
| alternatives | corpus | 0:1644 1:716528 2:5746 3:38 4:14 6:2 10:6 16:4 |
| alternatives | downstream | 0:5546 1:3334030 2:7898 3:73 |
| relation nodes | corpus | 1:697277 2:6 3:20755 4:2394 5:3454 7:72 9:4 17-32:20 |
| relation nodes | downstream | 1:3143694 3:196060 4:3727 5:3920 7:146 |
| inequalities | corpus | 0:11487 1:6 2:2133 3:2 4:850 5:569 6:1469 7:263 8:638 9:584 10:458 11:543 12:509 13:266 14:325 15:247 16:357 17-32:5784 33-64:423 65-128:194 129-256:18 257-512:3 |
| inequalities | downstream | 0:17407 2:844 4:173 5:784 6:882 7:179 8:270 9:1636 10:340 11:490 12:905 13:444 14:447 15:477 16:401 17-32:5119 33-64:3423 65-128:1214 129-256:466 257-512:62 513-1024:18 |
| size | corpus | 0:2101 1:3065 2:3197 3:2638 4:2140 5:1867 6:1359 7:5033 8:813 9:631 10:550 11:509 12:397 13:306 14:355 15:232 16:175 17-32:1106 33-64:582 65-128:70 129-256:2 |
| size | downstream | 0:644 1:3283 2:1673 3:2250 4:2077 5:1806 6:1866 7:1648 8:1480 9:1474 10:1508 11:1297 12:1161 13:994 14:1097 15:1235 16:758 17-32:5764 33-64:2774 65-128:1037 129-256:133 257-512:22 |
| shapes entering a loop | corpus | 1:103 2:2 |
| places at a join | corpus | 1:84 2:22 |

## Over a ceiling, and not finished

- `rel6-neg-instances-past-the-ceiling` is over the instances ceiling, as the
  case intends.
- `rel6-pos-instances-of-two-rounds-at-the-ceiling` and
  `rel6-neg-instances-of-two-rounds-past-the-ceiling` did not finish in 3000 s,
  with 50 trials a problem (run 51307955991). Their counts are unknown.
- Three functions of `next` are not judged: a type at a position is over the
  draft's limit on carried invariants.

## Program shapes on the real checker

Levels beyond 4 are not tried. "Model" is the branch count in #1714's
conclusion.

| shape | n | cases examined | level | model |
| --- | --- | --- | --- | --- |
| `bxor` both ways | 3 | 12 | 2 | 4 |
| | 6 | 124 | 4 | 88 |
| | 9 | 1,020 | unknown | 760 |
| | 12 | 8,188 | unknown | 6,136 |
| pairwise distinct, n-1 values | 4 | 55 | 3 | 8 |
| | 5 | 343 | 4 | 44 |
| | 6 | 2,479 | above 4 | 272 |
| | 7 | 20,305 | unknown | 1,968 |

The two-million trials of these jobs ran out where the level is unknown.

Why the numbers differ is the account of the round that wrote the model, asked
on 2026-12-23; the model's code is not kept, and the account was not rerun.
The model counted refuted leaves, not cases examined: in the same unit its
`bxor` figures are 4, 116, 1,012 and 8,180, 8 below the checker's at every n.
The account guesses that the first split differs. For the distinct integers
the model also probed every unequal pair as a choice, which the checker's
search does not: it splits an unequal literal and never probes it. The account
takes that to be the main difference and did not verify it.

Two-way references (O5890). Each is rejected for an unrelated `u64` addition,
so the problem counted is open.

| shape | depth | places at a join | open items | atoms | most inequalities |
| --- | --- | --- | --- | --- | --- |
| write through one, read another | 3 | 8 | 25 | 46 | 92 |
| | 4 | 16 | 65 | 104 | 208 |
| | 5 | 32 | 161 | 234 | 468 |
| plain read | 8 | 256 | 1 | 520 | 1,040 |
| | 9 | 512 | 1 | 1,033 | 2,066 |
| | 10 | 1,024 | 1 | 2,058 | 4,116 |

The full search examines one case in each write-and-read shape and none in the
plain reads. By the doubling of the atoms, depth 11 of the plain read would be
over 4096; it was not counted.

Reslices under a condition each (O6091):

| n | cases examined | level | places at a join | atoms |
| --- | --- | --- | --- | --- |
| 3 | 0 | 0 | 8 | 9 |
| 4 | 0 | 0 | 16 | 12 |
| 5 | 0 | 0 | 32 | 15 |
| 6 | 0 | 0 | 64 | 18 |
| 7 | 0 | 0 | 128 | 21 |
| 8 | 0 | 0 | 256 | 24 |

## O6091's growth is in the checker that the switch deletes

On 2026-12-22 the check of the reslicing function was profiled by instruction
count (run 51277633413, commit 5c4ca438d). For n = 5, 6 and 7 it executed
889,258,524, 4,107,704,652 and 26,763,481,274 instructions; the control, which
rebinds to the same place each time, executed 251.8, 254.8 and 258.7 million.
At n = 7, `entailment::flow::run_analyzer` held 98.7%, of it
`apply_kills_with_pending_results` 75%, `state::close` 71% and
`insert_pending_edges` 64%. `semantic/entailment` is the engine #480 deletes.
The new checker's derivation does no case work on this shape; only the listed
places double.
