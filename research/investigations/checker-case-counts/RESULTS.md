# Results (preliminary)

Counted on 2026-12-23; see [README.md](README.md) for what each number means.
The counts in the tables were taken at commit ead9659bd (run 51307955991) and,
for what that run cut short or did not finish, at 20d124af7 (run
51318035342), both on main before #1664 merged. They are preliminary: two
cases did not finish; the final count of k, with both finished, is in
[bounded-case-trials](../bounded-case-trials/README.md#levels-and-work-under-the-rule-as-built),
and the final K is to be counted by #1750. "Corpus" is `conformance`, `next` and `programs`;
"downstream" is Firn, Halo and Snowghost.

## Recommendation

- **k = 2.** Every problem of an existing program that the full search proves
  is proved at level 2 or below; none is above 2 and none is unknown.
- **Paths at a loop's header**, as numbers only, no K recommended: no
  reference enters a loop with more than 1 static path shape under a root; the
  back edges bring up to 3 ([below](#paths-at-a-loops-header)).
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

Obligations that only nested join values prove are
[listed below](#obligations-only-nested-join-values-prove).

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
| places at a join | corpus | 1:84 2:22 |

## Paths at a loop's header

Static path shapes per reference and root, counted apart for the paths that
enter the loop and for those its back edges carry, the unchanged ones
included. Counted at commit f3a1a7ecc (run 51360788309) over the corpus of
that day, and counted again at commit a59854c3e (run 51364519684), with the
same header counts, by code that also lists a reference it cannot describe (a
place not known on an entering or a back edge, or a root with no
description). It listed none in the corpus or in Firn, Halo or Snowghost, so
no reference was left out of these numbers, and the downstream programs, which
have no rows, carry no reference through a loop's header that they rebind.

At ordinary joins, two references had places the checker did not know when
this was counted, and are in no count: `probe` of
`fn8-neg-guard-through-rebound-atomic-binder` and `sample` of
`hold-pos-joined-held-alias`, both bound to shared state by an `atomic`
statement (run 51364519684). Since #1704 gave the state an `atomic` holds a
place, `sample`'s reference is counted, with one place at each of its two
roots.

| | conformance | next | programs | distribution (root:places) |
| --- | --- | --- | --- | --- |
| entering | 1 | 1 | 1 | 0:26 1:81 |
| carried by the back edges | 2 | 3 | 3 | 0:28 1:57 2:20 3:2 |

A root with 0 entering shapes is one the reference reaches only through a back
edge. The places where the back edges carry more than 1, in all of which the
loop rebinds the reference:

| target | case or program: function | entering | carried |
| --- | --- | --- | --- |
| conformance | `op2-neg-wildcard-cover-is-not-identity`, `ref1-pos-wildcard-alias-content-write`, `ref1-pos-wildcard-range-descent`: `inspect` | 1 | 2 |
| conformance | `ref1-pos-iterative-owned-link-descent`: `main` | 1 | 2 |
| conformance | `ref1-pos-wildcard-three-holder-join`: `inspect` | 0 (two references), 1 (one) | 2 |
| next | `ref4-pos-loop-cursor-length-kept-across-a-field-write`: `probe` | 1 | 2 |
| next | `state5-neg-inner-loop-writes-through-outer-cursor`, `state5-neg-loop-cursors-in-one-subtree-lose-a-fact`, `state5-pos-loop-cursors-in-separate-fields-keep-a-fact`: `walk` | 1 | 2 |
| next | `type11-neg-loop-reference-cover`, `type11-pos-loop-reference-restored`: `walk` | 1 | 2 |
| next | `state5-neg-loop-references-pass-targets-on`: `rotate` | 1 | 3 |
| programs | `owned_link_cursors`: `raise_values`, `remove_even`, `repeated_sum`, `sum` | 1 | 2 |
| programs | `owned_link_cursors`: `edge` | 1 | 3 |

In `data.tsv`, the `header shapes` rows of runs 51307955991 and 51318035342
were taken before the two were counted apart: each is the entering count, or
the back edges' where nothing enters. The rows of run 51364519684 count them
apart.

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

#1714's conclusion gives 2^n paths for a reference that chooses between two at
each of n levels. The places at a join in both tables agree with it at every
size counted: 8, 16 and 32 at depths 3 to 5, 256, 512 and 1,024 at depths 8
to 10, and 8 to 256 for n from 3 to 8 reslices.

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

## Obligations only nested join values prove

The new checker does not try the choice of a join inside another's (the answer
for #1749). These obligations are proved where it does (setting B, level 2)
and not otherwise. They were found by judging each function a second time with
joins nested and naming the records whose answer turns into a proof.

A rejudged proof has 5,000 case trials, and one that runs out of them counts as
not proved. Run 51364519684 (commit a59854c3e, on main with #1664) records each
that does: none did, and no counted problem ran out deciding with joins nested,
so the trial limit hid nothing from it. It leaves out the `rel6-pos-instances`
and `rel6-neg-instances` cases, at and past the instance ceiling. The runs
before #1664 did not record it, so their list below is what they found, not a
proof that there was no more.

**On main with #1664** (main at c19383902, commit 98136d274, run 51350299196,
and again run 51364519684; all downstream shards finished in both) one function remains, twice in
one source: `move_results` of `lib/halo/vm/calls.wf`, which Firn builds too.
The goals are the sum `dest + i` (line 55) and the subscript `stack^.inner[d]`
(line 58). Nothing in the corpus or in Snowghost needs nesting.

Every other obligation in the list below is proved on that main with join
values kept: the Firn and Snowghost functions named there, judged again one by
one, leave nothing unproved but `move_results` (commit 4c157e539, run
51358099323).

**Before #1664** (runs 51323714990 and 51334800461; two shards of Firn and
Halo each half unfinished) there were four groups. The first count's 35
"entries" (25 Snowghost, 9 Firn, 1 Halo) counted problems; the list below
counts obligations by place.

| group | goal | where |
| --- | --- | --- |
| 1. append after a conditional growth | `place_back` or `insert_at` has room (FN-8) | Snowghost, 25 places, 120 judged instances (below); `push_item` of five range cases (conformance 8 records, next 6) |
| 2. loop invariant over arms that call | the log is no shorter than at entry (INV-1) | Firn `stream_log_rewritten`, `streams.wf:1997` |
| 3. postcondition after conditional appends | `log^.inner.len >= entry(log)^.inner.len` (FN-9) | Firn `incr_log`, `record_effects`, `zmpop_meta`, `set_meta`, `stream_write_meta`, `getex_meta`, `expire_meta` |
| 4. index below a bound two clamps reach | `dest + i` and `stack^.inner[d]` | Halo and Firn `move_results` |

The Snowghost places of group 1:

| place | function | instances |
| --- | --- | --- |
| `afe.wf:363` | `insert_afe_at` | 1 |
| `atom.wf:333` | `push` | 3 |
| `buffers.wf:25` | `push_item` | 1 |
| `buffers.wf:37` | `push_within` | 4 |
| `build.wf:95` | `push_item` | 8 |
| `build.wf:159` | `push_item` | 39 |
| `bytes.wf:33` | `push_within_bytes` | 1 |
| `bytes.wf:61` | `push_within_codepoints` | 1 |
| `declarations.wf:135` | `put` | 21 |
| `dom.wf:691` | `push_attribute` | 1 |
| `dom.wf:622` | `push_node` | 1 |
| `inherited.wf:734` | `add_own` | 1 |
| `inherited.wf:1718` | `push_index` | 1 |
| `intern.wf:52` | `append_group` | 26 |
| `longhands.wf:600` | `append_byte` | 1 |
| `path.wf:113` | `push_within_pathspan` | 1 |
| `reach.wf:218` | `push_range` | 1 |
| `reach.wf:184` | `push_reach` | 1 |
| `serialize.wf:36` | `emit` | 1 |
| `serialize.wf:305` | `push_closer` | 1 |
| `stack.wf:203` | `insert_open_at` | 1 |
| `types.wf:99` | `push_alt` | 1 |
| `types.wf:68` | `push_compound` | 1 |
| `types.wf:37` | `push_instr` | 1 |
| `types.wf:156` | `push_order` | 1 |

### The smallest program of each group

The programs are in [join-only](join-only/). "Before" is the checker before
#1664 (run 51354147963), "after" the one with it
(run 51352858638).

| group | program | before | after | what proves it without nesting |
| --- | --- | --- | --- | --- |
| 1 | `g1-grow-nested` | needs nesting | proved | an invariant after each of the two joins (2 lines, `-invariant-join-only`); one in each arm alone does not (`-invariant`) |
| 2 | `g2-loop-arms` | needs nesting | proved | not found: one in each arm does not (`-invariant`) |
| 3 | `g3-postcondition` | needs nesting | proved | the entry length in a `let` and an invariant after each join (4 lines, `-invariant`) |
| 4 | `g4-clamps` | needs nesting | needs nesting | `invariant fits: filled <= room;` after the first clamp (1 line, `-invariant`) |

An `if` does not serve. In group 1 the current checker rejects a test of the
room before the append as redundant (OP-5, `g1-grow-nested-if`). In group 4,
tests of `s` and `d` inside the loops leave `dest + i` unproved
(`g4-clamps-if`), and `if i < room` around each body is rejected as redundant
(`g4-clamps-if-room`).

On the pinned Halo source, the one line added to `move_results` leaves it no
unproved obligation (run 51352858638, job `halo-2-invariant`).

### Against the downstream-gaps record (#1704)

Its README on branch `work-1704-26e0fade` (at 51b9f41b6):

- It gives "a bound left after `x != 0` or a growth" (`push`, `push_node`,
  `push_attribute`, `push_item` and others) to #1664. That is group 1, and
  with #1664 on main none of it needs nesting.
- It gives Firn's log-length postconditions and header invariant (groups 2 and
  3) to #1754, inferred. They already need no nesting on main at c19383902,
  where #1754 is not merged; that #1664 is the change that did it is a guess
  from its being the merged change to the derivation.
- It names `move_results` as the program's to change, by the same invariant or
  by `imin`, and had not run either over Halo or Firn. The invariant is run
  over Halo here.

None of the obligations is left without a way to prove it.

### What nesting would cost

Case trials summed over all problems, join values kept then also nested, on
main before #1664 (runs 51323714990 and 51334800461). No problem in these sums
ran out of its 5,000 trials, either way:

| programs | kept | nested |
| --- | --- | --- |
| conformance | 4,578 | 5,135 |
| next | 4,723 | 5,532 |
| programs | 2,531 | 2,978 |
| Snowghost | 16,651 | 32,414 |
| Firn, shards 0 and 1 of 3 and 5 of 6 | 7,650 | 11,049 |
| Halo, the same shards | 3,200 | 5,077 |

The sums of the sixth that remains of Firn and Halo (shard 2 of 6) were not
taken: with the sums on, that shard did not finish in 3000 s, and without them
the third that holds it finishes in 300 s (run 51355362174). On long chains of
joins:

| joins in a row | 4 | 8 | 16 | 32 |
| --- | --- | --- | --- | --- |
| chain on one variable, kept | 10 | 18 | 34 | 66 |
| chain on one variable, nested | 42 | 99 | 187 | 363 |
| joins of separate values then added, kept | 8 | 16 | 32 | unfinished |
| joins of separate values then added, nested | 183 | 915 | 3,627 | unfinished |
