# Which kept build should a Lean check start from? (2026-12-23, item 1820)

Restored Lean builds took up to 1,869 s on EPYC 7763 after the prelude model
(`6788aed46`, item 766) merged. This record says where that time went and
compares ways to shorten it. It is exploratory. No criterion was written
before the readings. [The present policy](proof-build-cache.md#the-present-policy-item-1820-2026-12-23)
is what was chosen from it.

## Where the seconds go

A build that rebuilds nearly everything keeps four processors busy. Lake's
`Built` lines of [run 51259308435](https://github.com/Ming-Research/Whitefoot/actions/runs/51259308435)
(EPYC 7763, 1,819.86 s, 1,007 modules) sum to 5,514 s for the modules, 900 s
for their C objects and 80 s for the module libraries. That is 6,494 of the
7,279 processor seconds available. The longest import chain in main's kept
times is 282 s of 3,723 s (`proof-lake` entry of `2ab4741d5`, EPYC 9V74), so
the build is limited by total work. Splitting modules along the chain cannot
shorten it much.

Item 766 changed 310 files, `Value`, `Types` and `Modules.View` among them.
1,013 of 1,068 modules depend on the changes. The last wide build before it (run 51236002604, 1,227.03 s)
and the merge check share 187 modules that took at least 5 s in both. Their
sums are 2,996 and 3,116 s. The later build took longer because it rebuilt
more, 1,007 modules against 830 and 609 C objects against 43. The modules
common to both slowed by 4%.

A profile of every module ([run 51274996027](https://github.com/Ming-Research/Whitefoot/actions/runs/51274996027),
four CPU models, 4,561 s) puts 1,281 s in kernel type checking and 961 s in
imports. 39 modules spend most of their time in the kernel, 943 s together.
Most evaluate a whole execution or grammar table. These three modules stand
out for a few costly steps ([run 51282932642](https://github.com/Ming-Research/Whitefoot/actions/runs/51282932642),
Xeon 6975P-C):

| Module | Costly steps (s) |
| --- | --- |
| `Whitefoot.TypeProof.InputInventory` | one declaration's kernel check, 46.9 |
| `Fixtures.TypeInterface` | `change` 10.8, `exact` 11.4, 10.6, 3.6 and 2.25, `refine` 9.11 |
| `Fixtures.ConstSources` | `refine` 16.8, 5.48 and 5.14, `exact` 5.06 |

They took 70, 74 and 39 s in run 51259308435.

### After changing those steps

Each slow equality was one the kernel checks in under half a second and the
elaborator unfolds for seconds. The fixtures now leave them to the kernel
(`Fixtures/KernelRfl.lean`). In `InputInventory` it was the reverse: the kernel
unfolded `placeSums` for an `rfl`, and a rewrite avoids that. Each file was
compiled three times before and after, in turn on one host. The table has the
medians in seconds.

| Module | Before | After | Run and CPU |
| --- | ---: | ---: | --- |
| `Whitefoot.TypeProof.InputInventory` | 30.79 | 0.85 | [51303140022](https://github.com/Ming-Research/Whitefoot/actions/runs/51303140022), Xeon 6975P-C |
| `Fixtures.TypeInterface` | 44.94 | 12.49 | [51319391460](https://github.com/Ming-Research/Whitefoot/actions/runs/51319391460), Xeon 6975P-C |
| `Fixtures.ConstSources` | 24.95 | 12.19 | the same |

## Compiling the C with less optimization

On one EPYC 9V74 the 1,073 objects took 46 s at `-O0`. The checks that
run the compiled code lose far more (run 51282932642, seconds at the
present `-O3`, then at `-O0`): 17 guard fixtures 160.87 and 672.98, `runs`
26.64 and 191.99, `conformance` 3.88 and 36.90, `syntax` 3.87 and 27.35. In
[run 51277162850](https://github.com/Ming-Research/Whitefoot/actions/runs/51277162850)
`-O1` compiled in 172 and 182 s against 192 and 198 s at `-O3` on two EPYC
9V74, and in 143 and 145 s against 162 and 166 s on two Xeon 6975P-C, with 24
guard fixtures within 2.5%. Keep `-O3`.

## Where each check started

[The table](lean-build-starts-2026-12-22.tsv) has the 361 restored builds of
the fast check and `proof.yml` from 2026-12-22 20:54 to 2026-12-23 07:23 UTC
whose restored source could be matched to a commit. The logs give the run,
key, commit and seconds. The cost columns are computed. They sum main's kept
module times (3,723 s for the whole model) over the changed modules and all
that import them, from the restored commit, from the newest main commit in
the checked commit's history, and from the last commit of that history whose
check had finished in the hour before, passed or failed. `-` means there was
none.

| Start | Sum of costs (s) |
| --- | ---: |
| As restored | 632,221 |
| The closer of that and the main ancestor | 437,572 (-31%) |
| The closer of that and the last checked ancestor | 513,495 (-19%) |
| The closest of the three | 349,402 (-45%) |

Two causes stand out.

- **A merged tree has no build for up to an hour.** `6788aed46` merged at
  05:46 and was first restored at 06:51. Its merge check had built the same
  `proof/` tree, but a check the engine starts does not save. Meanwhile each
  work that merged main rebuilt all of it. Run 51265921858 took 1,798.84 s
  with a cost of 3,461 s from the older entry and 11 s from main's own tree.
  Run 51265312607 took 1,585.13 s where the tree was main's own.
- **A failed build is thrown away.** 156 of the 379 builds read failed. The
  next check then rebuilds the modules that had passed.

40 builds repeated a source already built in the period, 3.6 of 63.4 h.
Preferring a work's own entry over main is right more often than not (89
restores against 25, by over 20%), so replacing one fixed order with another
does not help. Not propagating changes that touch only proof bodies, as
Lean's module system could, would save at most 10% (569,855 s).

## The choice against real entries

[Run 51325491280](https://github.com/Ming-Research/Whitefoot/actions/runs/51325491280)
built main's `6788aed46` and saved it under its `proof/` tree. Its other jobs
then chose their start from the repository's real list of entries.

| Commit | CPU | Predicted | Built | Build stage (s) |
| --- | --- | ---: | ---: | ---: |
| `68e389425`, the commit of run 51265921858, with its own older driver | EPYC 9V74 | 2 | 1 failed | 2.78 |
| `6788aed46` again | Xeon 6975P-C | 0 | 0 | 0.79 |
| with one definition added to `BoundaryRoots` | Xeon 6975P-C | 8 | 11 | 18.91 |
| then one to `OwnershipStrands`, and a wrong proof | Xeon 6975P-C | 30 | 27 | 117.35 |

The first row failed in the same module at the same lines as run 51265921858,
which took 1,798.84 s on an EPYC 7763. On EPYC 9V74 eight builds of the table
that rebuilt nearly everything (costs of 3,459 to 3,466 s) took 1,206 to
1,359 s. The three modules built beyond the prediction in the third row are
`Conformance`, `Runs` and `Syntax`, after Lake relinked `Whitefoot:shared`. In the last row the wrong proof and its two
importers are the three not built, and the record of the failed build left
exactly three out. Choosing the start took 7.5 and 10.5 s, of which fetching
the history was 6.1 and 7.6 s.

[Run 51409188610](https://github.com/Ming-Research/Whitefoot/actions/runs/51409188610)
kept a failed build and resumed from it. With one definition added to
`OwnershipCases` and a wrong proof in `ScopeExitResearch`, a Xeon 6975P-C built
31 modules in 122.69 s and failed at the wrong proof. The next
commit corrected the proof. Its check, on an EPYC 9V74, chose the failed build
(estimated at 89 s) over main's (690 s) and built 8 modules in 30.62 s:
`ScopeExitResearch`, its importers `StateRootsHeld`, `Fixtures` and `Runs`,
and the four roots that wait for `Whitefoot:shared`, which the failed build
had not relinked. No module that the failed build finished was built again.
The choices of this run took 10.8, 0.8, 1.0 and 3.0 s. Fetching the history
was 8.1 s of the first, and the others already had it.

## Room for the entries

An entry is 815 MB. GitHub keeps 10 GB for the repository and evicts the
least recently used. At 07:34 on 2026-12-23 it held 16 entries, Rust's
included, and none was saved more than 75 minutes earlier. A replay of the same checks
with LRU eviction starts each from the closest entry in its history, saves
rebuilds costing over 400 s, and has main's tree at the merge. It leaves out
the first 2.5 h. Costs are relative to what the 241 checks restored.

| Entries that fit | Saved builds | Cost |
| --- | --- | ---: |
| 9 | main only | -4% |
| 9 | main and passed | +24% |
| 9 | main, passed and failed | +34% |
| 20 | main and passed | -26% |
| 20 | main, passed and failed | -39% |
| 60 | main, passed and failed | -40% |

The replay with 9 entries does worse than the checks really did. GitHub
evicts later than a strict limit, so read these as comparisons. The figures
with failed builds count every module of a failed build as built and are an
upper bound. GitHub sells cache space above 10 GB at
[0.07 USD per GiB and month](https://github.blog/changelog/2025-11-20-github-actions-cache-size-can-now-exceed-10-gb-per-repository/). A limit above 10 GB
also needs a budget that covers it: [past the budget GitHub makes the cache
read-only](https://docs.github.com/en/actions/reference/workflows-and-actions/dependency-caching).
After the limit was raised on 2026-12-23 the repository held 14.98 GB, no entry
was saved after 08:49 UTC, and run 51303140022 was refused with "You have
reached your configured budget".
