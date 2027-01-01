# Would splitting the most edited Lean files shorten the builds? (2026-12-24, item 2040)

Since 2026-12-23 six files of `proof/Whitefoot/` were changed by up to 17
merges each: `OwnProofs/Interface`, `StateStatements`, `StateSources`,
`Concurrency`, `Realizes` and `ConcurrencyLemmas`. Each has 463 to 1,011 of
the 1,436 modules behind it. This record estimates what moving their
declarations into smaller files would save. It is exploratory: no criterion
was written before the readings.

**Result.** A split into two files each saves 2.7% to 5.4% of the module
seconds the merges rebuild, and 1.5% to 3.5% when merges that landed together
are counted as one build. Moving out just the declarations that changed saves
2.6% to 3.4%. One file for every declaration, which nobody would keep, saves
5.5% to 9.6% with the other imports as they are. The files were not split for
this. Nor were ten other widely imported files, each of which would save at most
2.2% that way. One part of `OwnProofs/Interface` was moved out later, with the
division of the slow files on the longest chain of imports:
[lean-import-chains.md](lean-import-chains.md#what-the-division-changed).

## Method

The replay takes the 117 merges to main from 2026-12-23 to `700caefa6` that
change `proof/`, applies the set of modules each changed to the import graph
of `700caefa6`, and follows the reverse imports. Each reached module counts
the seconds of main's kept timings for that tree (7,509 s in all, each module
at least 1 s). The rebuilds of today's graph are therefore larger than the
ones that happened. The sum over four processors agrees with the clock: the
median merge rebuilds 4,048 module seconds, about 1,010 s, and the formal
builds of those days mostly took 700 to 1,500 s.

The declarations each module uses come from the elaborated terms in main's
kept build ([run 51738841495](https://github.com/Ming-Research/Whitefoot/actions/runs/51738841495),
whose probe is in commit `19e450833`). A declaration that a tactic only
unfolds leaves no trace in a term, so this misses uses and gives the upper
end of each saving. The lower end also counts a use wherever a module's
source has the last part of a declaration's name, over six letters long,
which finds some that are not there. A merge changed a declaration when its
text, comments aside, differs between the merge and its first parent.

As a check on using today's graph, the graphs as they were at each merge give
65,127 modules reached in all, and 57,911 (11% fewer) without the six files'
changes.

In the split graphs a module imports the parts whose declarations it uses,
and the files' own imports. "Two files" puts the declarations that more than
450 modules reach, and all they use, in one file and the rest in another.
The ends are
5.0% and 3.3% at a cut of 300, 5.4% and 2.7% at 450, and 4.5% and 2.6% at 600. The [data](lean-split-estimate-2026-12-24.tsv)
has a row for each merge, with the seconds of each graph (`terms` is the upper
end, `names` the lower). Commit `7af861192` holds the program that makes it,
`lean-split-estimate.py` beside this record, with the probe's output and the
module timings it reads. In a checkout of that commit it takes about 35 s and
prints the same file. It does not print the cuts at 300 and 600, the savings
of single files, of the two concurrency files alone and of each of the ten
other files, the merges that landed together, the counts of merges that save
over 1,000 seconds, the graphs as they were at each merge, the works in
progress or the unused imports. Those came from separate scripts that are not
kept.

## Which declarations change

An edit counts when a merge changed the text of a declaration that was there
before. The uses are the modules whose terms name the declaration, and its
reach the modules rebuilt if it alone changed in a file of its own.

| File | Declarations | Changed | In two merges or more | Most often: merges, users, reach |
| --- | ---: | ---: | ---: | --- |
| `OwnProofs/Interface` | 272 | 81 | 10 | `RowTailSelections`: 3, 4, 157 |
| `StateStatements` | 67 | 14 | 4 | `ValueActsCovered`: 4, 1, 77 |
| `StateSources` | 144 | 21 | 10 | `Act.formedIn`: 5, 13, 601; `State.perform`: 5, 19, 601; `Act`: 4, 60, 601 |
| `Concurrency` | 155 | 13 | 4 | `MemberReordering`: 2, 3, 15 |
| `Realizes` | 307 | 81 | 11 | `LawfulCells`: 2, 147, 997; `Loc.elems`: 2, 110, 716 |
| `ConcurrencyLemmas` | 232 | 24 | 5 | `StepLabel.Independent`: 2, 3, 39 |

Most declarations that changed did so once, so there is no small fixed set to
move out. Of those that changed most, the ones of `StateSources` and
`Realizes` are what most modules behind the file need in any case.

## Savings

| Graph | Module seconds | Saved | Median merge (s) |
| --- | ---: | ---: | ---: |
| As it is | 485,641 | | 4,048 |
| The six files' changes cost nothing | 436,394 | 10.1% | 3,945 |
| One file for every declaration of the six | 439,071 to 459,135 | 5.5% to 9.6% | 3,940 to 3,968 |
| Two files for each of the six | 459,332 to 472,418 | 2.7% to 5.4% | 3,940 to 4,029 |
| Two files, the declarations changed in these merges and all that use them apart | 469,341 to 473,216 | 2.6% to 3.4% | 4,013 to 4,037 |
| The same for those changed in two merges or more | 470,211 to 473,206 | 2.6% to 3.2% | 4,013 to 4,037 |
| One file for every declaration of the six, and exact imports everywhere | 416,210 to 439,967 | 9.4% to 14.3% | 3,652 to 3,908 |
| Two files for `Concurrency` and `ConcurrencyLemmas` alone | | 1.0% to 3.6% | 3,945 to 4,035 |

The two splits by change are made knowing which declarations these merges
changed, which a split made beforehand would not. They still save less than the
split by reach at its upper end, because a declaration that uses a changed one
has to move with it.

Four to 14 of the 117 merges would save over 1,000 module seconds with two
files each, and 11 of the 14 change one of the two concurrency files.

Splitting one file alone saves, at the upper end:

| File | Two files | One file for every declaration |
| --- | ---: | ---: |
| `OwnProofs/Interface` | 1.1% | 1.7% |
| `StateStatements` | under 0.1% | under 0.1% |
| `StateSources` | under 0.1% | under 0.1% |
| `Concurrency` | 0.4% | 1.4% |
| `Realizes` | 0.7% | 1.2% |
| `ConcurrencyLemmas` | 1.9% | 3.1% |

A merge within four minutes of the one before it on main, whatever that one
changes, landed in the same lot of the engine or near it. The 117 make 71 such
groups, whose joint rebuilds come to 354,780 module seconds against 485,641
one by one. Two files for each of the six, cut at 450 as above, save 1.5% to
3.5% of that.

## Why so little

The six files' changes seldom are what makes a merge's rebuild wide. 63 of
the 117 merges change one of them. In 42 of the 63 the merge's other changes
alone rebuild at least 90% of the same seconds: they touch another file as
many modules import, such as `Interpreter` (1,220 modules behind it),
`Modules.View` (1,341), `PropertyTable` (1,238), `Contract` (1,201) or
`References` (1,014).

## Other widely imported files

The probe also covers `Interpreter`, `Modules.View`, `PropertyTable`,
`Contract`, `Judgments`, `Places`, `Rows`, `References`, `StateJoin` and
`OwnProofs.Common`. One file for every declaration of one of these ten saves
at most 2.2% (`Interpreter`), counting uses at the upper end. For all sixteen
files together it saves 12.5% to 19.0%, the median merge falling from 4,048 s
to between 3,744 and 3,936 s, and 15.3% to 22.9% if every module also imported
exactly what it uses. Nobody would keep a file for every declaration: two files
for each of the six, cut by reach, get about half of what it saves there. The
columns `seconds_sixteen_*` have each merge.

## The works in progress

On 2026-12-24 the branches of 20 unmerged works changed one of the six
files: 1043, 1205, 1770, 1824, 1839, 1841, 1876, 1879, 1882, 1891, 1915,
1916, 1917, 1943, 1959, 1965, 1972, 1998, 1999 and 2001. The same replay of
each branch's changed modules gives 4,388 to 7,299 module seconds a work.
Only for 1943, 1965, 1998 and 1999 would the rebuild shrink by over 1% if
the six files' changes cost nothing (1943 from 5,928 s to 4,314 s, 1965 from
4,597 s to 644 s, 1998 and 1999 from about 4,400 s to 3,835 s).

Built one by one the 20 come to 122,960 module seconds. In lots of four they
come to 32,718 with the widest together and to 34,738 to 35,907 in 30 random
groupings. Landing in full lots saves about 71%, and which works share a lot
changes little.

## Imports nothing uses

435 of the 5,307 imports supply no declaration that the importing module
uses. Dropping them all and importing directly what modules below then lack
would save 5.0% at best, and with one file for every declaration of the six
9.4% to 14.3%. Dropping only the widest one near these files, that of
`ConcurrencyLemmas` in `ConcurrencyProof/MemberLineage/Locality`, saves
nothing, since modules below it use `ConcurrencyLemmas` through other
imports. This was not tried in a build either.

## Limits

No split was built. The estimate covers three days of proof work and says
nothing of edits of another kind. The C objects and the shared library that a
changed definition relinks are left out of every row.
