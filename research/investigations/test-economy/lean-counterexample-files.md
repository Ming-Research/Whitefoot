# The two slow counterexample files (2026-12-25, item 2054)

`Fixtures/OwnershipCounterexamples.lean` and `Fixtures/StateCounterexamples.lean`
(about 11,000 lines each) were the two slow modules that the work on the twenty
slowest ones left unchanged. The question: are they still slow, and does
splitting each into modules that build at once shorten a build?

## Where the time goes

Main's kept module timings for the tree of `9de3b4bbf`: 53.4 s and 48.7 s of
7,312 s for 1,513 modules. They time the Lean step only, inside a parallel
build. Each file alone, with the command Lake ran (GitHub x86-64, 4
processors; one reading each, on different CPU models, so compare only within
a row):

| File | Lean step | C compile | Run |
|---|---|---|---|
| Ownership | 30.7 s (33.7 s CPU) | | 51802880876 |
| State | 15.2 s (20.4 s CPU) | | 51802880876 |
| Ownership | | 16 s | 51806532499 |
| State | | 8.7 s | 51806532499 |
| Ownership | 30.1 s | 17.8 s | 51810415682 |
| State | 15.6 s | 9.6 s | 51810415682 |

Ownership runs almost wholly on one processor: `#guard` and `#eval` commands
elaborate one after another. State uses about 1.3. A first profile with
`lake env lean` alone took 150 s for Ownership: it loads no precompiled
library and interprets the model, so it does not show what a build does.

`-Dcompiler.extract_closed=false` makes the generated C 31 to 36% smaller but
saved 1.7 s of 48 and 1.8 s of 25 in run 51810415682. Not taken.

## How often, and what a split can save

Of the 343 first-parent merges from 2026-12-18 to `9de3b4bbf` that change
`proof/`, 242 recompile Ownership and 227 State.

A replay scheduled each rebuild set on 4 processors over the import graph of
`9de3b4bbf` with the kept timings, longest remaining chain first, a split file
being equal parts that each import what the file imports, plus 1 s each, with
no shared base module. It is an upper bound on the saving and leaves out the C
compile.

- Merges since 2026-12-22 (132 recompile either file; median rebuild 1,169 s):
  2, 3, 4 or 8 parts change the mean by less than 2 s. Those builds are bounded
  by total work, not by either file (longest chain 525 s; through these files
  247 and 277 s).
- Each non-merge commit since 2026-12-18 that edits the file, its changed
  modules and their importers: with 4 parts, Ownership (161 commits) saves a
  median 39 s and a mean 24 s, State (142) a median 20 s and a mean 17 s.
  Sampled rebuild sets of 22 to 69 modules end on the file (177 s to 142 s and
  130 s to 113 s, those with 47 and 24 s for the files instead of the kept
  timings); sampled sets of over 500 modules save nothing.

## Who reads the two files

Neither is a leaf. At `9de3b4bbf`, 16 modules import Ownership directly (24
downstream) and 7 import State (19), so an edit anywhere in either file
rebuilds them all; the sampled sets of 22 to 69 modules are about this size.
A name scan (approximate) finds that what downstream reads, with what that
needs, is 87 of 634 named declarations and 751 lines of Ownership, and 257 of
827 and 689 lines of State. So the split is by use: those definitions in a
`Base` module that the importers import, and the checks in modules that only
the file's index imports. An edit of a check section then rebuilds its module,
the index, `Fixtures` and `StandardAxioms` (the last two 36.6 and 38 s in the
kept timings).

## The comparison for the split

Written before any split was measured. In one job on one runner, build the
original module and then the split modules one at a time with Lake, taking for
each module its Lean step plus its C compile and library link. For each file:

- the longest import chain through the split modules is at most two thirds of
  the original's total;
- the split modules' summed time is at most 1.15 times the original's;
- `Base` takes at most a third of the original's time.

A file that misses either is left as it was.
