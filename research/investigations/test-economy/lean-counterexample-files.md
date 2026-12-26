# The two slow counterexample files (2026-12-25, item 2054)

`Fixtures/OwnershipCounterexamples.lean` and `Fixtures/StateCounterexamples.lean`
(about 11,000 lines each) were the two slow modules that the work on the twenty
slowest ones left unchanged. The question: are they still slow, and does
splitting each into modules that build at once shorten a build?

**Result: still slow, not split.** Since new instances go in new files, the
edits these files still get come with model changes, whose rebuilds a split
does not shorten.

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

These replays are exploratory, with no criterion written beforehand, and the
programs that ran them are not kept.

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
827 and 689 lines of State. The better split is therefore by use: those
definitions in a `Base` module that the importers import, and the checks in
modules that only an index of the file imports. An edit of a check section
would then rebuild its module, the index, `Fixtures` and `StandardAxioms` (the
last two 36.6 and 38 s in the kept timings).

## The edits the files get now

The replay of commits above is mostly of a way of working that has ended. (It
counts 161 commits for Ownership because it reads the full history; the counts
below use `git log`'s default simplification, which gives 154.)
`ee604a4b5` (#1802, on main 2026-12-24 12:02 UTC) put in both file headers
that a new group of instances goes in a new file under `Fixtures/`.

- Before it: of the non-merge commits since 2026-12-18 in the history of
  `9de3b4bbf` that edit the file, 93 of 154 (Ownership) and 64 of 142 (State)
  change no Lean file under `proof/` outside `Fixtures/`; 78 of those 157 only
  add lines. The last is dated 2026-12-23.
- After it, to the reading on 2026-12-25 (about a day): 14 non-merge commits on
  all branches edit either file. 12 also change `proof/Whitefoot/`; the other
  two (`5566593c8`, `cc653388e`) change only comments in Ownership.

Those 14 replayed as above, with the split by use (a `Base` of a fifth of the
file's kept time, four leaf parts sharing nine tenths of it plus 1 s each),
their changed modules applied to the graph of `9de3b4bbf`:

| Commits | Rebuilt modules | Now | Split |
|---|---|---|---|
| 11 with model changes | 356 to 1,442 | 430 to 1,793 s | 5 to 7 s longer |
| 1 with model changes (`00156fbbc`) | 217 | 338 s | 315 s, or 341 s if `Base` changes |
| 2 comment-only | 27, 28 | 183 s | 89 s, or 140 s if `Base` changes |

The window is short, but it is all there is of the present use. The split would
move about 22,000 lines, change the imports of 23 modules and leave unmerged
branches that edit these files to move their changes by hand, to shorten
rebuilds that now rarely happen. The files are left as they are.
