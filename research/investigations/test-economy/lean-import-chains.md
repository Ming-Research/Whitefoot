# The longest chain of Lean imports and the reach of the widely used files

Read on 2026-12-31 for #2434, on main `56e1eb489a` (proof tree `05615d6824`),
which has the shorter chain of PR #1638.

## How it is computed

`lean-import-chain.py PROOF TIMES [MODULE...]` reads the imports from the
headers. A module weighs its recorded seconds, at least 1 s. The longest chain
is the path of imports with the largest sum. A module's reach is itself and all
that import it, directly or not.

`lean-import-times-2026-12-31.txt` holds two records of the hosted check, which
the workflows keep in the cache entries `proof-times-Linux-TREE`: first tree
`f3dbe5a9a0` (main before #1638), then `05615d6824`. A module the first tree does
not have repeats its second time. The shorter time counts. The second build ran
on eight loaded machines: `ConcurrencyProof/FlowRows` took 916 s there, 335 s in
the first record and 161 s alone on a machine, so one record measures the load too.

| Times | Longest chain (s) | Heaviest module on it |
| --- | ---: | --- |
| First record | 874.8 | RowReasons, 223.6 s |
| Second record | 1,265.7 | ConcurrencyProof/FlowRows, 915.9 s |
| The shorter of the two | 701.3 | RowReasons, 223.6 s |

The third line is the reference. Limits: the seconds are of shared hosted
machines, not of one named machine; the time to compile and link a module's
native code is not in them; the chain is a lower bound of a build, whose length
also depends on the number of processors.

## Where the slow files spend their time

Each file compiled alone in a hosted job over the kept build
([52993432505](https://github.com/Ming-Research/Whitefoot/actions/runs/52993432505),
[52995181710](https://github.com/Ming-Research/Whitefoot/actions/runs/52995181710),
[52997936957](https://github.com/Ming-Research/Whitefoot/actions/runs/52997936957)).
The first two ran on the tree before #1638.

| File | Alone (s) | Where |
| --- | ---: | --- |
| RowReasons | 102 | kernel checking 92 s, over some 60 theorems of 0.7 to 3 s |
| ReadProgram/Parallel | 53 | kernel checking of one theorem, 50 s |
| ConcurrencyProof/FlowRows | 161 | two `exact` steps, 88 s and 50 s |
| Fixtures/DescriptorPrograms | 40 | one `refine`, 36 s |
| Fixtures/SiteCertificates | 129 | one `#eval`, 107 s |
| Fixtures/NestedSites | 63 | one `#eval`, 59 s |
| Fixtures/MemberProbe | 48 | one `#eval`, 45 s |

`Fixtures` and `StandardAxioms` load every compiled module, and a constant of a
compiled module is computed as it loads. Before #1638 they took 48.2 s and
52.7 s in such a job, 1.6 s of it for `Fixtures` without the compiled modules.
After #1638, whose fixtures give the heavy constants a `Unit` parameter, they
took 14.5 s and 19.1 s, on another machine. Nothing is left to divide in them.

## What dividing the widely used files can save

The declarations each module uses were read from the built library (the workflow
of `ff19e7f313`). From them follow each module's needed imports, and the reach
each declaration would have in a file of its own. The least reach is that of the
whole file with every import in the model that nothing uses removed. Syntax and
notation are not seen by this reading, so a removed import still has to compile.

| File | Reach | Least reach | Lines whose own reach is at most half |
| --- | ---: | ---: | ---: |
| StateCode | 2,966 | 2,775 | 364 of 2,854 |
| Realizes | 3,405 | 3,102 | 501 of 5,584 |
| Rows | 3,079 | 2,431 | 78 of 3,125 |
| State | 2,985 | 2,897 | 18 of 2,419 |
| OwnProofs/StackOrder | 2,161 | 1,831 | 167 of 3,470 |
| OwnProofs/Interface | 2,653 | 2,426 | 996 of 3,912 |
| RowReasons | 1,454 | 1,226 | 9 of 1,451 |

So most of each file is needed, through other files, by most of what imports it.
Lines of low reach are not all movable: of StateCode's 364, all but 36 of the
larger runs are fields of the structure `StateLaws`, which 617 modules name. One
subject stands apart, `OwnProofs/Interface` 3227-3835, the obligations for each
kind of step and their induction. 25 modules name it, nothing left in the file
does, and its own reach is 1,191 modules or 4,923 s against 12,820 s. 198 of the
890 lines changed in the file since 2026-12-24 lie there.

What such a division saves over many merges is small. The replay of 117 merges
in [lean-split-estimate.md](lean-split-estimate.md) gives at most 1.1% of the
rebuilt seconds for two files in place of `OwnProofs/Interface` and at most 5.0%
for dropping every import that nothing uses, since most merges also change
another widely imported file.

Two imports carry much of the difference (the three root files are left out of
these two counts). `OwnStatements` imports
`Interface.Constructs` and uses nothing of it: without it Rows reaches 2,502.
`StateCode` without its unused imports lowers Realizes to 3,245.

`DescribeStatements` and `RowActsStatements` only list their parts, and 32 and 20
files import them whole. If those import the parts they use, the reach of the
parts falls:

| Part | Reach | With parts imported |
| --- | ---: | ---: |
| DescribeStatements/Headers | 1,361 | 697 |
| DescribeStatements/StartedCalls | 1,359 | 728 |
| DescribeStatements/ClauseReads | 1,241 | 665 |
| DescribeStatements/Entries, Sites | 1,240 | 596 |
| DescribeStatements/Objects | 1,240 | 651 |
| RowActsStatements/Storage | 1,177 | 653 |
| RowActsStatements/Forms | 1,177 | 635 |
| RowActsStatements/WriteComposition | 1,174 | 160 |

`SafetyPremises` reaches 11 modules since #1638.

These counts are of what a changed definition or statement can rebuild. A change
inside a proof rebuilds its own file alone.

## Would an import that is not public save more?

No, while the library is precompiled. In a
[trial](https://github.com/Ming-Research/Whitefoot/actions/runs/53000186929)
a file A held a definition, B imported A and used it only inside a proof, and C
imported B. After the definition in A changed, Lake built B, C and an ordinary
file that imports C again, both with `public import` and with `import` of A in B.
The likely cause (a guess) is that a file loads the compiled code of all it
imports, directly or not, which is then part of what Lake compares.

If Lake did not count that, imports that only proofs use would no longer be
passed on, and the reach would be 1,299 for StackOrder, 1,112 for RowReasons and
between 2,383 and 3,030 for the other five. The 726 ordinary files, the fixtures
among them, still follow whatever they import. The kinds of use were read from
the built library in the same run.

Dropping every unused import in the model besides dividing the slow files would
shorten the modeled chain by 3 s more, from 570 s to 567 s.

## A model of the divided chain

The parts' weights are assumed, not measured: 94 s for the proofs of
`ReadProgram/Parallel`, 133 s for that of `DescriptorPrograms`, and 170 s in three
files in series for the operand, row and last site lemmas of `RowReasons`. The
other site lemmas of `RowReasons` need none of those. With them in the same file
as the last site lemmas the chain is 570 s, and with a file of their own, of 10 to
20 s, 544 s, since `SourceGuards` then does not wait for the rest. With
`RowReasons` left whole it is 620 s. Dividing `Fixtures/MemberProbe` too changes
none of these: it is 544 s with and without.
