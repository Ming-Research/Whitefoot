# The longest chain of Lean imports and the reach of the widely used files

Read on 2026-12-31 for #2434, on main `56e1eb489a` (proof tree `05615d6824`),
which has the shorter chain of PR #1638. The slow files on the chain are divided
since, and some imports narrowed: [what the division changed](#what-the-division-changed).
The sections between describe the tree before it.

## How it is computed

`lean-import-chain.py PROOF TIMES[,TIMES...] [MODULE...]` reads the imports from the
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

## What the division changed

The parts of a divided file, and the slow part's place in it:

| File | Parts |
| --- | --- |
| RowReasons | `Defs`; `Sites`, the lemmas on the points of a code with sites; `Operands`, then `Rows`, the slow ones; the last lemmas in the file itself |
| ReadProgram/Parallel | `Defs`; the theorems in the file itself; `Entry`, one slow theorem that nothing uses |
| Fixtures/DescriptorPrograms | `Programs`; the slow proof in the file itself |
| Fixtures/MemberProbe | `Programs`; the two long runs in the file itself |
| OwnProofs/Interface | the obligations for each kind of step in `OwnProofs/StepObligations` |
| SourceRowsProof | `Operands`, the lemmas on operands and bindings; the slow proofs about whole rows in the file itself |
| Joins, RowCreate, ConsumeKeeps, RowLastBinding, OtherSteps, DescribeProof/History | the lemmas on what one more event changes of a history, from all six, in `Interface/PushedEvents` |

Every importer names the part it uses. So do the importers of
`DescribeStatements` and `RowActsStatements`; only the root still imports the two
lists. `StateCode`, `OwnStatements`, `RowProgress`, `CutRowChecks`,
`Fixtures/EntryArguments` and `Fixtures/ReadingProbe` each lost one import they
did not use, and the files below them import what they had through it.
`ValidityDigestProof` used only the lemmas now in `PushedEvents`, and through its
import of `DescribeProof/History` the chapters' setting depended on the
obligations of the steps. It no longer does. `ConcurrencyProof/CalleeEntries`, and
`FlowRows` through it, now import only the operand lemmas of `SourceRowsProof`.

### The weights of the parts

No build recorded the parts. Each whole file and each part was compiled alone,
twice, in one hosted job
([53011191947](https://github.com/Ming-Research/Whitefoot/actions/runs/53011191947);
for SourceRowsProof and `PushedEvents`
[53026824839](https://github.com/Ming-Research/Whitefoot/actions/runs/53026824839));
the shorter time counts. A part weighs the whole file's recorded seconds times
its own time over the whole file's. `lean-import-times-divided.txt` holds the
result, which takes the place of the first file's lines for the same modules.
`PushedEvents` comes from six files and weighs what it took alone, 1.0 s.

| File | Recorded (s) | Alone (s) | Parts alone (s) |
| --- | ---: | ---: | --- |
| RowReasons | 223.6 | 105.1 | Defs 3.4, Operands 42.0, Rows 59.4, Sites 1.7, itself 3.0 |
| ReadProgram/Parallel | 100.2 | 40.0 | Defs 1.5, itself 1.6, Entry 39.9 |
| Fixtures/DescriptorPrograms | 138.6 | 41.2 | Programs 2.8, itself 39.7 |
| Fixtures/MemberProbe | 120.9 | 45.3 | Programs 2.4, itself 39.4 |
| OwnProofs/Interface | 5.3 | 3.1 | itself 2.9, StepObligations 0.7 |
| SourceRowsProof | 51.2 | 30.7 | Operands 3.4, itself 27.8 |

### The longest chain

| Tree | Before (s) | After (s) |
| --- | ---: | ---: |
| `56e1eb489a`, the tables above | 701.3 | not divided |
| Main `d91b06f8f1` | 701.3 | 531.3 |
| Main `0581f0a0f3` | 701.3 | 549.3 |
| Main `771166b354` | 701.3 | 549.3 |

On `d91b06f8f1` it runs through `RowReasons` and `DescriptorPrograms` to
`Review2424Third`. Without the division of `MemberProbe` the chain would run
through `MemberProbe` and `NestedSites`, 541.6 s. The next chain ends in
`SiteCertificates`, one `#eval`, at 530.4 s, so dividing more proofs of the model
alone would have gained less than 1 s there.

`0581f0a0f3` has new files on the outer references, 17 of them one after
the other behind `ConcurrencyProof/FlowRows`, which weighs 334.9 s. The chain
through them was 594.9 s before `SourceRowsProof`, which stood in front of
`FlowRows`, was divided. Two proof steps take 138 of the 161 s that
`FlowRows` takes alone, so moving whole declarations gains little there.

These are sums of the recorded and scaled seconds above, a lower bound under the
limits given with the method, not a measured build. A file no build recorded, as
those 17, weighs the median, 2.2 s.

### The reach

Before is main `0581f0a0f3`, 192 modules more than the tree of the tables above.

| Module | Before | After |
| --- | ---: | ---: |
| StateCode | 3,150 | 3,155 |
| Realizes | 3,596 | 3,454 |
| Rows | 3,269 | 2,689 |
| State | 3,169 | 3,174 |
| OwnProofs/StackOrder | 2,346 | 2,309 |
| OwnProofs/Interface | 2,843 | 2,831, and StepObligations 1,383 |
| RowReasons | 1,611 | Defs 1,511, Sites 1,482, Operands 1,077, Rows 1,076, itself 1,075 |
| SourceRowsProof | 1,808 | Operands 1,726, itself 1,723 |
| ReadProgram/Parallel | 58 | Defs 60, itself 44, Entry 4 |
| Fixtures/DescriptorPrograms | 11 | Programs 12, itself 5 |
| Fixtures/MemberProbe | 42 | Programs 43, itself 3 |
| DescribeProof/History | 1,245 | 1,141 |
| DescribeStatements/Headers | 1,495 | 823 |
| DescribeStatements/StartedCalls | 1,493 | 912 |
| DescribeStatements/ClauseReads | 1,374 | 784 |
| DescribeStatements/Entries | 1,373 | 709 |
| DescribeStatements/Sites | 1,373 | 719 |
| DescribeStatements/Objects | 1,373 | 765 |
| RowActsStatements/Storage | 1,314 | 769 |
| RowActsStatements/Forms | 1,317 | 801 |
| RowActsStatements/WriteComposition | 1,311 | 175 |
| SafetyPremises | 14 | 14 |

StateCode and State reach five modules more because the new files count
separately. The counts grow with the model: on main `d91b06f8f1`, 102 modules
fewer, StepObligations reached 1,304 of Interface's 2,743 before, Headers 777 in
place of 1,446, and Rows 2,596 in place of 3,168. On main `771166b354`, 15 modules
more, they are 1,388 of 2,857, 823 in place of 1,500, and 2,699 in place of 3,284.

### Nothing but the place changed

Two comparisons against main `0581f0a0f3` in
[53026824839](https://github.com/Ming-Research/Whitefoot/actions/runs/53026824839)
found no difference:

- The lines of source, without module headers, imports, `namespace`, `section`,
  `open` and `variable` lines, a file's introduction and the word `private`:
  1,300,584 on both sides.
- The name, kind, universe parameters and type of every declaration of the two
  built libraries, and the value of each that is not a theorem: 142,211 on both
  sides. Names that Lean makes, such as `match_1`, are numbered by file; they are
  set apart and compared by content where a listed declaration uses them.

`theorems`, `coverage` and `syntax` count the same on both sides there: 917 statements
of which 795 are proved, 178 covered blocks and 5,476 judged cases.

Five theorems of `RowReasons` are no longer `private`, since another part uses
them: `placed_source`, `control_placed`, `readRefs_ends`, `siteRow_ends` and
`ends_edge`. Nothing is renamed.

The comparisons fail where they should. A changed statement
([53011191903](https://github.com/Ming-Research/Whitefoot/actions/runs/53011191903))
and a changed value of a definition
([53011192011](https://github.com/Ming-Research/Whitefoot/actions/runs/53011192011))
fail both; a removed `#guard`
([53011192302](https://github.com/Ming-Research/Whitefoot/actions/runs/53011192302)),
which leaves no declaration, fails the first. These
three ran before the numbered names were set apart, eight of which differed then.
