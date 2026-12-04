# What a function-fragmented cached build writes

The question: a cached build with `--fragments function` wrote each fragment's
text to the staging directory before it asked the cache for the fragment's
object, so a build that reused every object but one still wrote every text.
After the change a fragment's text is written only when its object is
compiled. How many bytes does an edit-and-rebuild of Firn write before and
after, how does that compare with the build that does not split, and does the
rebuild take longer?

## How it is measured

`measure.sh` (Linux, strace) runs on a CI runner, from the merge-base compiler
and the compiler of the change, both built with `cargo build --release`.

- Bytes: the sum of the bytes returned by `write`, `pwrite64`, `writev` and
  `pwritev` to every file descriptor of the whole process tree of one build
  that is not a pipe, a socket or under `/dev`, plus the size of the produced
  executable, which lld writes through a mapping strace does not see. The
  bytes written to files named `fragment-N.ll` are also summed alone. The
  earlier report that gave 455 MB, 354 MB, 20.6 MB and 105 MB is not in this
  repository (see the cache-slots README), so its method is not reused; these
  numbers are compared with each other, not with those.
- Program: `apps/firn` (entry `firn`) with `--cache`, copied into a scratch
  directory. The edit swaps the operands of one `+wrap` in `bytes_new`.
- Builds: A, the merge-base compiler with `--fragments function`; B, the same
  compiler with no `--fragments`; C, the compiler of the change with
  `--fragments function`. Each builds the original source over an empty cache
  (`cold`), then the edited source (`edit`). A2 and C2 repeat A and C over
  caches of their own, so that the difference between two builds of one
  compiler is known when the executables are compared.
- Seconds: A and C only, without strace, six rounds in which the two take
  turns going first; each round builds the edit and then restores the original,
  both timed. Round 1 is read for its spread; the statistic is the median of
  the other five rounds' ten builds.

## Criteria, written before the first run

1. The problem reproduces: A's `edit` writes at least 3 times what B's `edit`
   writes, and at least 70% of A's `edit` bytes go to `fragment-N.ll`. If it
   does not, the measured numbers are reported as they are and 2 and 3 apply
   to them.
2. The change removes it: C's `edit` writes at most 1.2 times what B's `edit`
   writes, and at most 2% of what A's `edit` writes to `fragment-N.ll`.
3. The executables of A and C built from the edited source are identical by
   `cmp`; where they differ, A2 against A and C2 against C say whether two
   builds of one compiler differ as well.
4. Not slower: the change is rejected if the median seconds of C exceed the
   median of A by more than the larger of A's range and 1 second.

## Results

Two runs of this script on `ubuntu-24.04` runners, each as a temporary
workflow that has since been removed (checked-in workflows may not read
`research/`): run 47281038729 on commit 44bcd2595 and the run named in
"Second run" below (47282451511 on commit a54472d94). The compiler of the
change is 707f8142f's code; the merge base 88eb0a18a is compiler A and B. Both compilers are built with
`cargo build --release`.

The program is `apps/firn` of this repository, not the downstream Firn test
program of the report that gave 455 MB: here one cold build of `apps/firn`
takes about 3 s and its executable is 0.8 MB. The numbers below therefore show
the mechanism and its proportion, and do not reproduce the 455, 354, 20.6 and
105 MB of that report, which cannot be checked from this repository.

### First run: bytes written by one edit-and-rebuild

Bytes written to files by the whole process tree (strace) plus the executable's
size; `fragment-N.ll` is the part of the first column written to the staged
fragment texts.

| Build | Phase | Written to files | to `fragment-N.ll` | Executable | Total |
|---|---|---|---|---|---|
| A, base, `--fragments function` | cold | 51,787,943 | 19,107,905 | 821,616 | 52,609,559 |
| A | edit | 29,717,165 | 19,107,905 | 821,616 | 30,538,781 |
| B, base, no fragments | cold | 29,524,925 | 3,838,027 | 784,864 | 30,309,789 |
| B | edit | 13,219,182 | 3,838,027 | 784,864 | 14,004,046 |
| C, change, `--fragments function` | cold | 51,789,646 | 19,107,905 | 821,720 | 52,611,366 |
| C | edit | 10,627,522 | 18,250 | 821,720 | 11,449,242 |
| A2 (repeat of A) | edit | 29,717,141 | 19,107,905 | 821,704 | 30,538,845 |
| C2 (repeat of C) | edit | 10,627,524 | 18,250 | 821,720 | 11,449,244 |

The base compiler writes the whole fragment text (19.1 MB) again on the edit
as on the cold build; the change writes one fragment's text (18,250 bytes).
B's edit writes the whole module text (3.8 MB) because its one object is
recompiled; B's text write on a warm build is the fault the cache-slot test
checks for, which this measurement does not run.

### First run: seconds

Edit and restore builds, six rounds with the compilers taking turns going
first, round 1 not counted (rounds 2 to 6, ten builds each):

| | n | min | median | max | range |
|---|---|---|---|---|---|
| A | 10 | 2.94 | 2.98 | 3.01 | 0.07 |
| C | 10 | 2.91 | 2.95 | 3.01 | 0.10 |

All 24 timings are in the run's notices; each is between 2.86 s and 3.01 s.

### Criteria

1. The problem reproduces (A's edit writes at least 3x B's and at least 70% of
   it to `fragment-N.ll`): not met on this program. A's edit writes 30.5 MB
   against B's 14.0 MB (2.2x) and 64% of A's file bytes (19.1 of 29.7 MB) are
   fragment texts. The program has too few fragments for the factor of the
   large Firn program; by the plan's rule the relative thresholds of 2 apply to
   these measured numbers.
2. The change removes it: met. C's edit writes 11.4 MB, less than B's 14.0 MB
   (limit 1.2 x 14.0 = 16.8 MB), and 18,250 bytes to `fragment-N.ll`, 0.1% of
   A's 19,107,905 (limit 2%).
3. Executables identical by `cmp`: not decidable in this run. A against A2, and
   C against C2, two builds of one compiler, differ in 11,676 and 13,539 bytes,
   as much as A against C (11,711): the builds are not byte-reproducible across
   processes. Guess (not tested in this run): the process id in the staging
   directory's name, which the runtime objects of a cold build may carry. The
   second run tests it.
4. Not slower: met. The median of C, 2.95 s, is below A's, 2.98 s.

### Second run

Run 47282451511 on commit a54472d94 (the script of this directory, with
builds counted by fragment and an equality phase). It repeats the first run's
measures and adds the equality phase, in which every build runs as process 1 of
a PID namespace (`sudo unshare --pid --fork`), so the staging directory has the
same name in every build.

Bytes of one edit-and-rebuild (`fragments:compiled:reused` is the report's
count of fragments and of objects compiled and reused over them and the
runtime):

| Build | Phase | Written to files | to `fragment-N.ll` | Executable | Total | fragments:compiled:reused |
|---|---|---|---|---|---|---|
| A | cold | 51,789,615 | 19,107,905 | 821,704 | 52,611,319 | 988:1005:0 |
| A | edit | 29,717,161 | 19,107,905 | 821,704 | 30,538,865 | 988:1:1004 |
| B | cold | 29,524,925 | 3,838,027 | 784,864 | 30,309,789 | 1:18:0 |
| B | edit | 13,219,182 | 3,838,027 | 784,864 | 14,004,046 | 1:1:17 |
| C | cold | 51,789,637 | 19,107,905 | 821,712 | 52,611,349 | 988:1005:0 |
| C | edit | 10,627,526 | 18,250 | 821,712 | 11,449,238 | 988:1:1004 |
| A2 | edit | 29,717,149 | 19,107,905 | 821,512 | 30,538,661 | 988:1:1004 |
| C2 | edit | 10,627,524 | 18,250 | 821,696 | 11,449,220 | 988:1:1004 |

The edit recompiles one of 988 fragments for the base compiler and for the
change, and the base compiler writes all 988 texts (19.1 MB), the change one
(18,250 bytes). The figures agree with the first run's to a few bytes.

Equality with equal process ids: A, A2, C and C2 are byte-identical to each
other, for the cold build of the original source and for the edit (six
comparisons, all identical). Without it, in the same run, two builds of one
compiler differ by 14,549 bytes (A, A2) and 17,021 (C, C2), and A against C by
10,767. So the raw `cmp` differences come from the build's process id, not from
the compiler: criterion 3 is met when the id is the same.

Seconds, rounds 2 to 6, ten builds each: A min 2.73, median 2.76, max 2.86,
range 0.13; C min 2.71, median 2.76, max 2.81, range 0.10. Criterion 4 is met
(2.76 is not above 2.76 plus the larger of 0.13 and 1 s). Both medians differ
from the first run's (2.98, 2.95) by runner variance, which the 0.2 s spread
within a run shows to be of the size of the effect sought; the script's three
builds of the same source on one compiler took 2.7 to 3.0 s throughout. The
seconds are those of a program whose rebuild is dominated by the link; they do
not measure the large Firn test program.

### Summary against the criteria

1. Not met on this program (2.2x, 64%); the relative thresholds of 2 apply.
2. Met: C's edit is 11.4 MB against B's 14.0 MB, and C's `fragment-N.ll` bytes
   are 0.1% of A's.
3. Met with equal process ids; undecidable by a plain `cmp` for the reason
   above.
4. Met.
