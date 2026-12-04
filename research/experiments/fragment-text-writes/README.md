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

The script ran as run 47281038729 of a temporary workflow (since removed, as
checked-in workflows may not read `research/`) on commit 44bcd2595, on an
`ubuntu-24.04` runner, with the merge base 88eb0a18a as compiler A and B. The
run publishes its numbers as notices on its job; they are copied below when
read.
