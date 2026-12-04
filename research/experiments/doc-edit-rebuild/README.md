# A reworded `doc` string and the whole-program check

The question behind the decision
[emitted-module-records-are-validated-from-a-table](../../../design/decisions/compiler/incremental-compilation.md):
how long does a build take after one `doc` string of Firn is reworded, with a
cache that holds the build before it, and what does the change cost the builds
that touch no `doc` string?

Nothing in this directory has been measured. The figures the item asked to
reproduce, 48.67 s for the whole-program check after one reworded `doc` word
and about 24 to 26 s after the work on shared-object checks and type
collection, come from the item's own account of an earlier measurement, whose
scripts and logs are not in this repository.

## What is to be measured

Firn's `--graph` build with `--cache`, on the dedicated 14900K runner, with
the compiler of the merge base and with the compiler of this change, each from
a fresh copy of one warm cache:

| Edit before the build | Time taken |
|---|---|
| none | the front end's time in the build report |
| one word of one `doc` string of an interface record | the same |
| one word of one `doc` string of a function body | the same |
| one constant of a function body | the same |
| none, into an empty cache | the same, and the time `prepare` spends on each module's text without `doc` strings and on writing it |

## What would reject the change

The change is rejected if any of these holds, each against its own repeated
runs:

- the front end after a reworded `doc` string takes more than 5 s;
- the front end of a build with no edit, of a build with an edited constant
  or of a cold build is slower than the merge base's by more than the spread
  of that build's repeated runs;
- the time spent on the text without `doc` strings and on writing it, in a
  cold build or a cold check, exceeds 1 s.

The sequence of builds also has to produce the executables the merge base
produces, byte for byte.
