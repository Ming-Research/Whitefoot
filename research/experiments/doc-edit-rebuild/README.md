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

`apps/firn` (entry `firn`) of this repository with `--cache` on the dedicated
14900K runner, with the compiler of the merge base and with the compiler of
this change, each from a fresh copy of the one warm cache its own compiler
built, one build after another, three repetitions with the two compilers
alternating which goes first. The report's `front_end_ms` and `module_reused`
are kept beside the command's wall time, and so is the machine's load before
each run.

| Edit before the build | Time taken |
|---|---|
| none | the front end's time in the build report |
| one word of the `doc` string of an interface function (`bytes/module.wfm`) | the same |
| one word of the `doc` string of a function body (`bytes/bytes.wf`) | the same |
| one constant of a function body (`24_u64` to `23_u64` in `bytes_new`) | the same |
| none, into an empty cache | the same, and the time `prepare` spends on each module's text without `doc` strings and on writing it |
| none, `--check` into an empty cache | the command's time, and the same time spent |

Each edit is built into a fresh copy of the warm cache, and also compiled to
LLVM text with `--emit-llvm` from another fresh copy, so that the two
compilers' text can be compared byte for byte and a reworded `doc` string's
text with the unedited program's. The linked programs of the two compilers
are compared after the compiler's process id and the linker's build-id are
masked.

The instrument is the temporary workflow
`.github/workflows/tmp-doc-edit-rebuild.yml` with its script
`.github/tmp-doc-edit-rebuild.sh`, both removed from the branch before the
full check; a run is the workflow's push-triggered run on a `wf-try/` branch
whose head commit message holds `doc-measure`. The compiler of the change
gets one line more, which prints the microseconds one call of
`remember_meanings` took, to standard error; the merge base's compiler has no
such call. The time of the digest is the sum of those lines in a build.

## Written before the results were read

The item's figures, 48.67 s and about 24 to 26 s, are of a program of its own
that is not in this repository, so what `apps/firn` takes is not known before
the run. The expectation is that after a reworded `doc` string the merge
base's front end takes about as long as the whole-program check of a program
whose module verdicts are all recorded, which is the cost the item reports,
and that the front end of this change takes the check of the one edited
module's records, the decoding of the recorded module and its rewriting, and
no more than 5 s.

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
