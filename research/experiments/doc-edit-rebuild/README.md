# A reworded `doc` string and the whole-program check

The question behind the decision
[emitted-module-records-are-validated-from-a-table](../../../design/decisions/compiler/incremental-compilation.md):
how long does a build take after one `doc` string of Firn is reworded, with a
cache that holds the build before it, and what does the change cost the builds
that touch no `doc` string?

## What this record is

[RESULTS.md](RESULTS.md) holds one measurement, made on 2026-12-04, of
`apps/firn` built with the merge base's compiler and with this change's. It is
a reference for the size of the effect, not a condition the change had to
meet: a time on a shared runner is not a property of the compiler, and the
change is accepted on tests that show which steps of a build are not done
again. The figures the item reported, 48.67 s for the whole-program check
after one reworded `doc` word and about 24 to 26 s after later work, are of a
program that is not in this repository and are not reproduced here: on
`apps/firn` the merge base's front end took 2.0 s after the same edit.

## Which steps a reworded `doc` string leaves undone

| Step | What shows it is not done again | Test |
|---|---|---|
| lowering and the emitted module read no `doc` text | two programs that differ in `doc` strings alone emit the same module | `driver::tests::doc_edits::lowering_and_output_do_not_read_doc_text` |
| no position the module quotes moves | every `file:line:column` the module holds is the same | `driver::tests::doc_edits::a_doc_edit_moves_no_line_or_column_in_the_output` |
| the whole-program check and the emitted module | the rebuild reports the module reused, and the text is the text of a build with no cache, for a build, a check between and a check before | `driver::tests::doc_edits::a_reworded_doc_reuses_the_emitted_module` |
| function analyses | no analysis is recorded by the rebuild, and one is recorded after an edit of code | `driver::tests::doc_edits::a_reworded_doc_records_no_function_analysis` |
| native objects and fragment text | the command's report states no object compiled, no fragment text staged and no analysis recorded, and the executable is the same bytes | `programs::cache_slots::a_reworded_doc_redoes_no_step_of_the_build` |
| the module verdicts of a rejected `doc` string | a `doc` string FORM-7 refuses is rejected with a recorded module present, in three places | `driver::tests::doc_edits::a_broken_doc_is_rejected_even_when_a_record_exists` and the same case through the command |

The cost on builds that touch no `doc` string is, for each record of a module
whose syntax is admitted, the digest of its text without `doc` strings, one
read of a small cache family and a write when the family holds no such digest;
[RESULTS.md](RESULTS.md) gives the time of that work in the measured builds.

## How the measurement was made

`apps/firn` (entry `firn`) with `--cache` on the dedicated 14900K runner, with
the compiler of the merge base and with the compiler of the change, each from
a fresh copy of the one warm cache its own compiler built, one build after
another, three repetitions with the two compilers alternating which goes
first. The report's `front_end_ms` and `module_reused` were kept beside the
command's wall time and the machine's load before each run. Each edit was
built into a fresh copy of the warm cache and also compiled to LLVM text with
`--emit-llvm`, so that the two compilers' text and a reworded program's text
could be compared byte for byte; the linked programs were compared after the
linker's build-id was masked.

| Edit before the build |
|---|
| none |
| one word of the `doc` string of an interface function (`bytes/module.wfm`) |
| one word of the `doc` string of a function body (`bytes/bytes.wf`) |
| one constant of a function body (`24_u64` to `23_u64` in `bytes_new`) |
| none, into an empty cache |
| none, `--check` into an empty cache |

The instrument was a temporary workflow and its script, run once on commit
`0c5cc9ea9` and removed from the branch before the change merged; both are in
that commit. The compiler of the change had one line more in the measured
copy, which printed the microseconds one call of `remember_meanings` took to
standard error.

## Limits

- One run on one machine on one day, three repetitions of each build.
- The record's publication was changed after the run (`baf6c47db`: the module
  is written from the table and the text without joining them), after the
  build with an edited constant was 1.0 % slower in its front end than the
  merge base's. The change rests on a guess that one more copy of the module
  for the write was the cause; the guess was not tested, and neither the
  guess nor the change was measured.
- The program is Firn only; no other program was measured.
