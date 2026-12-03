# Cache slots: one whole-program output and object for each program

Question: when the build cache keeps the emitted module and the program's
object in one slot for each program, so that an edit's record replaces the one
before it, does the cache stop growing with the number of edits, and does a
build cost the same seconds and give the same executable?

Decision: [whole-program-records-have-one-slot-per-program](../../../design/decisions/compiler/incremental-compilation.md).

## What was seen before the change

The numbers below were measured on 2026-12-02 on the fast jobs of Firn and
Halo, in a report on what those jobs write to disk, and are copied here from
it. The report's scripts and logs are not in this repository.

| Project | After | `entry-modules` | `program-objects` | State of the work, MB |
|---|---|---|---|---|
| Firn | the first request | 2 records, 98.0 MB | 2 records, 10.0 MB | 543.9 |
| Firn | the tenth later request | 12 records, 587.8 MB | 12 records, 60.0 MB | 1,084.8 |
| Halo | the first request | 4 records, 115.6 MB | 4 records, 5.9 MB | 278.4 |
| Halo | the tenth later request | 14 records, 545.8 MB | 14 records, 27.6 MB | 739.7 |

Each later request added one emitted module (49 MB for Firn, 43 MB for Halo)
and one object (5 MB, 2 MB) and nothing removed one. A twelfth request built
with all of them, with only the newest record of each, and with none gave
Firn's `firn-test` in 76.06 and 75.91 s, 75.99 and 75.80 s, and 75.91 and
75.95 s of processor time, and the same program byte for byte; Halo gave 61.44
and 61.93 s, 62.05 and 62.23 s, and 62.35 and 62.25 s.

## The comparison

`run.sh` builds `apps/firn` with `--cache` into an empty directory, then after
each of N one-line edits (a text constant's first byte), once with the compiler
of the merge base and once with the compiler of the branch, on one runner, with
the order alternating from edit to edit. It records each build's wall and
processor time, the bytes of `entry-modules` and `program-objects`, whether the
module and the objects were reused, and whether the two executables of one
edit are equal.

N is eight. The merge-base compiler adds a record of each family at every
edit, so the comparison has a growth to see.

## What would reject the change

Written before the first run. The change is rejected if any of these holds:

1. After the last edit, the branch's `entry-modules` plus `program-objects`
   hold more than 1.1 times what they held after the cold build.
2. The median wall time of the branch's builds after an edit (edits 1 to N) is
   outside the range from the smallest to the largest wall time of the merge
   base's builds after an edit; the same for user time.
3. Any pair of executables of one edit differs between the two compilers.
4. A build after an edit reuses its module (`module_reused` is true): the edit
   then did not reach the program's text.

A wall time is a time on a shared runner; a result outside the range is read
again before it is believed.

## Result

Not run. The script was written and its question and criterion fixed above, but
the work that made the change could reach only the engine's `fast` workflow, so
a temporary workflow that a push to the branch starts has no run on record, and no
comparison of the two compilers was made. What was observed of the change is
in the cases of `compiler/tests/programs/cache_slots.rs`: after five builds of
one entry over four different sources, `entry-modules` and `program-objects`
held one record each (the compiler before the change held one for each source),
every executable ran with its own exit code, and going back to the first source
built the first executable byte for byte.

The seconds of a build are not measured. A build that finds a slot holding a
record for other sources now reads that record and checks its checksum, where
it used to find no file: for a 49 MB record that is one read and one SHA-256 of
49 MB, against builds of 60 to 80 processor seconds.
