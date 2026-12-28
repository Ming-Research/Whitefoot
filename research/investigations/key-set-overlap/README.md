# Overlap of entries references with writes of their key set

Question: does the overlap permission [PAR-1, PAR-2] let a statement that uses a
reference to a map's entries run beside one that writes the key set or the key
bytes the entries were selected by?

It did until #1755 counted those reads. Each program under `programs/` was built with `--par
--par-call-grain off`, run 200 times with `WF_WORKERS=4`, and run 40 times built
with `--sanitize thread`. A wrong exit is a result other than the sequential one.
With one worker every program gave the sequential result in 20 of 20 runs.

| Program | Pair | Permission | Wrong exits | Race reports | CI run |
|---|---|---|---|---|---|
| `slot-then-write` | a callee reads `entries^[0]`; the set is written | granted | 184 | 40 | 51154046678 |
| `slot-alias-then-write` | the same through an alias | granted | 174 | 40 | 51154046678 |
| `length-then-write` | a callee reads through `&entries^.len`; the set is written | granted | 85 | 38 | 51154046678 |
| `slot-other-set` | the other set is written | granted | 0 | 0 | 51154046678 |
| `key-bytes` | key bytes are written; an entry is selected by them | granted | 143 | 40 | 51151225449 |
| `read-then-write`, `alias-then-write`, `target-then-write` | a callee reads `entries^.len`; the set is written | granted | 0 | 0 | 51151225449 |
| `entry-then-write` | a callee reads one entry formed before; the set is written | granted | 0 | 0 | 51151225449 |
| `write-then-form`, `write-then-bind` | the set is written; entries are formed under it | granted, narrowed in lowering | 0 | 0 | 51151225449 |
| `key-bytes-bind`, `key-bytes-after` | key bytes written before a `let`, or after the call | granted | 0 | 0 | 51151225449 |
| `both-read`, `other-set` | both read the set; the other set is written | granted | 0 | 0 | 51151225449 |

`entries^.len` reads the count the reference copied when it was formed, so those
programs do not race. In a statement that only reads its map, `entries^[i]` looks
its key up in the set at each use, and `&entries^.len` is the set's own word.

The loops `loop-own-set`, `loop-last-set` and `loop-read-own-set` get permission
from both checkers. `loop-last-set` must not: iteration 0 writes the set every
iteration reads. None ran then, because `--par` stopped at each with `InvalidIr`; without
`--par` they built.

`spawn-entries` is refused by [SHARE-2]: an entries reference exists only inside an
atomic statement, which contains no waiting call [WAIT-3].

The new checker granted each statement pair of the programs it was shown: all but
the `slot-*`, `length-then-write` and `target-then-write` programs (runs
51149304754 and 51151225449).

## With the key sets counted

Both judgments now count a read of each key set a reference depends on
([PAR-1, SHARE-2], #1755), and what a map subscript reads where it is evaluated
([OP-4], #1697). The same programs, built and run the same way in CI run
51292809307, gave no wrong exit in 200 runs and no race report in 40, for every
program that built. `slot-other-set` keeps its permission.

`loop-last-set` and `loop-own-set` build and run since #1697, which withdrew
their permission in the active checker. `loop-read-own-set` kept its permission
and still stopped with `InvalidIr` under `--par` until #1849 merged: the parts
of its split loop selected entries with the write flag of a statement that
writes. CI run 51513506083 built the three with the compiler before that merge
(f4af5d114), where only `loop-read-own-set` stopped, and with the merge
(d3e88c211), where all three built and exited 0 with and without `--par`.
`tests/programs/key_set_window_loops.wf` keeps the three loops.

## Permissions of Firn and Halo

CI run 51292809490 compared the `--par --par-ledger` reports of two compilers,
main at ca1877160 and that commit with this change (e87dffadf), on the same
source.

| Program | Permitted pairs | Chains | Loop lines | Difference |
|---|---|---|---|---|
| Firn-wf `firn-test` at 97b419016 | 2,509 | 4,482 | 554 | none |
| Halo-wf `halo-e2e` at 555dac4f9 | 1,198 | 2,205 | 282 | none |
| conformance case `par1-pos-entries-used-beside-a-write-of-their-key-set` | 2, then 1 | 3, then 2 | 2 | the pair `(weigh, fill)` is denied |
| conformance case `par1-pos-entries-used-beside-a-write-of-another-key-set` | 3 | 4 | 2 | none |

Counts are lines of the report, which merges identical ones; the reports were
compared line by line.
