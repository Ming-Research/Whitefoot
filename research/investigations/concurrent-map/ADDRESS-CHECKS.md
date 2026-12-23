# Address checks of a retired map table's cells

The [index](DESIGN.md) replaces a map's cell array when it moves. This record
states what AddressSanitizer checks of the retired array's addresses, before
and after the change that poisons a kept spare, and what it still does not
check.

## The question

A move retires the old table while a statement may still read its cells. A
retired table is freed, or its cells kept as the map's spare for a later move
to the same size, once no user is in it. Does the sanitized map test tell a
reader that is still allowed to use the cells from one that is not, in each
state the cells pass through?

## The states and what checked them

| State of the cells | A reader of them is | Checked before | Checked now |
| --- | --- | --- | --- |
| Retired, a user is in the table | allowed | functional assertions only (`reserves_keep_active_tables`, `reserves_keep_whole_tables`, `reserves_keep_word_tables`) | the same, and the cells are asserted not poisoned |
| Kept as the spare, no user in the table | not allowed | nothing: the array stays a live allocation, so a read returned the empty cell | poisoned: a read stops with `use-after-poison` |
| Taken from the spare by the next move | allowed (it is the new table) | the same-size move reuses the array | the cells are asserted unpoisoned and a read of the new table works |
| Freed to the pool | not allowed | `free` in the test program, so a read is `heap-use-after-free` | the same |
| Freed to the host (2 MiB or more) | not allowed | `munmap` | the same |

The one failing row is the second. The baseline run on 2026-12-19 (commit
`e409535e7`, Linux and macOS, storage `pool` and `mapped`) read a kept spare
with no report, and the assertion that the spare is poisoned stopped the
test with `reclaimed spare cells are still addressable`.

## The change

Under AddressSanitizer the map poisons the array it keeps as the spare and
unpoisons it when a table takes it and when it is freed. Without
AddressSanitizer both are empty. The map's test now runs a late read of the
spare in its own process, for each storage, and the sanitized make target
requires the process to stop with `use-after-poison`: a different failure, or
none, fails the target.

## What is still not checked

- A freed array of 2 MiB or more is unmapped. A read of it before its
  addresses are mapped again is a fault, which AddressSanitizer reports as a
  SEGV; a read after another mapping or the pool uses those addresses reads
  that user's memory and is not reported. A kept spare, by contrast, stays
  mapped, which is why poisoning is what covers it.
- In a compiled program the map takes its small arrays from the runtime's
  pool, which does not poison what it takes back (the test program takes
  from `aligned_alloc`, where `free` is reported). A late read of a small
  table, a replaced spare or a table header given back to the pool is
  therefore not reported in a program built with `--sanitize address`. Poison
  on give and unpoison on take belong in the pool, with the frame pool's
  checks (#1535); the map cannot poison before it gives a block back,
  because the pool writes its free list into the block.
- Whether a user may read a retired table whose publication it has not
  counted is decided by the functional assertions named above, not by an
  address check: the cells stay unpoisoned while a user is in the table.
