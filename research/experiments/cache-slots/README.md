# Cache growth and what dropping old records cost

The measurements that the decision
[whole-program-records-have-one-slot-per-program](../../../design/decisions/compiler/incremental-compilation.md)
cites. They were taken on 2026-12-02 on the fast jobs of Firn and Halo, in a
report on what those jobs write to disk, and are copied here from it; the
report's scripts and logs are not in this repository. Nothing in this
directory was measured on the change itself.

## How they were measured

A work's first request was built, then ten later requests, each one more line
on top of the one before: a constant in Firn's `bytes_new`, one exit code of
Halo's end-to-end probe. The size of the work's state by kind of cache record
was taken after each request, with `--cache` and no `--fragments`.

Then three copies of each work's state after those requests built a twelfth
request, as the fast job builds it: with every record of `entry-modules` and
`program-objects` kept, with only the newest record of each, and with none. The
order was kept, newest only, none, and then again, each from a fresh copy, on
one core. The programs built were compared byte for byte.

## What was seen

| Project | After | `entry-modules` | `program-objects` | State of the work, MB |
|---|---|---|---|---|
| Firn | the first request | 2 records, 98.0 MB | 2 records, 10.0 MB | 543.9 |
| Firn | the tenth later request | 12 records, 587.8 MB | 12 records, 60.0 MB | 1,084.8 |
| Halo | the first request | 4 records, 115.6 MB | 4 records, 5.9 MB | 278.4 |
| Halo | the tenth later request | 14 records, 545.8 MB | 14 records, 27.6 MB | 739.7 |

Each later request added one emitted module (49 MB for Firn, 43 MB for Halo)
and one object (5 MB, 2 MB), and nothing removed one.

The twelfth request, in processor seconds of two runs each:

| Project | All records kept | Only the newest kept | None kept | Programs |
|---|---|---|---|---|
| Firn (`firn-test`) | 76.06, 75.91 | 75.99, 75.80 | 75.91, 75.95 | equal byte for byte |
| Halo (end-to-end `test`) | 61.44, 61.93 | 62.05, 62.23 | 62.35, 62.25 | equal byte for byte |
