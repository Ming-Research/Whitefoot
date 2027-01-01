# Which kept Lean builds are worth their room? (2026-12-25, item 2053)

Exploratory; no criterion was written before the readings. The GitHub cache
limit in this study was 30 GB and the budget 5 USD a month, about 1,700 GB-hours of cache a
day. GitHub bills each hour's peak above 10 GB and evicts every hour, so saves
made within an hour count on top of the limit.

## What was saved and used

[`collect.py`](collect.py) read the logs of the 169 Lean checks of 05:01 to
09:16 UTC ([table](runs-2026-12-25.tsv)). It ran in a temporary workflow
([run 51762482996](https://github.com/Ming-Research/Whitefoot/actions/runs/51762482996)).

| Kept entry | Saved | Restored later | Restores |
| --- | ---: | ---: | ---: |
| `proof.yml`, passed | 4 | 4 | 103 |
| `fast.yml`, passed | 52 | 7 | 8 |
| `fast.yml`, failed | 40 | 15 | 25 |

The window is four hours long, so it says nothing about a work that returns
after longer.

## Rules replayed

[`simulate.py`](simulate.py) replays the checks with hourly LRU eviction. The
cost is modules rebuilt, on main's import graph, with every module weighing the
same. As a check of the replay, the logs' own counts sum to 97,658 modules and
86 wide checks, and the present rule replays as 98,690 and 87.

| Rule | Saves | Modules rebuilt | Entries left, no eviction | Works keeping their newest, 25 entries |
| --- | ---: | ---: | ---: | ---: |
| as now | 96 | 98,690 | +96 | 14 of 28 |
| delete the same work's older fast builds | 96 | 98,690 | +38 | 21 of 28 |
| delete every older fast build in the history not on main | 96 | 98,690 | +26 | 15 of 28 |
| do not save passed fast builds | 44 | 101,304 | +44 | 13 of 16 |
| no passed fast builds, and delete the same work's | 44 | 101,304 | +19 | 16 of 16 |
| skip a passed build within 50 modules of one | 94 | 98,690 | +94 | 14 of 28 |
| keep no failed build, and delete the same work's | 56 | 116,018 | +28 | 21 of 23 |

A commit's work is its `Work:` trailer. "The same work's" means a fast entry
whose `proof/` tree belongs, in the checked commit's history off main, only to
commits of that work. The third rule deletes other works' newest builds, where a
work merged another or a trial commit merged some: without eviction only 16 of
28 works keep their newest build under it, against 28 of 28 under the second.
Under the second rule the most entries added in one hour is 16, against 28 as
now.

## The bill and this model

Above the 20 GB of the limit that are billed every hour (480 GB-hours a day),
the model expects the GB saved in the hour. The bill read more: 1,548 GB-hours
on 2026-12-24, about 1.5 times the model's part above the floor, and 990 by
about 09:00 on 12-25, about 2.9 times, taking the reading to cover 00:00 to
09:00 UTC. The difference is not explained.

## What an entry holds

The `proof-lake-v2` entry of tree `3a279d4c1685`, restored on a hosted runner
([run 51762482996](https://github.com/Ming-Research/Whitefoot/actions/runs/51762482996)),
compresses with zstd to 1,046 MB.

| Part | Bytes | zstd |
| --- | ---: | ---: |
| `.olean` | 2,403 M | 740 M |
| `build/bin`, five executables | 684 M | 161 M |
| module `.so` | 281 M | 59 M |
| `.c.o` objects | 228 M | 34 M |
| `.c` | 286 M | 28 M |
| `.ilean` | 111 M | 17 M |

Without `bin` it is 885 MB, and `lake build` relinks the five executables: 6 s
against 4 s for an unchanged tree. Without the module `.so` files it is 987 MB
and the build takes 32 s. Compressing the `.olean` files first at zstd level 9
saves 47 MB for 38 s of compression, and at level 19 saves 151 MB for 671 s.

## The limit on 2026-12-29

On December 29 the owner raised the Actions cache limit from 30 to
60 GB. The overseer reported applying it to the organization and
Whitefoot, with the same 5 USD monthly budget and an estimated 3.50 USD
per month at 60 GB (Whitefoot overseer message 974). This is a cost
estimate, not a bill. The study above used the former limit.

The overseer reported that under 30 GB an entry could be evicted after
about 20 minutes without access. In three of 51 divided fast checks
over three hours, the last job reportedly lost the starting build and
rebuilt 2,360 to 3,053 modules, with about 50 minutes of extra work in
the long cases. The engine recorded the following successful fast
`proof` jobs. Times are seconds.

| Run | Engine reading | Whole job | proof-build-cached |
| --- | ---: | ---: | ---: |
| [52608381872](https://github.com/Ming-Research/Whitefoot/actions/runs/52608381872) | 44954 | 3180 | 2972.618 |
| [52606270074](https://github.com/Ming-Research/Whitefoot/actions/runs/52606270074) | 44903 | 3366 | no stage row |
| [52612352599](https://github.com/Ming-Research/Whitefoot/actions/runs/52612352599) | 44946 | 1065 | 839.623 |

These times confirm long joins. They do not independently identify
the evicted keys, count rebuilt modules or measure time saved by the
higher limit. The third job itself took less than 18 minutes.

## Lean differences on 2027-01-01

### Hosted measurements

The following readings were supplied for this change. Each work had a
2,400 MB compressed Lake directory. The runner replayed differences
already selected by content. It listed the anchor's files and marked the
time before unpacking. It repacked files with newer ctime and recorded
missing names. It used tar and zstd at level 3 with all cores. Restoring
includes putting the difference on the anchor. The last column includes
repacking and saving. It excludes the initial content comparison.

| Difference (MB) | Restore and apply (s) | Pack and save (s) |
| ---: | ---: | ---: |
| 5 | 1 | 1 |
| 335 | 15 | 7 |
| 922 | 26 | 14 |
| 1,127 | 28 | 15 |
| 1,719 | 49 | 21 |

All five restored directories matched the corresponding whole builds by
file content. A whole save took 28 to 37 seconds. A difference between
two main builds one merge apart was 270 MB. For 14 works, differences
from either of those builds ranged from 0 to 1,850 MB and were similar
for the two bases.

On work #2317 a real build rebuilt 4,504 of 4,512 modules. Selecting by
ctime alone kept 2,367 MB of 2,533 MB. Comparing modification times as
well as contents in the conversion kept 2,123 MB of 2,145 MB for #2401.
In a separate trial all files of 44 modules built with one thread matched
those built with four by content.

Two later conversions compared contents, kind and mode. The first two
columns of sizes are uncompressed. The last is compressed.

| Work | Different content (GB) | Only time differed (GB) | Kept (MB) |
| --- | ---: | ---: | ---: |
| #2121 | 9.0 | 2.0 | 1,872 |
| #2018 | 4.4 | 6.0 | 419 |

Three divided checks lost their chosen start before the join on January 1.
The readings count the modules built again on the last machine.

| Modules rebuilt | Total modules | Seconds |
| ---: | ---: | ---: |
| 4,395 | 4,483 | 1,937 |
| 2,798 | 4,464 | 393 |
| 4,473 | 4,473 | 9,388 |

### Space estimates

Use decimal GB and round the five-work mean of 821.6 MB to 822 MB.
Fifty whole work entries alone take 50 × 2.4 = 120 GB. The owner set the
shared limit to 120 GB. The previous record was 60 GB with a 5 USD monthly
budget. No new budget figure was supplied.

The proposal to keep each work's starting main build assumed 26 distinct
whole builds for 50 works. At the sample mean it needs
26 × 2.4 + 50 × 0.822 = 103.5 GB, about 104 GB. The shared anchor estimate
allows its predecessor, ten formal differences at the 600 MB rotation
threshold and one difference per work after cleanup. It gives
2 × 2.4 + 10 × 0.6 + 50 × 0.822 = 51.9 GB for one configuration.
With three of the fifty still whole the estimate is 56.634 GB.

These calculations use the same sample mean for both proposals. There
was no paired measurement across all 26 bases. The estimates exclude
other configurations, old entries awaiting eviction, concurrent saves,
anchor indexes, cache metadata, deletion lists, timings and other jobs.
A run's one-day artifact is separate. The threshold measures the inner compressed stream.
