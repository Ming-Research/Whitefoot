# Which kept Lean builds are worth their room? (2026-12-25, item 2053)

Exploratory; no criterion was written before the readings. The GitHub cache
limit stays 30 GB and the budget 5 USD a month, about 1,700 GB-hours of cache a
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

| Rule, no eviction | Saves | Modules rebuilt | Entries left at the end |
| --- | ---: | ---: | ---: |
| as now | 96 | 98,690 | +96 |
| delete the older fast builds of the same line | 96 | 98,690 | +26 |
| do not save passed fast builds | 44 | 101,304 | +44 |
| both | 44 | 101,304 | +17 |
| skip a passed build within 50 modules of one | 94 | 98,690 | +94 |
| keep no failed build (with deletion) | 56 | 116,018 | +22 |

"Of the same line" means a fast entry whose `proof/` tree is in the checked
commit's history and not in main's. With eviction down to 10 to 30 entries the
order of the rules does not change.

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
