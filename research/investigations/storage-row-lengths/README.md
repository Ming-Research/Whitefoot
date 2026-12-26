# How the new checker names the lengths the storage rows leave

Work on #1886 made the new checker carry the elements `append` and
`split_off` move, and give each window the length its Result cells do. Two
representations of that length were tried, because an element moved to and fro
is a case per move and the state must not form more of them than the moves.

- **A new value and an equality.** The call renews the length, and a fact
  published at the call says the new value equals the row's sum.
- **The sum itself.** The length is the state's value of the row's sum over
  the lengths before the call and the scalar arguments. A sum lies in the
  type of a length only where the call ran, so the derivation equates a place
  of that type with it only where the sum is known to be within the range.

Both give the four append, split and clear cases of the verdict ledger, and
their rejected controls, the draft's verdict.

## Measurement

One function over two windows `a` and `b` of capacity 100 repeats a round of
calls, and the state is asked for the element of `a` at a parameter `k` after
the last one. The count is of the values the state forms for that one read,
which is the same on every host; `over` marks a read that names more than the
4,096 values [DER-2] allows and so has no value. No criterion was written
before the runs, so they are exploratory. The prototypes ran in the GitHub
Actions runs 51398387719 (the equality) and 51409033812 (the sum), on
2026-12-23.

| Rounds | split at `p`, then append: equality | split at `p`, then append: sum | two splits at indexes of their own: sum |
| ---: | ---: | ---: | ---: |
| 1 | 23 | 23 | 24 |
| 2 | 62 | 47 | 75 |
| 4 | 264 | 89 | 468 |
| 6 | 1,024 | 131 | 3,021 |
| 8 | 4,016 | 173 | 20,379 |
| 10 | 15,936 | 215 | 53,247, over |
| 12 | 63,568, over | 257 | 53,285, over |
| 18 | 4,063,423, over | 383 | 53,399, over |
| 24 | not run | 509 | 53,513, over |
| 36 | not run | 761 | 53,741, over |

`append` alone took 196 values at 18 rounds with the equality and 182 with
the sum.

## What it shows

- A split and an append at one index leave the window the length it had. As a
  sum the two lengths are one value, so the element read is one slot at every
  round, and the work grows with the rounds. As new values they differ, each
  round has two more slots to ask for, and the work grows about fourfold per
  two rounds.
- Splits at indexes that differ name slots that really differ. The read then
  stops at the ceiling, and past it a round adds 19 values.

The equality prototype did not stop early at the ceiling, so its last rows
would be lower in a finished version; its reads would still be over the
ceiling from 12 rounds on, where the sum's name 24 values.
