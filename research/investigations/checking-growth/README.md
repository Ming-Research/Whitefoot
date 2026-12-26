# Checks that grew too fast (#1853)

Eleven places were reported on 2026-12-23 and 2026-12-24 where the check of a
small program, or of one downstream function, took far longer than its size
explains; a twelfth was found while these were measured. The question for each:
does its work still multiply with each branch, join, level or loop, which part
of the checker multiplies, and is that work needed?

A place counts as fixed when its counted work, not its seconds, grows with the
program and not with its paths, and when the new checker's answers and
permission verdicts on Firn, Halo and Snowghost are the same before and after.

Counts and seconds are of release test builds on hosted runners of different
processors, so seconds give an order of magnitude and no comparison between
runs. "Before" is main at `d044fed1f`; the runs are A 51742704012
(`91a8572d3`), B 51743504120 (`4e0d66df1`), C 51744916265 (`790408dfa`),
D 51746554771 (`21bd36185`) and, after the changes, E 51754556699
(`1785e49f5`) and F 51756892913
(`250c9cb26`, with main at `8d1aee757`). E and F also run the program before
the changes on the same runner, as "base", and compare the answers and the
permission verdicts of every function of Firn, Halo and Snowghost: none
differs. The probe that made them is not on main. Its
programs are small; those a test keeps are generated there.

## Outcome

| Place | Program | Before | After | Outcome |
| --- | --- | --- | --- | --- |
| 1 | an element taken after k branches that append 0 to k - 1 elements (O6289) | 1799 theory calls at 8 branches, 5685 at 12 (B, C) | 703 and 1545 (E) | no longer multiplies on main; kept by a count test |
| 2 | a value of nested structs joined with a parameter (O6290), and one chosen by a chain of `if` (O6314) | 0.8, 7.7, 57 s at 6 to 8 declarations; 0.12, 2.0, 65 s at 3 to 5 (B) | unchanged | left: the active checker, deleted at the switch |
| 3 | a fact about a value below n joined references, and a subscript with no proof (O6297) | 6 more theory calls for each level (B, C) | the same (E) | no longer multiplies on main; kept by a count test |
| 4 | a value read through n joined references (O6294) | 76 theory calls at 10 levels (D) | the same (E) | no longer multiplies on main; kept by a count test |
| 5 | the draft's cases `rel6-*-instances-of-two-rounds-*-the-ceiling` (O6296) | 0.69 and 0.63 s (B) | unchanged | left: only a test build asks the slow question |
| 6 | n bindings that each name the one before twice (O6513) | 53,178 expansions at 10 levels, 13,631,386 at 18 (B) | 55 at 10, 105 at 20 | fixed |
| 7 | Firn's `eval` (O6527) | 582 theory calls, 18,803 literals (D) | the same (E) | left: the work of eight new obligations |
| 8 | the sources of Firn's and Halo's `next` (O6528) | 9.6 s (E, its base) | 0.52 s (E) | fixed |
| 9 | n nested loops, each filling an array of its own (O6666) | 0.19, 6.1 s at 8 and 9 loops (B), 86 s at 10 (C) | unchanged | left: the active checker, deleted at the switch |
| 10 | the permission of the same `next` (O6667) | 18.2 s (E, its base) | 0.88 s (E) | fixed, with place 8 |
| 11 | two writes under a fact about a value below n joined references that differ in a subscript (O6737) | 0.13, 0.49, 2.0 s at 8 to 10 levels (D) | 0.15 s (E) | fixed |
| 12 | a fact that holds where n nested loops are left, each from every loop inside it | the largest list 438 facts at 6 loops, 39,030 at 12 (D) | 115 and 445 (E) | fixed |

## Places 8 and 10: lists of facts copied and compared whole

One of the three functions named `next` takes all of the time, and its counts
are the same in Firn and in Halo. It has 177 blocks and 50 joins. The facts
where its blocks begin add up to 134,676, the longest list 1,952. Of the
sources' samples 93% are in forming those lists (C): every join compared each
fact of each arm with every fact of the others, and the permission copied all
lists for each statement it judges alone, which took about half its samples.

The facts at a point are now a chain: the chain it continues, and those added
since. The arms of a join continue the chain of their fork, so the join shares
what they have in common and goes through what each added. The facts added in
blocks and on edges and the bounds joins record are shared one by one, so a
copy of a state copies no fact.

Hashing in place of comparing, on whole lists, was tried first (D): sources
10.3 to 2.4 s, permission 19.6 to 6.7 s, with equal answers. The chain takes
0.52 and 0.88 s.

| All functions, seconds in E | Sources, base | Sources | Permission, base | Permission |
| --- | --- | --- | --- | --- |
| Firn, 2364 | 17.8 | 7.4 | 36.7 | 13.2 |
| Halo, 1081 | 15.5 | 5.2 | 31.5 | 8.3 |
| Snowghost, 3843 | 7.5 | 6.9 | 34.4 | 22.6 |

## Place 12: one fact on many paths

```
loop @e2 {
  loop @e1 {
    if m >= 5_u64 { return unit; }
    if n == 1_u64 { break @e1; }
    if n == 2_u64 { break @e2; }
    break @e1;
  }
  if n == 3_u64 { break @e2; }
  break @e2;
}
invariant small: m <= 4_u64;
```

(Shortened to one line a branch.) `m <= 4` holds on every way out. A join kept
one copy of a fact for each condition it came under, and each level doubles the
ways, so at 12 loops one list had 39,030 entries of 313 facts and the sources
took 27 s (D). Hashing alone still doubles: 2.8 s at 12.

A fact now has one entry at a join. Its condition lists the arms that hold it,
each with the condition it was under there, by number; equal conditions have
one number, so what paths share is held and asked once.

| Loops | 2 | 4 | 6 | 8 | 10 | 12 | 16 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Largest list before (D) | 16 | 94 | 438 | 1,966 | 8,782 | 39,030 | |
| Largest list (E) | 15 | 53 | 115 | 201 | 311 | 445 | 785 |
| All lists (E) | 60 | 477 | 1,934 | 5,495 | 12,608 | 25,105 | 75,499 |
| Sources, ms (E) | 0.7 | 3.3 | 11 | 34 | 86 | 200 | 791 |

## Place 11: which reads may be another

The search begins by asking which reads may be at the place of another. It
listed every such pair, 72% of the samples (C), and used only the reads they
name. It now groups the reads by the variable parts of their subscripts, as two
reads of one group differ by constants alone, and stops at the first partner of
each read. The reads found are the same. It compares 191, 383, 767, 1,535 and
3,071 pairs at 6 to 10 levels (E), for reads that double at each level. That
doubling stays: the reads count against DER-2's 4,096 atoms, and past it (12
levels) none is compared. Reads that are all held apart still take a comparison
of each pair.

The report proposed to leave facts that share no operand with the goal out of
the problem. That needs a proof that no verdict changes; this does not.

## Place 6: bindings that name bindings

```
binding B1 : Work<u8> { run = mix::<B0, B0>; }
binding B2 : Work<u8> { run = mix::<B1, B1>; }
```

Each mention expanded the binding below again, four times the work for two more
levels, under both rule sets. A binding's arguments depend on its declaration
alone, so each is now expanded once. That moved the doubling to the instance's
name, which wrote each function argument out in full: 20 levels took 3.6 s and
40 did not end (C). A function argument with arguments of its own is now written
as a digest of them. 40 levels take 205 expansions (D).

The names of types that messages and the lock ledger show had the same
doubling. They write a function argument's own arguments out up to 1,000 bytes
and describe longer ones in words, with a digest that tells two apart.

Only instances over such an argument have another symbol than before, and types
over one may take another place in the one order in which atomic statements lock
(`atomic_type_order`).

## Places left as they are

- **2 and 9** are in code that the switch to the new checker deletes
  ([the checker's blocks](../spec-redesign/SKELETON.md#the-checkers-blocks-and-their-interfaces)).
  `entailment::flow::run_analyzer` holds 98.3% of the samples of the first
  program of place 2 and 97.1% of the second, and
  `range_judgment::judge_program` 98% of place 9's (B). The new checker's
  sources take 0.3 to 3.9 ms on them and 3 to 5 ms on place 9. Under the draft's
  rules they are as slow today, because the active checker still runs first (C).
  #480 measures them again once it is gone.
- **5**: the check takes under a second. What ran for 25 minutes is the
  question, asked by test builds alone, whether the whole state is
  contradictory at each proved goal (`Vacuity::Asked`): with it the first case
  did not end in the probe's 100 s (B).
- **7**: the work rose at `afd2dcac3` (PR1241), from 301 theory calls and 26
  answers to 4,481 and 34 (A). That change poses eight more obligations there,
  three requirements of calls and two header invariants of them unproved, so
  the search has to run to its end. Later changes brought it to 582.

## What the counts do not say

The programs are generated and small. A program whose paths multiply in another
way than these is not covered by them.
