# Gaps the draft specification left open (#1800)

Question: for each gap #1800 lists, what do the active checker and the draft's
rules answer today on a minimal program, and what should the draft say?

`probes/NN-<what>.wf` is a program for item NN of #1800. Where the item already
says what it should get, the name ends in `-pos` (accepted) or `-neg`
(refused); for item 12 the question is the loop's parallel permission, and every
program is accepted. Probes that became cases of the draft's ledger are named
below by their case, whose file is `tests/conformance/next/cases/<id>.wf`.

## How it was measured

On 2026-12-22 a temporary test printed, for each probe, the verdict of the
command line's active rules, the verdict under the draft's rules
(`RuleSet::Draft`) and, for items 06 and 12, both checkers' parallel
permissions. Runs:
[51279495021](https://github.com/Ming-Research/Whitefoot/actions/runs/51279495021)
(compiler of a83dc26ab, all items and the three downstream programs at the
commits `.github/measure-programs.pin` names) and
[51281849431](https://github.com/Ming-Research/Whitefoot/actions/runs/51281849431)
(items 09, 12 and 13 again, after probes that failed for an unrelated reason
were corrected). The verdicts below are those of the probes as committed.

## Results before the draft changed

| Item | Probe or case | Active | Draft |
| --- | --- | --- | --- |
| 1 page count | case `type12-pos-first-page-after-one-append`; probe `second-page-beyond-chosen-facts` | OP-4, unproved | OP-4, unproved |
| | cases `type12-pos-empty-paged-has-no-page`, `type12-pos-page-count-at-most-length` | FN-8, unproved | REL-6, unproved |
| | case `type12-neg-second-page-after-a-full-page` | OP-4 | OP-4 |
| 2 ring head | case `type12-pos-ring-head-at-most-capacity` | accepted | REL-6, unproved |
| | case `type12-neg-ring-head-below-capacity` | FN-8 | REL-6 |
| 6 separation certificate | probes `refuted-neg`, `unproved-neg` | RANGE-5, one repair for both | the same text; the new checker's own report tells "meet" from "are not proved disjoint" |
| 8 frozen equality | case `op16-neg-frozen-referents` | OP-1 | OP-1 |
| | case `rel5-neg-frozen-equality-in-a-requirement` | OP-1 | REL-5 |
| | case `op16-pos-frozen-inner-values` | accepted | accepted |
| 9 one key | cases `rel5-neg-two-variants-at-a-key-spelled-by-a-constant`, `-by-a-definition`, `range1-neg-vacuous-two-variants` | RANGE-1 | REL-5 |
| | case `rel5-pos-two-variants-at-two-keys` | accepted | accepted |
| 10 split_off | cases `ref2-pos-split-keeps-an-element-before-the-split`, `ref2-pos-element-reference-formed-after-a-split` | accepted | accepted |
| | cases `ref2-neg-split-ends-a-moved-element`, `ref2-neg-take-back-ends-a-prefix-element` | REF-2 | REF-2 |
| 13 OP-5 repair | probes `kept-branch-gives-below-an-if`, `kept-block-releases-later` | OP-5 | OP-5 |
| | probes `kept-branch-rewritten-pos`, `kept-block-rewritten-pos` | accepted | accepted |

Item 1: the facts chosen for the page count are that it is zero where the length
is zero, above zero where the length is, and at most the length. They prove
`type12-pos-first-page-after-one-append`, not the second page of a storage
longer than one page.

Item 8 is no gap: `Frozen` is declared `opaque nocopy` in appendix A, and OP-16
admits no declaration that removes a capability.

Item 9: a subscript takes an atom, so `xs^[0_u64 + j]` cannot be written. Two
spellings of one key are a named constant beside its literal and a `define`
beside its value, and both checkers take each pair as one key.

Item 12, permission of the loop (every program is accepted):

| Probe | Active | Draft |
| --- | --- | --- |
| `helper-reads-length` | no | no |
| `helper-requires-bound`, the same helper with the bound in `requires` | no | yes, by `+wrap` |
| `row-wider-than-body` | no | no |
| `row-as-narrow-as-body` | no | yes, by `+wrap` and `*wrap` |
| `append` | no | no |
| `filled-by-index` | yes | yes |

The active checker refuses `helper-reads-length` for a reason other than the
length read, since it refuses `helper-requires-bound` too; which reason was not
looked for. It does grant a length-reading helper in the conformance case
`par2-pos-indexed-helper-call`, over a `Box<Array<u8>>` updated by `ior`, which
the draft refuses. That case, not the probe, shows what the draft loses.

Loop permissions over the downstream programs, counted per instance:

| Program | both yes | active only | draft only | neither |
| --- | --- | --- | --- | --- |
| Snowghost | 217 | 6 | 26 | 1241 |
| Halo | 18 | 1 | 10 | 237 |
| Firn | 40 | 3 | 20 | 450 |

- Three of Snowghost's six "active only" loops, both loops of `build_filters`
  and the one of `collect_stage`, write through a helper that tests its index
  against the length of the array it accumulates into. That is the form of
  `helper-reads-length`; that the length read alone refuses them is inferred.
- The other seven are refused because places are not proved disjoint, which is
  no matter of the accumulation rule.
- No "active only" loop is refused for a row wider than its helper's body.
- A loop whose first conflict is one append against the same append of another
  iteration: Snowghost 22 loops (43 instances), Firn 2, Halo 0. Most fill or
  copy a buffer. Only the first conflict is printed, so a loop may have others.
  Loops that test `len < cap` before the append are refused at that test and
  are not counted.

## Results with the draft's rules as changed

- Item 1: the three accept cases pass under the draft's rules and the second
  page after one full page is still rejected at OP-4. Item 2: `head <= cap`
  is derived and `head < cap` is not. Before the change, run
  [51306369924](https://github.com/Ming-Research/Whitefoot/actions/runs/51306369924),
  the accept cases of both failed; with it, run
  [51306375704](https://github.com/Ming-Research/Whitefoot/actions/runs/51306375704),
  every case above passes.
- Item 6: the rejection names the pair and its disposition.
- Item 12: a helper that reads the array's length accumulates for its caller, so
  `helper-reads-length` and the four loops of `par2-pos-indexed-helper-call` are
  granted. The other permissions of the table stay as they were.
- Item 13: `kept-branch-gives-below-an-if` and `kept-block-releases-later` have
  the disposition decided, and the deletion request lists them
  (`research/investigations/redundancy-on-values/RESULTS.md`).

Snowghost's loop permissions, listed again at the same pinned commit on
2026-12-23, run
[51312682534](https://github.com/Ming-Research/Whitefoot/actions/runs/51312682534)
(the compiler of 3d99aeaf5):

| Program | both yes | active only | draft only | neither |
| --- | --- | --- | --- | --- |
| Snowghost | 221 | 2 | 28 | 1239 |

The three loops of `build_filters` and `collect_stage` are granted by both. The
two "active only" loops left, in `match_all` and `store_transparency`, are
refused because their places are not proved disjoint. The sixth loop,
`for (i in 0_u64..count)` of `match_elements` in `shapes.wf`, is now granted by
both through item 12 as well: `match_indexed(bits: &bits^[start..end], ...)`
accumulates by `ior` and `set all = band(all, fits)` by `band`. The ranges
`bits^[start..end]` of two iterations are still not proved disjoint, which was
the reason printed before. The listing of the work's own changes without main's
later ones, run
[51382695898](https://github.com/Ming-Research/Whitefoot/actions/runs/51382695898)
(the compiler of 70d8abeff), grants it; those of main at ca1877160 and
19b7abfbe, runs
[51377046764](https://github.com/Ming-Research/Whitefoot/actions/runs/51377046764)
and
[51382694895](https://github.com/Ming-Research/Whitefoot/actions/runs/51382694895),
do not.
