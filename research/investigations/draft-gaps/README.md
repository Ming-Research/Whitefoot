# Gaps the draft specification left open (#1800)

Question: for each gap #1800 lists, what do the active checker and the draft's
rules answer today on a minimal program, and what should the draft say?

`probes/NN-<what>.wf` is a program for item NN of #1800. Where the item already
says what it should get, the name ends in `-pos` (accepted) or `-neg`
(refused); for item 12 the question is the loop's parallel permission, and every
program is accepted.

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

## Results

| Item | Probe | Active | Draft |
| --- | --- | --- | --- |
| 1 page count | `first-page-pos`, `second-page-beyond-chosen-facts` | OP-4, unproved | OP-4, unproved |
| | `empty-count-pos`, `count-at-most-length-pos` | FN-8, unproved | REL-6, unproved |
| | `full-page-second-neg` | OP-4 | OP-4 |
| 2 ring head | `head-at-most-cap-pos` | accepted | REL-6, unproved |
| | `head-below-cap-neg` | FN-8 | REL-6 |
| 6 separation certificate | `refuted-neg`, `unproved-neg` | RANGE-5, one repair for both | the same text; the new checker's own report tells "meet" from "are not proved disjoint" |
| 8 frozen equality | `equality-neg` | OP-1 | OP-1 |
| | `contract-equality-neg` | OP-1 | REL-5 |
| | `inner-equality-pos` | accepted | accepted |
| 9 one key | `same-neg`, `constant-spelled-neg`, `defined-spelled-neg` | RANGE-1 | REL-5 |
| | `other-pos` | accepted | accepted |
| 10 split_off | `prefix-element`, `formed-again-pos` | accepted | accepted |
| | `past-element-neg`; `take-back-prefix-element-neg` | REF-2 | REF-2 |
| 13 OP-5 repair | `kept-branch-gives-below-an-if`, `kept-block-releases-later` | OP-5 | OP-5 |
| | `kept-branch-rewritten-pos`, `kept-block-rewritten-pos` | accepted | accepted |

Item 1: the facts chosen for the page count are that it is zero where the length
is zero, above zero where the length is, and at most the length. They prove
`first-page-pos`, not the second page of a storage longer than one page.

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
