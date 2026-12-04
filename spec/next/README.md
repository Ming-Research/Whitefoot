# The redesigned specification, in draft

This directory drafts the redesigned kernel specification beside the active one,
`spec/kernel-spec.md`. It has no authority: the compiler, the conformance cases
and the Lean model follow the active specification until one merge, the switch,
moves `kernel-spec.md` and `kernel-appendix.md` from here to `spec/`, writes the
ledger's overlay into the manifest, and deletes the rest of this directory and
of `tests/conformance/next/`. A change here needs no `spec/log.md` entry; the
switch's entry records every rule's change, read from the rule map and the
ledger below. The plan behind this layout, the checker's blocks and the Lean
partition are in `research/investigations/spec-redesign/SKELETON.md`.

`make static` runs `.github/check-spec-next.py` on this directory and on the
ledger. This file defines the formats that check holds.

## Files and who edits them

| Path | Holds | Edited by |
| --- | --- | --- |
| `kernel-spec.md` | the core: title `# Kernel Specification` and chapters 1 to 13 | each chapter by its S item |
| `kernel-appendix.md` | title `# Kernel Specification Appendices` and appendices A, B and C | S11 |
| `rules/01.tsv` to `rules/13.tsv`, `rules/A.tsv`, `rules/B.tsv`, `rules/C.tsv` | the rule map rows of one chapter or appendix | that chapter's S item |
| `rules/retired.tsv` | the rule map rows of retired rules | the S item each row names |
| `tests/conformance/next/ledger/t1.jsonl` to `t8.jsonl` | the verdict ledger of one T item | that T item |
| `tests/conformance/next/cases/` | sources of cases new to the redesigned language | the T items |

The headings of both files are fixed: the check requires exactly the chapter
and appendix headings, in order, that the skeleton set. A chapter or appendix
may add `###` headings of its own.

## The fixed rule form

A rule starts at a line that begins with its bracketed id and runs to the next
such line or the next heading. Its first sentence names its subject and states
its condition as a total, positive rule. Its last line is its one rejection:

```
[FAM-N] Subject, with the condition as a positive, total sentence.
...body...
Rejection: [FAM-N] at <location>, payload <fields>.
```

or, for a rule that rejects nothing, `Rejection: none.` A rule owns at most one
rejection, so the line names the rule's own id. Outside the three tables and
the grammar, a rule's text names no construct, type or host declaration; that
check waits for the construct table's rows (item S2).

## The rule map

Each `rules/*.tsv` file has the header `old	disposition	new	item	note`, tab
separated, and one row per rule:

| `disposition` | `old` | `new` | Reserves `new` |
| --- | --- | --- | --- |
| `keep` | an active rule id | the same id | yes |
| `renumber` | an active rule id | its new id | yes |
| `merge` | an active rule id | the id of the rule that receives it | no |
| `retire` | an active rule id | `-` | no |
| `new` | `-` | the new id | yes |

`item` is the S item that writes the row's rule, `S1` to `S11`. `note` names
the parts of a rule with several destinations, which takes its surviving
part's disposition.

The check holds:

- Every base rule id of the active specification is an `old` of exactly one
  row, and every `old` is an active rule id.
- `retire` rows are in `retired.tsv` and only there.
- An id is reserved by one `keep`, `renumber` or `new` row. A reserved id is no
  other row's `old`, so an id never changes its meaning.
- A `merge` row's `new` is an id some `keep`, `renumber` or `new` row reserves.
- Every rule defined in the two files is reserved, by a row of the file of the
  chapter or appendix that defines it.

Before the switch a bracketed reference resolves when its id is defined in the
two files or reserved in the map, so a chapter can cite a rule another chapter
has not yet written. At the switch the existing strict check of
`spec/kernel-spec.md` takes over.

## The verdict ledger

The ledger records the verdict, in the redesigned language, of each case whose
verdict or cited rules change, one JSON object per line:

```
{"id": ID, "target": EXPECT, "rules": [RULE...]?, "class": CLASS, "why": TEXT}
```

- `id` is a case of `tests/conformance/manifest.jsonl`, or, for class
  `new-case`, a case whose source is in `tests/conformance/next/cases/`. A case
  has at most one entry in all the ledger files.
- `target` is an EXPECT of the manifest's own grammar (`tests/conformance/runner.py`),
  the `diagnostics` form included.
- `rules`, when present, replaces the mapped list below.
- `class` is one of: `rule-id-only` (only the cited rule ids change),
  `move-keeps-facts` (a value moved no longer loses its facts),
  `relation-shape-widened` (a relation shape the old rules refused),
  `derivation-stronger` (the one derivation proves what the old steps did not),
  `property-cell` (a cell of the type property table),
  `now-redundant` (a test or certificate that is now provable, so redundant),
  `over-ceiling` (a problem over a ceiling of the one derivation),
  `new-case` (a case new to the redesigned language).
- `why` says why the target is what the redesigned rules give.

No entry restates today's verdict: the manifest holds it. Laid over the manifest
the ledger gives the complete verdict table of the redesigned language, and the
switch writes it into the manifest:

- A case's `rules` is its ledger entry's `rules` when it has one. Otherwise it
  is its manifest ids, each mapped through the rule map (`keep` gives the id as
  cited, `renumber` and `merge` give the row's `new`, `retire` drops it), with
  repeats removed and the first order kept. An entry must give `rules` where
  the mapped list is empty or lacks a rejection rule of its target.
- A case's `expect` is its entry's `target`, or else the manifest's.
- A coverage annotation's `rule` maps the same way; an annotation of a retired
  rule is dropped.

The check validates each entry's overlaid case with the runner's own
`expectation_errors`, over the ids defined in the two files or reserved in the
map, and prints how many manifest cases still have an overlay that fails it:
the cases a T item has still to enter. Before the switch that count is
information. At the switch the written-back manifest goes through the runner's
ordinary validation against the then active specification, which needs it to
be zero.
