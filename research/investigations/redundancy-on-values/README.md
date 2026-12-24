# Redundancy judged on values, beside the active checker

Item #475 (work W475) judges the draft's three redundancy rules by the new
checker's basis [DER-3]: a branch condition its basis decides [OP-5], a
certificate whose target its basis decides in its entering state [PRF-1],
and the effect-row entries another entry covers or no access exhibits
[EFF-1, EFF-2], which the structural checker already judges. It also gives
the request that deletes redundant source [DIAG-3] as library code that only
the compiler's tests reach until the switch. The active checker stays the
acceptance path; the new judgments run only in the compiler's tests, on the
facts of a test stand-in. [RESULTS.md](RESULTS.md) gives the numbers.

Item #1956 replaced the stand-in by the fact sources and deleted it: under the
draft's rules the new checker now judges every condition itself.
[FORMAL-SOURCES.md](FORMAL-SOURCES.md) records that comparison. The question
and the criterion below are the first comparison's.

## When the question and the criterion were written

They are quoted from W475's plan as the engine kept it (`plan_agent` version
5 and `acceptance` version 5, written on 2026-12-07), before any run of the
comparison below, and this file changes neither.

## Question

Over the conformance corpus, does the new checker's redundancy judgment, on
the stand-in's facts, reach the verdicts that the works of the redesign
handed to the redundancy block (C8 of the redesign's skeleton)?

- T5's ready line `op5-pos-redundant-explicit-use-needed`;
- the 15 `now-redundant` ready lines of
  `research/investigations/spec-redesign/T3-READY-LINES.jsonl` and the one of
  `tests/conformance/next/ledger/t3.jsonl`;
- the five originals of T1's `*-certificate-deleted` ready lines;
- the 42 and 3 cases of section 3 of
  `research/investigations/spec-redesign/T2-TARGETS.md`;
- the `op5` lines of `tests/conformance/next/ledger/t5.jsonl`.

## The comparison

The corpus test
`driver::tests::redundancy_corpus::the_redundancy_judgments_repeat_over_the_corpus`
judges every function of every conformance case twice, the second time on a
state formed again, and with `WHITEFOOT_REDUNDANCY_RECORD=<scratch TSV>`
writes one row per case: the active checker's rule, and the new checker's
redundant, admitted, not-posed and stopped judgments. A target is met where
the new checker's judgment of its case gives the target's verdict for
redundancy: a redundant rejection under the target's rule for a target that
rejects as redundant, none for one that accepts.

## Rejection criterion

A posed judgment that disagrees with a target for a reason other than a
missing fact source rejects the module as written: the module is wrong, or
the target is, and a target that looks wrong goes to the owner. A
disagreement where the stand-in gives no fact the target needs (a `*` row's
result, a loop header's invariant, a call's facts) is a gap of the stand-in,
listed with the fact it lacks, and rerun by #471 once its fact sources
replace the stand-in.

Where the rules give another verdict that only the new checker reaches, the
case becomes a ready line of class `now-redundant`, with a source the new
checker accepts once the redundant form is deleted. No ledger line changed then, since the
ledger holds only targets the draft's front end reaches; #1956 moved the lines
into the ledger.
