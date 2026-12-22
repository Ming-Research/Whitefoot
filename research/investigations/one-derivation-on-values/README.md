# The one derivation on values, beside the active checker

Item #470 (work W470) implements the draft's one derivation as block C3 of
the new checker (`compiler/src/semantic/kernel/derive`): [DER-1]'s four steps,
[DER-2]'s two ceilings, [DER-3]'s basis, [OP-18]'s interval and [STATE-4]'s
join bounds, over the state of block C2 (#469). The active checker stays the
acceptance path; the new derivation runs only in the compiler's tests. This
record states the questions its tests answer and the criteria each answer is
judged by. [RESULTS.md](RESULTS.md) gives the numbers.

## When the criteria were written

The criteria below are quoted from W470's plan as the engine kept it: the
acceptance conditions of version 4, written on 2026-12-07 before any of the
derivation's runs, and the owner's question `comparison-scope` (version 2,
taken by its recommendation). This file was written after the first runs, and
changes none of them; where a criterion was narrowed after a measurement
rejected it, RESULTS.md says so, with the measurement, the reason and how the
work went on.

## Questions

1. Does the derivation, as the draft states it and implemented on values,
   judge every function of the conformance corpus with no internal failure,
   and give the same outcome when judged again on a state formed again?
2. Does it prove any obligation the active checker refutes, among those it can
   pose before the fact sources of #471: local invariants, and postconditions
   at the returns?
3. Do the probe programs of the derivation study
   ([derivation-ceiling](../derivation-ceiling/RESULTS.md), its section on the
   probes) get the verdicts that study records for the owner's chosen rule?
4. How does the derivation's work grow on chains of joins when the facts
   arrive in program order and each join's bounds are computed once?
5. Which entries of the T2 record's C3 row
   ([T2-TARGETS.md](../spec-redesign/T2-TARGETS.md), section 9) does the
   derivation decide on its own, and how?

## Criteria, as written before the runs

From acceptance version 4 of W470's plan:

- Question 1 (condition 9): "The corpus test computes join bounds, block
  contradiction and the interval of each operation-table row's operands at its
  instruction for every function of every conformance case, with no internal
  failure and the same outcome on a second judgment."
- Question 2 (condition 10, and `comparison-scope` option 1): "No local
  invariant or selected-return postcondition the old checker refutes is proved
  by the new derivation at a point whose state the derivation finds not
  contradictory, and call requirements are counted as not posed."
- Question 3 (condition 7): "Each #450 probe listed in plan_agent ... gets the
  chosen-rule verdict RESULTS.md records for it, `q-swaps-inv`'s own
  invariants each proved too."
- Question 4 (condition 8): "On q-chainsym, q-flagchain and q-guarded at
  k = 64, 128, 256 with facts added in program order, the probes, the
  theory-step calls of the derivation and of the joins, and the literals
  handed to the theory step at 2k are at most 5 times those at k."

Question 5 had no criterion before the runs: T2's record merged while the work
was running, and its C3 row lists what is owed. The derivation's part of each
entry is a problem with one answer the draft's text fixes, and the test states
that answer.

## The instrument

- The corpus: `driver::tests::kernel_corpus`. Every function the state of C2
  forms is judged twice ([`derive/recording.rs`](../../../compiler/src/semantic/kernel/derive/recording.rs)).
  A local invariant is posed at its point with the relation the new formation
  (C5) formed. A postcondition is posed at every return where it needs no
  fact source: an unrouted clause of a function with one result, its result
  read as the returned value with no step below it. Every other clause, and
  every call requirement, is counted as not posed.
- The tripwire: a case the active checker refuses at a local invariant it
  names as refuted ([INV-1] or [PRF-1]) must have no function whose invariant
  of that name the new derivation proves; a case it refuses at a refuted
  postcondition ([FN-9]) must have no function it names whose posed clause
  the new derivation proves at every return it is posed at.
- The probes and chains: `semantic::tests::kernel_derive::probes`. Each probe
  program of the study is copied into the test, its goal written as a local
  invariant before the call. The facts the state of C2 does not hold yet came,
  for the measurements here, from a test-only stand-in: entry requirements,
  comparison-valued branch conditions, exact `+` and `-` results once their
  domain is proved, and written local invariants once proved. Since #796 the
  probes walk the fact sources of #471 judged by the one derivation, with a
  test-only local-invariant implementation
  (`semantic/tests/kernel_derive/invariants.rs`) until #474's replaces it.
- The counts: probes (each join choice and each other choice the saturation
  tries), theory-step calls, and the literals handed to the theory step
  (the sum over calls of each call's literals), the joins' bound computations
  included and also counted apart.
- Atoms, as [DER-2] counts them here: each distinct value the problem names
  (a value, a variant tag, a join's selector), plus one for each distinct
  member of an exclusion's set, after step 2's definitions; an integer literal
  is its integer [REL-2] and no atom. The draft's text does not yet say which
  reading of "atom" it means (T2-TARGETS.md, section 4).
