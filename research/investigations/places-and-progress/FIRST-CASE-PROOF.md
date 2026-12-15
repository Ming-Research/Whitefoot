# How the first concurrent case can be proved

[Overview](DESIGN.md) · [Proof plan](PROOF.md) · [First case](FIRST-CASE.md) · [Schedules](SCHEDULES.md) · [Prediction](PREDICTION.md)

This record belongs to item #1175. It holds what the item's research measured
and read on main `d67043cfc` before any proof was written: how many
executions [bound_context_block_end.wf](../../../tests/programs/bound_context_block_end.wf)
has, what the kernel pays to follow them, and where the shared definitions of
[FIRST-CASE.md](FIRST-CASE.md) do not yet fit two strands. The probe files
are in [first-case-walk](first-case-walk/); each was copied to
`proof/Fixtures/` on the item's branch and run by the `proof` check, which
shows a failing `#eval`'s text.

## Measurement 1: how many executions, and what a step costs the kernel

This run was exploratory: it had no criterion written before it. Its probes
are [Counts.lean](first-case-walk/Counts.lean) and
[KernelLadder.lean](first-case-walk/KernelLadder.lean), run on commit
`aa47230d5` of the item's branch (fast workflow run 49478620127, the whole
`proof` job 85 s).

`Counts.lean` follows every interleaving of `firstCaseCode` from
`Machine.start` under the empty environment with native code. A node is a
machine reached by one schedule prefix, so two prefixes that reach the same
state are two nodes.

| Program | Nodes | Ends | Ends with a status | Depth | States | Stuck nodes | Races | Steps reading the environment |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| the first case | 2595 | 189 | 189, all status 0 with the events of `firstCaseOrder` in order | 28 | 48 | 0 | 0 | 0 |
| `2_u64 / value^` in the child's block, guard kept | 2595 | 189 | 189, all status 0 | 28 | 48 | 0 | 0 | 0 |
| the same without the guard | 2599 | 192 | 189 | 28 | 50 | 4 | 0 | 0 |

- "States" counts the distinct pairs of steps the two strands have taken.
- "Races" counts the ends whose trace `races` finds a race in.
- "Steps reading the environment" counts the strands whose next row ends in an
  overlap site, a host call or an input, or that wait for a host outcome.
- The three ends of the unguarded variant that have no status stop with the
  child stuck: "the domain of /'s row does not hold at its operands".
- The nodes above depth 8, 12, 16, 20, 24 and 28 number 11, 38, 246, 894,
  1650 and 2406.

`KernelLadder.lean` has the kernel evaluate executions by `decide +kernel`
and reads the clock between theorems.

| What the kernel evaluated | Time |
| --- | --- |
| 10 steps as `pick` takes them | 0.40 s |
| the whole picked execution | 0.60 s |
| the picked execution again, then `races` of its trace | 4.5 s |
| every interleaving to depth 8 (11 nodes) | 0.39 s |
| to depth 12 (38 nodes) | 0.53 s |
| to depth 16 (246 nodes) | 1.21 s |

From depth 12 to depth 16 the kernel paid 3.3 ms for each further node.
`races` of one trace costs about 3.9 s, so evaluating it at all 189 ends
would take over 12 minutes.

The same run checked two more things.

- **The stores of two strands' arrivals.** At the child's arrival at its
  block, the store `arrivalsOf` gives differs from the child's entry store at
  the root context's binding `value@[1, 0, 2, 0]`. The root context's 15
  arrivals hold 0, 0, 0, 0, 0, 1, 2, 2, 2, 2, 0, 0, 0, 0, 0 bindings of the
  child's activation.
- **A second program.** [share-pos-guard-progress-through-relay.wf](../../../tests/conformance/cases/share-pos-guard-progress-through-relay.wf)
  runs from its source on the machine with `firstCaseParams` and its own
  releases, and ends with status 7 after 27 steps of the root context and 17
  of the started one, as its manifest entry says.

## Measurement 2: the whole walk with a proof's checks

**Question.** Can the kernel follow every interleaving of the first case with
the checks that its safety and progress need, at a cost `proof.yml` can
carry on every run?

**Comparison.** [KernelWalk.lean](first-case-walk/KernelWalk.lean) has three
theorems, each by `decide +kernel`, and reads the clock between them:

1. the plain walk of all 2595 nodes;
2. the walk that checks at every node that no strand is stuck and no step
   reads the environment, and at every end that the status is 0 and the
   events are in order;
3. the walk that checks at every end that the trace has no race, by a check
   that computes happens-before only from an event that a later event
   conflicts with.

Native guards check first that all three hold, and that the cheaper race
check and `races` agree at every end.

**Criterion, written before the run.** The method is rejected if the three
walks together take more than 120 s of the kernel's time on the CI machine,
or if any of them does not reduce. The proof would then need the 48 states
closed under steps with the trace erased, which needs a lemma that a step
does not read the trace and a way to tell two machines apart without
comparing the functions they hold. Under 120 s the method is taken, and the
walks are split over modules that build at once.

**Result.** Not run yet.
