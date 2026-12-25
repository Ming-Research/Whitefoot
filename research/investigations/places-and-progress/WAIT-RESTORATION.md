# Wait restoration prototype evidence

Study #1217 proposes tracking which strand owes restoration of a declared
condition for an `atomic … when`. This record holds compiler evidence for
the prototype. The first probe asks whether the new checker's derivation
can rule out skipping the first iteration of the existing concurrent case.

## First entry to the counted loop

The [probe](../../../compiler/src/semantic/tests/kernel_derive.rs) checks
[the existing program](../../../tests/programs/bound_context_block_end.wf)
and obtains the loop's captured lower and upper values from the analysis
phase. At the entry jump it asks whether the lower value is at least the
upper value. The derivation refutes that comparison for `0_u64..1_u64` and
proves it for the control with `0_u64..0_u64`. Both sources pass the active
checker. The exhaustion edge at a later test still matters because the
loop can finish after the body runs.

The probe passed on `af8e12c9636601a5ef10c38c02bdb251931fee95` in
[fast CI run 49771472654](https://github.com/Ming-Research/Whitefoot/actions/runs/49771472654).
The obligation walk applies the endpoint proof only to first entry. It
still visits the exhaustion edge after an iteration. The first program
restores the condition before joining. Using the bound result before the
write moves the join to that use. With the empty range, the activation
exits with the construction obligation still outstanding.

## Existing controls

[Gate run 49749353827](https://github.com/Ming-Research/Whitefoot/actions/runs/49749353827)
on `92f4c7f6d5b1a3f3639ae9a7e1a2f527980cbab8` passed the
[runtime test](../../../compiler/tests/programs/contexts.rs) that runs
`deadlock_loop_join.wf` on one and four drivers and checks both reported
wait sites. The producer waits on its ninth insertion into the eight-slot
queue. The starter waits at the loop body's implicit join before it can
start the consumer. The same run passed the new checker's test that lists
type-invariant obligations at atomic exits as unsupported. The prototype
needs the held object's state before release to pose its own exit queries.

## Downstream input

The [repository pin](../../../.github/measure-programs.pin) selects Firn
revision `97b419016c6759161e8b990f5812fba67166b579`. Its
[module graph](https://github.com/Ming-Research/Firn-wf/blob/97b419016c6759161e8b990f5812fba67166b579/firn/modules.wfg)
declares the `firn` server entry and imports its Halo dependency.

## Corpus trial

[CI run 49790883386](https://github.com/Ming-Research/Whitefoot/actions/runs/49790883386)
ran the census on compiler revision
`bd836be8c32f044155c9030f220134420942415d`. After correcting the atomic
exit recorded for a trailing `give`, [CI run 49797187852](https://github.com/Ming-Research/Whitefoot/actions/runs/49797187852)
produced byte-identical TSVs on `d319d6a5aba62d23b927180329c17f8a634c214e`.
[CI run 49805300088](https://github.com/Ming-Research/Whitefoot/actions/runs/49805300088)
re-ran the census after review on `29a492172e32b59e35f45ceb146349d1a8747dc8`.
The baseline totals were the same. [CI run 49818218687](https://github.com/Ming-Research/Whitefoot/actions/runs/49818218687)
replayed the census with guard coverage checks on
`6180f038f43160f891160649173b2b0f982a5159`. This revision includes the
resolved cancellation identity and shared recorder failures. All common
inputs kept their baseline verdicts. The merged `WAIT-3` change added 35
conformance inputs, of which 16 passed the trial and 19 stopped at the
draft front end. [CI run 49822795663](https://github.com/Ming-Research/Whitefoot/actions/runs/49822795663)
replayed all three corpora with each guard inventory paired to its own
prototype analysis. Its TSVs are byte-identical to run 49818218687. The
paired replay used `3d7d78ee4fc6531db5b23a929f4ed098d1fdadd5`.

The Firn unit is the pinned server entry and its dependency closure.
The program units are standalone files with a `main` and the entries of
the program module graphs. The conformance units are the 3,276 runnable
manifest cases. Its 13 coverage notes own no source case. The census
checks original source with test condition declarations.

| Corpus | Inputs | Accepted | Rejected | Undetermined | Recorded guards |
| --- | ---: | ---: | ---: | ---: | ---: |
| Firn | 1 | 0 | 0 | 1 | 16 |
| Whole programs | 148 | 116 | 11 | 21 | 28 |
| Conformance | 3,276 | 1,494 | 13 | 1,769 | 29 |

The ordinary active and draft checks accepted 1 and 0 Firn entries, 143
and 127 whole programs, and 1,595 and 1,510 conformance cases. Of the
undetermined inputs, the draft check stopped on the Firn entry, all 21
whole programs and 1,766 conformance cases. The remaining three conformance
cases use cancellation state. The supplied declaration creates an unfired
state behind a `CancelSource`. The prototype cannot link that creation or
the `cancel_fire` transition to the state exposed by `cancel_state`, so it
records undetermined results at the affected calls. The [site table](WAIT-RESTORATION-SITES.tsv)
includes those locations.

The experiment takes a test condition from each single-state predicate it
can read in the analysis form. Each guard selects the condition declared
for it. A helper call or one-word cell read is a rule rejection. A form
outside the predicate representation, such as Boolean negation of a
held-state read, is undetermined. The declaration applies to every
instance of its resolved state type, including the bare types. The
condition table gives the guard site and predicate, with zero-based field
and waiter ordinals. Baseline trial signatures have empty restoration
clauses. Their guard and join capability is the transitive closure of
the recorded direct events and ordinary calls.

The [Firn TSV](https://github.com/Ming-Research/Whitefoot/actions/runs/49822795663/artifacts/17013090964),
[program TSV](https://github.com/Ming-Research/Whitefoot/actions/runs/49822795663/artifacts/17013605028)
and [conformance TSV](https://github.com/Ming-Research/Whitefoot/actions/runs/49822795663/artifacts/17013211244)
record each input, both front-end results, the declarations and each
finding. The TSV's detail column uses `\t` and `\n` escapes for its
internal fields and newlines. The committed site table retains the
locations, predicates and origins from those artifacts, collapsing repeated
observations that share the same source coordinates and payload. A row
marked `Undetermined` can carry a rejection observation from the active
analysis path. Its verdict uses the draft front-end outcome.

## Guard coverage

The ordinary analysis supplies the inventory of `Await` instructions.
For every analysis of a body, the recorder keeps its own guard inventory
with its prototype form or build failure. The census matches each recorded
guard to the prototype's result by source node within that analysis. If
the prototype form could not be built or judged, the row gives the reason
at the original guard site. The site table collapses identical rows only
after all analyses have been checked. The focused control uses two
analyses of the same callable, verifies the reason when the second form
fails to build, and then removes its `Await` to show that coverage fails
even though the first analysis has a judgment for that guard.

| Trial | Corpus | Declared | Rule rejection | Undetermined | Guard sites |
| --- | --- | ---: | ---: | ---: | ---: |
| Baseline | Firn | 7 | 6 | 3 | 16 |
| Baseline | Whole programs | 21 | 5 | 2 | 28 |
| Baseline | Conformance | 21 | 7 | 1 | 29 |
| Signature annotations | Whole programs | 1 | 0 | 0 | 1 |
| Signature annotations | Conformance | 6 | 0 | 0 | 6 |

Every coverage row in the replay matches a declaration or a diagnostic
with the same source node and detail. All six baseline guards marked
undetermined use Boolean operations outside the prototype predicate
representation. The [site table](WAIT-RESTORATION-SITES.tsv) records each
guard location and result alongside the input's verdict.

## Signature annotation trials

The [annotation catalog](../../../compiler/src/driver/tests/wait_restoration_census.rs)
pairs a callee's parameter with the condition selected at a guard in the
original program. The census runs those annotations on the original
sources and records `annotated-result` and `signature` rows. One whole
program and one conformance case pass in this trial. Four conformance
cases still reject. Firn contributes no signature trial because its
entry stops in the draft front end.

| Input | Signature obligation | Result |
| --- | --- | --- |
| `lone_timer_writer.wf` | `timer_writer.started` owes `main:34`. | Accepted. The started function sets `ready` before its loop. |
| `share-pos-guard` | `produce.cell` owes `main:13`. | Accepted. The started function establishes readiness. |
| `share-pos-guard-admits-requirement` | `fill.queue` owes `main:14`. | Rejected. The child reaches a guard while it owes restoration. |
| `share-pos-guard-progress-bound-result` | `run.cell` owes `consume:3`. | Rejected. The checker cannot prove the counted additions establish the condition before the join at line 17. |
| `share-pos-guard-progress-through-relay` | `run.cell` owes `consume:3`. | Rejected. The main call leaves the obligation for `total` with its caller. |
| `share-pos-guard-waits-for-starter` | `run.cell` owes `consume:3`. | Rejected. The main call also leaves the obligation for `total` with its caller. |

The line `main:34` is that of `lone_timer_writer.wf` as it was at this census;
the annotation catalog names the line of the program as it is now.

## Rewrites and remaining limits

| Observation | Example | Rewrite or limitation |
| --- | --- | --- |
| Same type, two independent roles | [relay](../../../tests/conformance/cases/share-pos-guard-progress-through-relay.wf#L28) creates two zero-initialized `Shared<u8>` objects. The call at line 30 can reach a join while the caller owes restoration. | The focused relay fixture declares `run`'s obligation on its first parameter in both versions. The same-type trial still owes the condition for `total`. The rewrite uses `Ready` for `cell` and `Total` for the accumulator. |
| Join earlier than restoration | [queue example](../../../tests/programs/deadlock_loop_join.wf#L21) owes the nonempty condition from line 21 at the bound start's block-end join, reported at line 24. | Start an enabling context before that join, with an explicit handoff where the context owns restoration. Moving this join alone still leaves the empty/full protocol to express. |
| A family of waiters needs different values | [busy contexts](../../../tests/programs/busy_contexts.wf#L19) hands the turn from one waiter to another and reaches another guard. | The fixed-turn control proves that writing one turn cannot establish `turn == mine` for every `mine`. This prototype has no indexed transfer of responsibility for individual turns. |
| Related queue conditions need a handoff protocol | [file turns](../../../tests/programs/linear_shared_file_turns.wf#L39) removes a file, performs host writes and waits on a second condition at line 49 before putting it back. The [concurrent queue](../../../tests/programs/shared_objects.wf#L23) has both empty and full conditions. | The accepted host-wait control restores with an unguarded atomic statement. Using that rewrite in these programs requires proving that no one else can consume the reserved slot. The trial supplies no such reservation. |
| Indirection inside the guard | [helper wake](../../../tests/programs/helper_guard_wake.wf#L39), [cell-free generic guards](../../../tests/conformance/cases/decision-cell-pos-cell-free-generic-guard.wf#L15), and Firn's `connection_events/owners.wf:188`. | A state field checked at atomic exit can represent a predicate that the writer can update there. These examples also need to preserve their original wake alternatives. A helper call or a compound observation involving another object remains outside the trial predicate representation. |
| A child or ordinary callee owns the only restoration | [starter witness](../../../tests/conformance/cases/share-pos-guard-waits-for-starter.wf#L25), [timer writer](../../../tests/programs/lone_timer_writer.wf#L35) and the two process-exit entries. | Add a signature obligation when a known callee can restore the same shared object. The focused same-object handoff control exercises this form. Process exit can also settle the activation by terminating the process, which the obligation walk does not model. |
| A transition is supplied behind an opaque handle | [cancel fire](../../../tests/conformance/cases/cancel-guard-run-firing-enables.wf#L2). | The declared operation's relation between the watch and the shared state needs a representation in the prototype. The census leaves these inputs undetermined. |
| Initial value reached through an opaque constructor result | [frozen guard](../../../tests/conformance/cases/share1-pos-frozen-read-in-guard.wf#L6) freezes `7` and waits for that byte at line 10. In the census the prototype reports an obligation from the shared creation at line 8. | The state table gave `frozen_new` an opaque result, so the initial-value query could not derive the `.inner` projection from its argument. Since item 1825 the table knows the frozen content, and the prototype reports no obligation here. The checked rewrite stores `7` directly in the registry and reads the scalar field. It passes the draft front end and the prototype. |

Both versions of the relay control passed the active front end. The
prototype reported the outstanding accumulator obligation in the bare
version and accepted the rewrite with separate types. The focused
control passed in [CI run 49794386985](https://github.com/Ming-Research/Whitefoot/actions/runs/49794386985)
on `96da173c1d3dc0fa5dbdc59013263773b743be84`.

Firn reached active analysis for 2,868 function forms, of which the
recorder kept 176 with atomic or supplied state operations. The first draft stop is
`SHARE-2` at `connection_events/owners.wf:188:49`, where the active guard
holds an inbox and cancellation state together. The seven declaration sites
in the active observation cover AOF rewrite state, script engine pool state
and shutdown state. Applying every declaration of `Meta` to writes of that
type produced many simultaneous debts, including in
`commands/dispatch.wf:1422`. The report also locates guards that reach a
helper, such as `connection_events/owners.wf:216` and
`serverlog/serverlog.wf:310`. The experiment has no checked Firn rewrite.
Separating independently maintained conditions would require changing
Firn's shared state and its atomic boundaries together.

The pipe control makes host calls while other contexts supply progress.
It creates no guard restoration obligation. The trial makes no liveness
claim about the host operations.

## Reproduce in CI

The [trial workflow at the measured revision](https://github.com/Ming-Research/Whitefoot/blob/3d7d78ee4fc6531db5b23a929f4ed098d1fdadd5/.github/workflows/tmp-wait-restoration.yml)
sets up the pinned Firn checkout with `.github/measure-firn.py source firn-test`
and runs one job for each `WHITEFOOT_WAIT_CORPUS` value (`firn`, `programs`
and `conformance`). Set `WHITEFOOT_WAIT_REPORT` to the desired report path
and, for Firn, `WHITEFOOT_WAIT_FIRN` to the pinned checkout.

```sh
perl .github/run-check.pl wait-restoration-census cargo test \
  --manifest-path compiler/Cargo.toml --profile gate --locked --offline \
  --lib driver::tests::wait_restoration_census::wait_restoration_census \
  -- --exact --ignored --nocapture
```

The [focused fixture module](../../../compiler/src/semantic/kernel/wait_restoration/tests.rs)
contains the exact control edits and signatures. The explicit census run
checks the timer writer signature annotation, missing forms in both trials,
guard coverage across repeated analyses, and annotated forwarding before
writing the corpus report. The missing-guard control deliberately triggers
and catches a panic, so its message appears before `WAIT CENSUS self-tests passed`
when running with `--nocapture`.

The replay used the same Firn pin as the census above, and the self-tests
passed in all three jobs. The programs job also ran the ordinary
wait-restoration unit selection, which passed 23 tests and skipped the
census entry point. [CI run 49829548618](https://github.com/Ming-Research/Whitefoot/actions/runs/49829548618)
