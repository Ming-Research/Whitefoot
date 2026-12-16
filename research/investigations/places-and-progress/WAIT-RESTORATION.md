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
It establishes the result at the first test. The transfer of restoration
obligations and the derivation at atomic block exits still need probes.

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
declares the `firn` server entry and imports its Halo dependency. This is
the input for the prototype census. The census has yet to run.
