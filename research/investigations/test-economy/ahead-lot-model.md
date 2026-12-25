# Ahead Lean run: what one lot's cycle can save

Question: with `ahead = ["proof.yml"]` in `[ci.full]`, how much shorter is the cycle of one lot than the cycle without it, using the Lean build times already recorded? The item that adds the line expected 15 to 9 minutes per lot (an estimate, not measured).

Comparison: the same sampled sequence of lots, with the cycle of each lot computed by two rules.

- Without ahead: a lot's check takes `max(G, OV + c)` and the next lot gets its turn after a handoff `H`, where `c` is the lot's incremental Lean build.
- With ahead, as the engine runs it: when a lot gets its turn, the next lot's proof run is started after `D`. It builds on the newest kept build in its history when it starts, so it rebuilds every lot that is not yet kept. The lot's own proof run waits for its early run and then restores the exact build (`R`).
- With ahead, serial (a counterfactual): each early run starts only after the previous one has ended.

Rejection criterion: if the engine's ahead rule saves less than 10 percent of the cycle in this model, the item's expectation of 15 to 9 minutes does not hold, and the measurement after the line merges should be read against this model's baseline.

Inputs: the 213 successful Lean builds in `lean-build-starts.tsv` (column `build_s`), sampled with replacement over 3,000 lots. `G` is a constant gate time, `R` 143 s (the exact-restore time quoted in item #1985, not checked here), `OV` 143 s, `H` 60 s, `D` 60 s. The script is `ahead-lot-model.py` in this directory.

| G (s) | H, D (s) | status quo (s) | ahead as engine (s) | ahead serial (s) |
|---|---|---:|---:|---:|
| 540 | 60, 60 | 856 | 831 (-3%) | 763 (-11%) |
| 540 | 0, 0 | 796 | 774 (-3%) | 731 (-8%) |
| 400 | 60, 60 | 810 | 792 (-2%) | 733 (-9%) |
| 900 | 60, 60 | 1059 | 1023 (-3%) | 973 (-8%) |

Reading: the early run saves little because the Lean builds form a chain, each lot building on the previous one's kept build, and an early run that starts before its predecessor has finished rebuilds the predecessor's changes too. Under the engine's rule the cycle is still close to one build per lot.

Bias, in two directions whose net effect is not known. (1) `ahead()` adds the incremental builds of the lots an early run covers (`sum(c[base + 1:k + 2])` in `ahead-lot-model.py`). Where two adjacent lots change the same modules, a real build compiles each module once, so the sum overstates the early build and understates the gain. (2) The model gives every batch an early run at its turn that passes and is never voided. The engine starts one only when the next lot is already queued at the turn, and a failed batch voids it, so the model overstates the gain. Both are inferences from the code, not measurements.

Not modelled: the next lot not yet queued at a turn (so no early run for that batch), the 16 percent of batches that fail (the item's figure), the failure of an early run, the cancelling of an early run that was not made on the same main tree or on works and heads that begin what is checked (the engine's rule in wf-agents `crates/carry`; the model always takes the early build), the correlation between a lot's gate time and its build, and the 30-minute or budget stop of a build that rebuilds two lots. The model is a calculation over recorded durations, not a measurement of the ahead run.
