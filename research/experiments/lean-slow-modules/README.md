# The slowest Lean modules of the proof build

Question: which modules take the most build time in recent runs of
`proof.yml`, weighted by how often they are rebuilt, and can each one's slow
step be made cheaper without checking less?

Comparison, fixed before any change: each changed module's solo wall time,
base and candidate built and profiled in one job on one runner. A change stays
only where the time falls by at least 10%; otherwise it is reverted.

`collect.py` reads the last 60 runs that ran the build job (2026-12-25, push
and engine runs) and totals Lake's `Built <module> (<time>)` lines. These
seconds are taken while four processes build at once, so they are larger than
a module built alone. `modules.tsv` holds the 60 modules with the largest
total, `runs.tsv` each run. The first 20 modules hold 43852 of 217386 module
seconds (20%), the first 100 hold 44%, and `Fixtures` 36%. The 51 runs that
built anything built a mean of 4263 module seconds. The `estimate` and `whole`
columns of `runs.tsv` were not matched and are empty.

A profile of the first 22, one at a time (`lake lean <file> -- --profile
-Dtrace.profiler=true`, AMD EPYC 9V45, run 51744370160), shows three kinds of
cost: kernel reduction of `decide +kernel` proofs (the case walks,
`Prelude.ReadProof`, `InputQuestionInventory`), evaluation of `#guard` and
`#eval` (`CleanupTransfer`, `DrainedSteps`, `OwnershipTargets`), and `cbv` with
kernel checking (`ViewShared`, `ViewSources`).
