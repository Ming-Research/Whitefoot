# After a Lean build is stopped at its time limit

Question: what does the Lean check do once `lake build` is stopped by its time
limit, and what do Lake's files say about the stopped build (item 2052)?

Probe, run 51759823662 (hosted Linux, Lean 4.35.0, commit 85ea24d56, the
temporary workflow `tmp-stopped-build.yml` of that commit): a model of nine
modules with `precompileModules`, where module `B` never ends elaborating, one
library and five executables, checked by `.github/proof-check.sh` with a limit
of 60 s for each stage.

Measured:

- The build was stopped at 60 s (exit 124). Each of the four later stages then
  built `B` again and was stopped at 60 s; the check took 321 s.
- Lake's output up to the stop names no module being built.
- `ir/B.setup.json` was written and `lib/lean/B.trace` was not. `C`, which
  imports `B`, has neither.
- `lake --no-build exe` exits 3 for each executable that imports the
  precompiled library, one whose own import (`A` or `D`) was built included:
  none of the four later stages can run while a module of that library is
  unbuilt. `lake --no-build exe coverage`, which does not import it, passes.
- The record of kept sources held `A` and `D` only. `Coverage`, built by the
  first stage before the build stage began, was counted as unfinished.

The same model with the changed scripts, run 51761729551 (commit 28a505552):
the build was stopped at 60 s, no later stage started, the check took 75 s and
ended naming `B.lean` as the module being elaborated and the four stages that
did not run. The record held `A`, `Coverage` and `D`.
