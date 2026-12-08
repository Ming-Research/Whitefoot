# Keeping the Lean build between proof runs

`proof.yml` and the `proof` job of `fast.yml` check the Lean models in `proof/` from an empty checkout. Their stage
`proof-build` (`lake build`) compiles all 86 Lean files each time, though the model of the active specification
(`WhitefootProof`, 17,366 of the 35,664 lines under `proof/`) does not change until the specification's model is
replaced, and a work changes a few files. This record states what was changed, the question, and what is measured and
what is not yet.

## The change

- Both workflows restore the Lake build directory `proof/.lake` from GitHub's cache before the stages. The key names the
  runner OS, a hash of `proof/lean-toolchain` and `proof/lakefile.lean`, and a hash of every `.lean` file under
  `proof/`; the restore falls back to the newest entry of the same toolchain and lakefile. Lake decides what to
  recompile from the hashes of the sources and imports, so a restored directory is used only for modules whose inputs
  did not change.
- Only a run of `proof.yml` on `main` that no engine request started (a push to `main`, or a run started by hand on
  `main`) saves an entry, and only when its exact key was not found. Every other run restores and never saves. With
  every run saving, each distinct content of a work or a fast request would write an entry into `main`'s scope of the
  repository's cache, which has a cap of 10 GB and evicts the least recently used entry, so the entry the others
  restore from would be evicted by the churn. A saving rule of one entry per change of `main` keeps the set small, and
  a run rebuilds its own difference from `main`.
- The build stage runs under the label `proof-build-cached` when a directory was restored and `proof-build` when not
  (`WHITEFOOT_PROOF_CACHE`, `.github/proof-check.sh`), each with its own row in `.github/time-budgets.txt`.
- A run that restored a directory first deletes the built files of every module that has no source file any more, so
  that a build with a still-imported deleted module fails as a build from nothing does, without relying on what Lake
  does with a stale file. The script prints how many files it deleted.

## Question and criterion

Does a build that restores the directory `main` kept cost a small part of a build from nothing on the same CPU model,
when one leaf proof file changed, and does it give the verdict the build from nothing gives, also when a restored file
is stale, a proof is wrong or an imported module is deleted?

The proposal is rejected if, on one CPU model, the restored build of a one-leaf-file change takes more than 25% of the
cold build of the same content, or if any restored run gives a verdict (the exit status of each stage) different from
the cold run's.

## What the records show of the build before the change

- A build from nothing: `lake build` took 70.85 s and 72.06 s at two commits on 2026-10 (`research/investigations/
  l1-determinism/README.md`, item 9); 96.5 s, 55.1 s and 88.6 s for one content on three hosted runners on 2026-12-07
  (comment of `.github/time-budgets.txt`); 97.5 s on 2026-10-24 (`time-budgets.md`).
- The job `Lean model and proofs` of `proof.yml`, whole (checkout, installing Lean, the five stages), in the engine's
  records of passed runs: 34 runs from 69 s to 158 s, median 86 s, with two passed jobs of 27 s and 28 s left out (a
  query of the table `timed_jobs`, 2026-12-07).

## What is not measured

The measurements need a run of this branch's own `proof.yml`, which the engine does not start before the merge (it
runs `main`'s file) and whose log the session that wrote this change cannot read. The cached row of
`.github/time-budgets.txt` therefore holds the cold row's value until runs on `main` after the merge record its times,
and no speed-up is claimed here. To be read after the merge, from the runs on `main`: the merge push's log shows
`Cache saved`; the build stage of a later run reports `proof-build-cached`, with the modules Lake built and the number of
built files the run deleted (which also shows whether Lake's directory layout is the one the deletion assumes); the
stage seconds per CPU model of a change to one leaf file, of the module with the most dependents (counted from the
`import` lines), of a run whose restore missed and of a deliberately broken proof, each compared with a build from
nothing on the same CPU model; the budget of the cached row, then set by the rule from those runs. The rejection
criterion above applies to them. If Lake does not reuse the restored directory, Lake's artifact cache
(`LAKE_ARTIFACT_CACHE`) is the alternative to try.
