import Lake
open Lake DSL

-- The Lean models of the specification and their proofs. Lean's own library
-- is the only dependency; `lean-toolchain` pins the release.
package «whitefoot-proof» where
  leanOptions := #[⟨`autoImplicit, false⟩]
  -- Lean compiles a module with one thread, since the order in which several
  -- finish can show in the `.olean`. A large check is built on several machines
  -- and their products are put together, which needs equal bytes. As many
  -- modules as there are processors are still compiled at once.
  weakLeanArgs := #["-j1"]

-- The active and draft models share a precompiled library with the fixtures.
-- The model roots list every module of their respective models. Build every
-- fixture, so a failing `#guard` anywhere under `Fixtures/` fails the build.
@[default_target]
lean_lib Whitefoot where
  roots := #[`WhitefootProof, `Whitefoot, `Fixtures]
  globs := #[.one `WhitefootProof, .one `Whitefoot, .andSubmodules `Fixtures]
  precompileModules := true

-- Building `StandardAxioms` fails when any declaration of either model
-- or of `Fixtures` depends on an axiom beyond Lean's standard three.
@[default_target]
lean_lib StandardAxioms

-- The reader of the specifications' rule blocks that `coverage` and `runs`
-- share.
lean_lib SpecText

-- The groups of checks of `lake exe runs` that have modules of their own.
lean_lib RunChecks where
  globs := #[.submodules `RunChecks]

-- The overlaid verdict table, which `.github/check-spec-next.py --overlay`
-- writes, as `syntax` and `runs` both have it written and read it.
lean_lib Overlay

-- `lake exe coverage` checks both models' sentence coverage of their
-- specifications; `coverage.txt` and `Whitefoot/coverage.txt` describe it.
@[default_target]
lean_exe coverage where
  root := `Coverage

-- `lake exe conformance` runs the model of the active specification on the
-- conformance cases written in its fragment; `Conformance.lean` describes the
-- comparison.
@[default_target]
lean_exe conformance where
  root := `Conformance

-- `lake exe theorems` checks that each statement of the model of `spec/next/`
-- is proved or has its file under `Whitefoot/open/`.
@[default_target]
lean_exe theorems where
  root := `Theorems
  supportInterpreter := true

-- `lake exe runs` runs the machine of the model of `spec/next/` on the
-- conformance cases of the older fragment; `Runs.lean` describes it.
@[default_target]
lean_exe runs where
  root := `Runs

-- `lake exe syntax` compares the grammar data of the model of
-- `spec/next/` with the draft's fences, checks that it is strong LL(2), and
-- judges the conformance cases by the syntactic stages; `Syntax.lean`
-- describes it.
@[default_target]
lean_exe «syntax» where
  root := `Syntax
