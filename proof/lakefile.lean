import Lake
open Lake DSL

-- The Lean models of the specification and their proofs. Lean's own library
-- is the only dependency; `lean-toolchain` pins the release.
package «whitefoot-proof» where
  leanOptions := #[⟨`autoImplicit, false⟩]

-- The model of the active specification, `spec/kernel-spec.md`.
@[default_target]
lean_lib WhitefootProof

-- The model of the redesigned specification in `spec/next/`
-- (research/investigations/spec-redesign/SKELETON.md, "The Lean model").
-- Its modules are precompiled, so the `#guard`s of the fixtures evaluate its
-- grammar analysis and its machine as native code: interpreted, the two
-- fixture files took 30 to 62 s each to build, and 0.4 and 0.6 s precompiled
-- (research/investigations/spec-redesign/LEAN-L2.md, "Density").
@[default_target]
lean_lib Whitefoot where
  precompileModules := true

-- The term elaborators `nats%` and `strs%` (`Embed.lean`), which part L2's
-- statements use to embed the lowered grammar and its tables as literal data
-- computed as the file is elaborated. It is a library of its own, outside
-- `Whitefoot`, whose every declaration `StandardAxioms` walks: the literals
-- are plain data, and the elaborators are not part of the model.
lean_lib Embed

-- Code that drives the model of `spec/next/`: the provisional parameters of
-- the construct rows that parts L4, L6 and L13 will give, scripts that drive
-- the machine and the construct rows, and probes of the lexical structure,
-- the grammar and the form judgments; a failing `#guard` fails the build.
-- Every file under `Fixtures/` is built.
@[default_target]
lean_lib MachineFixtures where
  roots := #[`Fixtures]
  globs := #[.andSubmodules `Fixtures]

-- Building `StandardAxioms` fails when any declaration of either model
-- depends on an axiom beyond Lean's standard three.
@[default_target]
lean_lib StandardAxioms

-- The reader of the specifications' rule blocks that `coverage` and `runs`
-- share.
lean_lib SpecText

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

-- `lake exe theorems` checks the theorem table of the model of `spec/next/`,
-- `Whitefoot/theorems.txt`, against the built library.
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
