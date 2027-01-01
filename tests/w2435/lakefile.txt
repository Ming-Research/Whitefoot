import Lake
import Lake.Build.Module
open Lake DSL

-- The Lean model of the specification and its proofs. Lean's own library
-- is the only dependency; `lean-toolchain` pins the release.
package «whitefoot-proof» where
  leanOptions := #[⟨`autoImplicit, false⟩]
  -- Lean compiles a module with one thread, since the order in which several
  -- finish can show in the `.olean`. A large check is built on several machines
  -- and their products are put together, which needs equal bytes. As many
  -- modules as there are processors are still compiled at once.
  weakLeanArgs := #["-j1"]

-- include_str and #eval read these files while compiling. Library-wide
-- needs would rebuild the entire model. Extend Lake's normal module trace
-- with the bytes read by that module, keeping its other dependencies intact.
@[«module_facet»] def fixtureTrace : ModuleFacetDecl :=
  .mk Module.presetupFacet <| mkFacetJobConfig (buildable := false) fun mod => do
    let setup ← Module.presetupFacetConfig.run mod
    -- A reader is a fixture's name or, for any other module, its path.
    let reader := if (`Fixtures).isPrefixOf mod.name then mod.name.getString!
      else mod.name.toString.replace "." "/"
    let mut inputs := #[]
    for row in (← IO.FS.lines (mod.pkg.dir / "fixture-inputs")) do
      let path :: readers := row.splitOn " " | continue
      if readers.contains reader then
        -- A question mark marks an existence check for an obsolete file.
        let file := mod.pkg.dir / ".." / (path.dropPrefix "?").toString
        if path.startsWith "?" && !(← file.pathExists) then continue
        inputs := inputs.push (← inputBinFile file)
    if inputs.isEmpty then return setup
    let files := Job.mixArray inputs
    discard files.await
    return setup.map fun s => {s with trace := s.trace.mix files.getTrace}

-- The model shares a precompiled library with the fixtures. Its root lists
-- every module of the model. Build every fixture, so a failing `#guard` anywhere under `Fixtures/` fails the build.
@[default_target]
lean_lib Whitefoot where
  roots := #[`Whitefoot, `Fixtures]
  globs := #[.one `Whitefoot, .andSubmodules `Fixtures]
  precompileModules := true

-- Building `StandardAxioms` fails when any declaration of the model
-- or of `Fixtures` depends on an axiom beyond Lean's standard three.
@[default_target]
lean_lib StandardAxioms

-- The reader of the specification's rule blocks that `coverage` and `runs`
-- share.
lean_lib SpecText

-- The groups of checks of `lake exe runs` that have modules of their own.
lean_lib RunChecks where
  globs := #[.submodules `RunChecks]

-- The reader of the conformance cases that `syntax`, `runs` and `reader` share.
lean_lib Cases

-- The comparison of a case with the syntactic stages that `syntax` and
-- `reader` share.
lean_lib CaseSyntax

-- `lake exe coverage` checks the model's sentence coverage of the
-- specification; `Whitefoot/coverage.txt` describes it.
@[default_target]
lean_exe coverage where
  root := `Coverage

-- `lake exe theorems` checks that each statement of the model
-- is proved or has its file under `Whitefoot/open/`.
@[default_target]
lean_exe theorems where
  root := `Theorems
  supportInterpreter := true

-- `lake exe runs` runs the machine of the model on the
-- conformance cases of the fragment; `Runs.lean` describes it.
@[default_target]
lean_exe runs where
  root := `Runs

-- `lake exe syntax` compares the grammar data of the model of
-- `spec/` with the specification's fences, checks that it is strong LL(2), and
-- judges the conformance cases by the syntactic stages; `Syntax.lean`
-- describes it.
@[default_target]
lean_exe «syntax» where
  root := `Syntax

-- `lake exe reader CASE...` judges the named conformance cases, or programs
-- by their paths, with the reader of source programs and reports each failing
-- check; `CaseReader.lean` describes it. The check does not run it.
@[default_target]
lean_exe reader where
  root := `CaseReader
