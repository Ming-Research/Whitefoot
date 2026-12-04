# Proof receipts for every function

## Question

A whole-program check analyzes each function's entailment (phase B) and
keeps a proof receipt of an accepted analysis under a key built from its
inputs [MOD-8]; a later check with the same key takes the receipt instead of
analyzing again. On 2026-12-02 a measurement of Firn's `firn-test` rebuild
after a one-line change (the study of item #651, with the compiler Firn pins,
`63b7cbb03820`) found phase B at 9.50 s with `--par` and 4.81 s without, and
named three causes:

1. 508 functions build no key: the key text names a `CapturedPlaceId`, which
   has no stable spelling, so `StableText::push` gives up
   (`compiler/src/semantic/check/receipts.rs`).
2. A `--par` build takes no receipt at all (`receipts_for` in
   `compiler/src/driver.rs`): the overlap lowering reads the permission
   table, and a receipt does not retain the analysis results the permission
   judgment reads.
3. With an absolute graph path, 6 analyses of `pkg::server` miss their
   receipts: some key varies with the path's spelling.

This investigation asks whether spelling captured places by their structure,
retaining the permission judgment's evidence in the receipt and reading
receipts in a `--par` build bring Firn's phase B after a one-line change to
about 0.75 s in both modes, with the same LLVM text and program, and what
the third cause is.

## Arms and measure

- Base: `whitefootc` at the pin `63b7cbb03820`. Main's compiler refused
  Firn-wf `a4963ed` on 2026-12-03 (MOD-4,
  `research/investigations/object-judgment-repeats/README.md`); if it still
  does, the comparison is the pin against the pin with this work's change
  applied, which is the build Firn uses.
- Changed: the pin with the diff of this work's `compiler/src` from its merge
  base applied.
- Main pair: the work's merge base against its head, on the repository's own
  `apps/firn`, after `if idle != 0_u64 {` in `apps/firn/server/server.wf` is
  written `if 0_u64 != idle {`. It checks byte identity and reuse on main; its
  times are reported, not judged.
- Workload: Firn-wf `a4963ed`, Firn's `firn-test` build, `--graph
  firn/modules.wfg --entry firn --cache <dir> -o <out>` from Firn's root,
  with `--par --par-call-grain off` and without. Each arm builds once from
  nothing into its own cache per mode. Each round copies that cache, applies
  req-a (`firn/server/promoted.wf`: `if held_bytes > 1073741824_u64 {`
  becomes `if 1073741824_u64 < held_bytes {`) and rebuilds. Three rounds
  alternate the arms' order.
- Host and timing: the self-hosted 14900K runner, every compiler process on
  CPU 2, processor seconds of the compiler and the clang and linker it waits
  for, read with `getrusage(RUSAGE_CHILDREN)`.
- Counts and phase B: each arm again with a measurement-only patch, applied
  in the temporary workflow and never merged, that prints, when asked, one
  line per analysis the check could take from a receipt (key-less with the
  word it could not spell, hit or miss) and the seconds of each analysis
  inventory. Phase B is the sum over the inventories the check may take
  receipts for (the concrete inventories; the symbolic validation of generic
  templates is not phase B).
- Output: the two arms' rebuilds after req-a. Their `--emit-llvm` texts are
  compared with `cmp`; their programs are compared byte by byte against a
  control, the base arm's two rounds, which differ in the embedded runtime
  source path and the build-id (#648). The changed arm's compared rebuild
  must show reused analyses: a cold build reads no receipt.
- Path: one arm's cache filled by a build with a relative graph path, then a
  build of the same tree with an absolute graph path, then a build of a copy
  of the tree in another directory with an absolute path. The patch writes
  every key text when asked, so a key that misses can be compared with the
  key the earlier build recorded.

## Predictions and criterion

Written before the first run.

- Base, after req-a: about 508 key-less analyses; phase B about 9.5 s with
  `--par` and about 4.8 s without.
- Changed, after req-a: no key-less analysis; phase B about 0.75 s in both
  modes (key building about 0.5 s, reading receipts 0.1 s, the edited
  function's analysis and the rest 0.15 s; an estimate, not a measurement).
- The rebuild's processor seconds fall by about 8.75 s with `--par` and
  about 4 s without.
- Receipts grow by the permission evidence and shrink by keeping each
  receipt's item spellings once; no figure is predicted for the net size.
- A cold build costs about the same: the change adds the key building of the
  508 functions and the receipt encoding, both small against the analyses.
- Rejected if: after the change phase B with `--par` exceeds 2.0 s in any
  round, or the changed arm's rebuild gives LLVM text different from the
  base arm's.
