# Omitted result binders with same-named variants

Whitefoot #1421 checked which result an `ensures when V(...)` clause
addresses when several results have a variant spelled `V`. In CI on
2026-12-16, the compiler rejected either order of two source enums with
`Some`. With `Item` in place of `Some`, it selected the first result in
each order. With a source enum that declares `Some` on the left and
`Option<u64>` on the right, it selected the right result. The draft front
end gave the same verdicts. The Lean route judgment rejected every omitted
route with two candidates, including the mixed prelude case.
[Rust job][rust-job] · [Lean job][lean-job]

## Sources

The base case is `some_omitted.wf`. The two constructions return different
payloads, so the two equalities distinguish which result the route selects.

```wf
enum RouteLeft {
  Some(value: u64);
}

enum RouteRight {
  Some(value: u64);
}

fn pair() -> (left: RouteLeft, right: RouteRight) pure contract {
  ensures when Some(value: payload): payload == 1_u64;
} {
  let a = RouteLeft::Some(value: 1_u64);
  let b = RouteRight::Some(value: 2_u64);
  return a, b;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
```

Each row changes the base source as described. Reversing results writes
`(right: RouteRight, left: RouteLeft)` and `return b, a;`. Using `Item`
replaces every `Some` in the file. [Exact sources][sources]

| Case | Changes from `some_omitted` |
| --- | --- |
| `some_reversed` | Reverse the results. |
| `some_left` | Write `left is Some` in the route. |
| `some_right` | Write `right is Some` in the route and compare with `2_u64`. |
| `some_only_right` | Rename the left enum's variant and its construction to `Other`, and compare with `2_u64`. |
| `some_same_type` | Use `RouteLeft` for the right result type and its construction. Keep both declarations. |
| `item_left_bound` | Use `Item` and compare with `1_u64`. |
| `item_right_bound` | Use `Item` and compare with `2_u64`. |
| `item_reversed_left_bound` | Use `Item`, reverse the results, and compare with `1_u64`. |
| `item_reversed_right_bound` | Use `Item`, reverse the results, and compare with `2_u64`. |
| `some_prelude_right` | Remove the second enum declaration and its following blank line. Write `right: Option<u64>`, construct it with `Some<u64>(value: 2_u64)`, and compare with `2_u64`. |

## CI observations

The Rust probe ran the ordinary source-check continuation through
`check_under`, with `RuleSet::Active` and `RuleSet::Draft` on the same
bytes. Both modes gave the verdict in the compiler column. Every rejection
shown was a source error in `CompilationStage::Semantics`. Both the
`FN-9` selector errors and the `CALL-4` same-type error marked the
`result_route`. The active CALL-4 text gives the `ensures_clause` as the
site of the ambiguity error. [Rust job][rust-job] · [Active specification][active]

The new relation recorder used the result ordinal and variant field
already selected by the shared front end. For every formed relation, the
fact-source walk selected the one written `return` and formed a REL-6
goal there from the selected payload. The incoming checker record cites
FN-9. The probe checked the literal in the enum that guards the goal.
When the front end refused the selector, the new checker received neither
a relation nor a return record. The standalone derivation recorded
`posed: false` for every formed routed multi-result clause. The fact-source
walk used `TypeRanges` with a fixed `Open` answer for the printed goal.
The goal and selection are evidence of what would be owed at the return.
[Rust probe][rust-probe] · [Rust job][rust-job]

In Lean, `judgeRecord .source` obtained a derivation tree for each source.
`readSource`, `Fixture.resultTys` and `RelRead.contractBlock` read the
enum declarations, result types and contract from that tree. The fixture
supplied `RelSetting` queries from those declarations and read the source
payload field types from their nodes. For the mixed case it supplied PRE-1's
`Option<u64>` instance, whose `Some` has a `value: u64` field. The probe
ran `blockFormed`, `routeFailure` and `routedCtx`, and read the route's
byte interval from the tree. A formed route supplies a `payload: u64`
binder. Lean's reported REL-5 condition 3 failures are in resolution. Body
checking, return proofs and whole-program verdicts were outside the Lean
probe. [Lean probe][lean-probe] · [Lean job][lean-job] · [Draft PRE-1][appendix]

Ordinals are zero-based. `left/0/1` means binder `left`, ordinal 0 and
payload 1. For the new formation, the site is the route at 10:16, or 6:16
in the mixed prelude case. The recorded variant, field and tag are
`(0, 0, 0)` for formed source-enum routes and `(1, 0, 1)` for the
prelude route. The table shows each formed goal with the recorded payload
literal substituted for the corresponding value. Byte intervals are
half-open. [Rust job][rust-job] · [Lean job][lean-job]

| Case | Active and draft front ends | New relation and return goal | Lean route formation |
| --- | --- | --- | --- |
| `some_omitted` | FN-9 `InvalidPostconditionSelector` at 10:16 `[162, 182)` | Stopped at selector | REL-5(3) at `[162, 182)`, no result |
| `some_reversed` | FN-9 `InvalidPostconditionSelector` at 10:16 `[162, 182)` | Stopped at selector | REL-5(3) at `[162, 182)`, no result |
| `some_left` | Accepted | `left/0/1` at 14:3, goal `1 == 1` | Formed at `[162, 190)`, `left/0` |
| `some_right` | Accepted | `right/1/2` at 14:3, goal `2 == 2` | Formed at `[162, 191)`, `right/1` |
| `some_only_right` | Accepted | `right/1/2` at 14:3, goal `2 == 2` | Formed at `[163, 183)`, `right/1` |
| `some_same_type` | CALL-4 `AmbiguousResultRoute` at 10:16 `[161, 181)` | Stopped at selector | REL-5(3) at `[161, 181)`, no result |
| `item_left_bound` | Accepted | `left/0/1` at 14:3, goal `1 == 1` | REL-5(3) at `[162, 182)`, no result |
| `item_right_bound` | FN-9 `UndischargedPostcondition` at 14:3 `[291, 303)`, `a.Item.value == 2_u64` refuted | `left/0/1` at 14:3, goal `1 == 2` | REL-5(3) at `[162, 182)`, no result |
| `item_reversed_left_bound` | FN-9 `UndischargedPostcondition` at 14:3 `[291, 303)`, `b.Item.value == 1_u64` refuted | `right/0/2` at 14:3, goal `2 == 1` | REL-5(3) at `[162, 182)`, no result |
| `item_reversed_right_bound` | Accepted | `right/0/2` at 14:3, goal `2 == 2` | REL-5(3) at `[162, 182)`, no result |
| `some_prelude_right` | Accepted | `right/1/2` at 10:3, goal `2 == 2` | REL-5(3) at `[122, 142)`, no result |

In `resolve_route_variants`, `Item` has no prelude lookup result and
the first contextual source declaration is retained. A conflict between
the two source owners for `Some` preserves the prelude declaration.
Neither source result carries that declaration, while `Option<u64>`
does. `postcondition_route_ordinal` counts carriers of the resolved
variant identity. Two results of the same enum therefore reach the
existing ambiguity check. The same-name prelude resolution test and both
conformance controls passed in the Rust job.
[Resolver][resolver] · [Route ordinal][ordinal] · [Rust job][rust-job]

## Specification reading

The active CALL-4 text counts result ordinals of the route's enum type.
FN-9 and DIAG-1 require admission before resolving the clause body. The
draft carries the type-count condition forward into REL-5. For two
distinct result enums both declaring the variant, each type occurs once.
The omission condition needs an owner before it can select which type to
count. [Active FN-9, CALL-4 and DIAG-1][active] · [Draft REL-5][draft]

| Draft rule | What it determines for the witness |
| --- | --- |
| Chapter 10 grammar | `result_route` admits an omitted binder and supplies the variant spelling. |
| TYPE-5 and FN-2 | The signature gives the result types after substitution. Fields have their declared types. |
| TYPE-6 and PRE-1 | Variant names are deferred until the owner is known. A source variant resolves within its enum. A prelude variant resolves through its constructor declaration. TYPE-6 delegates the route owner to REL-5. |
| FN-1 | Result order fixes ordinals, the corresponding return expressions and delivery at the call. Each ordinal is judged separately. |
| REL-5(3) and DIAG-4 | The owner and route are judged in resolution, before the clause's reads. The order of rejection reporting cannot select a result. |
| REL-3, REL-6 and CALL-6 | They use the selected route to form and prove obligations at exits and to instantiate facts at calls. |

The payload fields and their types are identical in the two candidate
enums. The grammar and the rules above leave both owners possible. Trying
both return proofs would let a body edit change the meaning of the
contract its callers see under FN-1.

## Proposed wording for discussion

Draft REL-5 condition 3 reads

> a route names one result of the function whose type after substitution
> has variants, one variant V of that type and distinct declared fields
> of V, each bound to a fresh name; it may leave out the result's binder
> exactly when one result has that type;

Proposed replacement for condition 3

> For the written variant V, the candidates are the function's results
> whose types after substitution declare V. A route with a written result
> binder names the candidate with that binder, and a route with the binder
> omitted names the sole candidate. The route names distinct declared
> fields of V, each bound to a fresh name.

Require the result binder when there are two candidates. Under this
proposal, both omitted `Some` orders, all four `Item` cases, the
same-type case and the mixed prelude case fail condition 3 in resolution.
Both explicit routes and the one-candidate shorthand continue to form.
When several candidates exist, the writer adds `binder is` and can keep
the contract's subject when reordering results. A first-result rule would
save that spelling and give the contract a different subject when the
results are swapped, as the `Item` comparison shows. This is a proposed
amendment to the draft. [Draft REL-5][draft] · [Rust job][rust-job]

## Reproduction

The investigation started from main at
`3a83e5c753412b74cb396c65b0f0d70fbf7424d0`. The first probe
`2b387b06ab8c287dea6533f0cabcd4b56c517ebc` failed its candidate-count
expectation, showing the name-sensitive behavior. The full matrix ran at
`28f5a12750d56eadabeaec7f9f47b0db34a396da`, based on main at
`6fcc83c082d760f638d389fd9527a8ff591d8634`.
[Initial CI job][first-job] · [Full-matrix revision][probe-revision]

Both Rust jobs built the library and corpus test binaries under the
`gate` profile. In these commands, `RUNNER_TEMP` is the GitHub Actions
scratch directory that holds the fast job's restored Cargo configuration.
`fast_test` and `runner` spell out the shared command and the test
binary's runner arguments. [Initial Rust job][first-job] · [Full Rust job][rust-job]

```bash
fast_test=(
  cargo
  test
  --manifest-path compiler/Cargo.toml
  --profile gate
  --config "$RUNNER_TEMP/fast-cargo.toml"
)
runner=(--config "target.'cfg(unix)'.runner=['env','RUSTC_BOOTSTRAP=1']")

perl .github/run-check.pl fast/test-build "${fast_test[@]}" \
  --lib --test=corpus --no-run --locked --offline
```

At `2b387b06`, the named-test step ran the candidate-count expectation
that exposed the difference. At `28f5a127`, it ran the expanded
observation and return-goal probe. Both commands also ran the existing
resolver control. [Initial Rust job][first-job] · [Full Rust job][rust-job]

```bash
# At 2b387b06
perl .github/run-check.pl fast/tests "${fast_test[@]}" --locked --offline "${runner[@]}" \
  --lib --test=corpus --no-fail-fast -- -Z unstable-options --report-time --exact --include-ignored \
  driver::draft_rules::tests::omitted_route_requires_one_result_with_the_written_variant \
  resolution::tests::route_labels_retain_the_declared_enum_when_a_prelude_variant_has_the_same_name

# At 28f5a127
perl .github/run-check.pl fast/tests "${fast_test[@]}" --locked --offline "${runner[@]}" \
  --lib --test=corpus --no-fail-fast -- -Z unstable-options --report-time --exact --include-ignored \
  driver::draft_rules::tests::observes_same_named_result_variant_routes \
  resolution::tests::route_labels_retain_the_declared_enum_when_a_prelude_variant_has_the_same_name
```

Both jobs ran the same two conformance cases by passing their IDs to the
corpus adapter. [Initial Rust job][first-job] · [Full Rust job][rust-job]

```bash
export WHITEFOOT_CONFORMANCE_CASES='call4-neg-ambiguous-route-over-two-enum-ordinals type6-pos-variants-belong-to-their-enum'
perl .github/run-check.pl fast/cases "${fast_test[@]}" --locked --offline "${runner[@]}" \
  --test corpus -- -Z unstable-options --report-time --exact --nocapture \
  conformance::adapter::the_corpus_reaches_its_declared_verdict_through_the_ordinary_compiler_path
```

At `28f5a127`, the proof job invoked the CI proof driver below.
Its `proof-build-cached` stage ran the Lake command in `proof/`.
Building `Fixtures.RouteAmbiguity` printed the route findings.
[Lean job][lean-job]

```bash
bash "$PROOF_CHECK/proof-check.sh" "$RUNNER_TEMP/proof-logs"
```

```bash
cd proof
lake \
  build
```

The engine request below reproduces the passing run, including the
runner setup. [Rust job][rust-job] · [Lean job][lean-job]

```json
{
  "commit": "28f5a12750d56eadabeaec7f9f47b0db34a396da",
  "tests": [
    "driver::draft_rules::tests::observes_same_named_result_variant_routes",
    "resolution::tests::route_labels_retain_the_declared_enum_when_a_prelude_variant_has_the_same_name",
    "conformance/call4-neg-ambiguous-route-over-two-enum-ordinals",
    "conformance/type6-pos-variants-belong-to-their-enum"
  ],
  "checks": ["proof"]
}
```

[active]: ../../../spec/kernel-spec.md
[draft]: ../../../spec/next/kernel-spec.md
[appendix]: ../../../spec/next/kernel-appendix.md
[resolver]: https://github.com/Ming-Research/Whitefoot/blob/28f5a12750d56eadabeaec7f9f47b0db34a396da/compiler/src/resolution/engine.rs#L702
[ordinal]: https://github.com/Ming-Research/Whitefoot/blob/28f5a12750d56eadabeaec7f9f47b0db34a396da/compiler/src/semantic/check/ensures.rs#L3453
[sources]: https://github.com/Ming-Research/Whitefoot/tree/28f5a12750d56eadabeaec7f9f47b0db34a396da/proof/Fixtures/RouteAmbiguityCases
[rust-probe]: https://github.com/Ming-Research/Whitefoot/blob/28f5a12750d56eadabeaec7f9f47b0db34a396da/compiler/src/driver/draft_rules/tests.rs#L48
[lean-probe]: https://github.com/Ming-Research/Whitefoot/blob/28f5a12750d56eadabeaec7f9f47b0db34a396da/proof/Fixtures/RouteAmbiguity.lean
[first-job]: https://github.com/Ming-Research/Whitefoot/actions/runs/49781932887/job/153367111999
[probe-revision]: https://github.com/Ming-Research/Whitefoot/commit/28f5a12750d56eadabeaec7f9f47b0db34a396da
[rust-job]: https://github.com/Ming-Research/Whitefoot/actions/runs/49787306837/job/153385592116
[lean-job]: https://github.com/Ming-Research/Whitefoot/actions/runs/49787306837/job/153385592211
