# The first case of automatic overlap in Lean: research

[Overview](DESIGN.md) · [The first concurrent case](FIRST-CASE.md) · [Part L12's proofs](../spec-redesign/LEAN-L12-PROOF.md)

This record belongs to item #1220. The item asks for one real program with
an automatic overlap, two members that write disjoint places, carried in
Lean from the acceptance judgment through the machine to its top-level
conclusions, as [FIRST-CASE.md](FIRST-CASE.md) did for the first concurrent
program. The sections up to [What the owner chose](#what-the-owner-chose)
are the research before the plan, on 2026-12-15, against main `f1b778535`;
[The statements of part 1](#the-statements-of-part-1) records what the
first part of the work added, and its table which statements #1227 and
#1228 have since proved. [The statements of #1229](#the-statements-of-1229)
cover a first member that loops. [The general statements on the
case](#the-general-statements-on-the-case-1230-research) records #1230's
check of the two trees of part L12 on the case, and [the per-machine
premises](#the-per-machine-premises-1259) #1259's proofs of their
per-machine premises there. Each line says whether it
was run in CI, proved, read from the source, or inferred.

## The candidate program

```
fn store(slot: &u64, value: u64) -> result: unit writes(slot) {
  set slot^ = value;
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let left = 0_u64;
  let right = 0_u64;
  store(slot: &left, value: 3_u64);
  store(slot: &right, value: 5_u64);
  let sum = left +wrap right;
  if sum == 8_u64 {
    return std::process::exit_status(code: 0_u8);
  }
  return std::process::exit_status(code: 1_u8);
}
```

Part 1 added it to the corpus as
[par1-pos-two-calls-write-two-bindings.wf](../../../tests/conformance/cases/par1-pos-two-calls-write-two-bindings.wf).
Before it the corpus had one positive case of PAR-1 that runs,
[par1-pos-a-view-argument-is-a-footprint-on-its-origin.wf](../../../tests/conformance/cases/par1-pos-a-view-argument-is-a-footprint-on-its-origin.wf).
The table compares the two against what the Lean rows
(`proof/Whitefoot/Rows.lean`) ran at the time of the research.

| | The candidate above | The corpus case |
| --- | --- | --- |
| The compiler permits the pair of calls | run: `PAR permitted   pair.wf:9  pair(store, store)  eligible` | run: a `PAR permitted` line names `pair(fill, fill)` |
| Rows the model lacks | the overlap site only | the overlap site; range formation (`&left[0_u64..2_u64]`, which `withSteps` ends with "a run of elements waits for part L4") |
| Library calls to stand in for | none | `array_filled`, `slots_from_array` (#766); inferred: the release of both runs at each return, since a return that leaves a value whose release does work is not defined |
| A member's obligations | none: `store` has no requirement and no partial operation | `requires 2_u64 <= destination^.len`, which part L9 does not yet derive on a source, so a stand-in would assert it |
| The substituted write path | the borrowed binding, read from the call | the run a bound range reference was formed over, which needs the selection of part L4 |

The other programs with automatic overlap, under `tests/programs/parallel/`
and `tests/programs/compute/`, use boxes, matches on references, host
output and loops over runs, none of which the rows run.

## Question, comparison and criterion

`found` of this item's work asked, before any probe ran: can the kernel walk
every interleaving of the chosen program under the choice that takes its
site, and under the one that overlaps nothing? Criterion, the relay's
(FIRST-CASE.md): at most 20 000 machines and a kernel check of at most
60 s; otherwise the evidence falls back to a native walk.

## What the probes gave

Four temporary probes ran in CI and were removed. The first is commit
`3c95de9a1` of this item's branch (fast workflow run 49531485340), the
second commit `0ecf6a048` (run 49532713483), the third commit `7ce5f592a`
(run 49536812949), on [the variant below](#the-variant-whose-first-member-never-returns),
the fourth commit `bc4717e10` (run 49538289721), on
[the two controls below](#two-controls-the-judgment-must-refuse). A fifth,
commit `122c98e51` (run 49541640341), printed
[each program's whole ledger](#the-whole-ledgers).

- **The compiler** (three tests of `compiler/src/driver/tests.rs`, all
  passed): the candidate compiles, its ledger holds the line above, and the
  corpus case's ledger permits its pair too.
- **The rows as they are** run the candidate in order to status 0 (a
  `#guard`): every construct but the site is already there.
- **A site.** The probe wrapped the code so that the row at the first call
  statement evaluates both calls' arguments and ends with `Control.overlap`
  of the two callees' entries, as the hand-written fixtures of
  `Fixtures/Concurrency.lean` do. With it, both choices end with status 0.
- **The size.** Overlapping nothing: 11 machines, one final, the longest
  execution 10 steps. Taking the site: 46 machines, 6 finals, the longest
  execution 11 steps, no stuck strand, no final with a race.
- **The kernel.** `decide +kernel` proved the walk under each choice over a
  literal tree (`lit%`), with these tests: at each machine no strand is
  stuck and the history is empty before the end and the code-without-site's
  after it; at each final the status is 0, the trace has no race, and the
  store (root by root), the end and the projected history equal those of
  the final machine of the code without a site. The `proof` job took 87 s
  with both walks and 84 s without them; which builds each run restored is
  not recorded, so this bounds the walks' cost only loosely.
- **The overlap shows.** Taking the site, some machine holds 5 in `right`
  while `left` still holds 0; no machine of the other choice does (two
  `#guard`s).

The criterion is met with a wide margin, so the statements can be kernel
theorems.

**On the corrected rows (#1942).** The rows now give a call's `unit` result a
binding and a release, and hold a return's result while the edge releases.
The walk that takes the site passes 1934 machines with 252 ends, its longest
execution 17 steps. The one that overlaps nothing passes 18, and the code
without a site 17. `overlapCaseParams` lists no release on an edge that leaves
a scope: every binding of the case holds a `u64` or `unit`, whose release has
no other effect. With those releases listed, the walk that takes the site
passes 40 328 machines, over the criterion's 20 000 (both counts by a
temporary probe, commit `9889cc9b3`, run 51506434873). So these statements
are not about code that lists every release the realization asks for;
realizing overlapped calls is #1890's.

## Findings

These findings describe the original probe, before the
[member rows](#the-integrated-rows) and the
[host's termination](#the-hosts-termination-494).

1. **The original site evaluated every member's operands before any member ran.**
   Its row supplied `Control.overlap` with the callees' entries and argument
   values under either choice. PAR-1 counts argument evaluations in each
   member's footprint. `PermissionKeepsInOrder` compares two choices of one
   code and could miss a difference from the source common to both choices.
   The first case therefore also compares both choices with the code
   without sites. [The member rows of #1231](#the-integrated-rows) address
   this finding for argument evaluation in general.
2. **A source program makes one host event.** The rows end no row with
   `host`, `hostNow`, `input` or `endExecution` (source reading of
   `Rows.lean`); the only host event of a source program is the end of the
   execution. The statement about the external history at every prefix is
   then true and thin for any source program on main: nothing before the
   end, the same end. Members that make host effects wait for #494.
3. **No member of the candidate fails to return.** Every final machine the
   walks pass has ended with status 0, after the join of both members. On
   main's machine a final machine with a member that has not completed needs
   a stuck member, exhaustion, or an end of the execution while members run
   (source reading of `stepStrand`), and the candidate has none of them. A
   member can also loop forever. A loop that keeps writing grows the trace
   and the strand's step count without bound. The comparison for that
   variant uses `StepsIgnoreTraceAndCounts` to set aside internal events
   and step counts under the no-exhaustion premise
   ([the statements of #1229](#the-statements-of-1229)).
4. **The kernel proof of this program uses no lemma of the two trees.** The
   walk decides every interleaving of 46 machines; the exchange, serial and
   reordering lemmas (#918) and the member lemmas (#1031) are needed for
   every program, not for this one. What this case can give the trees is
   each of their statements decided on a source program under both choices,
   and which of them its executions reach at all: it has no accumulated
   cell, no nested site, no object and no certificate.
5. **The walk lemmas stop at an overlap site.** `envFree` is false where a
   row ends with `Control.overlap`, since the step reads the
   implementation's choice. A program with sites needs the lemma that two
   environments which choose alike at the sites a walk reaches give the same
   walk, and one walk for each choice.

## Where a member gets a reference argument (#1231)

The first finding separates the order of argument evaluation from the
permission to overlap. Moving evaluation into a member raises a second
question. Can the member forward a reference it reads without acquiring
the target at launch? In
[`OverlapArguments.lean`](../../../proof/Fixtures/OverlapArguments.lean)
both calls pass `p`, which holds a reference to `x`. In the second program
`p` is a parameter of a different activation from the one that owns `x`.
There is no name for `x` in the activation that reaches the site.

Compare the plain source, the site's two choices and a member given
only the place of `p`. Check that the judgment derives each site, both
callees receive the original target, each member makes its own read of
the correct binding, and both the actual and the isolated rows have
local sources. The plain source makes both reads in the root context.

Test whether the source of a passed reference can be the whole binding
read by the row. Require the exact value in the pre-row store and a plain
read of a binding the frame may name. Reject this approach if it admits
an unrelated target, a missing or nonlocal read, or a value supplied by
the row's own write. It must also derive the existing origin guarantee
for every selected place from the pre-row invariant, including every
element and the base of a range.

### What the trials established

The temporary `Trial` in `proof/Fixtures/OverlapArguments.lean` at
`6788c05f8` ran the same source on the machine in
[`Interpreter.lean`](../../../proof/Whitefoot/Interpreter.lean).
Its site gave each member the statement position, the caller's activation
and private references to the caller's bindings named by the statement.
It obtained the names from the `pbase` nodes and the scope at the position.
No value of a binding went into this list. Both choices launched the
list in source order. The member executed the ordinary call row with the
caller's activation for place selection, under the member's own origin.
The position lookup redirected an existing successor to a member return.
The callee's entry and the operand evaluator stayed the ordinary ones
([`Rows.lean`](../../../proof/Whitefoot/Rows.lean), `sourceRowWith`).

| Revision and fast proof run | Result of the comparison |
| --- | --- |
| `2ba59910c`, [49673435623](https://github.com/Ming-Research/Whitefoot/actions/runs/49673435623) | Both forwarding programs delivered `x` twice with the right read origins in the trial. Adding locality to the same four walks failed. Both walks checking the premises on the local forwarding case and both direct checks of valid reference sources failed too. |
| `38a09e889`, [49673432017](https://github.com/Ming-Research/Whitefoot/actions/runs/49673432017) | Changed only the source check and its proofs. All eight failures above disappeared. The original three forced-site failures and four read-origin failures in the existing model remained. |
| `5d8e196e7`, [49675009684](https://github.com/Ming-Research/Whitefoot/actions/runs/49675009684) | The trial passed the taken first case's kernel walk with `premisesAt` and the consumption checks. Gathering the looping variant under the taken choice did not finish within 50 states. |
| `6788c05f8`, [49676210976](https://github.com/Ming-Research/Whitefoot/actions/runs/49676210976) | The trial gathered 7 states in order and 52 taken. The kernel checked closure at 52 with `checkedAt`, no end and a possible next step. The extended schedule completed the second member. All trial guards passed. The existing model failed the three forced-site, four read-origin, three delayed-read and three consumption guards. |

Each run's `proof-build-cached-wide` exited 1. These are comparisons of
individual guards and proofs in failing builds. The trial and its library
changes were removed after the comparison. The source and locality
controls remain for the implementation. The full looping statement also
requires the starter and history checks in
[`OverlapStall.lean`](../../../proof/Whitefoot/OverlapStall.lean).

### Why the target has a source

`LocalTo` in [`Concurrency.lean`](../../../proof/Whitefoot/Concurrency.lean)
can establish that the member may read the caller's binding `p`. That
binding cannot cover `x` because the roots differ. The trial changed
the source required for a passed value in `RowSources`. For a call with
no destination in the first activation of a recorded member, check for
a plain read of a whole binding. Require the binding's first entry in
the pre-row store (`Store.root?`) to hold the exact reference passed,
and no write or consumption of that root anywhere in the row. For a
range this compares the base and the entire ordered list of elements.
The binding must pass the same `LocalTo` check as every other access.
Without that evidence each selected place still needs its direct
source. This rule grants no access to the target in the forwarding row.

The proof at `38a09e889` is `Roots.passed` in
`proof/Whitefoot/ConcurrencyProof/MemberLineage/Locality.lean`.
`Roots.localTo` puts the binding's origin on the path to the member.
`Roots.lookup` puts each selected place's origin on the path to the
binding. Composition by `Local.extend` gives `rowQuiet` its original
conclusion for every place the value selects. The check uses only
the pre-row store. The premises for accesses, newly bound references,
control destinations, handles and copies stay intact. Both the actual
and isolated checks use `rowSourcesB` in
[`PremiseForms.lean`](../../../proof/Whitefoot/PremiseForms.lean).
The controls include a missing read, a read of an inaccessible binding
holding the same reference, a changed target, a new reference supplied
by the row itself and a changed range. The nested case checks locality
and execution only. The source view's `siteDenotes` identifies bindings
of the entry's first activation.

### Choice and limits

Keeping eager evaluation would save a call and a return per member.
The delayed-read program shows what a proof of that option would have
to account for even on a derived site. In run 49673435623, after eight
steps in order the source and the trial had no read of the independent
argument, while the existing site had a read by the starter. The first
call loops. These are internal accesses. The comparison establishes no
different observable result for a permitted program. The consumption
control forces a site with a `nocopy` argument beyond the scalar boundary
of the provisional judgment. The other forced site, refused for the
read of `right`, left 1 in `left` in order in the trial. Taken, it
admitted both 0 and 1 and every final had a race (run 49676210976).

### The integrated rows

In [`SourceSites.lean`](../../../proof/Whitefoot/SourceSites.lean) each
member now starts at the position of its statement. Its entry carries the
caller's activation. The private bindings name only distinct roots resolved
in that statement's scope. The row runs the source's own argument evaluator
at the member's step. Its successor returns from the member, and the
starter resumes after the last statement once all members have returned.
The locality check and `Roots.passed` above apply to this path.

[`SourceArguments.lean`](../../../proof/Whitefoot/SourceArguments.lean)
states `SourceSiteArguments` for every successful launch. The launch
leaves the store and event prefix intact. Both choices give the member
frames the source positions in order. At each such position the member
and ordinary rows agree for every current store, reach and event prefix.
They either fail for the same reason or produce the same store, ordered
events, callee and named arguments, with the member's own return point.
The proof uses the same induction on operands as the proofs for starts
and accumulated cells. It assumes neither stability across intervening
calls nor that every member returns. Equivalence of complete executions
for arbitrary programs remains a separate question.

On the original model at `e14bbebc6`,
[run 49679813623](https://github.com/Ming-Research/Whitefoot/actions/runs/49679813623/job/153025799597)
failed 16 guards, including a shadowed binding used twice beside a
literal-only call. On the integrated rows at `4bd96a190`,
[run 49679818020](https://github.com/Ming-Research/Whitefoot/actions/runs/49679818020/job/153025814478)
passed those guards and checked the returning and looping proofs. The
build failed on the two old closure sizes and the old expectation that
the forced operand-read control met the simulation premises.
At `c76ae3adb`,
[run 49683106852](https://github.com/Ming-Research/Whitefoot/actions/runs/49683106852/job/153037347398)
passed the full `proof` check with `SourceSiteArguments`, both exact
closure sizes and the independent check that every final of the forced
overlap races. The positive simulation checks still pass on the permitted
pair.

## The variant whose first member never returns

```
fn spin(slot: &u64, value: u64) -> result: unit writes(slot) {
  loop {
    set slot^ = value;
  }
}
```

`main` is the candidate's with its first call `spin(slot: &left, value:
3_u64)`, and `store` stays for the second. The third probe ran two tests on
it, both passed: the compiler accepts it, and its ledger holds
`PAR permitted   stall.wf:15  pair(spin, store)  eligible`. The same
function with `return unit;` written after the loop is rejected under FN-1
(`UnreachableStatement`, the probe's other two tests), so the body ends
with the loop. The permanent test
`the_first_overlap_case_variant_whose_first_call_never_returns_is_permitted`
in `compiler/src/driver/tests/overlap_first_case.rs` checks acceptance and
the [whole ledger](#the-whole-ledgers) under the name `stall.wf`. It passed
in [run 49617039184](https://github.com/Ming-Research/Whitefoot/actions/runs/49617039184)
before the proof of the step lemma.

## Two controls the judgment must refuse

Both are the candidate with its two calls changed, and the compiler accepts
both and denies their pair (the fourth probe; two tests passed, and a third
printed the lines):

- both calls write one binding, `store(slot: &left, value: 3_u64);
  store(slot: &left, value: 5_u64);`:
  `PAR denied      twin.wf:9  pair(store, store)  condition 1: the write of s1 overlaps the write of s2 at &left vs &left`;
- the later call's value operand reads the binding the earlier call writes,
  `store(slot: &right, value: 1_u64); store(slot: &left, value: right);`:
  `PAR denied      twin.wf:9  pair(store, store)  condition 1: the write of s1 overlaps the operand read of s2 at &right vs right`.

The second is the one finding 1 makes necessary. A member's accesses are
its rows' parallel-footprint column, its own operand evaluations included,
and its calls' effect rows (PAR-1). A derivation that read only the callee's
row would see a write of `right` and a write of `left`, find them disjoint
and form a site. Taking it could read the old value of `right` and store
it in `left` where the source stores 1. So the views of the first case are read from the
whole statement: for each node, the own accesses of the construct-table row
its form selects (`constructTable` and `TableAccess.footprint` of
`proof/Whitefoot/Constructs.lean`), then the callee's row; a node the
derivation does not resolve gives an access with no place, which overlaps
every place. Part 1 wrote that derivation (`treeAccesses` of
`proof/Whitefoot/SourceSites.lean`); what it says of the two controls is in
[the statement table](#the-statements-of-part-1).

## The whole ledgers

The fifth probe printed the compiler's whole permission ledger of each
program, under the name `p.wf` (four tests that fail by design).

The candidate:

```
PAR chain       p.wf:7  run(a let statement, a let statement)  2 members through line 8
PAR permitted   p.wf:8  pair(a let statement, store)  eligible
PAR permitted   p.wf:9  pair(store, store)  eligible
PAR chain       p.wf:9  run(store, store)  2 members through line 10
PAR denied      p.wf:10  pair(store, a let statement)  condition 1: the write of s1 overlaps the operand read of s2 at &right vs let sum = left +wrap right;
```

The control whose calls write one binding:

```
PAR chain       p.wf:7  run(a let statement, a let statement)  2 members through line 8
PAR permitted   p.wf:8  pair(a let statement, store)  eligible
PAR denied      p.wf:9  pair(store, store)  condition 1: the write of s1 overlaps the write of s2 at &left vs &left
PAR denied      p.wf:10  pair(store, a let statement)  condition 1: the write of s1 overlaps the operand read of s2 at &left vs let sum = left +wrap right;
```

The control whose later operand reads what the earlier call writes:

```
PAR chain       p.wf:7  run(a let statement, a let statement)  2 members through line 8
PAR denied      p.wf:8  pair(a let statement, store)  condition 1: the write of s1 overlaps the write of s2 at let right = 0_u64; vs &right
PAR denied      p.wf:9  pair(store, store)  condition 1: the write of s1 overlaps the operand read of s2 at &right vs right
PAR denied      p.wf:10  pair(store, a let statement)  condition 1: the write of s1 overlaps the operand read of s2 at &left vs let sum = left +wrap right;
```

The variant:

```
PAR chain       p.wf:13  run(a let statement, a let statement)  2 members through line 14
PAR permitted   p.wf:14  pair(a let statement, spin)  eligible
PAR permitted   p.wf:15  pair(spin, store)  eligible
PAR chain       p.wf:15  run(spin, store)  2 members through line 16
PAR denied      p.wf:16  pair(store, a let statement)  condition 1: the write of s1 overlaps the operand read of s2 at &right vs let sum = left +wrap right;
```

So the compiler permits more of the candidate than its pair of calls: the
two `let` statements are a run, and `let right` may overlap the first
call. PAR-1's members are statements. The derivation in `SourceSites.lean`
selects only call statements. The first case's statements cover the two
choices at the site of its two calls. Overlaps involving a declaration
remain outside them.

## What the owner chose

On 2026-12-15 the owner took three options of this item's questions: the
candidate above is the program; the comparison for a member that does not
return is proved on the variant above, by the lemma of finding 3; and the
work is cut into five parts joined by their statements, of which this
item's work does the first:

1. the statements and the shared interface: the program in the corpus, the
   sites derived from the permission judgment, the lemma of finding 5, and
   every statement about the candidate as an open row with a run of its
   own;
2. the proofs of acceptance and permission;
3. the walks and the statements about results and the external history;
4. the variant, the lemma of finding 3 and the comparison for a member that
   does not return;
5. the general statements of part L12 and the statements of the trees of
   #918 and #1031, decided and where possible proved on the candidate.

The parts after the first are items #1227 (acceptance and permission),
#1228 (the walks, statements 1 and 2), #1229 (a member that does not
return), #1230 (the general statements on the candidate) and #1231 (a
site's argument evaluation and the in-order execution, finding 1 in
general). The same day the owner also chose to keep the program as it is:
the statements speak of the choice at the site of its two calls, and the
overlaps PAR-1 permits of its `let` statements
([the whole ledgers](#the-whole-ledgers)) are outside them.

## The statements of part 1

Part 1 added the case to the corpus with three compiler tests that pin its
ledger and its controls' (`compiler/src/driver/tests/overlap_first_case.rs`);
the derivation of sites from the judgment
(`proof/Whitefoot/SourceSites.lean`); the lemma of finding 5
(`reaches_choice` and `walk_safe_choice` of
`proof/Whitefoot/WalkChoice.lean`), with its use on a hand-written code with a site
(`twoWrites_never_stuck`, `proof/Fixtures/Walk.lean`); and the statements
(`proof/Whitefoot/OverlapCase.lean`), each registered as open, with a run of its own in
`proof/Fixtures/OverlapCase.lean`. A run of a statement about executions
walks every interleaving of the code with its site natively, to 20 steps,
under the choice that takes the site and under the one that overlaps
nothing. The kernel also walked the code under each choice with the test
`walk_safe_choice` reads at each machine (`checkedAt`), and from the two
walks proved for every environment that no machine an execution reaches has
a stuck strand (`overlapCase_never_stuck`); #1228 replaced these with walks
that add the statements' tests ([the statements of #1228](#the-statements-of-1228)).
The kernel's walks of another hand-written code with a site,
`localWrite`, whose members write the two parts of one binding, failed the
proof check twice while the same walks evaluated natively passed (fast runs
49596797845 and 49598339254 against 49596792848), so a native pass alone
does not show that the kernel finishes a walk.

| Statement | Row | Proved by | Run |
| --- | --- | --- | --- |
| `OverlapCaseParses` | `OverlapCaseParses L14 proved overlapCaseParses` | #1227, proved | the case as a literal record whose facts the kernel checks (`OverlapCaseProof/Parses.lean`); `lake exe runs` compares the file's bytes with the literal. Both controls' lines derive their literal trees by the same route (`sameBindingParses`, `operandReadParses`), and each byte literal is its lines' bytes (`*Bytes_lines`, `OverlapCaseProof/Judged.lean`) |
| `OverlapCaseAccepted` | `OverlapCaseAccepted L14 proved overlapCaseAccepted` | #1227, proved | the kernel computes GIVE-1's failures and chapter 12's rejections, none |
| `OverlapCaseSites` | `OverlapCaseSites L14 proved overlapCaseSites_derived` | #1227, proved | the kernel evaluates `sitesOf` of the case |
| `OverlapCasePermitted` | `OverlapCasePermitted L14 proved overlapCasePermitted` | #1227, proved | the kernel evaluates the judgment of the run; a guard that the views are exactly one write of `left` and one of `right` |
| `OverlapCaseSameBindingRefused` | `OverlapCaseSameBindingRefused L14 proved overlapCaseSameBindingRefused` | #1227, proved | the kernel evaluates `sitesOf` of the control; a guard that a site forced onto it does not end as the source in order does |
| `OverlapCaseOperandReadRefused` | `OverlapCaseOperandReadRefused L14 proved overlapCaseOperandReadRefused` | #1227, proved | the kernel evaluates `sitesOf` of the control; guards that the later call's views are exactly a write of `left` and a read of `right`, and that a site forced onto it ends with 0 in `left`, where the source in order leaves 1 |
| `OverlapCaseSeparationSound` | `OverlapCaseSeparationSound L14 proved overlapCaseSeparationSound` | #1227, proved | for every code with sites from a source (`siteCode_separationSound`, `SourceSitesProof.lean`): the judgment separates no binding from itself where the statement that is the member accesses it at once (`SitePlace.direct`), and two bindings of different names do not overlap |
| `OverlapCasePermittedChoice` | `OverlapCasePermittedChoice L14 proved overlapCasePermittedChoice` | #1227, proved | from its form for every code with sites (`siteCode_permittedChoice`), given each site's view is permitted, which the kernel evaluates for the case's one site |
| `OverlapCaseSafe` | `OverlapCaseSafe L14 proved overlapCaseSafe` | #1228, proved | the two walks: no strand stuck and no race at any machine, every interleaving ends within 20 steps; by the kernel, the walk under each choice with `walk_safe_choice`'s test (`overlapCase_walk_inOrder`, `overlapCase_walk_taken`), and from the two, for every environment, that no reachable machine has a stuck strand (`overlapCase_never_stuck`, a part of the statement) |
| `OverlapCaseEnds` | `OverlapCaseEnds L14 proved overlapCaseEnds` | #1228, proved; of executions the host did not end since #494 | the two walks: every final machine has ended with status 0 |
| `OverlapCaseKeepsInOrder` | `OverlapCaseKeepsInOrder L14 proved overlapCaseKeepsInOrder` | #1228, proved; of executions the host did not end since #494 | the two walks: every final machine has the store, end and projected history of the source's in-order end; the walk of the code without a site: every execution ends there |
| `OverlapCaseKeepsInOrderOneCode` | `OverlapCaseKeepsInOrderOneCode L14 proved overlapCaseKeepsInOrderOneCode` | #1228, proved; of executions the host did not end since #494 | the two walks, whose finals are all alike the same in-order end |
| `OverlapCaseHostHistory` | `OverlapCaseHostHistory L14 proved overlapCaseHostHistory` | #1228, proved; of every execution, the host's terminations included, since #494 | the two walks: before the end every history is empty, and the end and its history are the in-order end's |
| `OverlapCaseMembersReturn` | `OverlapCaseMembersReturn L14 proved overlapCaseMembersReturn` | #1228, proved; of executions the host did not end since #494 | the two walks: every final machine has every taken member completed |
| `OverlapCaseOverlapShows` | `OverlapCaseOverlapShows L14 proved overlapCaseOverlapShows` | #1228, proved | two guards to 20 steps: some machine under the choice that takes the site holds 5 in `right` and 0 in `left`, and no machine of the code without a site does under the choice that overlaps nothing; that it reads no choice at all is inferred from its rows, which build no site |

The run column of the rows #1228 proved says what part 1 ran; #1228 removed
those runs, which [its proofs](#the-statements-of-1228) cover. The run
column of the rows #1227 proved says how each is proved; #1227 removed the
fixture's runs that each of its statements now states, and kept those that
check more than a statement says (the views, the forced sites).

#1230 reads `OverlapCaseSeparationSound` and `OverlapCasePermittedChoice`
as the premises of part L12's statements at this code; both hold, as
`SourceSitesProof.lean` proves, of every code with sites from a source, the
second once each site's own view is permitted. The
[proofs of #1229](#the-statements-of-1229) replace part 1's native checks
of the variant's site, absence of stuck strands within 12 steps and
completion of the later member on one schedule.

### Premises

| Premise | How it is settled | Class |
| --- | --- | --- |
| The literal bytes are the file's | `lake exe runs` | run |
| Judgment and execution read one program | by definition: both read `overlapCaseSource` | definition |
| The literal site is the one the judgment derives | `OverlapCaseSites` | proved (`overlapCaseSites_derived`) |
| A member's views are what its statement reads and writes, its arguments' evaluation and its callee's effect row at its actuals included | the rules of `treeAccesses` over the construct table (`Constructs.lean`); the guards on both programs' views | source reading and run |
| Two places are compared only by the path judgment of `Places.lean` | `siteSeparate` calls `overlapsR` | source reading |
| Each member evaluates its own arguments as in the source | `SourceSiteArguments` in `SourceArguments.lean` | proved for source sites (#1231) |
| A callee's body does only what its effect row says | the walks run the bodies | run on this case. The general statement `CallRowComposes` in [CallStatements.lean](../../../proof/Whitefoot/CallStatements.lean) is proved from the covers of a step's accesses and of what a call writes after its row. |
| Every execution under an environment that chooses alike at the walked site reaches a machine the walk reaches, or the host's termination of one, the walk's environment naming no termination | `reaches_choice`, `walk_safe_choice` | proved |
| The case's walks meet that lemma's hypotheses: no row reads an input, no step takes more than one host effect, and a site row reads only the key `([], 0)` | the kernel's walks `overlapCase_walk_inOrder` and `overlapCase_walk_taken` (`proof/Whitefoot/OverlapCaseWalk.lean`), whose test at each machine includes `checkedAt` | proved |
| An execution the host did not end, but that ended, ran under an environment that does not terminate before the end, and under such an environment every execution of a walk is one | `notTerminates_of_end`, `reaches_lift` (`proof/Whitefoot/WalkTests.lean`), with the walks' test `hostAtEnd`: no host effect before the end, one at the step that ends | proved |

The rows run with the first concurrent case's stand-ins
([FIRST-CASE.md](FIRST-CASE.md#values-that-stand-in-for-later-parts)), and
the judgment with three of its own, each named in its doc comment in
`SourceSites.lean`: a call's obligations are proved when its callee has no
contract and no argument selects a step (part L9); its boundary nodes are
none when every parameter and result type of its callee is a scalar
(part L3); and every type's cells are empty, so `overlapsR` answers from the
roots and paths alone.

## The statements of #1228

#1228 proved the seven statements about the case's executions
(`proof/Whitefoot/OverlapCaseResults.lean`) from four kernel computations
(`proof/Whitefoot/OverlapCaseWalk.lean`), all to 20 steps:

- the walk of the code with its site under the choice that overlaps nothing
  and under the one that takes the site. At each machine it tests
  `checkedAt` and that the end and external history are those of a machine
  the source in order reaches. At each machine where no strand has a step it
  tests status 0, no race by `racesE`, the store, end and projected history
  of the end of one run of the source in order (`endsAlike`), and every taken
  member completed (`membersCompleteTest`);
- the walk of the source in order. At each machine it tests `checked` and
  that `left` and `right` do not hold 0 and 5; at each end, status 0 and
  `endsAlike` the same run's end;
- the search, under the choice that takes the site, for a machine holding 5
  in `right` and 0 in `left` (`anyWithin`).

`walk_safe_choice` carries the first two to every environment, since every
environment chooses one of the two at the site's key, and `walk_safe` carries
the third. Two ends each alike the one run's end are alike each other
(`endsAlike_alike`). The race clause of `OverlapCaseSafe` goes from a
machine to an end it reaches, as `firstCaseSafe` does. The tests and their
soundness lemmas that hold of any code, `sameStoreTest`,
`membersCompleteTest`, `endsAlike` and `anyWithin`, are in
`proof/Whitefoot/WalkTests.lean`.

### The host's termination (#494)

#494 gave the machine the host's termination of the execution [HOST-2]: the
environment names after how many host effects the host terminates, and with
what status, possibly before any. The case makes no host effect before its
end, so under an environment that names 0 the host may terminate it at any
step. Four of the seven statements were then false: `OverlapCaseEnds` (the
status is the host's), `OverlapCaseMembersReturn` (neither member need have
run) and both forms of `OverlapCaseKeepsInOrder`: the host may terminate an
execution that has taken the site after the later call wrote 5 to `right`
and before the earlier call wrote `left`, a store no execution of the source
in order holds (`OverlapCaseOverlapShows`). So the store at a termination is
not in general a store some in-order execution passes through. The
architect chose for the owner, on 2026-12-15, that these four speak only of
executions the host did not end, as the first case's do
([FIRST-CASE.md](FIRST-CASE.md)), and that the other three keep their text; `OverlapCaseHostHistory` speaks of every
execution, the host's terminations included, whose end and history are those
of the host's termination of the source in order at its start.

The walks still run under environments that name no termination, and test at
each machine also that no strand's next step takes a host effect unless it
ends the execution, and that one takes it (`hostAtEnd`), and, for the code
with its site, that the host has not ended it. An execution that ends
without the host ending it took that one host effect at the first place of
the order of host effects, so its environment does not terminate there
(`notTerminates_of_end`); under such an environment every execution of a walk
is an execution (`reaches_lift`), which gives each code an end alike the
in-order end. A machine an execution reaches is a walked one or the host's
termination of one (`walk_safe_choice`), which has taken no host effect and
holds no host event, so it ends alike the host's termination of the start of
the source in order (`terminateStep_alike`).

The fixture `proof/Fixtures/OverlapCase.lean` keeps a control of the end
test. With the site forced onto the control whose calls both write `left`,
every interleaving ends `endsAlike` that control's own in-order end where
the site is not taken, and not where it is: some interleaving leaves 3 in
`left`. The test therefore tells an overlap's result from that of another
program. For the later call that reads `right`, the original forced site
differed from the source under both choices (finding 1). With member rows,
declining leaves 1 in `left` as in the source. Taking the site admits both
0 and 1, and the walk checks a race at every final.

The same fixture runs the host's termination under the choice that takes the
site and a host that terminates after no host effect with status 7: some
execution ends with that status, one with a taken member not completed, and
one with `right` holding 5 while `left` holds 0; under the same choice with
no termination, no machine within 20 steps is one the host ended.

## The statements of #1229

The variant uses the [same parameters](#premises) as the returning case.
The source in `proof/Whitefoot/OverlapStall.lean` comes from the literal
tree of `overlapStallLines`. Both the site judgment and the machine read
that source. The compiler test and the Lean literal spell the lines
separately. A native guard checks the literal tree against the syntax
judgment on the Lean lines.

| Statement | Row when written | Theorem | What it proves |
| --- | --- | --- | --- |
| `StepsIgnoreTraceAndCounts` | L1 proved | `stepsIgnoreTraceAndCounts` | For any code, machine and strand, without exhaustion, forgetting before a step preserves its stop or effects and its result after forgetting. |
| `OverlapStallSites` | L14 proved | `overlapStallSites_derived` | PAR-1 derives the one site of the two calls in `main`. |
| `OverlapStallRunsOn` | L14 proved | `overlapStallRunsOn` | With every order open, every reachable machine under either choice that the host has not terminated has no end, no host event and no stuck strand. Some strand can step and the starter has not passed the join. |
| `OverlapStallHostHistory` | L14 proved | `overlapStallHostHistory` | Every prefix has the end and projected host history of a prefix of the source executed in order. The initial machine supplies both where the host has not terminated the prefix, and the source executed in order, terminated by the host at its start, where it has. |
| `OverlapStallLaterMemberRuns` | L14 proved | `overlapStallLaterMemberRuns` | Taking the site allows strand `[1]` to complete with 5 in `right`. Declining it never reaches that value. |

`Machine.forget` in `Forget.lean` keeps the host events in order and
resets each strand's step count. `ForgetProof.lean` proves the step lemma
and its consequence for `stepBy`. Under `Env.unordered` the trusted base
reports no exhaustion. Each checked machine reads no input and the only
choice key it can read is `([], 0)`, so the two closures cover every
`Env` with orders open.

`WalkClosure.lean` checks the start, the test at every gathered machine
and membership of every projected successor. `closes_reaches` then gives
the test at every reachable machine after projection by induction on
`Reaches`. If the host terminated the execution, the test holds at the
machine just before termination. The closures use environments that name
no termination. Each strand step under another environment is also a step
under these environments (`stepBy_choice`). The host produces no outcome
where no strand reads an input, and its termination ends the execution.
The comparison of a terminated prefix uses two further facts the test
checks. No host effect has occurred and the machine records the trace.

The kernel checks both closures. The native guards in
`proof/Fixtures/OverlapStall.lean` originally counted 6 machines in order
and 14 taking the site. With the member call and return rows they check
7 and 52, and with the release of the value an assignment displaces 9
and 117. Fuel bounds the gathering alone. The witness for
the later member uses the original machine. The root initializes the two
bindings and starts the members. The first calls `spin`, enters the loop
and writes once. The second calls `store`, writes, releases the value it
displaced and returns from both frames (`stallSchedule`, `stepsAlong_reaches`).

The returning case supplies a control under both choices. The root reaches
the sum before the execution ends. The closure with `starterHeld` fails
there and with the same fuel and an always-true test it closes. Another
control reports exhaustion after one step. Resetting the counts then
allows a step where the original machine stops. The guards, theorem table
and axiom check passed in [run 49654682023](https://github.com/Ming-Research/Whitefoot/actions/runs/49654682023/job/152936671410).

The variant's races are outside these statements. Forgetting discards
the access events needed to compare them. With the host's steps (#494) the
host may terminate the variant at any step, a member running among them
[HOST-2]. `OverlapStallHostHistory` compares that execution's end and
history with the source executed in order, which the host terminates at its
start; `OverlapStallRunsOn` takes the premise that the host has not
terminated the prefix, as the returning case's statements of its ends do
([above](#the-hosts-termination-494)). A guard of
`proof/Fixtures/OverlapStall.lean` runs such a prefix: under the choice that
takes the site and a host that terminates after no host effect with status
7, some prefix the host ended has that status and a taken member not
completed. `NonCompletingIteration` in
`proof/Whitefoot/Concurrency.lean` requires a final machine that the host
did not terminate and that is not settled (`Machine.Settled`). The looping
variant has a final machine only where the host terminated it.

## The general statements on the case (#1230): research

#1230 checks the statements of the two trees of part L12, #918 (results of
an overlap are the in-order ones) and #1031 (a taken member is never
stuck), on the case, and asks which of them the case reaches. The section
up to [the split](#the-split) is the research before its plan, on
2026-12-15, against main `22dff8d60` (both #1227 and #1228 merged);
[What the work added](#what-the-work-added) records the work itself. Each
line says whether it was run in CI, proved, read from the source, or
inferred.

### What the deciders were

Read from the source: `proof/Fixtures/ConcurrencyLemmas.lean` decides
#918's statements (`exchangesHold`, `readBackHolds`, `piecesHold`,
`inOrderMatched`) and, of #1031's, only the composed statement and its
obligation premise (`takenMembersDefined`, `obligationsSoundB`); the other
#1031 statements had no executable form. Every decider, and the chain it
stands on (`Determinism.lean`, `Concurrency.lean`, `ConcurrencyPremises.lean`,
`ConcurrencyCounterexamples.lean`), took a hand-written `Script`.

### The probes

- Commit `ded4925c8` (fast run 49616899708, failed): the chain made generic
  over `[Code C P] [BEq P]`, the record of sites over any place type
  (`SitesOf Q`, `Sites` kept as the scripts' `SitesOf Path'`), and a file
  of guards on the case. Two faults of the probe, not of the approach: one
  parameter left at the scripts' point type, and the coverage check, which
  requires every fixture file to be imported by `Fixtures.lean`.
- Commit `abcd80f26` (fast run 49631808664, proof job passed in 208 s): the
  same with both fixed. Every existing guard on the scripts still holds, so
  the generic chain decides as the script one did. The guards on the case
  (`proof/Fixtures/OverlapCaseTrees.lean`) all hold; they are listed below.
- Commit `fa87b7208` (fast run 49631806224, proof job passed in 234 s): the
  same plus two kernel walks of the case under the choice that takes the
  site, whose test at each machine is the premises' forms
  (`rowsStayLocalAt`, `handlesCountedAt`, `cellsHoldAt`, `coveredInB`, and
  separately `sitesAtChoice` with the judgment's views). Both passed; the
  file was then removed. The two job times are from different runs with no
  paired base, and recent proof jobs of other works took 247 to 484 s
  (engine timings), so they bound the kernel walks' cost only loosely.

The probe also wrote two deciders for #1031, which the work kept in
`Fixtures/ConcurrencyLemmas.lean` ([What the work added](#what-the-work-added)):
`placeFrameAt` (`MemberPlaceFrame` at the places `placesOf` samples) and
`membersMatched` (at every machine of every execution, every taken member
has a machine of its run alone from its start with the same frames, the same
counts of its origins and the same values at the places its next isolated
step needs: `MemberPrefixesMatch` with the agreement `MemberPlacesStable`
gives).

### What the case gave

Run in CI (`abcd80f26`), every guard below holds:

- the case under the choice that overlaps nothing and under the one that
  takes its site: no stuck strand or race; no machine has an object or a
  pending step; every member's origin is the root's; some member is taken;
  the steps are of the classes rows and sites, never objects;
- the frames and invariants (`framesAndInvariants`) under both choices;
- the exchange (`exchangesHold`) under both choices, with independent pairs
  and repeated reads to compare (both counts nonzero), and the read-back of
  orders (`readBackHolds`);
- the premises' forms (`premisesHold`) under both choices and under orders
  that name the end (`endsIn`); with places that stand for nothing the
  cover fails (`!premisesHold … noPlaces`);
- the three pieces and the three statements at every final of the taken
  choice under orders that name the end (`piecesHold`), and piece 1 (a)
  (`inOrderMatched`);
- `obligationsSoundB` and `takenMembersDefined` under the taken choice, and
  `!obligationsSoundB` with places that stand for nothing;
- `placeFrameAt` at every machine under both choices, and `membersMatched`
  under the taken choice.

Two controls, both forced sites the judgment refuses:

- the control whose calls both write `left`: `piecesHold` is false, because
  every final races and none meets the premises;
- the control whose later call reads `right` originally passed `piecesHold`.
  Both choices read the argument at launch, and comparing them missed the
  difference from the source (finding 1). With member rows, `piecesHold` is
  false. The read now races with its sibling's write, so no final satisfies
  `takenFaithfulB`. The judgment continues to refuse the site.

### Which statements the case reaches

The walks in this table use environments with no host termination.
The [host termination checks](#the-hosts-termination-of-the-premises-494)
also reach finals with incomplete members.

| Tree | Statement | The case reaches it | Decided on the case by |
| --- | --- | --- | --- |
| #918 | `StepsExchange`, `StepsExchangeDiamond`, `AlikeRespectsSteps` | yes: the two members' steps are independent | `exchangesHold` |
| #918 | `OrdersReadBack` | yes, thinly: its one ordered effect is the end | `readBackHolds` |
| #918 | `SerialMatchesInOrder` (a), (b) | yes | `inOrderMatched`; `serialMatchB` in `piecesHold` |
| #918 | `TakenReordersToSerial` | yes | `piecesHold` |
| #918 | `LateStepsLeave` | vacuously: no step is late, since every final has every member completed (`OverlapCaseMembersReturn`) | `piecesHold` (empty late part) |
| #918 | `PermissionKeepsInOrder` | yes | `piecesHold`, `inOrderMatched` |
| #918 | `HostEffectsFollowSharedState` | yes, thinly: one host event, the end (finding 2) | `piecesHold` |
| #918 | `NonCompletingIteration` | No: every final that the host did not terminate is settled (`overlapCaseSettled`). [The looping variant](#the-statements-of-1229) has a final only where the host terminated it. | none |
| #1031 | `MemberPlaceFrame` | yes | `placeFrameAt` |
| #1031 | `MemberLineage`, `MemberObjectPlaces`, `MemberFactsRestrict` | proved for every code | none needed |
| #1031 | `MemberPlaceSources`, `MemberOrdinaryPlaces` (first conjunct), `MemberPlacesStable` (first conjunct) | yes: a member needs its frame's bindings and its next step's places, all bindings | `membersMatched` decides the agreement they compose to, at the places `needsOf` samples, not each part |
| #1031 | `MemberOrdinaryPlaces`, `MemberPlacesStable` (second conjuncts) | no: no member waits at a site of its own | none |
| #1031 | `MemberRowTransfers`, `MemberStepTransfers` | yes, rows only | `membersMatched` with `takenMembersDefined` |
| #1031 | `MemberPendingTransfers` | no: no strand ever has a pending step | none |
| #1031 | `MemberJoinLaunch`, `MemberJoinAvailable`, `MemberJoinReduce`, `MemberJoinReplay`, `MemberJoinOrder`, `MemberJoinTransfers` | no: every site is the root's, so no member starts one | none |
| #1031 | `MemberBirths`, `MemberOtherSteps` | yes | `membersMatched` and `frameRecordsAt` |
| #1031 | `MemberPrefixPositions`, `MemberPrefixesMatch` | yes, ordinary positions only, no suspension | `membersMatched` |
| #1031 | `TakenMemberStepsDefined` | yes | `takenMembersDefined` |

### The premises on the case

| Premise | Where it holds of the case | Route to a proof |
| --- | --- | --- |
| `SeparationSound`, `PermittedChoice` | every code with sites from a source, every environment | proved (#1227: `siteCode_separationSound`, `overlapCasePermittedChoice`); a form that reads a view's place reads `sitePlace?`, which `sitePlace_eq_some_iff` proves equal to `siteDenotes`, the bridge part 2's soundness lemmas cross |
| `Good` (`SafeRuns` and a reached machine) | every environment | proved (#1228: `overlapCaseSafe`) |
| `NoExhaustion` | an environment whose trusted base reports none, the default | by definition |
| `Final`, `MembersComplete` at finals | executions the host did not terminate | With every order open, `overlapCaseEnds` and `overlapCaseMembersReturn` (#1228) prove status 0 and completion. With any orders and no exhaustion, `overlapCaseTakenFinals` and `overlapCaseInOrderFinals` (#1259) prove the corresponding completion and return clauses. |
| `OrdersCover` | no final under orders all open: the end is a host effect, which an empty order does not name; finals under `endsIn` | proved under orders that name one host effect and one end (#1259: `overlapCaseOrdersCover`) |
| `StepsFaithful` (`CoveredIn`, `PositionReadsApart`, `SitesFaithfulIn`, `RowsStayLocalIn`, `HandlesCountedIn`, `FirstFrameTailsIn`, `CopiesUnnamedIn`), `¬ Race` | every reached machine | `overlapCaseStepsFaithful` and `overlapCaseSafe` supply these facts to `overlapCaseTakenFaithful`, which also requires `NoExhaustion`, `OrdersCover` and `¬ HostTerminated`. |
| `ChoiceFaithful` | every execution under a choice that takes no more sites, whatever its orders | proved with `NoExhaustion` (`overlapCaseChoiceFaithful`): the members' facts from `overlapCaseMemberFacts`, and that no strand is stuck from `overlapCaseSafe` by `safeRunsUnderEnv`; both hold under every such environment |
| `Machine.Settled` | every final the host did not terminate | proved with `NoExhaustion` (`overlapCaseSettled`) |
| `ObligationsSound`, `MemberFacts` (`sites`, `resources`) | run at every machine and every isolated run from a taken member's start | proved under every environment (#1259: `overlapCaseObligationsSound`, `overlapCaseMemberFacts`), with no walk of a member's runs alone |
| `CellsLawfulIn`, `CellsAccumulate` | no site lists a cell | proved for every `SiteCode` by `siteCode_cellsLawfulIn` and `siteCode_cellsAccumulate` in [SourceRowsProof.lean](../../../proof/Whitefoot/SourceRowsProof.lean). Only [`siteRow`](../../../proof/Whitefoot/SourceSites.lean) produces an overlap control. `siteRow_finishes` proves that its cell list is empty. |
| `StartArgsAreValues` | no row of the case starts a call | proved for every `SiteCode` by `siteCode_startArgsAreValues`, including programs with `spawn`. The starting row checks that each argument is an owned value [WAIT-3]. The proof covers all points and stores, including those outside the walks. |
| `Rearranged`, `MemberHistory`, `MemberPosition` and the other interface premises | decided above | each is another statement's conclusion; proving it on the case is proving that statement there |

Inferred, from the sizes of the nearest precedents: the soundness lemmas
and walks of the per-machine premises are of the order of
`Fixtures/MemberTransfer.lean`'s proof of `MemberFacts` for a hand-written
code (about 1 100 lines).

### The split

The owner's question `split`, which the architect answered for the owner on
2026-12-15, cut the check into three parts:

1. this item: the deciders made generic, every one run on the case, the
   reach table and the premise table above;
2. a new item: the per-machine premises proved on the case, by a soundness
   lemma from each form to its `Prop` and kernel walks of the case and of
   each taken member's runs alone, taking `StartArgsAreValues` and
   `CellsAccumulate` as hypotheses;
3. a new item: those two premises proved for every code with sites from a
   source, by a lemma over the row builders.

### What the work added

Each line is run in CI or proved; the runs are fast runs of the proof check.

- The five fixture files of the chain decide any code whose points have an
  equality (`[Code C P] [BEq P]`) and views over any place type
  (`SitesOf Q`); their module docs say so. Of the chain's comparisons,
  `Fixtures/ConcurrencyLemmas.lean` keeps one value equality: `heldSame` is
  the structural equality of `Option Held`, and the store and member tests
  are the library's `sameStoreTest` and `membersCompleteTest`
  (`Whitefoot/WalkTests.lean`).
- `Fixtures/ConcurrencyLemmas.lean` holds the two forms for #1031:
  `placeFrameStep` and `placeFrameAt` (`MemberPlaceFrame`), and
  `runsFrom`, `startOf`, `needsOf`, `positionAt`, `membersMatched` and
  `matchedPairs` (`MemberPrefixesMatch` with `MemberPlacesStable`'s
  agreement). `needsOf` samples the places `MemberNeeds` names: every
  binding of the member's current activation either store names, and each
  place its next isolated step accesses with the places under it that
  `placesOf` samples. A member waiting at a site of its own passes
  `positionAt` untested (`MemberWaiting`'s branch). Both hold on
  `localWrite` and `reduction` under the taken choice, with pairs to compare.
  Controls: `twoWriters` fails `membersMatched` and passes it with the
  places not compared (`membersMatchedWith false`), so the failure is the
  place agreement; `stuckMember` likewise, its first member having no next
  isolated step.
- `proof/Whitefoot/SourceSites.lean` defines `sitePlace?`, the denotation
  of a source site's views as a function, and
  `proof/Whitefoot/SourceSitesProof.lean` proves
  `sitePlace_eq_some_iff : sitePlace? o n k q = some x ↔ siteDenotes o n k q x`.
  `siteDenotes` has no decision procedure, so a guard could only compare the
  function with itself.
- `proof/Fixtures/OverlapCaseTrees.lean` runs every form the reach table
  names on the case, its views' places read by `sitePlace?`, under the
  choice that overlaps nothing, the taken choice and the two with orders
  that name the end, each group of guards naming its statements and tree
  item. Beyond the research's guards: under both choices no machine has an
  object or a pending step and every member is the root's; `inOrderMatched`
  and `premisesHold` under the in-order choice with orders; `matchedPairs`
  nonzero. Control: a machine of the case paired with a successor whose
  `left` was set by no event fails `placeFrameStep`.

Runs: commit `f8fb76a7c` (fast run 49637873196) passed the proof check, every
guard on the scripts and on the case holding, with `sitePlace_eq_some_iff`
and the standard axioms check, and the static check. Two temporary commits
inverted each control: `49a5bc962` (fast run 49637880029) on the scripts and
`efd0328a8` (fast run 49637875261) on the case; each inverted guard failed
the build, and no other did.

## The per-machine premises (#1259)

#1259 proves the premise table's per-machine rows on the case: eight closed
statements of part L14 in `proof/Whitefoot/OverlapCasePremises.lean`, each
over every environment, and part L1's `OpenOrdersAllowEveryStep`, which the
route needs (`proof/Whitefoot/OpenOrders.lean`). Item 833 added
`OverlapCaseChoiceFaithful` and `OverlapCaseSettled` when it corrected the
statements that compare results.

| Statement | What it says of the case |
| --- | --- |
| `OverlapCaseStepsFaithful` | every reached machine is `StepsFaithful` with the case's judges, views and `siteDenotes` |
| `OverlapCaseCellsLawful` | `CellsLawfulIn` at every machine |
| `OverlapCaseObligationsSound` | `ObligationsSound` at every machine |
| `OverlapCaseInOrderFinals` | with no exhaustion, a final machine under `env.inOrder` that the host did not terminate has every member returned |
| `OverlapCaseTakenFinals` | with no exhaustion, a final machine under any orders that the host did not terminate has every taken member completed and every member returned |
| `OverlapCaseOrdersCover` | orders naming one host effect and one end cover every reached machine |
| `OverlapCaseMemberFacts` | `MemberFacts` at every reached machine, with no exhaustion |
| `OverlapCaseChoiceFaithful` | `ChoiceFaithful` under every environment with no exhaustion |
| `OverlapCaseSettled` | with no exhaustion, a final machine under any orders that the host did not terminate is past the join of every taken site and leaves no strand owing a step |
| `OverlapCaseTakenFaithful` | `TakenFaithful` at every reached machine its orders cover and the host did not terminate, with no exhaustion |

`proof/Whitefoot/OverlapCaseTrees.lean` applies `PermissionKeepsInOrder` and
`SerialMatchesInOrder` (each direction), `TakenReordersToSerial`,
`LateStepsLeave` and `TakenMemberStepsDefined` to the case. Each theorem takes
the statement, `NoExhaustion env` and, where the statement takes it,
`OrdersCover env m` and an execution the host did not terminate
(`¬ HostTerminated m`, [below](#the-hosts-termination-of-the-premises-494)),
and nothing else of the case. #1260 merged during the
work, so `StartArgsAreValues` and `CellsAccumulate` come from
`siteCode_startArgsAreValues` and `siteCode_cellsAccumulate` instead of
hypotheses.

### The route

- The forms moved from the fixtures into `proof/Whitefoot/PremiseForms.lean`,
  each defined once; the fixtures read the library's. Each has a lemma in
  `PremiseFormsProof.lean`: the form true at a machine gives its `Prop`
  there.
- `PremiseWalk.lean` takes a walk under one environment `e₀` with every
  order open whose test at each machine is `premisesAt`. It carries the walk
  to every environment that chooses as `e₀` does at the walk's one key
  (`PremisesWalked`), with its orders or with every order open. The bridge
  is `openOrdersAllowEveryStep` with `reaches_choice`, by which every machine
  an execution reaches is one the walk reaches or the host's termination of
  one.
- A member's run alone needs no walk of its own. `rootChoosesAt` asks that
  only the root strand reads the choice, and no member is the root. So a
  member's step under `env.solo` is its step under `env` with every order
  open, and the machines of its run alone are machines of the walk
  (`PremisesWalked.solo`). The plan's fallback, nested walks of each
  member's runs, was not needed.
- A final machine under orders that block a step is handled by
  `doneOrInnerStepB`. At each machine either every taken member has
  completed, no strand still waits to join one (`sitesJoinedB`) and every
  member returned, or some strand has a step whose
  effects are all inner. No order blocks such a step, so under no
  environment without exhaustion is that machine final (`stepBy_some_of_inner`,
  `not_final_of_inner`). Every machine of both walks passes it: the case has
  no machine where an order holds back a member that has not completed.
- `OverlapCasePremisesWalk.lean` has the kernel walk the case under the
  choice that overlaps nothing and the one that takes the site, by
  `decide +kernel`, with `premisesAt` and `ordersWithin 0 1 1` at each
  machine, and `ordersWithin 0 0 0` at each machine that has not ended.
  For the taken site the kernel checks the first four steps through the
  first member step, then checks the first path's subtree and all remaining
  subtrees separately. [`walk_of_split_at`](../../../proof/Whitefoot/WalkSplit.lean)
  joins the proofs. The prefix check requires every path at that depth to
  be listed, and each subtree gets the rest of the original 20 steps.

### The host's termination of the premises (#494)

#494's machine lets the host terminate an execution at any step of the case
(above, [the host's termination](#the-hosts-termination-494)). The walks run
under environments that name no termination, so a machine an execution
reaches is a walked one or the host's termination of one (`reaches_choice`).
That termination keeps the machine's strands, store, objects, counts and
members, and adds only its own event to the trace (`TerminatedFrom`,
`PremiseWalk.lean`). So the premises over every machine an execution passes
through hold at it from the walked machine's forms: the effect cover
(`TerminatedFrom.coveredIn_of`), the external word calls
(`wordCallsIn_of`), the handle counts, the cells, the guards' local reads and
the resources; a machine at which a step is taken has not ended and is a
walked one (`PremisesWalked.live`). Orders naming one host effect and one end
cover it because the walked machine had taken no ordered effect.

Part L12's check that a word's handles are confined to a member
(`Machine.handlesConfined`) read the execution's status as a holder, also
where the host terminated it; it now leaves the host's status out, as the
handle count already did (`handlesHeld`): the status is the host's input and
holds no handle of the program.

Three statements were false of a terminated execution: the host may
terminate one while a member runs, so `OverlapCaseInOrderFinals` and
`OverlapCaseTakenFinals` fail there, and part L12's pieces take an execution
the host did not terminate (`TakenFaithful.notTerminated`), so
`OverlapCaseTakenFaithful` does. Guards run the first two: under the
choice that declines the site and a host that terminates after no host
effect with status 7, `proof/Fixtures/PremiseForms.lean` finds an execution
the host ended with a member's frame still on the root's stack, and under the
choice that takes the site `proof/Fixtures/OverlapCase.lean` finds one with a
taken member not completed ([above](#the-hosts-termination-494)). The
architect chose for the owner, on
2026-12-15, that these three speak only of an execution the host did not
terminate (`¬ HostTerminated m`), as the case's statements of its ends do,
and that the other five keep their text and speak of terminated executions
too. The theorems of `OverlapCaseTrees.lean` that use the three take the same
premise. A walked machine keeps its trace (`FrameStep.Inv.record`), so the
host's termination of one holds its event (`TerminatedFrom.hostTerminated`)
and is not such an execution.

### The forms changed

Made exact, where the fixtures' forms only approximated their `Prop`:

- `siteChecks` tried members below 8 and cells below the listed count
  plus 4. It now checks every member of a run's view and every cell a use of
  the view names (`SiteView.cellsNamed`), and `SiteView.acc_none` proves
  that no other cell accumulates.
- `localB` read every entry of the store's roots. It now reads a binding as
  the store does, by its first entry (`Store.root?`).
- `readHandles?` took a handle from every read with no claim. It now takes
  one only from a read `ReadIn` names, with no claim and no update mark
  (`readFound`, `readSourceB`).

Stronger than their `Prop`, each named in its doc:

- `siteChecks` fails a loop or certified view that lists a cell: the place a
  loop's iteration stands for at every iteration is no finite check.
- `noCellsAt` (no site lists a cell) stands for `CellsLawfulIn` and for the
  cells of `MemberFacts.sites`.
- `resourcesB` (no root holds a handle, no strand owes a step) stands for
  `MemberResources`.
- `readsNoInput` (no strand waits for a host outcome or runs a row that
  reads one) makes `receivesValue` independent of the environment.
- `ordersWithin` bounds the counts of ordered effects for `OrdersCover`.

New: `rootChoosesAt`, `copyNamesAt` (`CopyNamesApart`), `soloRowsAt`
(`SoloRow` of every strand that is not the root's), `membersReturnedB`,
`innerStepB`, `doneOrInnerStepB` and `premisesAt`, which joins them.

### Controls

`proof/Fixtures/PremiseForms.lean` runs `premisesAt` at every machine of the
case under both choices. It shows it false with views whose places stand
for nothing. For each new form it gives an instance where the form is false;
for each exactness change, an instance the earlier form passed and the exact
one refuses, with a companion the exact one passes. The fixtures' existing
guards, the `noPlaces` controls among them, still pass on the library's
forms.

### Runs

Fast runs of the proof check, the job's time as the engine read it (the
whole job, its rebuild of the modules a change touches included):

| Commit | What it held | Fast run | Proof job |
| --- | --- | --- | --- |
| `e5b80324c` | the probe: the forms walked by the kernel under both choices | 49647095134 | passed, 112 s |
| `b1bb3ec2a` | `OpenOrdersAllowEveryStep` proved | 49647098401 | passed, 204 s |
| `5ef6a7295` | the forms, lemmas, walks and statements | 49656541096 | failed in `PremiseFormsProof.lean`, 350 s |
| `625acf952` | fixed, main with #1260 merged | 49659112244 | passed, 321 s; static passed, 102 s |
| `9448d2d83` | temporary: every guard of `Fixtures/PremiseForms.lean` inverted | 49660664551 | failed at each of its 20 guards and at nothing else, 89 s |

The ten latest passing proof jobs of other works the engine records took
222 s to 523 s. The engine keeps the job's time, not its stages', so the
walks' own cost against the stage budgets was not read; a fast check lists
an overrun without failing. The change is 2 206 lines added and 218 removed under
`proof/`, against the 1 100 inferred above. The forms' soundness lemmas
(`PremiseFormsProof.lean`, 817 lines) are most of the difference.
