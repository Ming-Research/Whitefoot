# The first case of automatic overlap in Lean: research

[Overview](DESIGN.md) · [The first concurrent case](FIRST-CASE.md) · [Part L12's proofs](../spec-redesign/LEAN-L12-PROOF.md)

This record belongs to item #1220. The item asks for one real program with
an automatic overlap, two members that write disjoint places, carried in
Lean from the acceptance judgment through the machine to its top-level
conclusions, as [FIRST-CASE.md](FIRST-CASE.md) did for the first concurrent
program. This is the research before the plan, on 2026-12-15, against main
`f1b778535`. Nothing here is proved on main yet: each line says whether it
was run in CI, read from the source, or inferred.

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

It is not in the repository yet. The corpus has one positive case of PAR-1,
[par1-pos-a-view-argument-is-a-footprint-on-its-origin.wf](../../../tests/conformance/cases/par1-pos-a-view-argument-is-a-footprint-on-its-origin.wf).
The table compares the two against what the Lean rows
(`proof/Whitefoot/Rows.lean`) run today.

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

Two temporary probes ran in CI and were removed. The first is commit
`3c95de9a1` of this item's branch (fast workflow run 49531485340), the
second commit `0ecf6a048` (run 49532713483).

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

## Findings

1. **A site evaluates every member's operands before any member runs.**
   `Control.overlap` takes each member as an entry with argument values, so
   the row that reaches a site evaluates the operands of all its members,
   under either choice. PAR-1 counts a member's operand evaluations in that
   member's footprint, so for a permitted run this cannot be observed, but
   no statement of part L12 says so: `PermissionKeepsInOrder` compares the
   taken choice with the in-order choice of the same code. For a run that
   is not permitted the hoisted evaluation would be a different program.
   The first case therefore forms a site only for a run the judgment
   permits, and compares both choices with the code that has no site at
   all. In general either the site's rows evaluate each member's operands
   inside the member, or a lemma is owed that hoisting them keeps the
   in-order execution.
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
   member that never returns is a member that loops,
   and its executions are unbounded: each step adds to the trace and to the
   strand's count of steps, so no bounded walk covers them. That comparison
   needs a variant program and a walk over machines with the trace and the
   step counts set aside, which rests on a lemma the library does not have:
   a step depends on neither.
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

## Inferred, to confirm in the work

- The lemma of finding 5 follows `stepStrand_unordered` case by case; no
  proof is written.
- A variant whose first member loops is accepted by the compiler and its
  pair permitted; no compilation was run.
- The lemma of finding 3 is new; its size is not known. The step function's
  cases are walked once in `ConcurrencyProof/StepWalk.lean`, for a relation
  between one step's start and its result, not between two machines.
