# The third whole program in Lean: research

[Overview](DESIGN.md) · [The first concurrent case](FIRST-CASE.md) · [The second whole program](SECOND-CASE.md)

This record belongs to item #1420. The item asks for a third whole program,
an existing one that uses what the first two did not, carried from
acceptance through the machine to the three conclusions of the general
safety statements (`NeverStuckAt`, `FactsHoldAt`, `RaceFreeAt`,
`proof/Whitefoot/Safety.lean`). The research was done on 2026-12-23. Nothing
here is proved: the runs are executable probes, each written so that the
check fails and prints what it found, and their code is not kept. A line
says "inferred" where no run or reading shows it.

## The program

The proposal is [heap_run.wf](../../../tests/programs/heap_run.wf), unchanged.
It is a program of the native corpus, which ends with status 12.

```text
fn total(run: Box<Slots<u8>>) -> sum: u8 pure contract {
  requires run.inner.len >= 4_u64;
} { ... four reads, added ... }

let built = box_slots_new::<u8>(capacity: 4_u64);
for @fill (at in 0_u64..4_u64, invariant grown: built.inner.len == at) {
  place_back(window: &built.inner, value: 3_u8);
}
invariant complete: built.inner.len >= 4_u64;
let sum = total(run: move built);
return exit_status(code: sum);
```

New against the first two programs: a heap cell, a window whose capacity is
a run-time value, a library function whose effect row writes parts of a
window (`window.next`, `window.len`), a written loop invariant and a written
local invariant, an owner moved into a callee, a release the compiler
derives, and a host function that gives the exit status. It uses no range
reference and no named constant, so no whole program tests those two yet.

## Which programs run

31 programs of `tests/programs/` ran on main's construct rows (`195835a91`,
run 51385949386, and a second base, run 51385955770). Two ended,
`copy_result_storage` and `raw_deflate_probe`, neither of which allocates on
the heap. Two passed 3000 steps, and the others stopped early:

| Program | Uses | Where the rows stop |
| --- | --- | --- |
| `heap_run` | heap, window functions, release | `box_slots_new`: the callee is outside the provisional resolution |
| `ipv4_checksum` | constants, ranges, window functions | `ipv4_header`, a named constant, is not in scope |
| `grayscale_pixels` | constants, ranges | range formation on one base, the constant `pixel_input` on the other |
| `fir_filter`, `telemetry_packet`, `percent_decode`, `utf8parse` | window functions | `slots_new` |
| `tail_list` | recursive boxes | `box_new` |

On the unmerged branch of #1848, whose rows run library and host functions
(run 51398840392), `heap_run` takes 46 machines and ends with status 12, and
`exit_status` receives 12. `ipv4_checksum` still stops at its constant, and a
read `let n = s.len` stops too (#1843), which `heap_run` does not have.

Each changed program or code stops, or ends, as it should there:

| Change | What the run does |
| --- | --- |
| the loop runs to 5, or the capacity is 3 | stops: a window operation outside its domain |
| the loop runs to 3 | stops: a read of a place that does not exist, at `total`'s fourth read |
| `built` is read after its move | stops: a read of a place that does not exist |
| the code omits the release of `run` | stops: a return while a binding holds a value whose release does work |
| the value is 4 | ends with 16 |

## What acceptance needs

With the present stand-in derivation (`IntervalTheory.lean`), `heap_run` and
its wrong variants are refused alike (run 51439567495), so it cannot carry
this program. It derives no equality, reads no measure below a field, and
opens no definition of a version (run 51441377187).

With the derivation on the unmerged branch of #1205 (`94939be6f`, run
51441842150) the loop's invariant is derived at both inputs, and `total`'s
requirement is derived for the program and lost for a loop to 3. Three gaps
of the model then remain.

1. **The state table refuses a call that writes a part of a window.**
   `writesRecorded` (`proof/Whitefoot/StateAcceptance.lean`) asks that each
   written entry select a whole value, so `unformedCalls` lists every call of
   `place_back`. The least witness is one call `place_back(window: &w,
   value: 3_u8)`.
2. **A loop header forgets the whole variable.** `RowRegion.changed`
   (`proof/Whitefoot/StateSetting.lean`) gives no place for a write of
   `window.next`, and `headerOf` then takes every root the reference may
   reach as changed. The header lists `built` whole beside its `len`, though
   [STATE-5] keeps the read of a place that no step changes. The capacity,
   which `place_back` does not write, is lost, and with it `len < cap`.
3. **The problem gives a header version no definition.** `verTr`
   (`Translate.lean` on #1205's branch) has no case for one, so a read of the
   header is never equal to the same read on entering the loop. `cap == 4`
   is derived before the loop and not in its body (run 51442525134).

A throwaway change of 2 and 3 on that branch (run 51442525858) shows that
nothing else is in the way of the requirements. It took `place_back` to
change the length alone, which is enough for these obligations but leaves out
the new element, so it is no repair.

| Program | Requirements not derived |
| --- | --- |
| as written | none |
| the loop runs to 5 | `place_back`'s `len < cap` |
| the capacity is 3 | `place_back`'s `len < cap` |
| the loop runs to 3 | `total`'s `len >= 4` |
| no loop invariant | both |
| no local invariant | none |

The last row says that the local invariant is redundant here: its own
obligation is checked, but leaving it out is no wrong program. Without
`total`'s requirement the calls owe nothing, and `total` no longer knows
`3 < len` at its fourth read (runs 51439567495 and 51440952225).

Chapter 7's judgment accepts a hand transcription of the program and refuses
a read of `built` after the move under OWN-17 (run 51440031828). It accepts a
transcription that omits the release of `run`. So the release is a claim
about the run, not about that judgment.

## Proposed parts

Statements join the parts, and item #1420 keeps the composition.

1. **Repair of the state table** (gaps 1 and 2, and 3 if #1205 merges without
   it). It waits for nothing but the rebase over #1205 for gap 3.
2. **The case and its statements**: the program's bytes, its linked code, the
   declarations of the two library functions and the host function, the
   setting of `Box<Slots<u8>>`, the transcription for chapter 7, and each
   statement as an open row of `theorems.txt` with executable controls. It
   needs #1848, #1205 and part 1.
3. **Acceptance**, from the statements of part 2.
4. **The run**, from the statements of part 2, independently of part 3.
5. **Composition** in #1420, through a `Reader` whose code is linked with the
   supplied definitions (#1872).

About 46 machines of one strand is far less than the 2595 the kernel already
walks for the first case, so the walk should fit the stage's budget
(inferred: time the first subtree in part 4).

Two things stay open whatever this case proves. Nothing here shows that the
rows' code realizes chapter 7's relation, which does not admit supplied
functions yet (#1225, #1876, #1888). And the declarations and definitions of
`place_back`, `box_slots_new` and `exit_status`, the allocator and the host
are premises of the trusted base, not conclusions.

## Rerun and proof boundaries, 2026-12-28 (#1902)

The preceding sections preserve the investigation at `eefacb902`. On main
`5bb16d25bb` the only additions in `d536654a1fc4e58a35ed32ccc7df906dda648caf`
were the probe and its import. [Run 52437911645](https://github.com/Ming-Research/Whitefoot/actions/runs/52437911645/job/162213624140)
passed. The selected path visited 47 machines, ended with one strand,
passed 12 to the host, returned status 12 and recorded `frees [1]`.
The state, call and run-fact checks reported no problems. These are finite
observations. The selected host returned 12 independently of its input.
The argument therefore needs its own check.

The probe used `ObligationProblem.derives` directly. #1939 (`eed0a3b812`)
already carries the header definition through `Env.headerKept`. Capacity
survives the selected writes to length and the append slot. No temporary
header fact or derivation procedure remains. The window model, linked
definitions and translation are now inputs from main.

### Premise inventory

Each goal below has the prefix `ThirdCase`. Only outstanding goals have
registrations in `proof/Whitefoot/open/`. The theorem inventory checks
the registrations against the built library. No case theorem is assumed. For the empty start
the existing results are `EntryStart.formed_empty` and `startWith_empty`
when the code's entry start is empty. For any formed start
`startWith_started` identifies the initial machine with that of the code
carrying the start. The executable checks supply no proof terms.

#### Acceptance (#1900)

| Goal | Inputs and remaining obligations |
| --- | --- |
| Parses | Derive the compact tree from the literal source bytes by the source record judgment. The file comparison is an independent check at run time. |
| Records | Establish bundle binding, canonical form and GIVE-1 for that one record. |
| Modules | Use the read source record, process graph and public interface, chapter 6 judgments and instance checks. Show sufficient fuel for every selector that reports a diagnostic on nonempty input. The control uses 64 and selects the first. |
| Layout | Check the actual cells for the boxed byte window, field zero, element, both measures, identity slot map and the two specialized writes. |
| Reading | Link on the normal input, resolve both functions and process aliases and compare both invariant readings with the types in scope. |
| Ownership | Check the chapter 7 bodies with the actual cells and conservative answers, including the reference, move and scope exit. |
| Calls | Construct the chapter 9 views with the written contract, specializations, host boundary and resolved overlap paths. Establish acceptance at every function. |
| Complete | Require successful linking, all four declarations and call sites, settled flow, present inputs and formed calls and steps. |
| Headers | Check the written invariant at entry and every back edge with a nonempty next batch. |
| Local | Discharge the written length invariant at its recorded state. |
| Room, Length | Discharge the respective nonempty requirements of the specialized append and the call of total in their pre-call states. |
| Bounds | Require a read and discharge at each of the four positions in total and no subscript rejection. |
| States | Check all calls and state judgments using the same symbolic code and derivation. |
| Contexts | Check chapter 12 source contexts, separation reading and absence of apart clauses. The reused typing answers require showing that no starts or atomic blocks need them and that the certified list is empty. |
| Accepted | Join the preceding goals on the same source. |

The manually projected process interface, module parameters, instance
schedule, name and expression types, row parameters and two body views
are case data. #1900 must justify their reading of the source, including
the absence of further instance visits and agreement of the call effects.
#1420 must establish agreement with the linked Reader's producers.
The normal input fixes a link for acceptance. The execution proofs use
`HeapCase.link_program` with each execution's own inputs and check the
source states and rows of that link.

The append binds no result in either body view. Chapter 7's RowStep
can express a measure but cannot name a window part. Following
Boundary.cut, it keeps window.len and ends window.next at window.
Substitution gives built.inner.len and built.inner at the call. Chapter 9
and the symbolic state retain len and next separately. #1900 must justify
this projection in the concrete view agreement. #1420 must carry that
agreement into the linked reading. A general extension of chapter 7's
row representation belongs to #2018.

#### Execution (#2462, originally #1901)

The seven statements in `proof/Whitefoot/ThirdCaseExecution.lean` have
proofs in [ThirdCaseProof](../../../proof/Whitefoot/ThirdCaseProof/).
Each theorem in namespace `Kernel` has the goal's name with a lowercase
initial. The universal results quantify over `InputsAllowed` and formed
starts with empty arguments. The caller may retain storage and objects.
The first root reply can encode any byte. Only the conclusion identifying
the returned byte with the argument uses the host correspondence in
`StatusHistory`. The model relies on correct allocation when resources
are available. Exhaustion and host termination remain external stops.

`Scan.lean` computes a comparison sequence with the linked constructor
and append bodies, ignoring turn restrictions and exhaustion.
`Windows.lean` proves that restoring caller storage preserves the window
operands, descriptor changes and bindings of the waiting activation.
`Steps.lean` uses the resulting boundary and event stamp to replay the
row with the same trace events and pending window changes.
`Simulation.lean` relates actual executions to prefixes of that sequence,
allowing a final host termination. The kernel checks that the scan reaches
completion within its bound. The historical probe's length plays no part
in the proof.

| Goal | Proof and result |
| --- | --- |
| NeverStuck | `Simulation.lean` excludes a stuck strand at every reachable machine, including supplied steps. |
| RaceFree | `Simulation.lean` and `Trace.lean` show that the whole trace belongs to the root strand. |
| FactsHold | `Arrivals.lean` transfers actual source arrivals to the comparison. `Coverage.lean` checks valuations against their records and proves that even absent bindings after a move or release agree with the full store. |
| Progress | `Simulation.lean` bounds the execution tail by 101 and identifies the root as the only stepping strand. `Turns.lean` accounts for completion, exhaustion and blocked orders at the host call and entry return. |
| Release | `Release.lean` proves one allocation, transfer of that value to `total`, one free at its return and no residual program allocation on normal completion. Counts exclude caller roots. |
| Status | `Status.lean` proves the argument is 12 independently of the reply. Normal completion returns that reply, hence status 12 under the history condition. |
| Normal | `Normal.lean` exhibits a permitted link and completed execution from the empty start, with the call and release, and establishes the history condition at every reachable machine in that environment. |

#### Composition (#1420)

`ThirdCaseSafe` joins Accepted, NeverStuck, FactsHold and RaceFree directly.
A separate obligation remains. #2452 supplies linked Reader support.
The current Reader builds SiteCode over SourcePt while linked executions
use CallPoint SourcePt. #1420 must instantiate the linked interface with
this bundle, declarations, layout, bodies, rows, symbolic states, code,
start and arrival projection, establish the trusted input conditions for
this reading and recover Reader.Accepts, NeverStuckAt, FactsHoldAt and
RaceFreeAt. No equality of the two code types is assumed.

General realization of chapter 7 remains outside the case. Named constants
and range references still lack a whole-program proof.
