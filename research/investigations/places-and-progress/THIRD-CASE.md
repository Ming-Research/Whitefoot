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
