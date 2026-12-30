# Chapters 1 and 2 of the redesigned specification: where the execution model came from, and worked cases

This is item 457 (S1 in [SKELETON.md](SKELETON.md)). It is a design record:
`spec/next/` has no authority until the switch, and nothing here is an
implemented capability. It serves the writers of chapters 7, 9 and 12 (items
S4, S6, S9) and the verdict ledger's T1, who read here what chapter 2 already
states, so that they cite it instead of stating it again.

## Where the execution content of today's rules goes

Today the execution model is spread over many rules. Chapter 2 states the
machine once; what stays elsewhere is per construct, per type or per
operation, and goes to the three tables or to the chapter that owns the
judgment.

| Active rule | Execution content | Where it goes |
| --- | --- | --- |
| SET-1, FN-1 | the order in which an assignment or a call evaluates, the counted loop's hidden update | the construct table rows (S2); EXEC-5 says what a step of a row is |
| STOR-1, STOR-3 | storage class, where releases run, the per-type release actions | the type property table (S3) and STOR-3 (S4); EXEC-6 says what a release step does |
| STOR-5, STOR-7 | no value holds a reference; relocation by copying bytes | EXEC-1 (the rejection goes to TYPE-8) |
| STOR-8 | one heap, total allocation, exhaustion | STOR-8 in chapter 2 (the no-heap judgments go to PROG-5 and MOD-17) |
| WIN-1 | a slot outside the window holds nothing | WIN-1 (S4); EXEC-2's store lets a place hold no value |
| OP-2, OP-6, OP-8 | the domain and value of each operation | the operation table rows (S5); EXEC-5 takes a step's value and its domain from the row |
| WAIT-2 | contexts, waits, inputs, progress, the end of an execution | WAIT-2 (strands, waits, progress), EXEC-7 (inputs), EXEC-8 (stops and the end) |
| SHARE-1 | handles, the executing atomic statement as a handle, the last handle's end | EXEC-2; the named operations and the close's results stay with SHARE-1 and appendix A |
| SHARE-3 | the one total order of shared effects | SHARE-3 (S9); EXEC-4 takes it as one of its five orders |
| EFF-2, EFF-5, PAR-1 | what a `move` argument contributes | EXEC-3 defines the access once; each judgment takes it by kind and root |

`spec/next/rules/01.tsv`, `02.tsv`, `12.tsv` and `retired.tsv` hold the
line-by-line destinations. The cited ids that now have several destinations
(SCOPE-2, CAP-1, ERR-4, WAIT-2, STOR-5, STOR-8, SHARE-1) make the cases that
cite them owe a ledger entry naming the new ids they exercise, as
`spec/next/README.md` requires.

## Names the rules keep

Chapters 1 and 2 spell no keyword, type, prelude function or host
declaration. They use the concept words that other chapters define and cite
them by rule id: context and start [WAIT-3], atomic statement [SHARE-2],
shared effect [SHARE-3], host call and its events [HOST-2], overlapped run
[PAR-1, PAR-2].

## Worked cases

Each case gives the steps, the rules each uses, and the outcome.

### A `move` argument (#352 section 5, chapter 2)

`f(item: move a, out: &b)`, with `f` writing through its reference parameter `out`.

- The row's accesses [EXEC-3]: a consumption of `a` (a write of `a` and every
  place under it, leaving them holding no value), and the writes `f`'s row
  makes through `b`.
- Declared effect [EFF-2]: `a` is a binding of the caller, not a path through
  a reference parameter, so the caller's row gains nothing from it; the
  effect comes only from accesses rooted at reference parameters.
- Call interference [EFF-5]: the consumption of `a` is compared with `b`'s
  accesses as a write, since a consumption counts as one.
- Parallel footprint [PAR-1]: the same write.

Today EFF-2, EFF-5 and PAR-1 each state their own sentence about it ("adds no
read or write", "contributes a consumption", "counts as a write"); now one
access gives all three.

### An atomic statement executing while the last other handle closes (#348)

Strand A runs an atomic statement on object O; strand B closes the only other
handle of O.

- [EXEC-2]: the statement counts as one handle of O from the step that begins
  it until the step that completes it, so B's close is not the last end; it
  receives no state.
- The statement completes; its handle ends; that end is the last, and it is
  not a close, so O's end of life releases the state once.
- In the other order (B's close executes after the statement completed) the
  close is the last end and receives the state.

The active case `share1-pos-close-leaves-the-state-to-an-executing-statement`
holds the exit status 9 in both orders; nothing in its verdict changes.

### A write to an immutable root is stuck

A step whose row writes a place under a frozen object's value. [EXEC-2]: an
immutable root admits reads only. [EXEC-5]: the step is not defined.
[EXEC-8]: the strand is stuck. [SAFE-1] says no accepted program gets there;
today SHARE-1's readonly-path rejection is what makes it so.

### A second release is stuck

A release of a place whose value was already released. [EXEC-3]: the first
release consumed the place, which holds no value. [EXEC-5]: a release is
defined exactly when its place holds a value, so the second is not. [EXEC-8]:
stuck. The same holds of a write into the content of a consumed owner: the
place does not exist, since a proper prefix holds no value [EXEC-2].

### The last handle of a frozen object, released by another strand

Strand B reads the frozen value through its handle and then releases the
handle; strand A then releases the last handle.

- B's read is a construct row access to an immutable root, which admits it
  [EXEC-2]; defined.
- Each release ends a handle [EXEC-3]; defined, each place holding its handle.
- A's release is the last end; the end of life releases the value. It is a
  step of EXEC-2's lifecycle, so the admitted accesses do not govern it.
- Race [EXEC-4]: B's read happens before B's release (order within a strand),
  B's release happens before the end of life (the fifth order), so the read
  and the release of the value are ordered. No race.

### Two contexts claim one decision cell

Both claims write the cell's word. [EXEC-2]: the word admits only reads and
claims, each a shared effect. [EXEC-4]: the one total order of shared effects
[SHARE-3] orders the two claims. No race; which claim wins is an input
[EXEC-7].

### An overlapped reduction, with an operation and with a mark

Two members of an overlapped counted loop each add into `C[0]`, and in a
second loop each mark `M[0]` with `true`.

- [WAIT-2]: each member accesses a copy of its own of `C[0]`, starting at 0,
  the identity of addition; the join combines the two copies into `C[0]` in
  member order. For the mark, each member's copy records that it marked
  `M[0]`, starting unmarked; the join writes `true` to `M[0]`.
- [EXEC-4]: the members' accesses are to places of different roots, so they
  do not overlap; the join's write happens after every step of both members.
  No race.
- Whether the combined value equals the sequential loop's is PAR-4's
  statement, not chapter 2's.

### Data that one arm computes, at the join (#226)

The program of item 226:

```wf
fn g(v: u8) -> r: u8 pure contract {
  ensures r == v;
} {
  return v;
}

fn main() -> status: std::process::ExitStatus pure {
  let a = array_filled::<u8, 1>(value: 255_u8);
  let y = a[0_u64];
  let y0 = y;
  if y < 255_u8 {
    set y = y + 1_u8;
    let w = g(v: y);
    set y = w;
  }
  let z = y0 + 1_u8;
  return std::process::exit_status(code: z);
}
```

- The value `w` is computed only on executions that take the true edge e. On
  e the checker holds `y0 < 255` and `w = y0 + 1`, each with condition e
  [STATE-1].
- At the join, a fact from the arm keeps its condition: the state has
  `y0 <= 254` only under e. An unconditional `y0 <= 254` would be false on
  every arrival by the false edge, where `y0` is 255, so [SAFE-2] forbids the
  checker to record it.
- At `y0 + 1_u8` the domain of the addition's row [OP-17], `y0 + 1 <= 255`, is
  not derived for the false edge: the program is rejected by OP-17.

Chapter 2 has no rule of its own for this (question `join-rule-for-226`,
option 1): every value is the result of one evaluation and never changes
[EXEC-1], and the join rule for facts is STATE-1's.

The paired program that is accepted moves the addition into the arm:

```wf
  if y < 255_u8 {
    let z = y0 + 1_u8;
    return std::process::exit_status(code: z);
  }
  return std::process::exit_status(code: 0_u8);
```

On e the fact `y0 < 255` holds, so the domain `y0 + 1 <= 255` is derived.

For T1: the first program is a `new-case` whose target is a rejection citing
OP-17 at the `y0 + 1_u8` operation; the second is its accepting pair. Today's
compiler rejects the first too (item 226's background).
