# Chapter 7 of the redesigned specification: probes and hand-offs

Item 460 (S4) wrote chapter 7, places, ownership and references, of
`spec/next/kernel-spec.md` and its rule map `spec/next/rules/07.tsv`. This
record serves the S and T items named below: it holds what main's checker did
with the examples the chapter decides, and what each of those items must write
because of the chapter. A section is deleted once its item has written what it
asks, and the file goes at the switch (item 480, C13) at the latest. Line
numbers are those of the active `spec/kernel-spec.md` at commit a8a50977f.

## Probes of main's checker

Run on 2026-12-05 by temporary unit tests of the semantic checker, at commit
3af7c7cfa (fast workflow run 47575987471), each example with one test per
verdict so that exactly one of each pair passes, and removed in the next
commit. Two controls show that the harness reaches fact invalidation: the
same-base case of PR 453 is accepted with `i < j` and rejected by OP-4 with
`i <= j`.

(a) Item 216, a write and a read whose outer indices `a` and `b` are unrelated
and whose inner indices are separated by `k < l`:

```wf
fn probe(rows: &[Slots<Slots<u8, 8>, 8>], a: u64, b: u64, k: u64, l: u64, m: u64) -> result: u8 writes(rows) contract {
  requires a < rows^.len;
  requires b < rows^.len;
  requires k < l;
  requires k < rows^[a].len;
  requires l < rows^[b].len;
  requires m < rows^[b][l].len;
} {
  set rows^[a][k] = slots_new::<u8, 8>();
  let value = rows^[b][l][m];
  return value;
}
```

Main rejects it with OP-4, residual `m < rows^[b][l].len`: the write removes
the length fact although OWN-7 separates the two places. The redesigned OWN-7
separates them (its worked line), so the case is accepted there.

(a') The same program with `requires k <= l;`: main rejects it with OP-4, and
the redesigned rules do too, since `k <= l` separates nothing.

(b) Item 217, an exchange whose targets end in a field and differ only in their
index step:

```wf
nocopy struct Token {
  v: u8;
}

struct Row {
  a: u8;
  b: Token;
}

fn exchange(rows: &[Row], i: u64, j: u64) -> result: unit writes(rows) contract {
  requires i < rows^.len;
  requires j < rows^.len;
} {
  swap(first: &rows^[i].b, second: &rows^[j].b);
  return unit;
}
```

Main accepts it. The redesigned OWN-7's equal-or-disjoint judgment admits it,
so the verdict does not change.

## Hand-offs

### #459 (S3, chapter 6, the type property table)

These parts of chapter 7's active rules move into TYPE-12 or FN-2; 07.tsv's
rows for them are already split, so they need no second split:

| Active lines | Content | Receiver |
| --- | --- | --- |
| OWN-1 L703 | which types have copy and drop | TYPE-12, copy and drop cells |
| OWN-1 L704 | a type parameter has its bound's capabilities | FN-2 |
| PROV-6 L813 | lacking drop by declaration, or by an owned part lacking it | TYPE-12, drop cell |
| PROV-6 L816-L821 | what each type owns, the zero-extent array, written type arguments, the two capability modifiers | TYPE-12, drop cells |
| PROV-6 L838-L840 | the type-ownership closure; whether a type's release does work | TYPE-12, drop and release cells |
| PROV-6 L851-L858 | a bound is a capability filter, with its instantiation rejection (no repair) | FN-2 |
| STOR-3 L922-L934 | each type form's release action | TYPE-12, release cell |
| REF-4 L753-L756 | the origin table | TYPE-12, reference-origin column |
| WIN-1 L875 | the slot each shape's subscript selects | TYPE-12, subscript cell (WIN-1's row stays whole; its note says so) |

Chapter 7 reads the table as follows, so the cells must give it: copy and drop
per type; the measures `len`, `cap` and `head`, by which WIN-1 calls a type a
window; whether a subscript is injective (OWN-7's transparent positions);
whether a type's release does work, and its release action (STOR-3); and for
the reference-origin column, the range kind a base gives, contiguous or run,
or none (REF-4's one rejection, which replaces today's Ring and Entries
refusals).

Two cells do not follow from owned parts, since OWN-15 makes a handle own
nothing of its object's value, and must be written as they are:

- `Shared<T>` lacks drop when `T` lacks drop (L813, L816, L2438; decision
  `linear-state-handle-is-linear`), while `SharedRead<T>` and `Frozen<T>` have
  drop.
- A constant-extent array of zero elements whose element type lacks drop also
  lacks drop (L817; decision `release-actions-follow-what-runs`), while its
  release does no work.

OWN-15 defines owned parts from place steps [EXEC-2, EXEC-3], not from the
placement column.

### #461 (S5, chapter 8, the operation table)

- OP-14: admit as the consumed argument a window [WIN-1] whose length is
  proved zero, and, for a window whose row places it only as the content of
  its owner [TYPE-12, placement], that owner with the window as its content;
  by the property table and not by a list of shapes. PROV-6 cites OP-14 as
  that route. This admits exactly today's writable set (L1312): the
  constant-extent windows bare, and the three runtime-capacity windows as
  `Box` content. It drops only the bare runtime-capacity `Slots<T>` and
  `Ring<T>`, which TYPE-9 forbids outside a `Box` and so cannot be written,
  and it admits no source struct that holds a window, an `opaque` or `nodrop`
  one included (decision `opaque-structs-have-no-usable-constructor`).
- OP-11: the equality allowance cites OWN-7's equal-or-disjoint judgment (two
  places of one length whose every position is identical steps or index steps
  on injective subscripts) in place of "equal-depth slots" (L1277), so
  field-ending targets are admitted, as probe (b) shows main does.

### #464 (S8, chapter 11, proof)

- REF-4 now states for every formation, wherever written, that the reference's
  `len` is `hi - lo`; delete the line that states it for a `let`-bound range
  only (L4034, ENT-3.S6, merged into STATE-2).
- OWN-7 is the relation by which a write removes overlapping places from the
  state; with it, probe (a) keeps its fact.

### #465 (S9, chapter 12, concurrency)

Define once, over OWN-15, that a value reaches its owned parts and,
transitively, the owned parts of every object value that a handle among them
names. Then:

| Walk | Today's members | Reads |
| --- | --- | --- |
| SHARE-1 L2438, a linear state has no part that is its own handle | field, payload, element, `Box` content, `Shared` state | reach |
| SHARE-1 L2441, a frozen value holds nothing that changes | field, payload, element, `Box` content | owned parts |
| SHARE-2 L2488, a guard's footprint holds no self-changing host handle | field, payload, element, map entry, `Box` content | owned parts |
| SHARE-3 L2497, a decision-cell-free boundary | field, payload, element, `Box` content, shared and frozen content | reach |

### #466 (S10, chapter 13, rejections)

- OWN-1 L706's sentence on where OWN-1 forms no candidate, and REF-3 L748's on
  where FN-1 forms none, go to DIAG-1's cross-rule order.
- PROV-6 L860, what the checked program retains of linearity, release graphs,
  destructuring binders and bounds, goes to DIAG-2.
- Chapter 7's rules state on their `Rejection:` lines which rejections carry a
  repair, as DIAG-1 L2220 asks of owning rules: OWN-1, OWN-16, REF-1 to REF-4,
  PROV-6, PROV-7 and WIN-3 do; OWN-11, OWN-17, LIV-1 and WIN-4 do not.

### #481 (T1, transfers that lose facts)

The case of probe (a) is accepted in the redesigned language and rejected by
OP-4 today; its control (a') is rejected in both. Both cite OWN-7.

### #484 (T4, types and storage)

- The case of #259 item 8: the residual refusal is PROV-7's alone (the owner's
  question `partial-consume-owner`, option 1). The cases that expect PROV-6
  for a partial consume, such as `prov6-neg-linear-value-partially-consumed`
  and `systcp-connection-moved-half-kills-binding`, move to PROV-7.
- PROV-7 also owns the refusal of a final `..` that covers a part lacking
  drop, in an own-place arm or a destructuring consume (active L831 and
  L885-L886, which WIN-3 owned): `win3-neg-arm-rest-covers-linear-payload`
  moves from WIN-3 to PROV-7.
- An assignment over a live place whose type lacks drop is WIN-4's (active
  L888): `win3-neg-overwrite-linear-place` moves from WIN-3 to WIN-4.
- PROV-6, STOR-3 and WIN-3 have several destinations now; a case citing one of
  them needs a ledger entry naming the new ids it exercises (PROV-6, PROV-7,
  OWN-13, STOR-3, TYPE-12, FN-2, WIN-3, WIN-4).

### #485 (T5, operations)

The case of probe (b), citing OP-11 and OWN-7: accepted today and in the
redesigned language.

### #486 (T6, ownership, references and effects)

OWN-1 and REF-4 have several destinations now. A case citing OWN-1 names one
or more of OWN-1 (consumption of a place not rooted in an own-mode binding),
OWN-16 (the spelling of a consumption), OWN-17 (a dead binding), TYPE-12 and
FN-2; a case citing REF-4 names REF-4 and, for the origin table, TYPE-12.

### #487 (T7, parallelism and shared state)

Reach over owned parts tightens two walks at their edges. L2438 also follows
map entries and the objects that read-only and frozen handles name, which
refuses a linear state that holds a read-only handle to its own object: that
handle keeps the last close from returning the state. L2497 also follows map
entries.
