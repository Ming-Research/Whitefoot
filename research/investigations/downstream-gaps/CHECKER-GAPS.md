# Gaps of the new checker in joins, slices, loops, permission and definitions

Question: of fourteen differences reported between the draft (`spec/next/`), the
new checker and each other, which are faults of the checker, which are rules of
the draft to change, and what does closing them change elsewhere? Asked by #1839,
on 2026-12-24. The verdicts are the draft rules' ones. "Before" is the checker
of main at that day (runs 51557220581 and 51559333361).

## What was found and done

| Gap | Before | Now | Witness |
|---|---|---|---|
| 1. A join's change that names a part an earlier join chose | the change is not recorded, so a later choice among such values has no bound; REL-6 | accepted, STATE-4 | `state4-*-a-choice-of-changes-by-a-part-an-earlier-join-chose*` |
| 1b. A join's change written as a sum that its fork already names | the change is not recorded, whoever chose the values; REL-6 | accepted, STATE-4 | `state4-*-a-choice-of-three-changes-by-one-sum*` |
| 2. A step with a run-time multiplicity in `apart` | RANGE-4 | the certificate holds and the loop is permitted, PAR-3 and PRF-1 changed | `driver/draft_rules/tests/permissions.rs` |
| 3. An element of a slice that partly overlaps a written one | its fact is lost | unchanged: the draft stays; a read from the array keeps the fact | `own7-*-an-element-past-a-written-slice-*` |
| 4. The length of a slice a join chose | no bound; a range requirement of the slice needed an invariant that states the length | the join still gives no bound (STATE-4 unchanged); the DER-1 that main has since PR 1362 tries the requirement's premises, so the program is accepted without the invariant | `der1-*-a-range-requirement-of-a-slice-a-join-chose*` |
| 5. A call through a rebound reference | every place the variable ever names is written | the places it may name at the call | `kernel_permission/rebound.rs` |
| 6. A frozen map with shared handles in its entries | accepted, which was unsound | SHARE-1 | `share1-*-frozen-*map*` |
| 7. The length of a slice beside a write of its elements | the pair overlaps | the length is a value of the reference (MSR-1, REF-4); a window's length still overlaps a call that may shorten it | `kernel_permission/run_lengths.rs` |
| 8. `+wrap` and ten like operators in a definition | accepted | REL-1 | `rel1-*-definition-*` |
| 9. A proof that names the first statement's fact though it needs none | not a fault of the new checker | no change | below |
| 10. Key sets derived in two places | a loop refused beside a write of another key set | one derivation, and the loop is permitted | `entries_a_loop_selects_below_a_cursor_depend_on_their_own_key_set` |
| 11. The capacity bound of a length with cases | not given, so a later choice between such lengths has no bound; REL-6 | given at the read, the program's or a relation's, and only there; a join's bound reads the capacity's own facts through it, as through the bound of a plain length | `state2-*`, `state4-*-within-the-capacities-bound*` |
| 12. The order of two reads of one value | one outcome in every order | no change; a test keeps it | `a_value_read_from_two_versions_gives_one_outcome_in_every_order` |
| 13. A write below a reference rebound deeper | every field below the root is renewed | the steps after the unknown part are compared, STATE-5 | `state5-*` |
| 14. A write of one variant's payload | another variant's facts are lost | they are kept, STATE-3 changed; validity and permission still overlap | `state3-*-a-write-of-*`, `ref2-*-variants-*` |

A linear state that holds its own handle inside a map was already refused, by
PROV-6; two cases keep it.

### Gaps 1 and 11 under main's derivation

The programs these gaps were reported with, a range fact read through one join,
have been accepted by main since PR 1362, whose DER-1 tries a range fact's premises
as cases: with either change disabled, all cases written for them still passed (run
51747332630). A join's choice is still probed and never split. So where a last join
chooses among values that earlier joins chose, only the bounds those joins recorded,
or that the reads gave, refute its inputs. The cases named above are of that shape,
and each accepted one is rejected with only its change disabled (run 51757818522,
over main `8d1aee757`).

Gap 1b was found while looking for them (run 51751293469). Of three branches one
after the other that write `x + n`, only the first join recorded `x' - x - n <= 0`.
At the later forks the sum was one value already, and its name hid `x`. The sum is
now read as its operands there.

### Gap 9

The report was of the active checker. The new one permitted all three of its
programs, also the one whose second statement is safe only through the first's
postcondition, which it should refuse. #1945 now judges each statement without the
facts of the other; its tests in `kernel_permission/alone.rs` refuse a pair that
rests on the first statement's postcondition.

### Limits found on the way

- A list walk that writes through a cursor and leaves by `break` loses the
  facts beside the written field after the loop, while the same walk without
  the `break` keeps them. The draft says so: only a loop's header compares the
  steps after an unknown part (STATE-5), and a write inside the body follows
  OWN-7, by which an unknown part overlaps everything below its root (STATE-3).
- A product used in `apart` must be proved not to overflow where each iteration
  begins. Where only a test inside the body bounds it, the test goes before the
  loop.
- A function with an `apart` loop still takes the active checker's verdict
  (#1972 removes that), so for gap 2 the tests judge the certificate and the
  permission, not the program's verdict.
- An atomic statement of the active rules may have two targets on one object,
  whose state the checker then keeps as two roots. A write through one is
  still taken as a write of the other. The limit costs a draft program
  nothing: of a statement's targets there at most one has a state that may
  change more than once, and the others are cancellation states, which the
  statement only reads (SHARE-2). Targets are whole handles, and two of
  different types are taken as apart, so a write of the ordinary object is no
  write of a cancellation state. Two cancellation states are taken as possibly
  one object, and no statement writes either.

## What it changes elsewhere

The new checker of main and the changed one were run over the corpus, 39,507
answers and permissions each, and over Firn, Halo and Snowghost at the pins of
`.github/measure-programs.pin`. Run 51757818523 repeated all of it over main
`8d1aee757`, with 39,609 lines a side for the corpus, and found the same
differences and no other.

- Obligations: no answer differs, over the corpus (run 51583662419), Snowghost
  (run 51581156349) or Firn and Halo (run 51574527009).
- Counted loops: no permission differs (run 51583662419).
- Adjacent statements of Firn and Halo: no permission differs, of 7,149 and
  3,371 pairs permitted (run 51583662419).
- Adjacent statements of Snowghost: one more pair is permitted, 13,337 in all
  (run 51583662419). In `has_pseudo` of `renderer/style/cascade.wf`, a call that
  writes the elements of the slice `out` stands before `let count = out^.len;`.
  The length is a value of the reference, which the call does not change (gap 7).
- Adjacent statements of the corpus: eight pairs turn from not proved to permitted
  and none the other way.

| Case | The two statements | Why they are apart |
|---|---|---|
| `fn9-neg-postcondition-after-parameter-rebinding` | `let one = 1_u64;`, `set p^ = 0_u64;` | `p` names the caller's cell there and the local `one` only after a later `set` |
| `share2-pos-entries-reference-kept-across-loop-rounds` | `let fresh = &m^[chosen^];`, a call that reads through `previous` | both only read the map and the key sets |
| `share2-pos-entries-length-reference-across-loop-rounds` | the same formation, a read of a kept length | both only read |
| `share2-pos-entries-reference-written-across-loop-rounds`, `share2-pos-entries-written-over-overlapping-sets-across-loop-rounds` | the same formation, a write of an entry through `previous` | the formation reads the key set, which the write of an entry leaves, and no entry |
| `share2-pos-entries-reference-formed-in-a-branch` | the branch that rebinds `current` and `chosen`, a read through `previous` | the branch writes two other variables |
| `ref2-neg-entries-kept-from-the-round-before-while-this-rounds-index-differs` | a branch that inserts into `sets^[j]`, `let chosen = &sets^[n];` | the formation reads no element of `sets` |
| `ref2-pos-payload-of-kept-entries-after-another-position-of-them-is-replaced` | a write of position 1, a read below position 0 | two positions of one selection are two entries |

Before, each of these met an access whose place the checker did not know.

Under the draft's rules, main at `8d1aee757` and this change merged with it were
compared over every case of the corpus and of `tests/conformance/next/cases` that
main has (run 51757818560). Two cases took over 90 s in this instrument on both
sides and were not compared: `rel6-neg-instances-of-two-rounds-past-the-ceiling`
and `rel6-pos-instances-of-two-rounds-at-the-ceiling`; the ledger's check holds
their verdicts.

Both comparisons gave the same differences and no other when repeated over main
`29c850000`, with 40,468 lines a side for the corpus (run 51788414302) and 4,942
verdicts under the draft's rules (run 51788414508).

- Verdicts: one differs. `x-base64-rfc-vectors-run`, whose definition uses
  `*wrap`, is refused (REL-1, which the compiler cites as FN-8). The ledger already
  replaces it at the switch by `x-base64-rfc-vectors-exact-product-run`.
- Counted loops: no permission differs.
- Adjacent statements: eleven pairs turn from not proved to permitted, and none the
  other way. Three are of the table above. Five are the `-one-object` twins of the
  `share2` cases there, their forms under the draft, for the same reasons.
  The other three:

| Case | The two statements | Why they are apart |
|---|---|---|
| `ref2-pos-loop-rebinding-replaced-before-the-backedge` | `set x^ = 1_u64;`, `let y = 5_u64;` | `x` names the caller's cell there and the local `y` only between two later `set`s |
| `ref2-pos-entries-formed-again-each-round-beside-another-key-set` | `key_set_insert(keys: &sets^[j], …);`, `set seen = entries^.len;` | the entries were selected by `sets^[i]`, and `i != j` |
| `ref4-pos-run-length-kept-across-an-element-write-call` | `let length = out^.len;`, a call that writes elements of `out` | the length is a value of the reference (gap 7) |

The comparison also caught two faults of the change itself, each now kept out
by a test:

- A write through one target of an atomic statement was permitted beside a write
  through another target on the same object, in
  `share2-pos-two-key-set-targets-on-one-map` (run 51577628562).
- A passed slice's length was asked while a loop's writes were being found,
  which made that length depend on itself, and ten functions of Snowghost got no
  permission (run 51574527009). A loop's writes need no length, so none is asked
  (run 51577628562).

## Sources the switch must rewrite

No definition in `lib/`, `docs/`, `tests/programs`, Firn, Halo or Snowghost uses an
operator that gap 8 refuses. 36 programs under
`tests/codegen/cases/bounds/output-capacity-lockstep/` do, by
`define covered = groups *wrap 3_u64;` (one with `4_u64`), whose rewrite is
`define covered = 3_u64 * groups;` (not run).
