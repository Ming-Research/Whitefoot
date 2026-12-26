# Nested subscripts, contradictory contracts and result names

Each program was judged under both rule sets on main at `8a55af0e3`
(2026-12-23), by a temporary library test that called
`check_under(.., RuleSet::Active)` and `check_under(.., RuleSet::Draft)`:
runs 51444233719, 51445308674, 51449240794 and 51450321716. `a` and `b` are `&[Slots<u8, 8>]`, `i` is
`u64`, and the contract bounds `i` and `b^[i].len` unless the row says
otherwise. "unsupported" is a stop with `CompositeValues`. The column
"Draft, item #1855" is the draft's verdict with that item's change, as the
library tests under `compiler/src/driver/draft_rules/tests/` and the ledger
cases state it; "same" is the verdict before.

| Program | Active | Draft | Draft, item #1855 | The draft's rule |
| --- | --- | --- | --- | --- |
| `invariant low: 0_u64 <= a^[b^[i].len].len;` | reject INV-1 | unsupported | accept | accept [REL-2, REL-3] |
| `use (0_u64 <= a^[b^[i].len].len);` | reject PRF-1 | unsupported | judged: accept where the target needs the step and it is derived, reject PRF-1 otherwise | formed and judged [PRF-1] |
| `define w = a^[b^[i].len].len;`, used in a `requires`, an `ensures`, a range clause or not at all | unsupported | unsupported | accept; reject REL-6 with no bound | accept [REL-1, REL-2] |
| `define at = b^[i].len;` with `a^[at].len` in a `requires` or an `ensures` | unsupported | accept | same | accept |
| a nested subscript written in a range clause, in its ranges or its conclusion, below its binder included | accept | accept | same | accept |
| `define at = i + 1_u64;` with `source^[at].len`; the same with `i - 1_u64`, `iand(i, 1_u64)` and `cvt::<u8, u64>(i)` | unsupported | accept | same | accept |
| `define at = i +wrap 1_u64;`, and the same over a definition that reads a nested subscript | unsupported | accept; unsupported over the nested one | reject REL-1, over a plain read since #1839 | reject REL-1 |
| the same definition with no bound on `at` | unsupported | reject REL-6 | same | reject REL-6 |
| `define at = i * 2_u64;` with `source^[at].len` | unsupported | unsupported, the new checker forming no value | accept | accept [REL-2] |
| `define at = 10_u64 - i;` with `source^[at].len`, `i <= 10_u64` required | unsupported | unsupported, the new checker forming no value | accept | accept [REL-2] |
| `define t = i + 1_u64; define at = iand(t, 7_u64);` with `source^[at].len` | unsupported | accept | same | accept |
| the same with `t = i * 2_u64` | unsupported | unsupported, the new checker forming no value | accept | accept [REL-2] |
| `source^[at].len` as a range clause's end, `at` being `i * 2_u64`, or `10_u64 - i` with `i <= 10_u64` | accept | accept | same | accept |
| the same with `10_u64 - i` and no bound on `i` | accept | reject REL-6 | same | reject REL-6 |
| with `n: u8` and `define wide = cvt::<u8, u64>(n);`, `define at = wide * 300_u64;`, `1000_u64 - wide` or `wide + 1000_u64`, each with `source^[at].len`: constants no `u8` holds | not run | unsupported, the new checker forming no value | accept; reject REL-6 with no bound on `at` | accept [REL-2] |
| the element at `wide * 2_u64` or `10_u64 - wide`, required in the contract and read by a body that computes the same sum | not run | reject REL-6, the body's element being another value | accept | accept [REL-2] |
| `define at = i + 1_u64; define low = iand(rows^[at].len, 7_u64); requires low == 1_u64;`, with a body that computes the same `low` and needs it to be 1; the same with `at` as `i * 2_u64` or a converted sum | not run | unsupported at `[at]` | accept; reject REL-6 where the body reads another element or uses another mask | accept [STATE-3] |
| `define sum = i * 2_u8; define whole = cvt::<u8, u64>(sum); define at = iand(whole, 7_u64);` with `rows^[at].len`, and a body that computes the same `at` | not run | unsupported at `[at]` | accept; reject REL-6 with another mask | accept [REL-2, STATE-3] |
| `define whole = cvt::<u64, u64>(i); define at = iand(whole, 7_u64);` with `rows^[at].len`, and a body that computes the same `at` | not run | reject REL-6, the contract's `at` being `iand(i, 7_u64)` | accept; reject REL-6 with a body that masks `i` itself | accept [OP-17, STATE-3] |
| `define same = cvt::<f64, f64>(v); requires cvt.defined::<f64, u8>(same);`, and a body that converts `same` | not run | reject OP-17, the contract's `same` being `v` | accept; reject OP-17 with a body that converts `v` itself | accept [OP-17, STATE-3] |
| `define at = i + 1_u64; requires rows^[at].len +defined x;`, and a body that adds `x` to the same element; the same with `at` as `i * 2_u64` or `4_u64 - i` | not run | accept; reject OP-17 for `i * 2_u64` | accept; reject OP-17 where the body reads another element | accept [DER-1, OP-17] |
| `define at = i * j;` with `source^[at].len` | unsupported | reject REL-5 | same | reject REL-5 |
| an interface member with `requires 5_u64 <= x; ensures r <= 3_u64; ensures x <= r;` | accept | accept | reject CALL-6 | reject CALL-6 |
| an interface member with `ensures r < x; ensures x <= r;` | reject CALL-6 | reject CALL-6 | same | reject CALL-6 |
| an interface member returning `s: Span`, whose type invariant is `span.start <= span.end`, with `ensures s.end < s.start;` | accept | accept | reject CALL-6 | reject CALL-6 [REL-3] |
| an interface member of a parameter `s: Span` with `requires s.end < s.start; ensures r < 1_u64; ensures 2_u64 <= r;` | reject CALL-6 | reject CALL-6 | accept | accept, its requirements alone being contradictory [REL-3, STATE-1] |
| a function with contradictory requirements alone | accept | accept | same | accept |
| `for (k in 0_u64..a^[b^.len].len)` | reject ENT-2 | reject ENT-2 | accept | accept [GRAM-13, STATE-5] |
| `for (k in 0_u64..a^[b^[i].len].len)` | reject ENT-2 | reject ENT-2 | accept | accept [GRAM-13, STATE-5] |
| `for (k in 0_u64..nodes^[b^.len].count)`, `count` a readonly field | reject ENT-2 | reject ENT-2 | accept | accept [GRAM-13, STATE-5] |
| `for (k in 0_u64..nodes^[i].count)` | accept | accept | same | accept |
| `for (k in 0_u64..nodes^[i].tag)` and `nodes^[b^.len].tag`, `tag` a writable field | reject ENT-2 | reject ENT-2 | accept | accept [GRAM-13, STATE-5] |
| a definition named as the result, no `ensures`, or routed ones only | accept | accept | reject TYPE-6 | reject TYPE-6 |
| the same with an unrouted `ensures` | reject FN-9 | reject FN-9 | reject TYPE-6 | reject TYPE-6 |
| a result named as a parameter, no `ensures` | accept | accept | reject TYPE-6 | reject TYPE-6 |
| the same with an unrouted `ensures` | reject FN-9 | reject FN-9 | reject TYPE-6 | reject TYPE-6 |
| two results of one name, with or without an `ensures` | accept | accept | reject TYPE-6 | reject TYPE-6 |
| a result named as a named const, no `ensures` | accept | accept | reject TYPE-6 | reject TYPE-6 |
| a result named as a const generic, no `ensures` | accept | accept | reject TYPE-6 | reject TYPE-6 |

The draft did not state the rule of the last two rows when the programs were
first judged. Item #1855 added it: TYPE-6's condition 5 judges a result
binder too, so a result may not take the name of a value live where it is
declared.

The active specification rejects a result name that repeats a parameter, a
definition, another result or a competing live declaration [TYPE-6, FN-9]
whatever `ensures` the function has, and its ENT-2 admits
`a^[b^.len].len` and `nodes^[b^.len].count` as endpoints, `b^.len` being a
term [MSR-1], but not `a^[b^[i].len].len`.

With the item's change the active checker rejects each result name of the
table at FN-9, whatever `ensures` the function has, and stops as unsupported
at the endpoints `a^[b^.len].len` and `nodes^[b^.len].count`, for which its
flow has no term. Its other verdicts in the table are unchanged.

A sum in a contract assumes nothing about its operation's domain: with
`define t = i + 1_u64;` masked by `iand` or compared in a requirement, and
with `define t = i * 2_u64;` compared in one, a body that computes the same
sum still rejects at OP-17 under the draft.

The two rows on a converted `u8` are of runs 51489394462, on the item's
branch before a subscript was read as the exact integer, and 51489394977,
after it. A subscript is a relation's integer whatever the types below it
[REL-2], so it is no result of a row at one type. An operand of a row is a
program's value: each `+`, `-`, `*` and conversion written in it is a row of
its own, and each subscript below it such a value too, and so
`iand(wide * 300_u64, 7_u64)` is the body's own value [STATE-3].

The two rows on operands are of `a_row_s_operand_is_the_value_the_body_computes`:
run 51508343595 on main at `d35a0122a`, 51508338950 on the item's branch
before an operand kept what is written, where 11 of its 28 programs missed
their verdict, and 51508336856 after it, where none does.

The ledger's `fn9-neg-indexed-entry-measures-distinct-selectors` has its
target at CALL-6: its two postconditions equate one result with two lengths
that its requirements make 0 and 1.

A function whose exit is reachable cannot show the missing contradiction: a
postcondition that contradicts the requirements is not derived at the exit
and rejects at REL-6. It shows where no body is checked.

No function in Firn-wf (2929), Halo-wf (1441), Snowghost-wf (11119), `lib/`
(306), `tests/` (11276) or `research/` (2885) has a result named as a
parameter, another result, a definition or a const generic, or as a named
const of its record; for the first four, no named const of its directory
either (a text scan on 2026-12-23, which finds each planted form but the
const).

## The downstream programs

Run 51473252733 (2026-12-23) judged every contract that has a postcondition
in four programs, at the commits `.github/measure-programs.pin` names for the
first three: by a temporary library test, under the active rules, so that no
other draft rejection hides a contract. It then took each module's draft
verdict with the judgment and without it.

| Program | Modules | Contracts of functions | Contracts of interface members | Contradictory | Not judged | Draft verdicts with and without the judgment |
| --- | --- | --- | --- | --- | --- | --- |
| Firn-wf, `firn/modules.wfg` | 29 | 1483 | 16 | none | none | identical, 22 accepted |
| Halo-wf, `tests/halo-e2e/modules.wfg` | 17 | 621 | 3 | none | none | identical, 16 accepted |
| Snowghost-wf, `renderer/modules.wfg` | 52 | 2250 | 0 | none | none | identical, 50 accepted |
| `lib/std/modules.wfg` | 13 | 318 | 0 | none | none | identical, 13 accepted |

A contract is counted once for each module whose check judges it. The active
rules accept all four programs.

No program has a contract to rewrite, so no program needs an issue for
CALL-6. The draft's rejections in them are of other rules and are the same on
main at `45b09a8bb` without the item's change (run 51471725604):

- Firn-wf: SHARE-2 at `connection_events/owners.wf:188`,
  `scripting/entry.wf:511`, `commands/collection-scan.wf:484`,
  `persistence/rewrite-dataset.wf:43` and `server/promoted.wf:33`; OP-1 at
  `store/store.wf:54`; and OP-17 at its Halo package's `vm/calls.wf:55`.
- Halo-wf: OP-17 at `vm/calls.wf:55`.
- Snowghost-wf: REL-6 at `css/selectors/anb.wf:721` and PRF-1 at
  `style/cascade.wf:615`.
