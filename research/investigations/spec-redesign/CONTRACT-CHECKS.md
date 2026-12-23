# Nested subscripts, contradictory contracts and result names: what main does

Each program was judged under both rule sets on main at `8a55af0e3`
(2026-12-23), by a temporary library test that called
`check_under(.., RuleSet::Active)` and `check_under(.., RuleSet::Draft)`:
runs 51444233719, 51445308674, 51449240794 and 51450321716. `a` and `b` are `&[Slots<u8, 8>]`, `i` is
`u64`, and the contract bounds `i` and `b^[i].len` unless the row says
otherwise. "unsupported" is a stop with `CompositeValues`.

| Program | Active | Draft | The draft's rule |
| --- | --- | --- | --- |
| `invariant low: 0_u64 <= a^[b^[i].len].len;` | reject INV-1 | unsupported | accept [REL-2, REL-3] |
| `use (0_u64 <= a^[b^[i].len].len);` | reject PRF-1 | unsupported | formed and judged [PRF-1] |
| `define w = a^[b^[i].len].len;`, used in a `requires`, an `ensures`, a range clause or not at all | unsupported | unsupported | accept [REL-1, REL-2] |
| `define at = b^[i].len;` with `a^[at].len` in a `requires` or an `ensures` | unsupported | accept | accept |
| a nested subscript written in a range clause, in its ranges or its conclusion, below its binder included | accept | accept | accept |
| `define at = i + 1_u64;` with `source^[at].len`; the same with `i - 1_u64`, `iand(i, 1_u64)`, `i +wrap 1_u64` and `cvt::<u8, u64>(i)` | unsupported | accept | accept |
| the same definition with no bound on `at` | unsupported | reject REL-6 | reject REL-6 |
| `define at = i * 2_u64;` with `source^[at].len` | unsupported | unsupported, the new checker forming no value | accept [REL-2] |
| `define at = 10_u64 - i;` with `source^[at].len`, `i <= 10_u64` required | unsupported | unsupported, the new checker forming no value | accept [REL-2] |
| `define t = i + 1_u64; define at = iand(t, 7_u64);` with `source^[at].len` | unsupported | accept | accept |
| the same with `t = i * 2_u64` | unsupported | unsupported, the new checker forming no value | accept [REL-2] |
| `source^[at].len` as a range clause's end, `at` being `i * 2_u64`, or `10_u64 - i` with `i <= 10_u64` | accept | accept | accept |
| the same with `10_u64 - i` and no bound on `i` | accept | reject REL-6 | reject REL-6 |
| `define at = i * j;` with `source^[at].len` | unsupported | reject REL-5 | reject REL-5 |
| an interface member with `requires 5_u64 <= x; ensures r <= 3_u64; ensures x <= r;` | accept | accept | reject CALL-6 |
| an interface member with `ensures r < x; ensures x <= r;` | reject CALL-6 | reject CALL-6 | reject CALL-6 |
| an interface member returning `s: Span`, whose type invariant is `span.start <= span.end`, with `ensures s.end < s.start;` | accept | accept | reject CALL-6 [REL-3] |
| an interface member of a parameter `s: Span` with `requires s.end < s.start; ensures r < 1_u64; ensures 2_u64 <= r;` | reject CALL-6 | reject CALL-6 | accept, its requirements alone being contradictory [REL-3, STATE-1] |
| a function with contradictory requirements alone | accept | accept | accept |
| `for (k in 0_u64..a^[b^.len].len)` | reject ENT-2 | reject ENT-2 | accept [GRAM-13, STATE-5] |
| `for (k in 0_u64..a^[b^[i].len].len)` | reject ENT-2 | reject ENT-2 | accept [GRAM-13, STATE-5] |
| `for (k in 0_u64..nodes^[b^.len].count)`, `count` a readonly field | reject ENT-2 | reject ENT-2 | accept [GRAM-13, STATE-5] |
| `for (k in 0_u64..nodes^[i].count)` | accept | accept | accept |
| `for (k in 0_u64..nodes^[i].tag)` and `nodes^[b^.len].tag`, `tag` a writable field | reject ENT-2 | reject ENT-2 | accept [GRAM-13, STATE-5] |
| a definition named as the result, no `ensures`, or routed ones only | accept | accept | reject TYPE-6 |
| the same with an unrouted `ensures` | reject FN-9 | reject FN-9 | reject TYPE-6 |
| a result named as a parameter, no `ensures` | accept | accept | reject TYPE-6 |
| the same with an unrouted `ensures` | reject FN-9 | reject FN-9 | reject TYPE-6 |
| two results of one name, with or without an `ensures` | accept | accept | reject TYPE-6 |
| a result named as a named const, no `ensures` | accept | accept | not stated |
| a result named as a const generic, no `ensures` | accept | accept | not stated |

The active specification rejects a result name that repeats a parameter, a
definition, another result or a competing live declaration [TYPE-6, FN-9]
whatever `ensures` the function has, and its ENT-2 admits
`a^[b^.len].len` and `nodes^[b^.len].count` as endpoints, `b^.len` being a
term [MSR-1], but not `a^[b^[i].len].len`.

A sum in a contract assumes nothing about its operation's domain: with
`define t = i + 1_u64;` masked by `iand` or compared in a requirement, and
with `define t = i * 2_u64;` compared in one, a body that computes the same
sum still rejects at OP-17 under the draft.

A function whose exit is reachable cannot show the missing contradiction: a
postcondition that contradicts the requirements is not derived at the exit
and rejects at REL-6. It shows where no body is checked.

No function in Firn-wf (2929), Halo-wf (1441), Snowghost-wf (11119), `lib/`
(306), `tests/` (11276) or `research/` (2885) has a result named as a
parameter, another result, a definition or a const generic, or as a named
const of its record; for the first four, no named const of its directory
either (a text scan on 2026-12-23, which finds each planted form but the
const).
