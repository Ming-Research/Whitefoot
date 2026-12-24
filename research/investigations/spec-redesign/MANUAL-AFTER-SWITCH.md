# What the manual and the safety claims change at the switch

These rules of `spec/next/kernel-spec.md` change what a program may write, or
which rule a rejection cites, against the active specification. The manual
(`docs/manual/`) and `docs/safety-claims.md` describe the active language and
stay as they are until the draft becomes active (item 480); item 742 then
brings them to the new rules with this list, which is deleted with
`spec/next/`.

| Change | Rule | What to write |
| --- | --- | --- |
| A `Bool` written alone is no relation: `requires flag;` is rejected, in an `ensures`, an invariant, a guard of a range clause and a certificate's comparison as well | REL-1, REL-5 | the contracts chapter shows `requires flag is True;` accepted and `requires flag;` rejected at REL-5 |
| `free_empty` on a window not proved empty is rejected at REL-6, as any requirement not derived at a call is | OP-17, REL-6 | the rejected example of a window of `nodrop` elements in `docs/manual/04-storage.md` is marked `reject REL-6`, and the `OP-14` row of `docs/safety-claims.md` cites REL-6 beside it |
| A certificate step that is inactive at the current instance states nothing there and is no failure: a step that names a fact inactive there, and a step written as a comparison that orders no integers there, as `use (value <= value);` does at `Bool` | PRF-1, PRF-2, REL-3 | the proof chapter (`10-proof.md`) shows a generic function whose step one type needs and another type makes inactive, both accepted |
| Whether a certificate is redundant, and whether a step repeats another, is judged once, of the function as written | FN-2, PRF-1 | the same chapter: a call with another type argument does not make a needed step redundant |
| A postcondition's reads are proved defined at each exit that selects it, a read inside `entry(...)` included | REL-3, REL-6 | the contracts chapter shows a subscript in an `ensures` that a guard before the return bounds, accepted, and the same without the guard, rejected |
| At a loop header a rebound reference has one path shape for each root; where a second shape enters or continues, it may name every place below their longest common prefix | REF-1, REF-2 | the reference chapter (`06-references.md`) shows a loop entered with `q` at `s^.a` or `s^.b` that writes through `q`: a reference to `s^.c` formed before the loop and read after it is rejected at REF-2, and the same program with that reference formed again after the loop is accepted; the draft's cases `ref2-neg-loop-entered-on-two-fields-covers-a-third` and `ref2-pos-loop-entered-on-two-fields-reference-formed-again` hold both programs |
| A subscript of a contract, an invariant or a certificate step may itself be read below a subscript, as in `a^[b^[i].len].len` | REL-1, REL-2, REL-6 | the contracts chapter shows it with `requires b^[i].len < a^.len;` accepted and without, rejected at REL-6 |
| A definition may be a subscript whatever sum it names, `i * 2_u64` and `10_u64 - i` included | REL-1, REL-2, REL-6 | the same chapter: `define at = i * 2_u64;` with `source^[at].len` accepted where the requirements bound `at`, and rejected at REL-6 where they do not |
| Both ends of a counted loop's range may read any integer value, an element or a writable field included, and a measure below a computed subscript | GRAM-13, STATE-5 | the entry that rejects such an end at ENT-2 becomes one that is accepted |
| A result named as a parameter, a definition or another result is rejected at TYPE-6 | TYPE-6 | the rejected example of `08-functions.md` is marked `reject TYPE-6` |
| A contract whose postconditions cannot hold together where every requirement does is rejected at its declaration; the requirements, the range clauses and the invariants of the parameters' and results' types count, and requirements that no call can meet reject nothing | CALL-6, REL-3 | the contracts chapter shows `requires 5_u64 <= x; ensures r <= 3_u64; ensures x <= r;` rejected at CALL-6, and the same without one of the postconditions accepted; and a function returning a struct that promises `start <= end` with `ensures s.end < s.start;`, rejected at CALL-6 |

The refusal of a `Bool` written alone prints no repair now, because the
command line applies the active rules and no applied repair can be checked
there. It gets its repair, `is True` after the value, with the accepted
program that results, in the change that makes the draft active (decision
`repairs-pinned-with-applied-sources`).

For the same reason, the repair of an unproved goal that tests a `Bool`, as
`requires a == b;` does where the call passes `False()` for `b`, offers only
the guard. The same change adds the routes that state the goal in a contract
or an invariant, spelled with `is True` or `is False`.
