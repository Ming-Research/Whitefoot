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
| A float comparison written alone is no relation, as a `Bool` is none: `requires fge(v, 0.0_f64);` is rejected, through a definition as well | REL-2, REL-5 | the contracts chapter shows `requires fge(v, 0.0_f64) is True;` and `requires fge(v, 0.0_f64) == flag;` accepted and `requires fge(v, 0.0_f64);` rejected at REL-5 |
| A relation is no side of `==` or `!=`, which compare two values: with `define below = x < y;`, `requires below == flag;` is rejected, and so are two relations compared and a domain query compared with a `Bool` | REL-1, REL-5 | the contracts chapter shows `requires bnot(bxor(below, flag is True));` accepted, `requires below == flag;` rejected at REL-5, and `requires flag == other;` over two `Bool` parameters accepted |
| A relation holds at most 4096 expression nodes once its definitions are written out: a literal, a name, `entry`, each selection, subscript and measure, each operation, comparison and variant test is one, and parentheses and a definition's name are none. In a range clause each end of a range, each guard and each conclusion is counted on its own | REL-2, REL-5 | the contracts chapter states the limit and what it counts; a chain of `define`s that each double the one before reaches it at the eleventh |
| An effect row states the entries of each category in the order of the parameters at their roots, and those of one parameter in the byte order of their paths, as `writes(rows.len), writes(rows.next)`; the repair is to reorder them | EFF-1 | the effects chapter shows a row over two parameters and two fields accepted in that order, and the same row in another order rejected at EFF-1 |
| `free_empty` on a window not proved empty is rejected at REL-6, as any requirement not derived at a call is | OP-17, REL-6 | the rejected example of a window of `nodrop` elements in `docs/manual/04-storage.md` is marked `reject REL-6`, and the `OP-14` row of `docs/safety-claims.md` cites REL-6 beside it |
| A certificate step that is inactive at the current instance states nothing there and is no failure: a step that names a fact inactive there, and a step written as a comparison that orders no integers there, as `use (value <= value);` does at `Bool` | PRF-1, PRF-2, REL-3 | the proof chapter (`10-proof.md`) shows a generic function whose step one type needs and another type makes inactive, both accepted |
| A certificate step may name a type's invariant, its first value being the value that has it, as `use small(values, i);` does. A named step whose range fact the state holds without a condition is not derived, so its values may be literals or values with no equal read, and its instance speaks of the content the fact speaks of: after a write it says nothing of the new content | PRF-1, PRF-2 | the proof chapter (`10-proof.md`) shows a step naming a type's range invariant accepted, a step at a literal value accepted, and a step over a requirement's fact after a write to its content that leaves a target about the new content rejected at REL-6 |
| Whether a certificate is redundant, and whether a step repeats another, is judged once, of the function as written | FN-2, PRF-1 | the same chapter: a call with another type argument does not make a needed step redundant |
| A postcondition's reads are proved defined at each exit that selects it, a read inside `entry(...)` included | REL-3, REL-6 | the contracts chapter shows a subscript in an `ensures` that a guard before the return bounds, accepted, and the same without the guard, rejected |
| At a loop header a rebound reference has one path shape for each root; where a second shape enters or continues, it may name every place below their longest common prefix | REF-1, REF-2 | the reference chapter (`06-references.md`) shows a loop entered with `q` at `s^.a` or `s^.b` that writes through `q`: a reference to `s^.c` formed before the loop and read after it is rejected at REF-2, and the same program with that reference formed again after the loop is accepted; the draft's cases `ref2-neg-loop-entered-on-two-fields-covers-a-third` and `ref2-pos-loop-entered-on-two-fields-reference-formed-again` hold both programs |

The refusals of a `Bool` written alone, a float comparison's result included,
of a relation compared with `==` or `!=` and of a relation of more than 4096
nodes print no repair now, because the command line applies the active rules
and no applied repair can be checked there. Each gets its repair with the accepted program that results, in the
change that makes the draft active (decision
`repairs-pinned-with-applied-sources`): `is True` after the value for the
first, for the second `bxor` for `!=` and `bnot` of it for `==`, with
`is True` after a `Bool` side, and for the third the split of the relation into
several clauses.

For the same reason, the repair of an unproved goal that tests a `Bool`, as
`requires a == b;` does where the call passes `False()` for `b`, offers only
the guard. The same change adds the routes that state the goal in a contract
or an invariant, spelled with `is True` or `is False`.
