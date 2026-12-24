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
| A `Paged` storage's page count is zero where its length is zero, above zero where the length is, and at most the length, in every state | TYPE-12, STATE-2 | `docs/manual/04-storage.md` shows page 0 read after one append with no test of `pages.len`, accepted, and page 1 after 512 appends of `u64`, rejected at OP-4; a page past the first needs a test of `pages.len` |
| A window's `head` is at most its capacity in every state; `head < cap` is not derived, since both are zero at capacity zero | TYPE-12, STATE-2 | nothing for `head <= cap`, which the active rules derive too; the storage chapter must not state `head < cap` |
| After `split_off`, a reference to an element before the split stays valid, and one to an element that moved ends; `take_back` and `remove_at` end every reference into the window | REF-2, OP-10 | the references chapter shows a reference to element 0 read after a split at 2, accepted, and one to element 2, rejected at REF-2 |
| A loop overlaps its iterations through a helper that tests its index against the array's length and then accumulates or marks, unless the value it writes has a measure of its own. A call counts by its declared row, and an append in each iteration keeps a loop sequential | PAR-1, PAR-4 | the parallelism chapter shows the length-testing helper as a parallel loop; a helper whose row names a whole record beside its row narrowed to the field, which overlaps; and the append loop beside the loop that fills by index, which overlaps |
| A condition its basis decides is rejected as redundant, where deleting the test is the repair, or as decided, where it needs a rewrite | OP-5, DIAG-1, DIAG-3 | the control-flow chapter says the deletion request removes the redundant ones and lists the decided ones: a value `if` whose kept branch delivers more than once, repaired by ending it in one delivery, and a kept branch that releases a box or a handle, or joins a started call, at its end, repaired by calling `release` or naming the call's binding where the branch ended, and a test without which a call started before it would be joined later, repaired by naming the call's binding before the statement that holds the test, and a condition that calls a function, repaired by binding the call's result before the test, and a kept branch that declares a name the enclosing block declares later, repaired by renaming it; and the chapter says the request lists the statements a deletion leaves unreachable, which a person deletes |
| At a loop header a rebound reference has one path shape for each root; where a second shape enters or continues, it may name every place below their longest common prefix | REF-1, REF-2 | the reference chapter (`06-references.md`) shows a loop entered with `q` at `s^.a` or `s^.b` that writes through `q`: a reference to `s^.c` formed before the loop and read after it is rejected at REF-2, and the same program with that reference formed again after the loop is accepted; the draft's cases `ref2-neg-loop-entered-on-two-fields-covers-a-third` and `ref2-pos-loop-entered-on-two-fields-reference-formed-again` hold both programs |
| A `&[T]` or `&Run<T>` parameter carries its elements' invariants: the caller proves them, the function may use them, and it proves them again before it returns once it has written the range | INV-2, REL-3 | the types chapter, where it treats type invariants, shows a function that sets one element of a `&[Sealed]` to a value its invariant admits, after which the caller hands the whole container on, accepted; and one that leaves the element broken, rejected at REL-6 at its return |
| A generic function that writes elements in a loop is rejected at its own return for a type that carries an invariant, since a loop's header keeps nothing of what the loop writes and the function cannot write the invariant of `T` | STATE-5, REL-6 | the same chapter shows `spread<T: copy>(part: &[T])` used at `Sealed`, rejected at REL-6, and the same function for `Sealed` alone with the header invariant written out, accepted |
| What `box_new`, `frozen_new`, `slots_from_array`, `slots_into_array` and the filled constructions return holds what they were given, so a value that satisfies its invariant still does in the box, the window or the array | OP-13, STATE-3 | the storage chapter shows a `Sealed` put in a box and the box handed on, accepted |
| The state `shared_close` hands back satisfies its type's invariants where the result is `Some` | STATE-2 | the sharing chapter shows a field of a closed state used as a subscript its invariant bounds, accepted, with no test |
| A function that receives a `Frozen<T>` learns no invariant of the value it holds | INV-2, TYPE-12 | the sharing chapter shows `look(it: &f^.inner)` for a parameter `f: &Frozen<Sealed>`, rejected at REL-6 |
| After a call that ensures `cell^[k] unchanged`, the caller keeps what it knew of the element's fields | DER-1, MSR-3 | nothing if the manual shows such a caller already, since the active rules accept it too |
| `swap` owes no type invariant, so a generic function exchanges two elements of a type that carries one | REL-3, OP-11 | the functions chapter shows `turn<T>(part: &Slots<T, 4>, left: u64, right: u64)` used at `Sealed`, accepted, which the active rules reject at FN-8 |

The refusal of a `Bool` written alone prints no repair now, because the
command line applies the active rules and no applied repair can be checked
there. It gets its repair, `is True` after the value, with the accepted
program that results, in the change that makes the draft active (decision
`repairs-pinned-with-applied-sources`).

For the same reason, the repair of an unproved goal that tests a `Bool`, as
`requires a == b;` does where the call passes `False()` for `b`, offers only
the guard. The same change adds the routes that state the goal in a contract
or an invariant, spelled with `is True` or `is False`.
