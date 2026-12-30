# What the checker protects in one strand

[Overview](DESIGN.md) · [Parallel computation](COMPUTE.md) · [Proof](PROOF.md)

These are working choices from the discussion. The examples are pseudocode.
The sections on a pool's contract, recursion, resource tables and cost are
proposed ways to test those choices. None describes a change to the compiler.

## Start with one name per store

Imagine a single main program. Each name designates one variable. An assignment
changes its contents. The expression `b = a + 1` builds a value for b. Nothing
has to change the name of a, and a remains available. Even a pool need never
leave its variable. This example supplies no reason to add a move operation.

Add a block. It needs local storage, initialization and an end to the locals'
scope. Add a function. Reuse the block by binding names from the caller. Add a
record. Now the record and its field overlap even with one name per root.
Add an array. Two paths can meet depending on data. This is where the language
has to reason about overlap even if it has no reference values at all.

A **place** is an active root followed by field, variant, element or range
selections. The root identifies a particular activation or store. Its name
alone cannot distinguish two recursive activations. A path denotes logical
storage. Registers, reuse of a stack slot and an in-place increment implementing
`y = x + 1` do not change it. A read requires a live root, a valid path, the
right variant and initialized contents. A write requires a valid destination
and establishes the appropriate initialization state. Changing the shape of a
parent can invalidate all the selections below it.

| Question | Smallest witness | What must hold |
| --- | --- | --- |
| Can the next access run? | Access after shrinking an array | The path is valid in the new state. |
| Can an old fact still justify it? | Write `a[j]`, read `a[i]` | The values agree on that path, or split on `i == j`, or forget. |
| Does this still name the same job? | A timer fires after slot reuse | The application's identifier or predicate matches. |
| Can two parameters be reasoned about separately? | Write through one, use an invariant of the other | The write cannot affect that other binding. |
| Can operations overlap in time? | Two calls write one element | An execution proof orders or separates the conflicting accesses. |
| Has a responsibility been discharged? | Leave a file open on an early return | A close, a documented transfer or another permitted terminal state is established. |

These questions can use the same paths. They have different answers. Sequential
writes to one valid place in one block are routine. They need no exclusion rule.

## Bind a call once

```text
let users = create_users(n)
    means create_users(n, users) with users initially empty

fn reset_count(record, out previous)
    requires record.count > 0
    ensures previous == entry(record.count) and record.count == 0
{
    previous = record.count
    record.count = 0
}
```

1. Evaluate arguments and their selectors once in source order. Preserve the
   selected paths. Check types, initialization modes, validity, separation and
   requirements in the caller. An effectful subexpression must finish before a
   later argument can rely on its changes. Recheck any earlier selection the
   evaluation could have invalidated, or reject that call.
2. On entry, give each formal the corresponding place. Changes are changes to
   the caller's place. Local variables still have block scope. Explicit copying
   creates a new value. An output binding is a destination. Its whole required
   result must be initialized on each normal return. A callee cannot read the
   uninitialized part, including through a contract. Returning a descriptor
   into a pool needs an available pool at the caller.
3. Check the body once against the parameter assumptions. A nested call
   composes paths. Recursion uses the same contract at each fresh activation.
   This supports separate compilation and compiled calls without source
   expansion. A backend may pass a small input in a register if behavior agrees.
4. At a normal continuation, apply the substituted write summary. Keep the
   unchanged part of the store. Give possibly written parts fresh versions
   constrained by initialization, types, preserved invariants and the
   postcondition. Keep old values needed by `entry`. No continuation follows
   a nonreturning call.

For `set(i, a[i])`, if i starts at zero and the body changes i to one, the
second binding still selects element zero. It need not keep i constant.
Freezing an index does not freeze the parent array. A path into a variant or
resizable store needs its structural support throughout its use, including
during re-entry. Do not keep a physical pointer over a possible relocation.
Reject a conflicting shape change, or re-resolve under a proved validity and
binding-preservation condition. A function that can shrink a and write its
former last element through a second binding fails the simple rule below.

## The separation choice

For distinct formals i and j, the possible writes through i must miss the
entire portion bound to j, including what keeps j valid. Check both directions.
Treat an output as writable. Treat write access to metadata that can invalidate
a selection as a conflict with that selection. Expand paths through explicit
stores, including aliases reached through copied indices. Sharing a read-only
input is fine. For the initial rule, a whole-array binding covers the whole
array even if a finer analysis would show fewer reads.

| Call | Proposed outcome and reason |
| --- | --- |
| `compare(x, x)` | Admit two reads. |
| `set_both(x, x)` | Reject distinct writable formals. |
| `inspect(a, a[i])` | Admit two reads with a proved bound. |
| `edit_element(a, a[i])` with the second writable | Reject even if the first is read-only. Pass a and i, then operate through a. |
| `edit(a[i], a[j])` | Admit when both paths are valid and any required inequality is proved. An ordinary branch can establish it. |
| `copy_within(a, i, i)` | One array binding. The function can define self-copy. Its body still proves all accesses. |
| `f(record.left, record.right)` | Admit disjoint fields if neither breaks the other's support. Re-establish enclosing invariants before exposing the record. |

Allowing arbitrary aliases would work for some single-threaded bodies. Consider
a callee that reads `limit > 0`, writes zero through another formal and then
divides by limit. Checking the body with independently versioned formals is
unsound if the two can meet. The alternatives are to expose alias cases in
contracts and check those cases, or specialize bodies to actuals. Banning all
repeated actuals also loses read sharing. The proposed middle rule spends some
expressiveness to keep modular checking. It cannot by itself justify blanket
backend alias annotations on entire objects.

A write to an invariant-bearing field can break a relation to a disjoint
field. Either the caller proves the enclosing invariant again before it is
assumed, or the module permits mutation only through an operation that
restores it. A separation proof alone gives no such relation.

An index descriptor binds just its own fields. In `put(pool, d, value)`,
the read of `d.index` belongs to d. The write to `pool[d.index]` belongs
to pool. With one writable pool, `put2(pool, d, e)` can update the same
slot twice in sequence. Passing `pool[d.index]` and `pool[e.index]` as two
writable bindings requires a proof that they differ. Any shorthand for an
implicit store must expose that root in the summary. A copied selector
never creates a fresh storage root.

## Infer the interface

Infer read and write summaries for code with bodies. Produce conservative,
versioned interface artifacts. The caller reads the artifact and contracts
without opening the body. A change that widens a summary invalidates dependent
checks. Indirect calls use a common checked bound. A recursive group can start
with an effect computation over a finite path vocabulary, combine summaries
until stable and widen uncertain indices or growing recursive paths to their
parent. An unresolved write includes all accessible mutable storage it could
reach. A method that cannot bound it more tightly can lose callers or speed.
The inference algorithm and its limits would need a fixed definition wherever
they affect acceptance. Imported primitives need independently justified
summaries even when there is no source body.

No write on an overlapping path gives the useful part of read-only binding
automatically. Contracts also have dependencies. A proof that reads a length
or a guard cannot survive a write that changes its meaning. A proof-only
dependency should never create an executed memory read. A stable handwritten
upper bound is worth revisiting if real module changes cause excessive
rechecking or break clients. The [earlier interface choice](../../../design/decisions/language/effects.md)
favored a visible boundary. Inference must preserve that benefit for the agent
reading a module.

## How far arrays go

A list node can store a next index. A tree can use child indices. A map can
have an array of buckets and an arena of entries. A vector can have a
descriptor `(pool, start, len, cap)`. A pool can use arrays for bytes or
typed cells and a table of allocated intervals. Each level needs a
representation invariant and operations that restore it. A client proves the
contract of an operation once at a call. It should not unfold the allocator on
every subscript.

```text
b = a                     // copy the descriptor
grow(pool, a, required)   // may replace the allocation
read(pool, b, 0)
```

The last read needs evidence about the **current** pool. It needs more than
`0 < b.len`. The extent must fit the live allocation with the required type,
alignment and initialization. Prove the arithmetic before forming the address.
If capacity grants write access, the pool must certify that capacity too.
Removing or reusing a region changes those facts for every descriptor that may
reach it. Through either descriptor, a payload write changes the same
underlying place. A descriptor's copied length cannot certify storage or grant
a second right to free it.

Three outcomes matter.

- The allocator kept the region and the proof survived. The read can proceed.
- The region disappeared or its validity is unknown. The unchecked read fails
  verification. Code can branch on an ordinary lookup with a checked result.
- A new compatible region occupies that location. If all current access
  conditions are proved, storage safety alone allows the access. A client
  promising to address the old record must check a stronger condition. A
  generation number must not wrap while an old observation can still be used.

A copyable value may contain an index. A **store** has its own identity.
Copying a whole store, if provided, must construct independent storage or have
an explicitly shared representation with the same logical root. Copying raw
allocator metadata and then freeing through both copies breaks the model.
A file number has the same problem. One possible representation puts open,
in-flight and closed state in an explicit table. Copies of an index reach that
same entry. Close changes the table, including any obligation to close on the
normal exits. The implementation still needs to prove reclamation exactly
once. A descriptor escaping the scope of its pool is inert without a compatible
store and proof. A bare physical address with implicit authority would undo
this argument.

A no-copy type might improve diagnostics or make a library proof cheaper.
This example alone does not demand a language-wide move discipline. Conversely,
a table that forces a lookup on every access, a global allocator lock or a
reference count on every copy could lose the performance case. Compare against
a scoped direct binding and an affine owner before committing. The remaining
test is an allocator with reuse and growth, two simultaneous descriptors, and
a real immutable frame shared by many recipients. Prove disjoint live regions,
release accounting and safe relocation below the array interface.

## What could force a retreat

General escaping references would require a rule about the continued validity
of selected locations. First try indices plus a bound store and structured
outputs. If a real callback needs to retain storage, give it a stable slot and
an explicit end condition. If this changes the asymptotic cost, or no local
proof of the end is practical, compare a narrowly scoped lifetime or transfer
rule on that example. The model removes a reason to require surface syntax.
It leaves real work for the storage proof and for libraries.
