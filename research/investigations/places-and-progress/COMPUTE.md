# What a parallel execution may change

[Overview](DESIGN.md) · [Places](PLACES.md) · [Services](SERVICE.md)

The distinction between permission, order and progress came from the
discussion. The exact contracts below are proposals. The examples use
pseudocode. No new keyword is assumed.

## Try the sequential language first

For an ordinary program specify its observations before choosing a scheduler.
Keep the returned values, the reachable storage at an interface, ordered
interactions with the environment including their prefixes, and completion,
explicit exit or divergence. Relate the same external choices at corresponding
operations. Do not require identical elapsed time. An actual clock read,
failure result, allocation observation or deadline decision is an input at a
specified operation. It cannot be moved to another operation by relabeling an
execution. A race-free implementation must realize a permitted source history.
A finite-prefix check also needs a progress argument. Silently running for
ever could otherwise match prefixes of a program that must print and finish.

This **strengthens** the default relative to the [draft, PAR-1 and HOST-1](../../../spec/next/kernel-spec.md).
HOST-1 allows independent external effects even while an earlier member never
completes. Retaining that policy is a real alternative. It gives the writer
more implicit overlap and puts the cost of requesting all observable order on
resource modeling. The strong default makes refactoring a loop into calls less
surprising. Test its lost overlap on actual pipelines.

```text
compute_forever()
print(stdout, "hello")
```

The ordinary source never prints the second line. A later calculation in
private storage is harmless only if its effects, use of resources and ability
to impede required work stay unobservable. Printing early cannot be undone.
Giving both operations stdout when both print catches one conflict. It cannot
represent the dependence on **reaching** the second line when the first uses
no output. This is the difference between a storage dependence and control.
Likewise `write(file, data)` followed by `flush(file)` must respect the same
logical file. Two wrappers for one endpoint cannot make those effects
independent. A pipe adds a separate concern. A serial blocking read before the
only write may never complete. A compiler cannot promise to make it work by
running the write early. Express both requests as outstanding if that is the
protocol. See [services](SERVICE.md).

Check the program first. An optimizer then tries proofs of independence,
commutation or a refinement specialized to the operation. A missing optimization
proof costs potential speed. A missing domain proof rejects the operation.
An explicit assertion promising separation is itself a proof obligation.
The [draft plan](../spec-redesign/SKELETON.md) already distinguishes these
outcomes when derivation hits a limit.

## Try breaking the simple disjointness test

| Source pattern | Required argument | Possible execution |
| --- | --- | --- |
| `dst[i] = f(src[i])` | Both arrays valid, no harmful overlap including inside f, independent obligations | Split ranges or vectorize. |
| `dst[index[i]] = v[i]` | Distinct live destinations, or an independent proof of the required last writer | Scatter. Otherwise keep order. |
| `hist[index[i]] +=wrap 1` | Same modular domain, no observation of intermediate values, valid inputs | Private counts and combine, or a hardware increment. |
| `x = 7` twice | Same value, no intermediate observer and no other effect | Elide a redundant store. Concurrent plain writes still race. |
| `ticket[i] = take_next(counter)` | Returned old values matter | Derive offsets preserving order, or use the source order. |
| `a[i] = a[i-1] + 1` | Cross-iteration read sees its required predecessor | Keep the dependence unless a different algorithm is proved equivalent. |

For checked signed eight-bit addition, start at 127, add -1, then add 1.
Both source additions fit. Swapping the two fails immediately. Mathematical
commutativity alone does not authorize reordering, reassociation or a raw
machine instruction. Every new intermediate needs its domain, or an equivalent
wider implementation whose result and observable behavior agree. A source
operation returning an overflow result has to preserve that result too.

[Snowghost's producer](https://github.com/Ming-Research/Snowghost-wf/blob/906f234872159c56bf2a96d160801c9d9451ba0a/renderer/style/levels.wf#L62-L90)
fills an inverse array. Its
[consumer](https://github.com/Ming-Research/Snowghost-wf/blob/906f234872159c56bf2a96d160801c9d9451ba0a/renderer/style/levels.wf#L172-L188)
uses `positions[slots[k]] == k` for valid entries and a separate depth
relation for parent reads. Equal destinations imply equal iteration indices
by substitution. This is a good witness for distinctness. The algorithm
should be free to prove the same property at construction, for example by
showing every existing valid entry smaller than the fresh one and preserving
pairwise uniqueness. Test expressing and transporting that induction without
allocating the inverse at run time. The [proof-data investigation](../proof-only-data/DESIGN.md)
records the extra binder needed for all segments. A new checker still owes a
finite derivation and a cost comparison. Repeated histogram keys cannot have
this inverse.

The permitted transformations form an open collection. A language with a
short list as its *only* permission would exclude future proofs. The required
checker judgments still need a fixed, deterministic acceptance procedure.

## Give order a meaning the writer can see

Consider two jobs that both increment a counter initially zero and save the
previous value in their own slot. Assume both increments fit.

```text
for i in [A,B]              { ticket[i] = take_next(counter) }
for i in any_order([A,B])   { ticket[i] = take_next(counter) }
```

The first permits only (0,1) in A,B order. The second also permits (1,0).
The spelling stands for a finite set of **occurrences** with a choice of
serial order. A repeated input still has two occurrences. It need not sample
a random permutation or promise parallel speed. An implementation can execute
one whole iteration at a time. A fetch-and-add may implement the second loop
when its complete meaning fits that instruction.

Two consequences constrain this proposal.

- If A emits 1 then 3 and B emits 2, the two serial histories are 132 and
  213. The interleaving 123 would require smaller units of choice. First try
  this construct only for memory work without irreversible effects.
- If both iterations require the same empty slot and fill it, checking each
  against the initial state is unsound. Every permitted next iteration needs
  its precondition in every reachable prefix. A practical proof uses a loop
  invariant over remaining occurrences. A conditional operation may recheck
  availability and return an ordinary refusal. A compiler cannot silently
  drop one occurrence. If no proof is available, the unordered version fails.
  The writer may provide a deterministic order that works.

Ordinary order plus a supplied permutation already suffices when the caller
knows the order. A ready set whose members each retire once, with no
arrivals, also realizes the finite choice for total actions. Defer new loop
syntax until an example needs scheduler-selected order without the rest of
that interface. This choice itself gives no guarantee about jobs behind a
nonreturning iteration.

## Add a progress requirement only where it changes a result

Consider private computations with no externally visible effects or cleanup
obligations. Let A run forever and B return true. Ordinary left-to-right
`A() || B()` runs forever. A parallel existential test could promise true
as soon as some branch supplies a witness in finitely many of its own steps.
No serial permutation picked in advance gives that promise for arbitrary A
and B. Swapping the looping and terminating computations breaks the other
fixed order.

A proposed generalization beyond the Boolean example takes a finite family
of computations returning optional results. Treat each arm as suspended on
entry. Eager evaluation of function arguments would already have lost.

```text
answer = choose {
    solve_by_index(input)
    solve_by_search(input)
}
```

| Results available in the branches | Obligation under fair service and adequate resources |
| --- | --- |
| A branch supplies Some(v) in finite local work | Eventually return one actual success. A divergent sibling must not prevent it. |
| More than one success | Either actual value is allowed. No fastest-clock or priority promise. |
| Every branch returns None, including the empty family | Return None. |
| No success and an unfinished branch forever | No finite negative conclusion. |

Take deterministic, independent arms first. Each is safe at entry. The guard
in `i < len && a[i] == 10` does not license evaluating the second operand
independently. A contract `valid(solution)` is a property of actual answers.
It gives no permission to invent a third value. Require each implementation
history to be permitted and all progress promises to hold. Implementations
need not realize every allowed answer. For two identical choices between 0
and 1, always choosing (0,0) can therefore be legal. A caller cannot assume
equality either. Sharing a result needs a proof about both invocations,
including the work and inputs on which each depends. An explicitly independent
random sample would have a different contract. A unique answer or a common
witness value recovers deterministic results. With true mapped to Some(unit) and false to
None this gives Boolean any. Negation gives all.

Why give up fixed priority? On an execution where A never answers and B
succeeds, progress requires returning B after a finite prefix. Another A can
have that same prefix and succeed just afterward. A rule preferring A whenever
it will ever succeed would have forbidden B. Without extra termination or
equivalence evidence the two promises conflict.

### Try removing the construct again

If the algorithms already expose finite steps, store each search state in
an array. Run one finite step of a ready search, retain unfinished states,
and stop on the first success or when all have failed. Round robin is enough
on one worker. All states and results have scoped storage. This implements
the proposed result contract with ordinary code. Parallel execution can skip
or cancel private work if it still reclaims each branch before its bindings
die. The compiler cannot just return and leave a worker using the caller's
array. A non-yielding arbitrary function would require preemption, inserted
safe points or a checked transformation to bounded steps.

**Recommendation for the Firn experiment.** Keep the Boolean example as a
test of semantics. Defer general automatic racing of arbitrary calls. Finite
steps and the same ready-work discipline needed for a server cover resumable
search. This gives up a convenient expression for an opaque, non-yielding
solver. It also avoids imposing preemption and cancellation on unrelated
functions. A read on a socket cannot participate as a discardable search
branch. Its bytes may already be gone from the stream.
