# Parallelism

What may run at the same time in a program: overlap that the checker proves leaves the sequential meaning unchanged, and contexts the writer starts with `spawn`.

### decision overlap-permission-comes-from-proofs
Overlap of statements or iterations is permitted only by checked ownership, effects, dataflow, control flow and domain proofs; a denied permission leaves the program sequential.
- rejected: an agent proposed a source keyword that grants overlap; the owner rejected it, because overlap is a liberty of the implementation, and it must keep the program's sequential meaning.
- replaced: `mustpar`, a checked assertion of a permission on a counted loop or a call, was on main; the owner changed it, because no program wrote it, the permission ledger reports a denial where a test can check it, and beside `spawn` a second call prefix would read as a weaker start.
- replaced: Staged-loop permission chosen by how an operation suspends or where it is implemented was on main; the owner changed it, because a call's declared effect row covers every place the callee may reach, and where an operation is implemented cannot permit overlap that row does not.

### decision accesses-are-judged-where-both-are-made
Two accesses are disjoint when derived so under the facts before the first member and each member's own facts and branch conditions up to its access, and none an earlier member establishes.
- replaced: judging both accesses only in the state before the first member was on main; the overseer changed it for the owner, because loops that skip empty elements would have no accepted form and the language would be weaker than it is now.
- rejected: an agent proposed using the branch conditions only for loops that carry `apart`; the overseer rejected it for the owner, because the same loop would be proved with `apart` and not run in parallel without it, two judgments of one thing.

### decision recorded-facts-are-promised-where-no-members-overlap
A fact recorded at a point is promised to hold at every arrival there of an execution that overlaps no members, and nothing is said of the facts in an execution that overlaps some.
- replaced: the promise about every execution was on main; the owner changed it, because a member may arrive before an earlier one has written what its fact says, and this is the smallest change and adds no exception.
- rejected: an agent proposed keeping the promise for every execution and saying of an overlapped member that only the facts before the group and its own hold at its arrival; the owner rejected it, because it adds a special case to the rule and a second state, with its own proof, for members.

### decision nested-layers-share-no-earlier-fact
Nested layers use no fact established by an earlier member of either, and a conflict keeps the outer layer unless a split read conflicts with an adjacent statement, which keeps the loop.
- replaced: Keeping the outer layer even for adjacent statements was on main; the owner changed it, because overlapping an append with a large loop could cost that loop nearly all its parallelism.
- rejected: an agent proposed choosing the layer by estimated work; the owner rejected it, because a wrong estimate can cost parallelism and a change in a callee's work can make the choice hard to predict.
- rejected: an agent proposed running the outer loop in order when the conflicting split is in a callee; the overseer rejected it for the owner, because moving an inner loop into a function should still keep the outer loop parallel.
- rejected: an agent proposed keeping the inner layer's permission in such a conflict; the owner rejected it, because the outer loop would then not run in parallel, and the inner work would be handed out again in each of its iterations.
- rejected: an agent proposed that an outer certificate never use a fact of a layer inside it; the owner rejected it, because it refuses programs that are correct in source order.
- replaced: Denying a loop whose invariant separates two overlapped statements of its body was on main; the owner changed it, because the outer loop would then not run in parallel, and the inner work would be handed out again in each of its iterations.

### decision a-reference-variable-is-a-root-in-overlap
In the overlap judgment a reference variable is a root of its own: rebinding it writes it, and every use of its name reads it.
- rejected: an agent proposed counting no access and adding a condition on two members that rebind and use one variable; the overseer rejected it for the owner, because it adds a second kind of conflict to judge, and a loop with `apart` would pass the check and not run in parallel.

### decision statements-read-their-references-key-sets
A statement that forms or names a reference reads each key set the reference depends on, in the overlap judgment of statements and of loop iterations.
- rejected: an agent proposed copying a set's keys when a reference is formed, so that its uses never read the set; the owner rejected it, because every such reference would allocate and copy all keys, in programs that run nothing in parallel too.

### decision spawn-starts-a-concurrent-context
A `spawn` of a waiting call starts a context that runs concurrently with its starter, and a call that is not spawned runs in order in its caller's context.
- replaced: A sequential meaning under which an implementation could run any permitted waiting call as a context was on main; the owner changed it, because concurrent I/O has programs with no sequential schedule, and which calls ran concurrently followed an analysis the writer could not see.

### decision concurrency-is-no-worse-than-one-driver
An execution on several drivers is one the language permits on one; contexts that all wait with no host operation outstanding may be stopped with a report, and deadlock freedom is not promised.
- rejected: an agent proposed refusing a program whose guard may never become true; the owner rejected it, because whether a guard holds depends on what other contexts do at run time, and no surveyed language proves deadlock freedom for guarded waits.

### decision a-spawn-joins-at-a-fixed-point
A `spawn` takes only value parameters and joins at activation exit or, for a `let`, before the first later executable statement naming the binding or able to leave its block, else at block end.
- rejected: an agent proposed unstructured tasks with join handles, or a gather primitive; the owner rejected it, because a handle needs a new type and a rule for consuming it, while joining when the activation leaves needs neither.
- rejected: an agent proposed joining a bound spawn at its use inside a statement; the owner rejected it, because later code would then have a joined and an unjoined path to merge.
- rejected: an agent proposed reference parameters for a call run as a context; the owner rejected it, because a reference cannot outlive its statement [REF-3], and such a call does.
- rejected: an agent proposed a spawn of a callee that does not wait, run in order; the owner rejected it, because such a callee cannot interleave with anything, so the word would have two meanings.

### decision spawned-relations-hold-from-the-join
A bound spawn delivers its result and guarantees over launch values on normal completion of its join, an earlier proof read fails at that read, and an unbound spawn delivers no guarantees.
- rejected: an agent proposed giving the starter only the result's type even after the join; the owner rejected it, because using the result as an index or divisor could then require testing a guarantee that the callee already proved.

### decision local-proofs-follow-executable-joins
Local proofs place no wait and run in source order after the joins at the next executable statement or block end, before checking the statement or releasing the block's values.
- rejected: an agent proposed an explicit join; the owner rejected it, because proofs can use the joins already required by executable code without a new statement or a change to the schedule.

### decision permission-is-apart-from-scheduling
Whether overlap is permitted is judged apart from whether the compiler or runtime actually overlaps it, and acceptance never depends on that choice.
- rejected: an agent proposed making acceptance depend on a lowering or runtime choice; the owner rejected it, because a permission is a proved property of the program, while scheduling is a choice of cost.

### decision a-counted-loop-is-a-permission-site
A counted loop is a site of parallel permission in its own right, judged by its own rule for iterations.
- rejected: an agent proposed treating loop permission as a special case of the rule for sibling calls; the owner rejected it, because whether iterations are independent must not depend on rewriting the loop as sibling calls.

### decision accumulating-reads-take-old-values
A member's own read accumulates a cell only when an accumulating write of that member takes the value as its old value and the value reaches only such writes [PAR-4].
- rejected: an agent proposed letting a certified loop pass with an unused read of the cell and denying overlap separately; the owner rejected it, because this adds an exception and accepts a certified loop that must run in order.

### decision waiting-statements-never-overlap
A statement or counted loop that contains a waiting call has no overlap permission.
- rejected: an agent proposed overlapping waiting statements on the compute scheduler; the owner rejected it, because an overlapped member runs as a compute task, and a compute task never waits.

### decision members-that-may-end-a-shared-handle-never-overlap
A statement or loop iteration that writes or consumes a place it did not create, whose type holds a `Shared` or `SharedRead` handle, has no overlap permission.
- rejected: an agent proposed delaying the handles' ends to the join, in member order; the owner rejected it, because the execution model, compiler and runtime would all need a delayed release, objects would be freed later, and the existing concurrency proofs would change.
- rejected: an agent proposed not promising the order in which overlapped members end handles; the owner rejected it, because one program could then give overlapped a result it cannot give in order, which breaks the constitution's third article.
