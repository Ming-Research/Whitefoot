# Checks whose cost follows the change

This record holds a design that no code implements yet. The owner settled it
in a session on 2026-12-07 and 2026-12-08. It asks how a project written in
Whitefoot is compiled, tested and merged so that checking one change costs
what the change affects, and not what the program holds. It serves the works
that build this after the redesigned specification and its checker are on
main. When a part is built, a document under `docs/` and the design tree's
decisions take that part over; this record keeps the question, the
alternatives and the measurements.

The specification rules cited are those of `spec/next/kernel-spec.md` as read
on 2026-12-08 at commit `d45058f04`. The part of the design that changes the
wf-agents engine and its flow is recorded in wf-agents'
`research/checks-follow-the-change.md`.

## Question

wf-agents runs more than ten agents at once on Whitefoot and on the projects
written in it. Writing code no longer limits them: checking it does. Today
the cost of checking one change grows with the size of the program, and the
program grows with every change.

Measured cases:

- Firn's test program, built again after one changed line, takes 80 s: the
  checks of each module 1.4 s, from the cache; the check and lowering of all
  39 modules as one program 49 s; clang 29 s for 2 changed functions of 5,515
  (wf-agents' `docs/fast-checks.md`, measured 2 December 2026).
- A test of a Whitefoot program is today a whole program run as a process.
  Halo's one test written in Whitefoot is an entry of its own graph,
  `lib/halo/number/tests/modules.wfg`. Firn's 194 tests are Rust tests in 8
  files, whose support code starts Firn's executable (counted in Firn's
  repository on 2026-12-08).
- Merges land one after another. Where each waits for a check of T minutes,
  at most 1440/T land in a day (worked out, not measured).

The cost has four sources:

1. What a check depends on is recorded coarsely: a whole program, a test
   program.
2. A result is not reused. It may depend on a path, a clock, a machine or a
   schedule, so nothing says that it still holds.
3. Merges queue, because nothing shows that two changes are independent.
4. A layer is checked against the bodies under it, and not against what those
   bodies returned.

**Scope.** The design is for projects written in Whitefoot. The compiler
written in Rust and its checks are only kept moving until the compiler is
written in Whitefoot, and nothing here is designed for them.

## The mechanism

### One rule for compiling, proving and testing

A check is a deterministic run. Its inputs are named by content, it records
what it read, and its result is kept under what was run and what was read.
The result holds while none of that has changed.

The compiler's verdicts and proof analyses follow this rule already: they are
queries that record their dependencies, and an unchanged value stops the
invalidation downstream (decisions `verdicts-and-analyses-are-recording-queries`
and `fresh-command-validates-sources`). Tests join it:

1. A test always runs from its start.
2. Each call of a function that carries a cache keeps the call's input, its
   output, the functions the call executed and the calls it made.
3. On a later run, a kept call is taken from the store and not executed while
   its input is the same and every function it executed is unchanged.
4. Where a function it executed did change, that function is first executed
   again on the inputs kept for it. If every output is the same as before,
   the kept call is still taken. Only where an output differs is the caller
   executed again, and the same is then asked of the caller's caller.

So after a change to one function, what executes is that function on its kept
inputs, and then the bodies on the path upward for as far as the outputs
differ. Every subtree beside that path is taken from the store.

The verdict is exactly the one that running every test again would give. An
input that no test gives is covered no better and no worse than today.

| The change | What executes above the changed function |
| --- | --- |
| A refactoring or an optimisation: no kept output differs | nothing |
| A fix: the outputs differ for some kept inputs | the callers of those calls, upward until the outputs are equal again |
| Behaviour changed widely | most tests, rightly |

What is saved is not the testing of a change. It is the running of the tests
that the change does not touch.

A change that adds behaviour changes no kept output: the tests that existed
gave no input that reaches the new behaviour. The new behaviour is tested by
new records, which run in full once and leave their calls in the store. So a
pair of input and output has two sources. The inputs come from the tests and
are kept at each level as they pass down; the outputs are computed by the
code and computed again only where the level below changed. The module graph
has no cycle [MOD-1], so there is always a lowest changed module whose inputs
are already kept. An empty store costs one full run of every test.

It follows that a change which alters behaviour shows as a difference in the
approved records (below): some are added or some are changed. A change with
no difference in any record is a refactoring or an optimisation, or its new
behaviour is not tested, and the tool can say that no record differs.

### What a record holds

A record is one call: the function, the inputs of the run, and the outputs
the caller can see.

The inputs of a run are the ones EXEC-7 lists as the inputs of an execution,
so each kind of state has one way to be recorded:

| What the call uses | What is recorded |
| --- | --- |
| Values whose fields are all public | The values. A construction outside the declaring module needs every field public [MOD-5], so such a value can be written down. |
| A value of a type with private fields | Not its representation: the sequence of calls that produced it. The value is named as the result of call n of that sequence. |
| The host | Each outcome the host gave [HOST-3]. |
| More than one strand | The orders EXEC-7 lists between strands: of host effects, of shared effects, of the ends of handles and of the ends of the execution. |

A value with private fields is named by the call that produced it for two
reasons. After a change of the module's representation, a kept representation
cannot be given to the new body, and such a change is the refactoring that
most deserves to rerun nothing. And two representations that differ inside
but answer every call alike would compare as different and send the
difference upward for nothing. A caller cannot select a private field
[MOD-5], so it can tell two such values apart only by the outputs of the
module's functions, and those outputs are compared.

A large mutable state that many calls reach through a reference is named the
same way. While every call so far was taken from the store, or executed again
to an equal output, the state is the one of the earlier run, and nothing has
to compare it.

A call that is taken from the store is not executed, so the state it would
have written does not exist. While every call is taken, the state is never
needed. When one call must execute, the state is made real: the calls that
produced it are executed again, or a kept copy is restored. What this costs
is not measured, and it decides how much a test of a stateful module saves.

What the host gave is an input of the execution [HOST-3, EXEC-7]. On a later
run the kept outcomes are given back in order, and the host calls that the
module makes are compared as its outputs. This holds while the module makes
the same host calls in the same order; when it does not, the record is made
again.

Not every function carries a cache. Finding that an input was seen and taking
the output cost time, and a small function executes faster than it is looked
up. A function carries a cache where the work under its call clearly exceeds
the lookup. The first set is the functions of module interfaces; a
measurement decides what follows.

A call that does not end is stopped by the number of steps the interpreter
executed, never by time, so that "did not end" is the same result on every
machine.

### The store

1. The store is a cache and never a ground. Each entry can be computed again
   from the repository's content and the toolchain, so losing it costs only
   time. Approved records are not in it: they are in the repository.
2. Every work and main share one store. An entry is named by content, and the
   same content gives the same result whoever computes it. An entry made from
   code that is not merged harms nobody: other content does not hit it.
3. Only the program that runs checks, under the engine's control, writes to
   the store. An agent cannot.
4. A key holds the content read, the version of the language and the identity
   of the toolchain. The toolchain is one identity at first, as the
   compiler's cache has it today (decision
   `whole-program-records-have-one-slot-per-program`), so a change of
   toolchain computes everything again. Once the compiler is written in
   Whitefoot, a result depends only on the toolchain functions it executed.
5. A wrong entry is found by computing it again. Results are deterministic,
   so any entry can be checked. A sample is computed again all the time, and
   a difference is a serious fault: the tool is not deterministic, the store
   is damaged, or something wrote that should not.

Rule 4 has a cost that must be measured. Firn's `whitefoot.pin`, which fixes
its compiler, changed 27 times between 2026-10-06 and 2026-10-12 (its git
history, counted 2026-12-08): in an active week the toolchain changes several
times a day, and each change runs everything again on the interpreter. The
run is not wasted. Where the new toolchain's output differs from the kept
entry, the toolchain's behaviour changed, so every project's records test the
toolchain.

The design agrees with decision `cached-and-fresh-checks-agree`, which
refuses a cache entry as a source of fact. An entry is used only while
everything it read is unchanged, which is a check of the current evidence.

How entries are removed is not decided. The owner refused a size cap and an
expiry by days for the compiler's whole-program records (decision
`whole-program-records-have-one-slot-per-program`); the grounds were outputs
of 49 MB each. Here whole-program outputs are not made for each change, and
what is kept is small records of single calls. The size is measured first.

### What runs the tests

The fast class of tests (below) runs on an interpreter of the checked
program. The product build is not on the path of a change.

1. It starts early. A function can run as soon as it is checked, without the
   whole-program step that costs Firn 49 s and the 29 s of clang.
2. The mechanism needs a runner that finds whether an input was seen, records
   the functions executed, skips a call and restores a state. Each of these
   needs control of how values are held, which an interpreter has.
3. The checked program states, for every operation, the places it reads,
   writes or consumes [DIAG-2]. Records need no further analysis, and the
   branches taken can be recorded on the way.
4. The order between strands is the interpreter's to fix. Where a strand
   executes, and whether two execute at the same time, is not observable
   [EXEC-7], so one fixed order is a legal execution. A test that wants other
   orders takes the seed of the order as a parameter.
5. An interpreted run and a compiled run are two executions of one program.
   With the same inputs they behave alike [EXEC-7], and no build mode may
   change what a program does (decision
   `an-accepted-program-has-one-behavior`). A difference between them is a
   defect of the toolchain, never a difference the language allows.

What is tested is then the interpreted program, and what ships is the
compiled one. The batch class closes this: it runs the approved records on
the product build and compares the outputs with the interpreter's. Each
record thereby checks the backend, which today is checked only where a test
happens to look. The interpreter of the Lean model in `proof/` is a third
reference for the constructs it covers.

Costs and unknowns:

- How much slower the interpreter is than machine code is not measured, and
  it is the largest unknown here. The nearest evidence is that the compiler's
  own verification refused an unoptimised build because unoptimised proof
  analysis made tests on real sources much slower (decision
  `verification-builds-the-gate-profile`). With a warm store little executes
  for a change; with an empty store, or for a wide change, much does.
- If it proves too slow, unchanged functions run as the machine code of the
  last product build and only changed functions are interpreted. This is more
  complex and is designed only after the measurement.
- The interpreter is a second implementation of the semantics. It is outside
  the product's trusted base, but it decides what merges. The comparison with
  the product build guards it.
- Each definition that the build supplies needs a deterministic definition
  for tests: the host functions of appendix B, 83 declarations, and the
  prelude.

## Tests

### No construct for tests

The language gets no construct for a test, and the design has no concept of
one. There are only records, of two kinds:

- An **observed** record has the output that the current body computed. It
  says only whether a change altered the output.
- An **approved** record has an output that someone stated to be right. It
  says whether the program is right. Approved records are the tests, and they
  are kept in the repository.

Checking a change executes the affected records on the new bodies. An
approved record whose output changed fails, unless the change itself changes
that record: that is the change of behaviour the change declares, and a
review reads it as data. An observed record whose output changed sends the
difference upward by the rule above and is listed for the review.

The build may select any ordinary nongeneric function of a registered module
as an entry [BUILD-1], with any admitted signature [PROG-3], and establishes
the arguments as any caller must. So the tool calls one function with the
inputs of a record, and the language adds nothing.

### What drives a function

The body of the tests is approved records at the level of single functions
and modules. A Whitefoot function has no state outside its parameters, so any
function can be called alone with its arguments: no state is set up first,
and nothing is faked.

The function of a record is one of two:

- The function under test, where its input can be written down. The tool
  calls it, and no code is written.
- An ordinary function written to drive it, where the input needs a sequence
  of calls, a loop, or a judgment of a property. For Firn this is a function
  that executes a list of commands on a new store and returns each reply. Its
  logic is written and checked once, and each case after it is a row of data.

A record of a whole program's run (the entry, the outcomes the host gave, the
history it showed) is a supplement. A whole program reaches only what its run
reaches, and an inner function's edge cases are hard to reach from outside,
so coverage cannot rest on such records.

### Three classes, by signature

| Class | Signature | Inputs of the execution | Result |
| --- | --- | --- | --- |
| 1 | no host parameter | none; with more than one strand, the order between them | the same on every machine and every run; kept and reused |
| 2 | host parameters, given by the test definitions of the host modules | what those definitions give, fixed by the record | the same |
| 3 | needs real files, network or time | the real machine | cannot be kept; belongs to the batch class |

The class is read from the signature. A function with no host parameter
cannot reach the host, because the language has no host access that does not
pass through a parameter (decision
`host-access-is-ordinary-values-and-functions`, [HOST-3]).

A program cannot form a host value itself: a value of an opaque struct is
formed only by a definition the build supplies [TYPE-2]. A test clock or a
test directory therefore comes from the definitions the test build supplies,
and its first state and the outcomes it gives are written in the record's
input. Those definitions may be exchanged without changing a verdict
[SCOPE-3, HOST-3]; what is asked of them is that the histories they give are
ones appendix B permits.

### What records do not solve

1. An observed output is what the body computed. Whoever approves it by
   copying it has tested nothing. The flow answers this: the expected outputs
   are written before the body, in the plan's acceptance, or approved by a
   session that did not write the body.
2. Equality of a whole output asks too much where only one field matters. The
   judgment is then an ordinary function that returns a Bool, and the
   approved record expects True. A property and a loop over many inputs are
   written the same way.
3. The cost of recording every call is not measured.

The tool knows every input each function was given. With the branches the
interpreter records, a branch that no record reaches can be listed, and a row
for that function added directly.

Approved records are files beside the module they test. Only a directory's
files whose names end in `.wf`, and its `module.wfm`, are a module's records
[MOD-2], so a file of records is no part of the program. Their format is the
tool's and is not decided.

## Merging

1. **Main is green** when, for main's present content, the store holds a
   valid passing result of every check: the check of each definition and each
   approved record.
2. **Merging a work** evaluates every check on main's present content plus
   the work's change, with the same store:

   | What the check read | Where its result comes from |
   | --- | --- |
   | nothing the work changed | main has it |
   | the work's change, and nothing merged since the work's base | the work's own run has it |
   | both | it executes |

   Where two changes are independent, nothing executes.
3. Merges still land one after another, and the engine is the only committer.
   Each costs the lookups and the third row.
4. Where a check of the third row fails, the work that came later goes back,
   with the check, and whose merge changed what the check read.
5. git, files and GitHub stay. git holds the history, and a textual conflict
   goes back as it does today.

Main then cannot turn red in the fast class: each content that lands was
checked as exactly that content. A check before a merge fails today for three
reasons: a check that had not run before, a failure the work did not cause,
and a main that moved. The first is gone, because every run evaluates every
check. The second is gone, because the fast class is deterministic and no
time limit decides a result. Only the third is left, and only where another
merge and the work were read by one check and do not hold together.

An example with no textual conflict: one work changes the signature of `f`,
and another adds a function that calls `f` by the old signature. The first
merges. The check of the new function read `f`'s interface, which changed, so
that one function is checked again, fails, and the second work goes back with
the cause.

## The batch class

A check belongs to the fast class when it is a deterministic function of the
repository's content that the compiler and the interpreter can compute, and
to the batch class otherwise. Nobody chooses the class.

| | Check | Why it is not in the fast class |
| --- | --- | --- |
| 1 | The interpreter against the product build: the approved records run on the product build | needs the whole-program build |
| 2 | The test definitions of the host modules against the real host: one sequence of host calls run on both | needs the real host |
| 3 | A sample of the store's entries computed again | checks the store itself |
| 4 | Speed and size | the numbers of the parts do not add up to the number of the whole |
| 5 | End-to-end tests on the real host, few | need real files, network and time |
| 6 | Other platforms | need other machines |

Rows 1 to 3 check what the fast class assumes. Each end-to-end test of row 5
says what it checks that no record of class 1 or 2 can.

1. The batch runs after merges and holds none back. When one batch ends, the
   next starts on the latest main and covers every merge since.
2. Each check keeps its own red or green, so that a new red shows while an
   older one stands.
3. The merge that caused a red is found first by what the failing check
   executed: only the merges of the batch that changed one of those functions
   are candidates. Where several are left, they are bisected.
4. The merge found is first taken back, as an ordinary merge that passes the
   fast class. Where that fails, later merges already use it, and a fix goes
   ahead of all other work.
5. A work whose purpose lies in this class, such as a change for speed or a
   change of the backend, asks for the batch checks on its own content before
   it merges, and waits for them itself.

Speed differs from the other rows, because a change may slow one thing on
purpose. Each project declares its bounds; a number beyond a bound is a red,
and a number within it is only recorded with its merge. A release is cut only
from a commit that is green in both classes.

Unknowns: how long a batch takes, which decides how many merges one batch
covers; and the cost of recording, in the product build, which functions a
test executed, which rule 3 needs.

## The shape of a project

Five rules for a project written in Whitefoot follow from the mechanism. They
are proposals for each project's principles (below).

1. **The host is touched only in the top layer.** The top reads the host into
   values and passes values down; what is to be written comes back up as
   values and the top writes it. Below the top no signature names a host
   type. Time is passed as a reading and not as a clock; what is to be logged
   is returned; a large file or a connection is read block by block at the
   top, each block given to a function of old state and block to new state
   and bytes to send; only the top loop waits.
2. **A program's own large mutable state stays in the few modules that manage
   it.** Every other function takes small values, or a reference to a small
   part.
3. **What crosses a module interface is small and stable.** The cutoff
   happens at interfaces, so more and narrower interfaces give more places to
   stop and smaller units to execute again.
4. **Little is read by nearly every check.** A value that every function
   reads, such as the specification's hash or one large table, makes every
   change of it a change of everything. Such a value is read only by the
   function that needs it.
5. **A project has at most one wide work at a time.** After a wide change
   lands, each other work computes again only the checks that read its own
   change, which is little. The wide work itself pays for running much on the
   interpreter. Two wide works at once are what to avoid: when one lands, the
   other runs nearly everything again.

Rules 1 and 2 are stricter for the host than for the program's own state. A
function that holds a host handle has a result that its arguments do not
determine; it can be reused only by replaying its whole history against the
test definitions, and not at all against the real host. A function that holds
the program's own large state is deterministic, and only dearer to reuse.

The language supports rule 1. Whether a function can reach the host is read
from its signature. The graph record lists each module's exact dependencies
[MOD-1], so a module whose row names no host module cannot write a host type,
and adding such a dependency is one visible line.

How far the projects are from rule 1, counted from the function headers on
2026-12-08, without tests and research directories:

| Project | Functions | Declare `waits` or name a host type |
| --- | --- | --- |
| Firn | 1,056 | at least 159, about 15% |
| Halo | 834 | 0 |

Firn's count is a lower bound: the list of host type names used was not
complete. Halo meets rule 1 already. 85% of Firn's functions cannot reach the
host, and records of class 1 can test them as they are.

The rules sometimes cost speed or convenience. Taking a value out, working on
it and putting it back is slow if it copies; ownership lets a value be moved
out and back, and what that costs depends on what a container offers, which
is not read here. An interpreter such as Halo gains least, since each
instruction changes the machine's state; there the cache works mainly at the
level of a whole test, which is a pure function of its script.

Three things are reported by machine, as outputs of a check or inputs of a
review: how deep host types are passed, how deep a large state is passed, and
how much a change executed again.

## Order and scope

1. The redesigned specification lands.
2. Its checker lands.
3. The infrastructure is built: the interpreter, the records, the store and
   the merge rule. The compiler is still written in Rust then, so the first
   version is built in the Rust compiler.
4. The compiler is written in Whitefoot on that infrastructure.
5. The other projects move.

Step 3 comes before step 4 for a reason that is measured: Firn's 80 s for one
line is what a Whitefoot project costs under today's way of building and
testing. Writing a compiler in Whitefoot under that way would carry the same
limit into the largest piece of Whitefoot code, the one that most needs many
agents at once. The first version of step 3 is discarded with the Rust
compiler at step 4.

Writing the compiler in Whitefoot:

1. The compiler has one outside library, sha2, and starts an outside program
   from two source files. It takes records in and gives values out, which is
   the shape that suits the mechanism best. It goes first.
2. The Rust compiler is the reference. For the same input the Whitefoot
   compiler gives the same verdicts, diagnostics and emitted code, so the top
   level of approved records is generated from the Rust compiler's outputs.
   The conformance cases are data already. The Rust tests, 3,953 functions
   marked `#[test]` (counted 2026-12-08), mostly test inner functions that
   the new compiler may not have, and that level is given anew.
3. The work proceeds interfaces first: a module's interface is written and
   checked, and many agents write the bodies at once, which is a ground the
   module system was introduced on (decision `a-program-is-a-graph-of-modules`).
4. The Rust compiler stops changing when the Whitefoot compiler compiles
   itself, the compiler so built compiles it again to the same result, and
   the two compilers agree on every record.

Not written in Whitefoot: the Lean model, whose checks run only where a
change touches the specification, the model or the conformance cases; the
runtime written in C, which is in the trusted base and is what the language
cannot express; and LLVM, an outside program.

Sizes, counted on 2026-12-08 from the tracked files, with tests and blank
lines: the compiler's Rust 457,902 lines, its Lean model 58,042, the C and
LLVM IR files directly in `compiler/src/backend` 19,153; Firn 35,915 lines
of Whitefoot and 15,212 of Rust tests; Halo 50,756 lines of Whitefoot.

Open: the standard library has no function that starts a process. The
compiler needs one to run clang, unless that step is left to the build
script outside it.

## What is measured first

**Solved** means: the time to check a change follows the size of the change's
effect on behaviour, and not the size of the program. It is measured by
replaying a project's real history: each commit is checked on a store warmed
by its parent, and the time and the share executed again are recorded. The
line must stay flat as the program grows. Firn's main has 199 commits and
Halo's 80 (2026-12-08).

No absolute number is set yet. The direction is seconds; a number set before
the measurements below would have no ground.

The first work after step 2 is the smallest interpreter with records, which
is needed in any case. Then the history of Firn and Halo is replayed and six
numbers are measured, before the store's service and the merge rule are
built:

| | What is measured | What it decides |
| --- | --- | --- |
| 1 | How much slower the interpreter is than machine code | whether unchanged functions must run as machine code |
| 2 | The slowdown with recording on; the calls across module interfaces in a test; the sizes of inputs and outputs | which functions carry a cache |
| 3 | For each replayed commit, the share executed again and the time | how much the mechanism solves; the number that matters most |
| 4 | In stateful tests, how long making the state real takes and how often it happens | whether copies of the state are kept |
| 5 | The size of the store and its growth for each commit | how entries are removed |
| 6 | How often two changes that were in work at once were read by one check | how much executes at a merge |

The replay needs commits that the new checker accepts. Firn and Halo were
written to the earlier specification, so probably only their commits after
they move to the redesigned one can be used; how many that is, is not known.

## What the specification gives, and what must be kept

Each step of the design rests on a rule the redesigned specification already
has:

| Step of the design | Rule it rests on |
| --- | --- |
| A value is compared, kept and restored by content | a value is a tree of the parts it owns, holds no reference, and no execution observes an address [EXEC-1]; a reference never leaves its function [REF-3] |
| A result is deterministic | the inputs of an execution are listed, and equal inputs give equal behaviour [EXEC-7] |
| What is not deterministic enters at one place | a host function reads and writes only through its arguments [HOST-3]; only a host function may lack a body [MOD-8] |
| A call's reads and writes are complete at its interface | an effect row is exact in both directions [EFF-2] |
| Only caller-visible outputs are compared | a private field cannot be selected outside its module [MOD-5] |
| The tool calls one function | any ordinary nongeneric function may be an entry [BUILD-1], with any signature [PROG-3] |
| Test definitions of the host | a definition the build supplies can be exchanged without changing a verdict [SCOPE-3, HOST-3] |
| The interpreter's input | the checked program states the places each operation reads and writes [DIAG-2] |
| One fixed order of strands | where and whether at once strands execute is not observable [EXEC-7] |
| The tool establishes a precondition by evaluating it on the record's values | a relation is a Boolean combination of atoms, such as a comparison of two affine integer expressions [REL-1] |
| A value is written down | every literal has one spelling [FORM-7] |

One rule would be widened: BUILD-1 says "nongeneric", so a record cannot call
a concrete instance of a generic function directly. Without the change, each
instance needs a wrapper that is not generic.

Four things are asked of the new checker and are no part of the
specification: the checked program of one function can be stored and read
back; each definition has a stable identity and a hash of its content; the
toolchain's identity is a separate part of a cache key, so that it can be
made finer later; and the product build can record which functions executed.

These properties are spread over more than ten rules, and nothing says that
together they carry this infrastructure. Three principles are proposed to the
owner, so that a later change of the language is judged against them:

```
### principle an-execution-depends-only-on-its-listed-inputs
Everything an execution's behavior depends on is an input the specification lists; no operation, declaration or build choice lets anything else change what an accepted program does.
Why: A result can then be kept under what ran and its inputs and reused on any machine; one influence that is not listed makes every kept test result and every comparison of two runs unsound.

### principle a-value-is-a-tree
A value is a tree of the parts it owns: it holds no reference, and no execution observes where it is stored.
Why: A value can then be compared, kept and restored by its content alone; a stored reference or an observable address ties a value to one run, and no result that holds one can be reused.

### principle only-host-modules-lack-bodies
Only a function of a host module the specification lists may lack a Whitefoot body, and a program has no other way to run code the checker has not read.
Why: Every outside influence then enters through one listed interface, which a test replaces with a fixed definition; one other door makes a result depend on code that no record names.
```

The five rules of "The shape of a project" are proposed in the same way to
each project written in Whitefoot.

## Alternatives not taken

- **Functional contracts, or a small model of each lower layer written by
  hand, so that tests above need not rerun.** Not taken: equality of the
  outputs of kept calls gives the same without a new proof language, and the
  language's relations state affine integer facts, not what a function
  computes [REL-1].
- **Read sets worked out from names, without running.** Not taken: Firn's
  command dispatch reaches every command and a compiler's pipeline reaches
  every pass, so such a set is everything.
- **Records of single calls with every value kept by content.** Not taken for
  values with private fields, for the two reasons under "What a record
  holds". It stays the easy case where no type changed.
- **A language construct for tests, or each test a whole program with its own
  entry in the graph.** Not taken: the build may already call one function,
  and a whole program for each test reads the whole program and pays the
  whole-program step.
- **A fake host written as ordinary values of the program.** Not possible:
  only a definition the build supplies forms a host value [TYPE-2].
- **Functions in appendix B that exist only for tests.** Not needed: the
  first state and the outcomes of the test definitions are the record's
  input.
- **Running the fast class on the product build, or on unoptimised machine
  code for each function.** Not taken as the first design, for the start
  time and for the control of values the mechanism needs. Machine code for
  unchanged functions stays the answer if the interpreter is too slow.
- **Grouping merges before they land.** Not needed in the fast class, where
  landing costs lookups. It is considered again only if the batch class turns
  red too often.
- **A wide change that holds every other merge back.** Replaced by rule 5 of
  "The shape of a project".
- **A store of definitions in place of git and files.** Not taken: the store
  is keyed by content read from the files, and git stays the history.
- **A key without the toolchain's identity, since a program has one
  behaviour.** Put off: the first design computes everything again when the
  toolchain changes, and reads the differences as a test of the toolchain.
- **Putting a table in place of a function in a running product.** Not part
  of this design. It pays only where computing a result costs clearly more
  than recognising the input, and where inputs repeat; a read of a store's
  entry is as dear as comparing that entry. The records give the number of
  calls, the distinct inputs and the time of each function, from which the
  gain of a cache at one function can be worked out.

## Open and not measured

Open:

- The format and the place of record files.
- Which functions carry a cache, beyond module interfaces.
- How entries leave the store.
- The bounds on speed that make a red, for each project.
- A function that starts a process.
- The widening of BUILD-1 to a concrete instance.
- The absolute numbers of "solved".

Not measured: the six numbers above; the time of one batch; the cost of
recording executed functions in the product build; how much harder a test is
to write where its driving function must pass the checker; how many of the
present tests become records of class 1 or 2; how deep each project passes
its large state.

Not checked rule by rule: that every kind of atom of a relation [REL-1] can
be evaluated on concrete values, which the tool needs to establish a
record's preconditions; and which other declarations, beside those of
appendix B that a search found (the driver count, the process identifier, a
stop request, a memory reading and a clock reading), state an input of the
execution.
