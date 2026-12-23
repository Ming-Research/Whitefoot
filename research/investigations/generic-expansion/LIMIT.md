# A limit that grows with the written code

The limit on implicit generic expansion chosen for #1094: at most 16 argument
vectors for each open written application, judged in each module's own check
and nowhere else. The Lean model defines and proves it
(`proof/Whitefoot/ExpansionLimit.lean`). The draft and the compiler do not have
it yet, which is #1093. The
[comparison](../../experiments/generic-expansion/COMPARISON.md) left rule B, a
fixed number K of vectors per origin and target, for further study. This note
states why a fixed number is the wrong shape, what is counted instead and what
#1093 takes over.

## The fault of a fixed number

Take one generic function that keeps n different records of its parameter in
n containers. It writes n open applications of the container and needs n
vectors at it. Nothing multiplies, and the work is linear in the source. B(K)
still refuses it at n = K + 1. Raising K moves the size at which an ordinary
generic subsystem stops compiling and does not remove the fault. This is an
argument from the definition of B, not a measurement.

Exponential growth is a different relation. The vectors outgrow the written
applications that lead to them.

## The count

Nodes are the source function and source nominal templates of FN-6. A written
application is open when a parameter of its writer occurs in it. Follow only
open applications from a declaration g at its own parameters.

- V(g, d) is the number of distinct complete argument vectors that reach d
  over at least one open application. The vector g starts from is not counted.
- W(g, d) is the number of distinct open applications (writer, target and
  written arguments) on the written paths from g to d whose applications are
  all open. One behind a closed application does not raise the allowance.
- The limit is V(g, d) <= K * W(g, d) for every g and d.

A closed application starts at its target's own row, so it adds nothing to g.
A declaration of the prelude is no node. It writes no application, so its
instances are at most the source instances times the prelude applications
written, plus those in the types of constants. A row of the operation table,
such as `box_new`, is an operation of the instance that uses it and no instance
of its own. The bound below is for source declarations.

**Only symbolic instances are judged.** An instance reached from a closed
application f<a> is a vector of f's own row with a substituted. Substitution
can merge vectors and cannot create one. A function actual is counted where it
is supplied, so a call through the parameter adds none. With G declaration
records, C closed applications, W open ones and D targets, all source instances
are at most (G + C)(1 + K W D). It is polynomial, and of one degree more than
B's. The Lean theorem `ExpansionCoversInstances` states it for the terms FN-6
generates from one module's input. Its condition `argumentsFit`
says that each application has the kinds of its target's header and names no
const parameter but its writer's, which FN-2, FN-3 and MOD-7 judge.

All four numbers are of one module's input: its own records and the interface
records it may read. The bound is on the instances that input generates. It
says nothing of the instances an entry of the whole program reaches, since
those also follow the bodies of other modules.

The search needs no finiteness. It stops at the first vector above an allowance,
so on acceptance and refusal it expands at most 1 + K W D vectors from each
declaration (`ExpansionWalkBounded`).

**Finding a repeat needs shared subterms.** Two chains that apply
`Pair<T, T>` at each of n levels build two equal terms of 2^n leaves without
sharing between them. Comparing the terms would read all of both. A const
argument `m + m` and a function argument that holds its parameter twice grow
the same way. The search therefore keeps one table of subterms for each g. A
row holds a constructor and the numbers of its children, so two vectors are
equal exactly when their numbers are. `ExpansionWalkBounded` bounds this work
too. With N the written argument nodes visited, g's own parameters included,
and A the applications tried, numbering compares at most N^2 rows and finding
repeats compares at most A^2 vectors. One comparison reads at most as many
numbers as one written argument list has arguments. The model scans its table
and its vectors. An implementation can hash both.

N counts an argument list as written out in full. The theorem takes its
largest size as given and does not bound it by the program's bytes. Comparing
two written applications, to drop exact repeats, reads their terms and is
outside these counts.

**Only g's own paths matter.** A declaration g does not reach changes neither
number, which is the fault that ruled out C. Repeating a call with the same
arguments changes neither number. A different open application on the path can
raise the allowance. That is intended, since the source grew.

## What it does at the boundary

The first level or size refused, from the closed forms:

| K | Two constructors per level, level i: 2^i > 2iK | n positions reset one at a time: 2^n - 1 > nK | n containers in one function |
| ---: | ---: | ---: | --- |
| 1 | 3 | 2 | never |
| 4 | 6 | 5 | never |
| 16 | 9 | 7 | never |
| B(16), for comparison | 5 | 5 | 17 |

K is the number of vectors one written application may stand for at one
target. Containers built from other containers multiply here. A function that
keeps n maps, over a library that uses two vectors per map, needs about 2n
vectors with about n applications, so K = 1 refuses it once n passes the
library's own applications.

[growth.py](../../experiments/generic-expansion/growth.py) recounts the trace
#1095 kept, for the symbolic instances of every checked unit. Its walk must
reproduce the recorded origins or it stops. On 2026-12-22 it printed:

| Program | Pairs at source targets | Largest V | Largest V / W |
| --- | ---: | ---: | ---: |
| indexed membership | 785 | 3 | 1.00 |
| hash map | 128 | 1 | 1.00 |
| Firn | 19499 | 1 | 1.00 |
| Halo | 17672 | 1 | 1.00 |

The largest V of indexed membership over all targets is 5, at prelude
operations. W here counts written sites, so sites with equal arguments count
apart, and the last column does not show V <= W for the rule's own W. The
limit refuses none of these programs for a simpler reason. No V at a source
target exceeds 3, and a reached target has W >= 1, so 16 W is at least 16.
They are no evidence for the value of K.

## Which verdict it belongs to

A module's verdict alone. Composition does not count, for three reasons the
owner gave. A change to a library's body must not stop a user who changed
nothing from compiling. An incremental build must be fast, and a count at
composition reads every selected module again. Check and build together should
be about as fast as those of Rust and C++.

The verdict on a module m has two parts, and m is refused when either refuses.

- **Interface part.** The declarations of m's interface record, on interface
  records alone: m's and those m may read.
- **Whole part.** All of m's declarations, on m's own records and the
  interface records m may read.

The first part exists because the second is not one that a user of m can
repeat. A body can add applications on the way to a target and so raise the
allowance. In one fixture a public function's signature brings 512 vectors to
a struct against an allowance of 288, and 15 more applications in its body
make that 527 against 528. The whole part accepts it. A user sees the
interface alone and would refuse. With the interface part, m's own verdict
refuses it first, and the module at fault gets the report.

A chain of public generic structs with one level per module is therefore
refused in the module that crosses the limit, because the interfaces show the
fields. A chain of functions with one level per module is accepted at any
length, because only bodies hold the calls. That is the cost under
[What the bound leaves out](#what-the-bound-leaves-out).

A user's instance can enter the declarations of an interface it reads. So a
check of m also judges the declarations of those interface records, on m's
input, and reports a refusal as that other module's. It refuses exactly when
the interface part of one of those modules does (`ExpansionInterfacesAgree`).
Both results are functions of the comparison view of MOD-8, so a change to
another module's body changes neither (`ExpansionReadsInterfaces`).

## What #1093 takes over

- **Rule.** For each judged function, struct or enum declaration g and each
  such declaration d, the distinct argument vectors that reach d from g's own
  parameters over one or more open written applications are at most 16 times the
  distinct open written applications on the paths from g to d whose applications
  are all open. A written application is open when a parameter of its writer
  occurs in its arguments, and two are the same when their writer, target and
  arguments are. A module's verdict judges the declarations of its interface
  record on interface records alone, and then all its declarations on its own
  records and the interface records it may read.
- **Stage.** Semantic, in a module's verdict, after FN-6 and before any
  instance is expanded. A build judges FN-6 for every module of the unit, then
  this limit for every module, and expands instances only if all pass. The
  search for this limit is bounded on any input, so it may also run where FN-6
  refuses. A check of a single module first judges FN-6 and this limit on the
  declarations of the interface records it reads. It reports a refusal there as
  that module's and gives no verdict on the module it was asked about. It reads
  no other module's body. #1093 chooses whether DIAG-4 gets a stage of its own
  for this or an order within the semantic stage.
- **No count at composition.** #1093 must not add one, nor a warning in its
  place.
- **Site.** The declaration g.
- **Payload.** The target d, the count at which the search stopped, the
  allowance, and for each vector its applications in order with a site that
  writes each. The search stops at allowance + 1, so the count is no total.
- **Representation.** One table of shared subterms for each search, for type,
  function and const arguments and the operands of const operations, with
  vectors compared by number. Comparing whole terms makes an accepted program
  exponential, and so does printing one without its shared parts. Written
  arguments should enter the table shared as well, since a written list can
  repeat what a binding supplies.
- **Repair.** Write one of the applications with closed arguments, give the
  applications at one level the same wrapping type, or move the part that does
  not depend on the parameter into a function that is not generic. The program
  is within the limit once no target exceeds its allowance.

## What the bound leaves out

**Growth through the bodies of different modules.** The bound is per module. A
chain of generic functions with one level in each module, each body calling the
next function at two different open arguments, doubles its instances at every
level. Each module writes two applications and is accepted. Composition expands
2^n instances of the last function, with no bound and no report. The owner
knows this and accepts it, for the reasons above. The fixture `functionLinks 9`
shows nine such levels accepted.

The bound also leaves out the cost of proving one instance, the invariants
carried through joins (#1097) and the text of types whose shared parts are
printed again (#1096). It bounds how many instances one module's input
generates and the work repeated once for each.
