# A limit that grows with the written code

A proposal for #1094. It is not a rule of the draft, and the owner has not
chosen it. The [comparison](../../experiments/generic-expansion/COMPARISON.md)
left rule B, a fixed number K of vectors per origin and target, for further
study. This note states why a fixed number is the wrong shape and what to
count instead.

## The fault of a fixed number

Take one generic function that keeps n different records of its parameter in
n containers. It writes n open applications of the container and needs n
vectors at it. Nothing multiplies, and the work is linear in the source. B(K)
still refuses it at n = K + 1. Raising K moves the size at which an ordinary
generic subsystem stops compiling and does not remove the fault. This is an
argument from the definition of B, not a measurement.

Exponential growth is a different relation. The vectors outgrow the written
applications that lead to them.

## The proposed count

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
An operation the prelude declares is no node. It writes no application, so its
instances are at most the instances of its callers times their written uses.
The bound below is for source declarations. Prelude instances get this second
bound.

**Only symbolic instances are judged.** An instance reached from a closed
application f<a> is a vector of f's own row with a substituted. Substitution
can merge vectors and cannot create one. A function actual is counted where it
is supplied, so a call through the parameter adds none. With G declarations,
C closed applications, W open ones and D targets, all source instances are at most
(G + C)(1 + K W D). This is the bound to prove in Lean. It is polynomial, and
of one degree more than B's.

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

A module's verdict judges its own declarations on the graph it can see: its
records and the interface records it may read. A chain of public generic
structs with one level per module is refused in the module that crosses the
limit. Growth through another module's function bodies shows at composition. Composition judges the declarations of
every selected module on the whole graph. A change to a library body can then
make a client's generic declaration fail at composition, as it already can
through CONST-1 at a concrete instance. Both graphs are judged, because the
smaller graph has the smaller allowance too.
