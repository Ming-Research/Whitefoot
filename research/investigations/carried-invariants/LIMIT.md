# Which limit on carried invariants?

The rule chosen for #1105 on 2026-12-22, on the evidence of the
[comparison](README.md). The Lean model defines it
([`CarriedLimit.lean`](../../../proof/Whitefoot/CarriedLimit.lean)) and
proves what is said below. #1104 brought it to
[INV-2](../../../spec/next/kernel-spec.md) of the draft and to the compiler,
which applies it under the draft's rules only
([`limit.rs`](../../../compiler/src/semantic/kernel/invariant/limit.rs)).
`carried-invariants-are-limited-by-their-ways` records it in the design
tree.

## The rule

Take one type at a position where [REL-3](../../../spec/next/kernel-spec.md)
owes or gives its carried invariants, and one invariant declared by an
instance that the type owns at any depth. Count two things.

- P: the nonempty paths on which INV-2 carries that invariant.
- W: the distinct owned-part steps on a way to it. These are the steps of
  the types reachable from the root whose target reaches the declaring
  type. Two fields of one struct are two steps. A type instance that
  occurs in many places gives its steps once.

The type is refused when P > 16 · W. An invariant the root itself declares
is on the empty path and is not counted.

W uses plain reachability. Asking whether a step lies on a path that
repeats no type is the two disjoint paths problem on a cyclic graph, so a
W defined by INV-2's own paths would have no known polynomial decision. In
a recursive type W therefore also counts steps that no carried path takes,
and the limit is looser there.

A refusal names one invariant and one path. Of the invariants over their
allowance it is the one whose first nonempty item comes first in INV-2's
order of the carried set, and the path is that item's (`CarryExcess`).
The semantic stage judges the limit at each position of REL-3's type
invariant row. The refusal's site is the written type of a parameter or a
result, a call where the build supplies the function, the construct that
forms the value, or the target of an atomic statement.

## Repairs and when they work

- Pass the parts as separate parameters. A construction of the whole value
  is a limited position too, so the program must also stop building and
  storing it. A relation between the parts, or a whole result, needs
  conditions of its own.
- Replace repeated fields by an array, which is one path. It adds a
  subscript, and INV-2 lifts an invariant only where its own bound
  variables and the path's subscripts number at most two. Past two the
  invariant is carried nowhere and the guarantee is lost without a
  rejection. The repair may be offered only where the sum stays at most two.
- State the relation as requirements and postconditions in place of the
  type invariant. Each function that needs it then restates it.

## Comparison with the earlier candidates

`python3 research/experiments/carried-invariants/ratio.py` counts P and W
on graphs of the earlier tool and checks each row's verdict. A is the total
of 256 and B is 256 for each declared invariant.

| Type | Total | Largest P | Its W | 16 · W | 4 · W | B | A |
| --- | ---: | ---: | ---: | --- | --- | --- | --- |
| Boxed fork, 6 levels | 64 | 64 | 18 | admits | admits | admits | admits |
| Boxed fork, 8 levels | 256 | 256 | 24 | admits | refuses | admits | admits |
| Boxed fork, 9 levels | 512 | 512 | 27 | refuses | refuses | refuses | refuses |
| 300 fields of one type | 300 | 300 | 300 | admits | admits | refuses | refuses |
| 300 fields of 300 types | 300 | 1 | 1 | admits | admits | admits | refuses |
| 20 fields of 20 fields | 400 | 400 | 40 | admits | refuses | refuses | refuses |
| 20 by 20 by 20 fields | 8,000 | 8,000 | 60 | refuses | refuses | refuses | refuses |
| 9-level fork beside a chain of 10 | 513 | 513 | 39 | admits | refuses | refuses | refuses |

A fixed number refuses wide types whose obligations grow only with the
source. C lets an unrelated declaration change a refusal, as the
[transitions](README.md#boundaries-and-repairs) show. The proportional rule
ignores unrelated declarations. The last row is its weakness: another long
way to the same invariant raises the allowance.

With E steps and D declared invariants in the root's graph, the admitted
nonempty items number at most 16 · E · D for one root. This bounds how many
obligations there are. It does not bound the work of proving one. In the
new checker a caller that carried 1,024 items requested 434,628,746,361
bytes in total, 7.8 times the request at half as many. A limit does not
repair that growth.

The pinned programs carry nothing on nonempty paths. They show that no
candidate refuses them and nothing about the number 16.

## Deciding it without listing every path

The types a root reaches are numbered once, so each step is an edge between
two numbers and parallel steps stay apart. Each declared invariant is then
decided on its own, a level of prefixes at a time. A step is kept only when
the invariant can still be reached with the prefix's types left out and
within the remaining subscripts. The nearest way there repeats no type, so
this test is exact (`CompletionExact`), on cyclic graphs too. No kept prefix
of a level extends another, so each stands for a different path. Once the
paths found and the prefixes kept exceed 16 · W, completing as many
prefixes as are needed gives 16 · W + 1 distinct paths, which proves the
excess. Only a level of at most 16 · W prefixes is expanded, and there are at
most as many levels as types.

The item a refusal names comes from one more search, with only the
invariants over their allowance left in the graph: from the root take at each
type the first step on a shortest way to one of them.

| Statement | What it says |
| --- | --- |
| `CarryGraphRepresents` | the graph is that of the types the root leads to, and it counts W as the rule does |
| `CompletionExact` | a step is kept exactly where a carried path goes on through it, and its completion is a shortest one |
| `PrunedListSame` | with every invariant left in, the pruned walk lists the carried set as INV-2's own walk does, in its order |
| `CarryLimitDecides` | acceptance is the rule, and a refusal returns the rule's item and 16 · W + 1 distinct paths of its invariant |
| `CarryWorkBounded` | building, deciding either way and listing each stay within a polynomial of the graph's types, steps and declarations |
| `CarryLimitTotal` | a root carries at most 16 · E · D nonempty items, and a program at most that times its positions |
| `ForkCarries` | the boxed fork of n levels has P = 2ⁿ and W = 3n |
| `CarryLimitRejectionDecides` | over a program's positions the verdict names the first whose type is over the limit |
| `BoundaryTypesCarry` | the types judged at a function's boundary are those REL-3's type invariant row reads an invariant from; the run a range reference names is one of them |

The bounds count a comparison of two types as one unit and are stated in the
graph's size. Reading them in the size of the written program needs bounds on
the number of positions, and on the steps and declared invariants of all type
instances. `CarryLimitTotal` takes these three as named premises, as it does
the finite list of instances. The [limit of #1094](../generic-expansion/LIMIT.md)
bounds the instances one module's input generates, not those of a whole program
whose levels lie in different modules' bodies.

## Repeated types on a path

Observation 5118 said that the Lean model stops at any repeated type and
INV-2 only at a repeated nominal type. In the draft the storage shapes are
prelude `opaque struct` declarations, and [TYPE-2](../../../spec/next/kernel-spec.md)
makes each struct declaration a nominal type. Only the run of elements that a
segment offset of a `Segments` selects has a step below it and is no such
declaration. A type repeated on a path is therefore nominal, or is a run
whose element type is on the path too (`RepeatedPartsAreNominal`). Such a run
declares nothing and has one step, to that element, so stopping at it or at
the element carries the same items and the model states INV-2's rule. The
compiler's walk stops at every repeated type as the model does.
