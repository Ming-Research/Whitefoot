# Which limit on carried invariants?

The rule chosen for #1105 on 2026-12-22, on the evidence of the
[comparison](README.md). No specification, model or compiler has a limit
yet.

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
order of the carried set, and the path is that item's.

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

Decide each declared invariant on its own. Extend prefixes level by level, and keep a prefix only when the
invariant can still be reached with the prefix's types left out and the
remaining subscripts. A shortest completion repeats no type, so this test
is exact. The kept prefixes of one level extend one another nowhere, so
each stands for a different path. Once the paths found and the prefixes
kept exceed 16 · W, completing each kept prefix gives that many distinct
paths, which proves the excess. No level is ever wider than the allowance
plus one step's fan-out, and there are at most as many levels as types. No
priority queue is needed. The first path of an invariant is found apart, by
taking at each step the first child that lies on a shortest completion.

## Repeated types on a path

Observation 5118 said that the Lean model stops at any repeated type and
INV-2 only at a repeated nominal type. In the draft the storage shapes are
prelude `opaque struct` declarations, and [TYPE-2](../../../spec/next/kernel-spec.md)
makes each struct declaration a nominal type. A type has a step below it
only through such a declaration, so a type repeated on a path is nominal
and the model states INV-2's rule. The compiler's walk differs: it gives
arrays and windows no nominal identity, which adds prefixes and no items.
