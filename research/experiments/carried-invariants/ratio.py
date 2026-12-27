"""Carried paths against the size of the type graph, for the choice of #1105.

For a root and each declaration pair (declaring instance and rank) print
P, the eligible nonempty paths that reach it, and W, the owned-part steps on
a way from the root to it: the steps of the types the root reaches whose
target reaches the declaring type. W reads plain reachability, with no path
rule and no subscript count, since whether one step lies on a path without
repeated types is a hard question on a cyclic graph. The last columns say
where each candidate limit refuses. Run with `python3 ratio.py`; it exits
nonzero when a closed form or a row's expected verdict fails.
"""

import collections
import sys

import graphs as G


def reaching(g, nodes, target):
    preds = collections.defaultdict(list)
    for u in nodes:
        for _, _, v in g[u].steps:
            preds[v].append(u)
    seen, stack = {target}, [target]
    while stack:
        for u in preds[stack.pop()]:
            if u not in seen:
                seen.add(u)
                stack.append(u)
    return seen


def ways(g, root, target):
    nodes = g.reachable(root)
    to = reaching(g, nodes, target)
    return sum(v in to for u in nodes for _, _, v in g[u].steps)


def pairs(g, root):
    counts = G.multiplicities(G.walk(g, root))
    return {pair: (paths, ways(g, root, pair[0])) for pair, paths in sorted(counts.items())}


def refusals(g, root):
    found = pairs(g, root)
    total = sum(p for p, _ in found.values())
    most = max((p for p, _ in found.values()), default=0)
    return {"16W": any(p > 16 * w for p, w in found.values()),
            "4W": any(p > 4 * w for p, w in found.values()),
            "each256": most > 256, "all256": total > 256}, total, found


def layers(width, depth):
    """`depth` levels of structs, each with `width` fields of the next."""
    types, add, link = G.builder()
    below = add("Leaf", declares=[0])
    for level in range(depth):
        top = add(f"S{level}")
        link(top, [("field", below)] * width)
        below = top
    return G.Graph(types), below


def many(kinds):
    """One field of each of `kinds` declaring types."""
    return G.fields_of((1,) * kinds)


def forked(n, detour):
    """The fork beside a chain of `detour` structs that ends at its leaf."""
    g, root = G.fork(n)
    types = list(g.types.values())
    below = 1  # Leaf
    for _ in range(detour):
        types.append(G.Type(len(types), "Link", True, [(0, "field", below)], []))
        below = len(types) - 1
    types.append(G.Type(len(types), "Top", True, [(0, "field", root), (1, "field", below)], []))
    return G.Graph(types), len(types) - 1


CASES = [
    # name, graph, the limits that refuse it
    ("fork 6", G.fork(6), set()),
    ("fork 7", G.fork(7), {"4W"}),
    ("fork 8", G.fork(8), {"4W"}),
    ("fork 9", G.fork(9), {"16W", "4W", "each256", "all256"}),
    ("300 fields of one type", G.fields_of((300,)), {"each256", "all256"}),
    ("300 fields of 300 types", many(300), {"all256"}),
    ("20 by 20 fields", layers(20, 2), {"4W", "each256", "all256"}),
    ("20 by 20 by 20 fields", layers(20, 3), {"16W", "4W", "each256", "all256"}),
    ("fork 9 beside 10 links", forked(9, 10), {"4W", "each256", "all256"}),
    ("blocked fork", G.blocked_fork(4), set()),
    ("linked list", G.linked_list(), set()),
]


def main():
    failed = 0
    for n in range(1, 11):
        g, root = G.fork(n)
        (p, w), = pairs(g, root).values()
        failed += (p, w) != (2 ** n, 3 * n)
    print("case\ttotal\tmost P\tits W\trefused by")
    for name, (g, root), expected in CASES:
        verdicts, total, found = refusals(g, root)
        p, w = max(found.values(), key=lambda pw: pw[0] / pw[1], default=(0, 0))
        got = {k for k, no in verdicts.items() if no}
        failed += got != expected
        print(f"{name}\t{total}\t{p}\t{w}\t{' '.join(sorted(got)) or '-'}{'' if got == expected else '  UNEXPECTED'}")
    for name, g, root, _ in G.matrix():
        failed += refusals(g, root)[0]["16W"]
    return int(failed > 0)


if __name__ == "__main__":
    sys.exit(main())
