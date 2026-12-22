"""Compare judgments walked over a shared graph of places with the same
judgments over every listed pair of paths, and count the work of each.

Run: python3 research/investigations/shared-reference-targets/model.py

A place set is a node: a root, one step below another node, or the union of
nodes. A node holds the paths from its root to it, and is never expanded by
the walks. The lists are the oracle: they apply the judgment of [OWN-7] to
two paths, position by position from the root, as `places.rs` and
`kernel/state/compare.rs` do. A walk that leaves out one arm, and one that
leaves out how deep each path goes on, must differ from the oracle.
"""

import random
import sys

SAME, APART, STOP = "same", "apart", "stop"


class Graph:
    """Hash-consed nodes; a node's number is greater than its parents'."""

    def __init__(self):
        self.nodes, self.ids = [], {}

    def add(self, node):
        if node not in self.ids:
            self.ids[node] = len(self.nodes)
            self.nodes.append(node)
        return self.ids[node]

    def root(self, name):
        return self.add(("root", name))

    def step(self, parent, step):
        return self.add(("step", parent, step))

    def join(self, arms):
        flat = []
        for arm in arms:
            inner = self.nodes[arm][1] if self.nodes[arm][0] == "join" else (arm,)
            flat += [one for one in inner if one not in flat]
        return flat[0] if len(flat) == 1 else self.add(("join", tuple(flat)))

    def paths(self, node, known=None):
        """Every path of a node: the list the walks replace."""
        known = {} if known is None else known
        if node not in known:
            kind = self.nodes[node]
            if kind[0] == "root":
                known[node] = {(kind[1], ())}
            elif kind[0] == "step":
                known[node] = {(root, path + (kind[2],)) for root, path in self.paths(kind[1], known)}
            else:
                known[node] = set().union(*(self.paths(arm, known) for arm in kind[1]))
        return known[node]


class Facts:
    """What one state proves of two subscripts."""

    def __init__(self, distinct, equal):
        self.distinct, self.equal, self.asked = distinct, equal, 0

    def step(self, left, right):
        """One position: (answer, provably the same place)."""
        if left[0] == right[0] == "field":
            return (SAME, True) if left == right else (APART, False)
        if left[0] == right[0] == "index":
            self.asked += 1
            pair = frozenset((left[1], right[1]))
            if pair in self.distinct:
                return APART, False
            return SAME, left == right or pair in self.equal
        if left[0] == right[0] == "range":
            return (SAME, True) if left == right else (STOP, False)
        return STOP, False


def depth(path):
    """`storage_depth`: half levels, a range counted only where it ends."""
    return sum((1 if at == len(path) - 1 else 0) if step[0] == "range" else 2 for at, step in enumerate(path))


def listed(graph, facts, left, right):
    """The judgments over every pair of listed paths."""
    overlap = certain = prefix = unsafe = False
    pairs = 0
    for one_root, one in graph.paths(left):
        for other_root, other in graph.paths(right):
            pairs += 1
            if one_root != other_root:
                continue
            sure, meets = True, True
            for a, b in zip(one, other):
                answer, same = facts.step(a, b)
                if answer == APART:
                    meets = False
                    break
                sure &= same
                if answer == STOP:
                    break
            if not meets:
                continue
            overlap = True
            certain |= sure
            prefix |= depth(one) < depth(other)
            unsafe |= not (
                len(one) == len(other)
                and all((a[0] == b[0] == "index") or facts.step(a, b) == (SAME, True) for a, b in zip(one, other))
            )
    return (overlap, certain, prefix, unsafe), pairs


def cost(step, last):
    """What one step adds to `depth`."""
    return (1 if last else 0) if step[0] == "range" else 2


def walked(graph, facts, left, right, broken=None):
    """The same judgments, each pair of nodes met once."""
    nodes = graph.nodes
    asked = {}
    aligned = {}

    def step(a, b):
        if (a, b) not in asked:
            asked[a, b] = facts.step(a, b)
        return asked[a, b]

    def arms(node):
        found = nodes[node][1] if nodes[node][0] == "join" else (node,)
        return found[:-1] if broken == "arm" and len(found) > 1 else found

    def met(one, other):
        """What two equally long paths, one ending at each arm, may be: a
        set of (surely one place, every position identical or two indices)."""
        found = set()
        for a in arms(one):
            for b in arms(other):
                found |= meet(a, b)
        return found

    def meet(a, b):
        if (a, b) not in aligned:
            found = set()
            x, y = nodes[a], nodes[b]
            if x[0] == y[0] == "root" and x == y:
                found = {(True, True)}
            elif x[0] == y[0] == "step":
                answer, same = step(x[2], y[2])
                if answer == SAME:
                    index = x[2][0] == "index" or same
                    found = {(sure and same, slots and index) for sure, slots in met(x[1], y[1])}
            aligned[a, b] = found
        return aligned[a, b]

    def spans(node):
        """For each root or step on a path of `node`: the depth its own step
        adds where the path ends there, and the least and the greatest depth
        of it and the steps below it where the path goes on."""
        ends = {at: 0 if nodes[at][0] == "root" else cost(nodes[at][2], True) for at in arms(node)}
        on = {}
        for at in range(node, -1, -1):
            if nodes[at][0] != "step" or (at not in ends and at not in on):
                continue
            found = ([ends[at]] if at in ends else []) + list(on.get(at, ()))
            for up in arms(nodes[at][1]):
                own = 0 if nodes[up][0] == "root" else cost(nodes[up][2], False)
                grown = [own + one for one in found] + list(on.get(up, ()))
                on[up] = (min(grown), max(grown))
        return ends, on

    overlap = certain = prefix = unsafe = False
    (left_ends, left_on), (right_ends, right_on) = spans(left), spans(right)
    for a in {**left_ends, **left_on}:
        for b in {**right_ends, **right_on}:
            x, y = nodes[a], nodes[b]
            for sure, slots in meet(a, b):
                if a in left_ends and b in right_ends:
                    overlap, certain, unsafe = True, certain or sure, unsafe or not slots
                if a in left_ends and b in right_on:
                    overlap = unsafe = True
                    certain |= sure
                    prefix |= broken != "depth" and left_ends[a] < right_on[b][1]
                if a in left_on and b in right_ends:
                    overlap = unsafe = True
                    certain |= sure
                    prefix |= broken != "depth" and left_on[a][0] < right_ends[b]
            # Two steps that may share storage and that nothing below aligns.
            if x[0] == y[0] == "step" and step(x[2], y[2])[0] == STOP and met(x[1], y[1]):
                overlap = unsafe = True
                least = min([left_ends[a]] if a in left_ends else left_on[a])
                if a in left_ends and a in left_on:
                    least = min(least, left_on[a][0])
                most = max([right_ends[b]] if b in right_ends else right_on[b])
                if b in right_ends and b in right_on:
                    most = max(most, right_on[b][1])
                prefix |= least < most
    return (overlap, certain, prefix, unsafe), len(aligned) + len(asked)


def random_graph(rng, ranges):
    graph = Graph()
    pool = [graph.root("x"), graph.root("y")]
    for _ in range(rng.randint(2, 7)):
        if rng.random() < 0.4 and len(pool) > 2:
            pool.append(graph.join(rng.sample(pool, 2)))
        else:
            kinds = [("field", rng.randint(0, 1)), ("index", rng.randint(0, 3))]
            if ranges:
                kinds.append(("range", rng.randint(0, 1)))
            pool.append(graph.step(rng.choice(pool[-3:]), rng.choice(kinds)))
    return graph, pool


def random_facts(rng):
    pairs = [frozenset((a, b)) for a in range(4) for b in range(a)]
    known = {pair: rng.choice(("distinct", "equal", None)) for pair in pairs}
    return Facts(
        {pair for pair, what in known.items() if what == "distinct"},
        {pair for pair, what in known.items() if what == "equal"},
    )


def compare_random(rounds):
    rng = random.Random(1752)
    differ = {None: 0, "arm": 0, "depth": 0}
    shown = None
    positive = [0, 0, 0, 0]
    for _ in range(rounds):
        graph, pool = random_graph(rng, rng.random() < 0.5)
        facts = random_facts(rng)
        left, right = rng.choice(pool), rng.choice(pool)
        expected, _ = listed(graph, facts, left, right)
        positive = [count + answer for count, answer in zip(positive, expected)]
        for broken in differ:
            given, _ = walked(graph, facts, left, right, broken)
            if given != expected:
                differ[broken] += 1
                if broken is None and shown is None:
                    shown = (graph.nodes, facts.distinct, facts.equal, left, right, expected, given)
    print(f"{rounds} random pairs; yes for overlap, surely one place, proper prefix, unsafe exchange: {positive}")
    print(f"the walk differs from the lists: {differ[None]}")
    print(f"a walk without the last arm differs: {differ['arm']}; one without depths differs: {differ['depth']}")
    if shown:
        print("first difference:", shown)
    return differ[None] == 0 and differ["arm"] > 0 and differ["depth"] > 0


def descent(graph, root, levels, step):
    at = graph.root(root)
    for level in range(levels):
        at = graph.join([graph.step(at, step(level, 0)), graph.step(at, step(level, 1))])
    return at


def growth():
    print("levels | choice | nodes | paths of one | pairs listed | pairs of nodes and of steps walked")
    for name, step in (
        ("field", lambda level, arm: ("field", arm)),
        ("subscript", lambda level, arm: ("index", 2 * level + arm)),
    ):
        for levels in (4, 6, 8, 16, 32):
            graph = Graph()
            one = descent(graph, "x", levels, step)
            other = descent(graph, "x", levels, lambda level, arm: step(level + (100 if name == "subscript" else 0), arm))
            _, walk = walked(graph, Facts(set(), set()), one, other)
            count = listed(graph, Facts(set(), set()), one, other)[1] if levels <= 6 else 4**levels
            print(f"{levels} | {name} | {len(graph.nodes)} | {2**levels} | {count} | {walk}")


def positions():
    """`g[row][column]` beside `g[row'][column']`: each position alone leaves
    them overlapping, though not both can be equal."""
    graph = Graph()
    at = graph.root("g")
    one = graph.step(graph.step(at, ("index", 0)), ("index", 1))
    other = graph.step(graph.step(at, ("index", 2)), ("index", 3))
    answer, _ = walked(graph, Facts(set(), set()), one, other)
    print("two subscripts, neither proved distinct on its own: overlap", answer[0])


if __name__ == "__main__":
    passed = compare_random(40000)
    growth()
    positions()
    sys.exit(0 if passed else 1)
