"""Carried invariant graphs for the comparison of #1106.

Reads only the extraction's JSON lines and graphs it builds itself, so it is
independent of the compiler: Python's standard library, run as `python3 -I`.
Each subcommand prints its rows and exits nonzero when a check fails.

  selftest              the tool's own fixtures, each with a mutated copy
                        that must fail
  synthetic [--deep N]  the synthetic matrix: closed forms, every arm,
                        thresholds, transitions and the falsifiers
  dumps --source DIR F  extracted inputs: the walk reproduced on every
                        recorded root, the written roots reconciled both
                        ways, every arm, thresholds and mutations
  lean OUT [F...]       a Lean file evaluating the model's `carried` on the
                        small synthetic graphs and the small extracted roots
  lean-compare LOG [F...]
                        the model's items, as Lean printed them, against
                        the tool's
  calibration F DEPTHS  the calibration sweep's criteria, for exactly the
                        comma-separated depths requested

A graph is a list of types. A type has an id, whether it is nominal, its
owned-part steps in order, each (place, kind, target) with kind one of
field, payload, inner and index, and its declared invariants, each the
number of its own bound variables, in declaration order. An item is
(path of places, declaring id, rank). The walk follows INV-2: a path stops
before a nominal type already on it, and an invariant is lifted where its
own bound variables and the path's subscripts number at most two.
"""

import collections
import functools
import heapq
import json
import math
import os
import re
import sys

LIMIT = 2  # bound variables a lifted invariant may have [INV-2]
FAILURES = []
QUIET = [0]  # above zero while a mutated fixture runs, whose failures are expected


def fail(message):
    FAILURES.append(message)
    if not QUIET[0]:
        print(f"FAIL {message}")


def check(condition, message):
    if not condition:
        fail(message)
    return condition


VERDICTS = []


def criterion(condition, message):
    """A falsifier the investigation fixed before the arms ran: its verdict
    is a result of the comparison, printed and counted, and it leaves the
    tool's exit status alone."""
    VERDICTS.append((condition, message))
    print(f"CRITERION {'holds' if condition else 'FAILS'}: {message}")
    return condition


class Type:
    __slots__ = ("id", "key", "nominal", "steps", "declares", "formed")

    def __init__(self, id, key, nominal, steps, declares):
        self.id = id
        self.key = key
        self.nominal = nominal
        self.steps = steps  # [(place, kind, target)]
        self.declares = declares  # [own bound variables]
        self.formed = None  # how each declared invariant was formed, from a dump


class Graph:
    def __init__(self, types):
        self.types = {t.id: t for t in types}

    def __getitem__(self, id):
        return self.types[id]

    def reachable(self, root):
        seen, stack = {root}, [root]
        while stack:
            for _, _, v in self.types[stack.pop()].steps:
                if v not in seen:
                    seen.add(v)
                    stack.append(v)
        return seen

    def size(self, root):
        """V, E and D of the subgraph `root` reaches."""
        nodes = self.reachable(root)
        edges = sum(len(self.types[u].steps) for u in nodes)
        pairs = sum(len(self.types[u].declares) for u in nodes if self.types[u].nominal)
        return len(nodes), edges, pairs

    def acyclic(self, root):
        state, order = {}, []

        def visit(u):
            stack = [(u, iter(self.types[u].steps))]
            state[u] = 1
            while stack:
                node, children = stack[-1]
                advanced = False
                for _, _, v in children:
                    if state.get(v) == 1:
                        return False
                    if v not in state:
                        state[v] = 1
                        stack.append((v, iter(self.types[v].steps)))
                        advanced = True
                        break
                if not advanced:
                    state[node] = 2
                    order.append(node)
                    stack.pop()
            return True

        return visit(root), order


def builder():
    """A small graph builder: `add` gives a type id."""
    types = []

    def add(key, nominal=True, steps=(), declares=()):
        types.append(Type(len(types), key, nominal, list(steps), list(declares)))
        return len(types) - 1

    def link(id, steps):
        types[id].steps = [(k, kind, to) for k, (kind, to) in enumerate(steps)]

    return types, add, link


# ---------------------------------------------------------------- the walk

def walk(g, root, rule="inv2", counters=None):
    """The carried list of `root`, in order, by INV-2's rule or the model's,
    which stops before any type already on the path."""
    c = counters if counters is not None else collections.Counter()
    items = []
    start_nominals = frozenset([root]) if g[root].nominal else frozenset()
    level = [((), root, start_nominals, frozenset([root]), 0)]
    while level:
        nxt = []
        for path, u, nominals, tys, subs in level:
            c["prefixes"] += 1
            t = g[u]
            if t.nominal:
                for rank, own in enumerate(t.declares):
                    if own + subs <= LIMIT:
                        items.append((path, u, rank))
                        c["outputs"] += 1
            for k, kind, v in t.steps:
                c["probes"] += 1
                s2 = subs + (kind == "index")
                if s2 > LIMIT:
                    continue
                if rule == "inv2":
                    if g[v].nominal and v in nominals:
                        continue
                elif v in tys:
                    continue
                c["retained"] += len(path) + 1
                nxt.append((path + (k,), v, nominals | {v} if g[v].nominal else nominals, tys | {v}, s2))
        level = nxt
    return items


def nonempty(items):
    return [item for item in items if item[0]]


def multiplicities(items):
    counts = collections.Counter((u, rank) for path, u, rank in items if path)
    return counts


# --------------------------------------------------------- pruning by need

def needs(g, nodes, counters):
    """req[v]: the fewest bound variables a path from v to an eligible
    declaration adds, its own included, searched backwards from the
    declaring types over the subgraph `nodes`. Whole-graph reachability
    ignores the nominals a prefix holds, so it only tells which prefixes
    have no completion."""
    preds = collections.defaultdict(list)
    for u in nodes:
        counters["construction"] += 1
        for _, kind, v in g[u].steps:
            counters["construction"] += 1
            preds[v].append((u, kind == "index"))
    # Own binders seed different distances. Process all zero-cost edges
    # at each distance before taking the next bucket, including when a
    # subscript improves a node already queued at a higher distance.
    buckets = [collections.deque() for _ in range(LIMIT + 1)]
    best = {}
    for v in nodes:
        t = g[v]
        if t.nominal and t.declares:
            cost = min(t.declares)
            if cost <= LIMIT:
                best[v] = cost
                buckets[cost].append(v)
    for cost, queue in enumerate(buckets):
        while queue:
            v = queue.popleft()
            counters["setup"] += 1
            if best[v] != cost:
                continue
            for u, index in preds.get(v, ()):
                counters["setup"] += 1
                cand = cost + index
                if cand < best.get(u, LIMIT + 1):
                    best[u] = cand
                    buckets[cand].append(u)
    return best


def walk_pruned(g, root, counters):
    nodes = g.reachable(root)
    req = needs(g, nodes, counters)
    items = []
    counters["probes"] += 1
    if req.get(root, LIMIT + 1) > LIMIT:
        return items
    start_nominals = frozenset([root]) if g[root].nominal else frozenset()
    level = [((), root, start_nominals, 0)]
    while level:
        nxt = []
        for path, u, nominals, subs in level:
            counters["prefixes"] += 1
            t = g[u]
            if t.nominal:
                for rank, own in enumerate(t.declares):
                    if own + subs <= LIMIT:
                        items.append((path, u, rank))
                        counters["outputs"] += 1
            for k, kind, v in t.steps:
                counters["probes"] += 1
                s2 = subs + (kind == "index")
                if s2 > LIMIT or (g[v].nominal and v in nominals) or req.get(v, LIMIT + 1) > LIMIT - s2:
                    continue
                counters["retained"] += len(path) + 1
                nxt.append((path + (k,), v, nominals | {v} if g[v].nominal else nominals, s2))
        level = nxt
    return items


# -------------------------------------------------- shared suffixes, links

def nominal_reach(g, nodes):
    """The nominal types each node reaches by one or more steps."""
    reach = {}
    for u in nodes:
        seen, stack = set(), [v for _, _, v in g[u].steps]
        while stack:
            v = stack.pop()
            if v in seen:
                continue
            seen.add(v)
            stack.extend(w for _, _, w in g[v].steps)
        reach[u] = frozenset(v for v in seen if g[v].nominal)
    return reach


def walk_shared(g, root, counters):
    """Suffix states keyed by node, subscripts and the prefix's nominals
    that the node can still reach, shared between prefixes; the ordered
    list is read back through parent links, one link per prefix."""
    nodes = g.reachable(root)
    req = needs(g, nodes, counters)
    if req.get(root, LIMIT + 1) > LIMIT:
        counters["probes"] += 1
        return [], 0
    reach = nominal_reach(g, nodes)
    counters["setup"] += sum(len(r) for r in reach.values())
    states = {}
    table = []  # state id -> (node, subs, own items, [(place, child state)])

    def state(u, subs, blocked):
        key = (u, subs, blocked & reach[u])
        if key in states:
            counters["hits"] += 1
            return states[key]
        sid = len(table)
        states[key] = sid
        table.append(None)
        counters["states"] += 1
        t = g[u]
        own = [rank for rank, b in enumerate(t.declares) if t.nominal and b + subs <= LIMIT]
        children = []
        for k, kind, v in t.steps:
            counters["probes"] += 1
            s2 = subs + (kind == "index")
            if s2 > LIMIT or (g[v].nominal and v in blocked) or req.get(v, LIMIT + 1) > LIMIT - s2:
                continue
            counters["edges"] += 1
            children.append((k, state(v, s2, blocked | {v} if g[v].nominal else blocked)))
        table[sid] = (u, subs, own, children)
        return sid

    top = state(root, 0, frozenset([root]) if g[root].nominal else frozenset())

    @functools.lru_cache(maxsize=None)
    def count(sid):
        u, subs, own, children = table[sid]
        return len(own) + sum(count(child) for _, child in children)

    total = count(top) - len(table[top][2])
    # The ordered list: breadth first over the shared states, each prefix a
    # (parent link, place) pair.
    links = [(-1, None)]
    level = [(0, top)]
    items = []
    while level:
        nxt = []
        for link, sid in level:
            u, subs, own, children = table[sid]
            for rank in own:
                path, at = [], link
                while at > 0:
                    counters["reconstruct"] += 1
                    parent, place = links[at]
                    path.append(place)
                    at = parent
                items.append((tuple(reversed(path)), u, rank))
                counters["outputs"] += 1
            for k, child in children:
                links.append((link, k))
                counters["links"] += 1
                nxt.append((len(links) - 1, child))
        level = nxt
    return items, total


# -------------------------------------------------------- bounded searches

def reach_pairs(g, root, counters):
    """Dᵣ: the declaration pairs an eligible nonempty path reaches, found
    as the fewest subscripts at each node from the root's own steps with
    the root left out; a shortest walk repeats no type, so it is a path."""
    best = {}
    queue = collections.deque()
    for _, kind, v in g[root].steps:
        counters["setup"] += 1
        s = int(kind == "index")
        if v != root and s <= LIMIT and s < best.get(v, LIMIT + 1):
            best[v] = s
            (queue.append if s else queue.appendleft)(v)
    done = set()
    while queue:
        u = queue.popleft()
        if u in done:
            continue
        done.add(u)
        counters["setup"] += 1
        for _, kind, v in g[u].steps:
            counters["setup"] += 1
            s = best[u] + (kind == "index")
            if v != root and s <= LIMIT and s < best.get(v, LIMIT + 1):
                best[v] = s
                (queue.append if kind == "index" else queue.appendleft)(v)
    pairs = set()
    for u, s in best.items():
        t = g[u]
        if t.nominal:
            for rank, own in enumerate(t.declares):
                if own + s <= LIMIT:
                    pairs.add((u, rank))
    return pairs


def distances(g, nodes, counters):
    """dist[(v, c)]: the shortest completion from v with c bound variables
    left to an eligible declaration, ignoring the prefix's nominals."""
    preds = collections.defaultdict(list)
    for u in nodes:
        counters["construction"] += 1
        for _, kind, v in g[u].steps:
            counters["construction"] += 1
            preds[v].append((u, kind == "index"))
    dist = {}
    queue = collections.deque()
    for v in nodes:
        t = g[v]
        for c in range(LIMIT + 1):
            if t.nominal and any(own <= c for own in t.declares):
                dist[(v, c)] = 0
                queue.append((v, c))
    while queue:
        v, c = queue.popleft()
        counters["setup"] += 1
        for u, index in preds.get(v, ()):
            counters["setup"] += 1
            cu = c + index
            if cu <= LIMIT and (u, cu) not in dist:
                dist[(u, cu)] = dist[(v, c)] + 1
                queue.append((u, cu))
    # More bound variables left never lengthen a completion.
    for v in nodes:
        for c in range(1, LIMIT + 1):
            if (v, c - 1) in dist and dist.get((v, c), math.inf) > dist[(v, c - 1)]:
                dist[(v, c)] = dist[(v, c - 1)]
    return dist


def completion(g, v, c, blocked, counters):
    """The shortest completion from v with c bound variables left, avoiding
    the nominals `blocked` holds: breadth first, charged as distances."""
    start = (v, c)
    seen = {start}
    level = [start]
    length = 0
    while level:
        nxt = []
        for u, left in level:
            counters["distances"] += 1
            t = g[u]
            if t.nominal and any(own <= left for own in t.declares):
                return length
            for _, kind, w in t.steps:
                counters["distances"] += 1
                l2 = left - (kind == "index")
                if l2 < 0 or (g[w].nominal and w in blocked):
                    continue
                if (w, l2) not in seen:
                    seen.add((w, l2))
                    nxt.append((w, l2))
        level = nxt
        length += 1
    return math.inf


class Counted:
    """A heap key that counts its comparisons."""
    __slots__ = ("key", "counters")

    def __init__(self, key, counters):
        self.key = key
        self.counters = counters

    def __lt__(self, other):
        self.counters["comparisons"] += 1
        return self.key < other.key


def over(candidate, K, Dr):
    """The stop rule of a candidate, as a test on the running counts."""
    if candidate == "A":
        return lambda total, pair: total > K
    if candidate == "B":
        return lambda total, pair: pair > K
    return lambda total, pair: total > K * Dr


def bounded_queue(g, root, candidate, K, counters, acyclic=None):
    """Ordered enumeration by attainable length, then the steps: refuses at
    the first excess, giving the canonical witness, or admits with the
    complete list in walk order."""
    nodes = g.reachable(root)
    dist = distances(g, nodes, counters)
    counters["probes"] += 1
    if dist.get((root, LIMIT), math.inf) == math.inf:
        return "admit", [], 0
    pairs = reach_pairs(g, root, counters)
    Dr = len(pairs)
    if acyclic is None:
        acyclic, order = g.acyclic(root)
        counters["setup"] += len(order)
    stop = over(candidate, K, Dr)
    heap = []
    sequence = 0

    def key(path, v, left, blocked):
        if acyclic:
            d = dist.get((v, left), math.inf)
        else:
            d = completion(g, v, left, blocked, counters)
        return len(path) + d

    start_nominals = frozenset([root]) if g[root].nominal else frozenset()
    k0 = key((), root, LIMIT, start_nominals)
    if k0 == math.inf:
        return "admit", [], Dr
    heapq.heappush(heap, Counted((k0, (), sequence), counters))
    payload = {(): (root, start_nominals, 0)}
    items, total, per = [], 0, collections.Counter()
    peak = 1
    while heap:
        entry = heapq.heappop(heap)
        counters["pops"] += 1
        _, path, _ = entry.key
        u, nominals, subs = payload.pop(path)
        t = g[u]
        if t.nominal:
            for rank, own in enumerate(t.declares):
                if own + subs <= LIMIT:
                    items.append((path, u, rank))
                    counters["outputs"] += 1
                    if path:
                        total += 1
                        per[(u, rank)] += 1
                        if stop(total, per[(u, rank)]):
                            counters["witness"] += sum(len(p) for p, _, _ in items)
                            counters["queue"] = max(counters["queue"], peak)
                            return "refuse", items, Dr
        for k, kind, v in t.steps:
            counters["probes"] += 1
            s2 = subs + (kind == "index")
            if s2 > LIMIT or (g[v].nominal and v in nominals):
                continue
            blocked = nominals | {v} if g[v].nominal else nominals
            kk = key(path, v, LIMIT - s2, blocked)
            if kk == math.inf:
                continue
            child = path + (k,)
            counters["retained"] += len(child)
            sequence += 1
            payload[child] = (v, blocked, s2)
            heapq.heappush(heap, Counted((kk + 1, child, sequence), counters))
            peak = max(peak, len(heap))
    counters["queue"] = max(counters["queue"], peak)
    return "admit", items, Dr


def bounded_stack(g, root, candidate, K, counters):
    """A depth-first walk pruned by need that stops at the first excess; it
    can give another witness than the ordered one, and sorts a complete
    admitted list into walk order before any consumer reads it. A prefix is
    one parent link; a path is read back only for an item."""
    nodes = g.reachable(root)
    req = needs(g, nodes, counters)
    counters["probes"] += 1
    if req.get(root, LIMIT + 1) > LIMIT:
        return "admit", [], 0
    acyclic, order = g.acyclic(root)
    counters["setup"] += len(order)
    pairs = reach_pairs(g, root, counters)
    Dr = len(pairs)
    stop = over(candidate, K, Dr)
    items, total, per = [], 0, collections.Counter()
    start_nominals = frozenset([root]) if g[root].nominal else frozenset()
    links = [(-1, None)]

    def path_of(link):
        path = []
        while link > 0:
            counters["reconstruct"] += 1
            link, place = links[link]
            path.append(place)
        return tuple(reversed(path))

    stack = [(0, 0, root, start_nominals, 0)]
    peak = 1
    while stack:
        link, depth, u, nominals, subs = stack.pop()
        counters["pops"] += 1
        t = g[u]
        if t.nominal:
            for rank, own in enumerate(t.declares):
                if own + subs <= LIMIT:
                    items.append((path_of(link), u, rank))
                    counters["outputs"] += 1
                    if depth:
                        total += 1
                        per[(u, rank)] += 1
                        if stop(total, per[(u, rank)]):
                            counters["queue"] = max(counters["queue"], peak)
                            return "refuse", items, Dr
        for k, kind, v in reversed(t.steps):
            counters["probes"] += 1
            s2 = subs + (kind == "index")
            if s2 > LIMIT or (g[v].nominal and v in nominals) or req.get(v, LIMIT + 1) > LIMIT - s2:
                continue
            blocked = nominals | {v} if g[v].nominal else nominals
            if not acyclic and completion(g, v, LIMIT - s2, blocked, counters) == math.inf:
                continue
            counters["retained"] += 1
            links.append((link, k))
            stack.append((len(links) - 1, depth + 1, v, blocked, s2))
            peak = max(peak, len(stack))
    counters["queue"] = max(counters["queue"], peak)

    def compare(a, b):
        counters["comparisons"] += 1
        ka = (len(a[0]), a[0], a[2])
        kb = (len(b[0]), b[0], b[2])
        return (ka > kb) - (ka < kb)

    items.sort(key=functools.cmp_to_key(compare))
    return "admit", items, Dr


def saturated(g, root, candidate, K, counters):
    """On an acyclic graph, counts at each (node, subscripts) saturated at
    the limit plus one, adding a target once per edge, decide excess
    without forming a path; B counts one terminal pair at a time."""
    acyclic, order = g.acyclic(root)
    counters["setup"] += len(order)
    if not acyclic:
        return None
    pairs = sorted(reach_pairs(g, root, counters))
    Dr = len(pairs)

    def total_for(limit, wanted):
        memo = {}
        for u in order:  # children before parents
            for subs in range(LIMIT + 1):
                t = g[u]
                n = 0
                if t.nominal:
                    n += sum(1 for rank, own in enumerate(t.declares)
                             if own + subs <= LIMIT and wanted(u, rank))
                for _, kind, v in t.steps:
                    counters["probes"] += 1
                    s2 = subs + (kind == "index")
                    if s2 <= LIMIT:
                        n += memo.get((v, s2), 0)
                memo[(u, subs)] = min(limit, n)
                counters["states"] += 1
        n = 0
        for _, kind, v in g[root].steps:
            s2 = int(kind == "index")
            if s2 <= LIMIT:
                n += memo.get((v, s2), 0)
        return min(limit, n)

    if candidate == "A":
        return ("refuse" if total_for(K + 1, lambda u, r: True) > K else "admit"), Dr
    if candidate == "C":
        return ("refuse" if total_for(K * Dr + 1, lambda u, r: True) > K * Dr else "admit"), Dr
    for pair in pairs:
        if total_for(K + 1, lambda u, r, pair=pair: (u, r) == pair) > K:
            return "refuse", Dr
    return "admit", Dr


def thresholds(items, Dr):
    m = multiplicities(items)
    M = sum(m.values())
    if M == 0:
        return {"M": 0, "Dr": Dr, "max_m": 0, "A": None, "B": None, "C": None}
    return {"M": M, "Dr": Dr, "max_m": max(m.values()), "A": M, "B": max(m.values()), "C": -(-M // Dr)}


def valid_witness(g, root, candidate, K, Dr, witness, full):
    """A refusal's witness: actual items of the root, in excess."""
    actual = collections.Counter(full)
    have = collections.Counter(witness)
    if any(have[item] > actual[item] for item in have):
        return False
    m = multiplicities(witness)
    total = sum(m.values())
    if candidate == "A":
        return total > K
    if candidate == "B":
        return any(v > K for v in m.values())
    return total > K * Dr


# --------------------------------------------------------- synthetic matrix

def fork(n, declared=True, boxed=True, own=0):
    types, add, link = builder()
    scalar = add("u64", nominal=False)
    leaf = add("Leaf", steps=[(0, "field", scalar)], declares=[own] if declared else [])
    below = leaf
    for level in range(1, n + 1):
        if boxed:
            cell = add(f"Box<F{level - 1}>")
            link(cell, [("inner", below)])
            below_cell = cell
        else:
            below_cell = below
        top = add(f"F{level}")
        link(top, [("field", below_cell), ("field", below_cell)])
        below = top
    return Graph(types), below


def chain(n):
    types, add, link = builder()
    scalar = add("u64", nominal=False)
    below = add("Leaf", steps=[(0, "field", scalar)], declares=[0])
    for level in range(1, n + 1):
        top = add(f"S{level}")
        link(top, [("field", below)])
        below = top
    return Graph(types), below


def one_branch(n):
    """Each level holds the productive part once and a fork without
    declarations once."""
    dead_graph_types, add, link = builder()
    types = dead_graph_types
    scalar = add("u64", nominal=False)
    plain = add("Plain", steps=[(0, "field", scalar)])
    leaf = add("Leaf", steps=[(0, "field", scalar)], declares=[0])
    dead, good = plain, leaf
    for level in range(1, n + 1):
        dead_cell = add(f"Box<D{level - 1}>")
        link(dead_cell, [("inner", dead)])
        d = add(f"D{level}")
        link(d, [("field", dead_cell), ("field", dead_cell)])
        good_cell = add(f"Box<G{level - 1}>")
        link(good_cell, [("inner", good)])
        g = add(f"G{level}")
        link(g, [("field", good_cell), ("field", dead_cell)])
        dead, good = d, g
    return Graph(types), good


def fields_of(multiplicities_by_type, extra_unreachable=False):
    """A root whose fields reach declaring types the given number of times:
    (1,1,1), (3), (3,1) and the like."""
    types, add, link = builder()
    scalar = add("u64", nominal=False)
    leaves = [add(f"L{i}", steps=[(0, "field", scalar)], declares=[0]) for i in range(len(multiplicities_by_type))]
    if extra_unreachable:
        add("Unreached", steps=[(0, "field", scalar)], declares=[0])
    root = add("Root")
    steps = []
    for leaf, times in zip(leaves, multiplicities_by_type):
        steps.extend(("field", leaf) for _ in range(times))
    link(root, steps)
    return Graph(types), root


def arguments(equal):
    """Pair<A, A> or Pair<A, B>: one instance reached twice, or two."""
    types, add, link = builder()
    scalar = add("u64", nominal=False)
    a = add("A", steps=[(0, "field", scalar)], declares=[0])
    b = a if equal else add("B", steps=[(0, "field", scalar)], declares=[0])
    root = add("Pair")
    link(root, [("field", a), ("field", b)])
    return Graph(types), root


def cycle_blocked():
    """U reaches A's declaration only through a step back to A: a prefix
    through A cannot take it, one through another field can."""
    types, add, link = builder()
    scalar = add("u64", nominal=False)
    a = add("A", declares=[0])
    cell = add("Box<A>")
    u = add("U")
    root = add("R")
    link(a, [("field", scalar), ("field", u)])
    link(cell, [("inner", a)])
    link(u, [("field", cell)])
    link(root, [("field", a), ("field", u)])
    return Graph(types), root


def linked_list():
    """Node { v: u64; next: Option<Box<Node>> }: a cycle the walk blocks."""
    types, add, link = builder()
    scalar = add("u64", nominal=False)
    node = add("Node", declares=[0])
    option = add("Option<Box<Node>>")
    cell = add("Box<Node>")
    link(node, [("field", scalar), ("field", option)])
    link(option, [("payload", cell)])
    link(cell, [("inner", node)])
    return Graph(types), node


def arrays(depth, own):
    """depth subscripts above a leaf whose invariant has `own` bound
    variables of its own."""
    types, add, link = builder()
    scalar = add("u64", nominal=False)
    below = add("Leaf", steps=[(0, "field", scalar)], declares=[own])
    for level in range(depth):
        below = add(f"Array^{level + 1}", nominal=False, steps=[(0, "index", below)])
    root = add("Holder")
    link(root, [("field", below)])
    return Graph(types), root


def mixed_binders():
    """The inner declaration needs two binders, but the path through
    its array needs just one. The outer subscript leaves room for it."""
    types, add, link = builder()
    leaf = add("Leaf", declares=[0])
    inner = add("Array<Leaf>", nominal=False)
    middle = add("Middle", declares=[2])
    outer = add("Array<Middle>", nominal=False)
    link(inner, [("index", leaf)])
    link(middle, [("field", inner)])
    link(outer, [("index", middle)])
    return Graph(types), outer


def blocked_fork(depth):
    """Both fields reach Node, whose fork can only return to that Node.
    The second field gives the excess at K=1, after the blocked fork."""
    types, add, link = builder()
    node = add("Node", declares=[0])
    below = add("Box<Node>")
    link(below, [("inner", node)])
    for i in range(depth):
        parent = add(f"Fork{i}")
        link(parent, [("field", below), ("field", below)])
        below = parent
    link(node, [("field", below)])
    root = add("Pair")
    link(root, [("field", node), ("field", node)])
    return Graph(types), root


def array_of_nodes():
    """Array<Node, 2> whose element's field is the same array type: INV-2
    takes one more prefix than the model, and no more items."""
    types, add, link = builder()
    scalar = add("u64", nominal=False)
    row = add("Array<Node,2>", nominal=False)
    node = add("Node", declares=[0])
    link(row, [("index", node)])
    link(node, [("field", scalar), ("field", row)])
    return Graph(types), row


def payloads():
    """An enum whose variants hold declaring parts, the second two."""
    types, add, link = builder()
    scalar = add("u64", nominal=False)
    leaf = add("Leaf", steps=[(0, "field", scalar)], declares=[0])
    twice = add("Twice", steps=[(0, "field", scalar), (1, "field", scalar)], declares=[0, 0])
    either = add("Either")
    link(either, [("payload", leaf), ("payload", twice), ("payload", leaf)])
    return Graph(types), either


def inactive():
    """A declaring instance the root does not reach, and one that is only
    reached below three subscripts."""
    types, add, link = builder()
    scalar = add("u64", nominal=False)
    add("Unreached", steps=[(0, "field", scalar)], declares=[0])
    leaf = add("Leaf", steps=[(0, "field", scalar)], declares=[0])
    a1 = add("A1", nominal=False, steps=[(0, "index", leaf)])
    a2 = add("A2", nominal=False, steps=[(0, "index", a1)])
    a3 = add("A3", nominal=False, steps=[(0, "index", a2)])
    root = add("Root")
    link(root, [("field", a3), ("field", scalar)])
    return Graph(types), root


def renumbered(g, root):
    """The same graph with its ids in reverse discovery order."""
    ids = sorted(g.types)
    mapping = {old: len(ids) - 1 - i for i, old in enumerate(ids)}
    types = [Type(mapping[t.id], t.key, t.nominal, [(k, kind, mapping[v]) for k, kind, v in t.steps], list(t.declares))
             for t in g.types.values()]
    return Graph(types), mapping[root], mapping


def matrix():
    """The synthetic inputs, each named, with its closed forms where the
    investigation states them."""
    rows = []
    for n in range(0, 5):
        for declared in (False, True):
            g, root = fork(n, declared)
            expect = {"V": 2 * n + 2, "E": 3 * n + 1, "prefixes": 5 * 2 ** n - 3,
                      "M": (2 ** n if declared and n > 0 else 0)}
            rows.append((f"fork-{'leaf' if declared else 'plain'}-{n}", g, root, expect))
        g, root = fork(n, True, boxed=False)
        rows.append((f"structs-{n}", g, root, {"V": n + 2, "E": 2 * n + 1, "prefixes": 3 * 2 ** n - 1,
                                                 "M": 2 ** n if n > 0 else 0}))
        g, root = chain(n)
        rows.append((f"chain-{n}", g, root, {"M": 1 if n > 0 else 0}))
        g, root = one_branch(n)
        rows.append((f"one-branch-{n}", g, root, {"M": 1 if n > 0 else 0}))
    for spec, extra in [((1, 1, 1), False), ((3,), False), ((3, 1), False), ((3,), True), ((2, 2), False), ((1,), False)]:
        g, root = fields_of(spec, extra)
        name = "fields-" + "-".join(map(str, spec)) + ("-unreached" if extra else "")
        rows.append((name, g, root, {"M": sum(spec)}))
    for equal in (True, False):
        g, root = arguments(equal)
        rows.append((f"arguments-{'equal' if equal else 'distinct'}", g, root, {"M": 2, "Dr": 1 if equal else 2}))
    g, root = cycle_blocked()
    rows.append(("cycle-blocked", g, root, {}))
    g, root = blocked_fork(4)
    rows.append(("blocked-fork", g, root, {"M": 2, "Dr": 1}))
    g, root = mixed_binders()
    rows.append(("mixed-binders", g, root, {"M": 1, "Dr": 1}))
    g, root = linked_list()
    rows.append(("linked-list", g, root, {}))
    for depth in range(4):
        for own in range(3):
            g, root = arrays(depth, own)
            rows.append((f"subscripts-{depth}-own-{own}", g, root, {"M": 1 if depth + own <= LIMIT else 0}))
    g, root = array_of_nodes()
    rows.append(("array-of-nodes", g, root, {}))
    g, root = payloads()
    rows.append(("payloads", g, root, {"M": 4}))
    g, root = inactive()
    rows.append(("inactive", g, root, {"M": 0}))
    return rows


# ------------------------------------------------------------- arm checks

ARMS = ("walk", "prune", "shared", "queue", "stack")


def check_prefix_bound(g, root, items, counters, label):
    longest = max((len(path) for path, _, _ in items), default=0)
    check(longest <= g.size(root)[0], f"{label}: path longer than V")
    bound = 1 + len(items) * longest
    check(counters["pops"] <= bound,
          f"{label}: expanded {counters['pops']} prefixes, bound 1+qL = {bound}")


def run_arms(g, root, reference, label):
    """Every non-grouping arm's ordered output against `reference`; gives
    the counters of each arm."""
    counters = {}
    c = collections.Counter()
    out = walk(g, root, counters=c)
    counters["walk"] = c
    check(out == reference, f"{label}: walk differs from the reference")
    c = collections.Counter()
    out = walk_pruned(g, root, c)
    counters["prune"] = c
    check(out == reference, f"{label}: pruned walk differs")
    c = collections.Counter()
    out, total = walk_shared(g, root, c)
    counters["shared"] = c
    check(out == reference, f"{label}: shared suffix list differs")
    check(total == len(nonempty(reference)), f"{label}: shared count {total} != {len(nonempty(reference))}")
    big = max(1, len(reference) + 1)
    c = collections.Counter()
    verdict, out, _ = bounded_queue(g, root, "A", big, c)
    counters["queue"] = c
    check(verdict == "admit" and out == reference, f"{label}: ordered enumeration differs")
    c = collections.Counter()
    verdict, out, _ = bounded_stack(g, root, "A", big, c)
    counters["stack"] = c
    check(verdict == "admit" and out == reference, f"{label}: sorted stack walk differs")
    return counters


def judge_candidates(g, root, items, label):
    """Thresholds from the complete list, and each bounded arm on both
    sides of each candidate's threshold."""
    Dr_walk = len(multiplicities(items))
    pairs = reach_pairs(g, root, collections.Counter())
    check(len(pairs) == Dr_walk, f"{label}: Dᵣ by reachability {len(pairs)} != {Dr_walk} from the list")
    t = thresholds(items, len(pairs))
    rows = []
    for candidate in "ABC":
        K0 = t[candidate]
        Ks = [1, 2] if K0 is None else sorted({k for k in (K0 - 1, K0, K0 + 1) if k >= 1})
        for K in Ks:
            expected = "refuse" if (K0 is not None and K < K0) else "admit"
            for arm in ("queue", "stack", "saturated"):
                c = collections.Counter()
                if arm == "queue":
                    verdict, out, Dr = bounded_queue(g, root, candidate, K, c)
                elif arm == "stack":
                    verdict, out, Dr = bounded_stack(g, root, candidate, K, c)
                else:
                    got = saturated(g, root, candidate, K, c)
                    if got is None:
                        continue
                    verdict, Dr = got
                    out = None
                check(verdict == expected, f"{label}: {arm} {candidate} K={K} gives {verdict}, threshold {K0}")
                if out is not None:
                    check_prefix_bound(g, root, out, c, f"{label}: {arm} {candidate} K={K}")
                    if verdict == "admit":
                        check(out == items, f"{label}: {arm} {candidate} K={K} changed the admitted list")
                if verdict == "refuse" and out is not None:
                    check(valid_witness(g, root, candidate, K, Dr, out, items),
                          f"{label}: {arm} {candidate} K={K} witness is not an excess")
                    if arm == "queue":
                        check(out == items[:len(out)], f"{label}: ordered witness is not the list's first items")
                rows.append((candidate, K, arm, verdict, sum(c.values())))
    return t, rows


def growth(values):
    out = []
    for a, b in zip(values, values[1:]):
        if a == 0 and b == 0:
            out.append(1.0)
        elif a == 0:
            out.append(math.inf)
        else:
            out.append(b / a)
    return out


def synthetic(deep):
    print("## synthetic matrix")
    print("name\tV\tE\tD\tprefixes\tmodel_prefixes\titems\tdirect\tM\tDr\tmax_m\tK_A\tK_B\tK_C\tprune\tshared_states\tqueue_pops")
    for name, g, root, expect in matrix():
        c = collections.Counter()
        items = walk(g, root, counters=c)
        cm = collections.Counter()
        model = walk(g, root, rule="model", counters=cm)
        V, E, D = g.size(root)
        check(model == items, f"{name}: the model's rule gives other items: {model} / {items}")
        for key, value in expect.items():
            got = {"V": V, "E": E, "prefixes": c["prefixes"], "M": len(nonempty(items))}.get(key)
            if key == "Dr":
                got = len(multiplicities(items))
            check(got == value, f"{name}: {key} = {got}, expected {value}")
        counters = run_arms(g, root, items, name)
        t, _ = judge_candidates(g, root, items, name)
        g2, root2, mapping = renumbered(g, root)
        items2 = walk(g2, root2)
        check(items2 == [(p, mapping[u], r) for p, u, r in items], f"{name}: renumbering changes the list")
        t2, _ = judge_candidates(g2, root2, items2, name + " renumbered")
        check(t2 == t, f"{name}: renumbering changes a threshold")
        print(f"{name}\t{V}\t{E}\t{D}\t{c['prefixes']}\t{cm['prefixes']}\t{len(items)}\t{len(items) - len(nonempty(items))}"
              f"\t{t['M']}\t{t['Dr']}\t{t['max_m']}\t{t['A']}\t{t['B']}\t{t['C']}"
              f"\t{counters['prune']['prefixes']}\t{counters['shared']['states']}\t{counters['queue']['pops']}")
    transitions()
    criteria(deep)


def transitions():
    """K = 2 on the multiplicities the investigation names: which candidate
    admits each, and what adding an independent declaration changes."""
    print("## transitions at K = 2")
    print("input\tmultiplicities\tM\tDr\tA\tB\tC")
    seen = {}
    for spec, extra in [((1, 1, 1), False), ((3,), False), ((3, 1), False), ((3,), True), ((2,), False), ((1, 1), False), ((2, 2), False)]:
        g, root = fields_of(spec, extra)
        items = walk(g, root)
        Dr = len(reach_pairs(g, root, collections.Counter()))
        verdicts = []
        for candidate in "ABC":
            v, _, _ = bounded_queue(g, root, candidate, 2, collections.Counter())
            verdicts.append(v)
        name = "-".join(map(str, spec)) + ("+unreached" if extra else "")
        seen[name] = verdicts
        print(f"{name}\t{spec}\t{len(nonempty(items))}\t{Dr}\t" + "\t".join(verdicts))
    check(seen["1-1-1"] == ["refuse", "admit", "admit"], "(1,1,1) separates A from B and C")
    check(seen["3-1"] == ["refuse", "refuse", "admit"], "(3,1) separates B from C")
    check(seen["3"] == ["refuse", "refuse", "refuse"], "(3) is refused by all three")
    check(seen["3+unreached"] == seen["3"], "an unreachable pair changes no verdict")


def criteria(deep):
    """The investigation's falsifiers on the fork: pruning arms' counters on
    the empty variant, and bounded refusal work at fixed K."""
    print("## empty variant: pruning arms' counters by depth")
    depths = list(range(0, 13))
    readings = []
    for n in depths:
        g, root = fork(n, declared=False)
        reading = {}
        for arm in ("prune", "shared", "queue", "stack", "saturated"):
            c = collections.Counter()
            if arm == "prune":
                walk_pruned(g, root, c)
            elif arm == "shared":
                walk_shared(g, root, c)
            elif arm == "queue":
                bounded_queue(g, root, "A", 2, c)
            elif arm == "stack":
                bounded_stack(g, root, "A", 2, c)
            else:
                saturated(g, root, "A", 2, c)
            for key, value in c.items():
                reading[(arm, key)] = value
            reading[(arm, "total without construction")] = sum(v for k, v in c.items() if k != "construction")
        c = collections.Counter()
        walk(g, root, counters=c)
        reading[("walk", "prefixes")] = c["prefixes"]
        readings.append(reading)
    keys = sorted(set().union(*readings))
    print("arm\tcounter\t" + "\t".join(map(str, depths)) + "\tmax growth\tjudged")
    for arm, key in keys:
        values = [reading.get((arm, key), 0) for reading in readings]
        rates = growth(values)
        worst = max(rates) if rates else 1.0
        # The walk's own prefixes are the baseline; the graph's construction,
        # shared by every root of a program, is reported apart.
        judged = arm in ("prune", "shared", "queue", "stack") and key != "construction"
        print(f"{arm}\t{key}\t" + "\t".join(map(str, values)) + f"\t{worst:.3f}\t{judged}")
        if judged:
            criterion(worst <= 1.2, f"empty variant: {arm} {key} grows at most {worst:.3f} times in one level")
    check([r[("walk", "prefixes")] for r in readings] == [5 * 2 ** n - 3 for n in depths], "the walk's empty prefixes are 5·2^n−3")
    print(f"## refusal at fixed K on the fork with a leaf declaration, depths 1..{deep}")
    print("candidate\tK\tarm\t" + "\t".join(str(n) for n in range(1, deep + 1)) + "\tmax growth from 4")
    breakdown = {}
    for candidate in "ABC":
        for K in (1, 2, 4):
            for arm in ("queue", "stack", "saturated"):
                works = []
                for n in range(1, deep + 1):
                    g, root = fork(n, declared=True)
                    c = collections.Counter()
                    if arm == "saturated":
                        verdict, Dr = saturated(g, root, candidate, K, c)
                        out = None
                    else:
                        run = bounded_queue if arm == "queue" else bounded_stack
                        verdict, out, Dr = run(g, root, candidate, K, c)
                    if candidate == "A" and K == 2 and n in (4, 5, 8, 16):
                        breakdown[(arm, n)] = dict(c)
                    # One declaring pair, reached 2^n times: every candidate
                    # refuses exactly where 2^n exceeds K.
                    M = 2 ** n
                    limit = K + 1 if candidate == "A" else K * Dr + 1
                    expected = "refuse" if M > K else "admit"
                    check(verdict == expected, f"fork {n}: {arm} {candidate} K={K} gives {verdict}")
                    if verdict == "refuse" and out is not None:
                        # All of this fork's paths have the same length.
                        # Their field choices are the bits of their ordinal,
                        # each followed by the one step down through the box.
                        witness = [(tuple(step for bit in reversed(range(n))
                                          for step in ((i >> bit) & 1, 0)), 1, 0)
                                   for i in range(K + 1)]
                        check(Dr == 1 and out == witness and len(out) <= limit,
                              f"fork {n}: {arm} {candidate} K={K} invalid excess witness {out}")
                        check_prefix_bound(g, root, out, c, f"fork {n}: {arm} {candidate} K={K}")
                    works.append(sum(c.values()))
                rates = growth(works[3:])  # from depth 4 to 5 on
                worst = max(rates) if rates else 1.0
                print(f"{candidate}\t{K}\t{arm}\t" + "\t".join(map(str, works)) + f"\t{worst:.3f}")
                criterion(worst <= 1.2, f"refusal work of {arm} {candidate} K={K} grows at most {worst:.3f} times in one level from depth 4")
    print("arm\tdepth\tcounters of A at K = 2")
    for (arm, n), c in sorted(breakdown.items()):
        print(f"{arm}\t{n}\t{c}")


# ---------------------------------------------------------------- dumps

def load(path):
    types, calls, written, forms, inputs = [], [], [], {}, []
    with open(path) as handle:
        for line in handle:
            row = json.loads(line)
            kind = row.pop("kind")
            if kind == "type":
                steps = [(s["k"], s["kind"], s["to"]) for s in row["steps"]]
                types.append(Type(row["id"], row["key"], row["nominal"], steps, [d["own"] for d in row["declares"]]))
                types[-1].formed = [d["formed"] for d in row["declares"]]
            elif kind == "call":
                calls.append(row)
            elif kind == "written":
                written.append(row)
            elif kind == "form":
                forms[row["form"]] = row
            elif kind == "input":
                inputs.append(row)
            else:
                fail(f"{path}: unknown row kind {kind}")
    check(len(inputs) == 1, f"{path}: expected one input record")
    if inputs:
        meta = inputs[0]
        check(meta["forms"] == len(forms), f"{path}: missing forms")
        per_form = collections.Counter(c["form"] for c in calls)
        for index, form in forms.items():
            check(form.get("calls", 0) == per_form[index], f"{path}: missing calls of form {index}")
        check(all(c["form"] in forms for c in calls + written), f"{path}: unknown form")
    return Graph(types), calls, written, forms, inputs[0] if inputs else None


FUNCTION = re.compile(r"^\s*(?:pub(?:\([^)]*\))?\s+)?fn\s+(\w+)")


def enclosing(source, file, line, cache={}):
    """The function of the compiler's source that holds `line`."""
    if file not in cache:
        for base in (source, os.path.join(source, "compiler")):
            candidate = os.path.join(base, file)
            if os.path.exists(candidate):
                with open(candidate) as handle:
                    cache[file] = handle.read().splitlines()
                break
        else:
            cache[file] = None
    lines = cache[file]
    if lines is None:
        return "?"
    for number in range(line - 1, -1, -1):
        match = FUNCTION.match(lines[number])
        if match:
            return match.group(1)
    return "?"


CLASS = {"entry": "entry", "launch": "launch", "requirement_goal": "launch", "deliver": "deliver",
         "exit": "exit", "exit_goal": "exit", "construction": "construction", "construction_goal": "construction",
         "hold": "hold", "held_entry_facts": "hold"}
BY_RECORD = {"requirement_goal", "exit_goal", "construction_goal", "held_entry_facts"}


def listed(text):
    """The number of entries a Rust `Debug` list prints."""
    if text.strip() in ("", "[]"):
        return 0
    depth, count = 0, 1
    for ch in text.strip()[1:-1]:
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth -= 1
        elif ch == "," and depth == 0:
            count += 1
    return count


def item_of(row):
    return (tuple(row["path"]) if row["path"] is not None else None, row["declaring"], row["rank"])


def reconcile(calls, written, source, label):
    """Every written position has the walk's carried set at its point, and
    every carried set the walk computed is one of the written roots."""
    problems = []
    by_form = collections.defaultdict(lambda: ([], []))
    for call in calls:
        name = enclosing(source, call["file"], call["line"])
        call["function_name"] = name
        call["class"] = CLASS.get(name, "?")
        by_form[call["form"]][0].append(call)
    for row in written:
        by_form[row["form"]][1].append(row)
    unresolved = 0
    for form, (observed, expected) in sorted(by_form.items()):
        drafted = collections.Counter((c["class"], tuple(c["point"] or ()), c["root"])
                                      for c in observed if c["function_name"] not in BY_RECORD)
        wild = collections.Counter()
        for row in expected:
            key = (row["class"], tuple(row["point"] or ()), row["root"])
            if row["root"] is None:
                unresolved += 1
                wild[key[:2]] += 1
                continue
            if drafted[key] > 0:
                drafted[key] -= 1
            else:
                problems.append(f"form {form}: written {key} has no carried set")
        for (cls, point, root), count in list(drafted.items()):
            while count > 0 and wild[(cls, point)] > 0:
                wild[(cls, point)] -= 1
                count -= 1
            if count > 0:
                problems.append(f"form {form}: carried set {(cls, point, root)} x{count} is no written root")
        for key, count in wild.items():
            if count:
                problems.append(f"form {form}: written {key} of unknown type x{count} has no carried set")
        roots = {(row["class"], row["root"]) for row in expected}
        classes = {row["class"] for row in expected if row["root"] is None}
        for c in observed:
            if c["class"] == "?":
                problems.append(f"form {form}: carried set from {c['function_name']} line {c['line']}")
            elif c["function_name"] in BY_RECORD and (c["class"], c["root"]) not in roots and c["class"] not in classes:
                problems.append(f"form {form}: a record's carried set {(c['class'], c['root'])} is no written root")
    return problems, unresolved


def reproduce(g, calls, label):
    problems = []
    for call in calls:
        c = collections.Counter()
        got = walk(g, call["root"], counters=c)
        want = [item_of(row) for row in call["items"]]
        if got != want:
            problems.append(f"call {call['form']}.{call['ordinal']} root {call['root']}: tool {got[:4]} / walk {want[:4]}")
        elif c["prefixes"] != call["prefixes"]:
            problems.append(f"call {call['form']}.{call['ordinal']} root {call['root']}: prefixes {c['prefixes']} / {call['prefixes']}")
    return problems


def mutations(g, calls, written, source, label):
    """Each of the four changes must make the reproduction or the
    reconciliation fail."""
    results = {}
    target = next((c for c in calls if any(row["path"] for row in c["items"])), None)
    if target is None:
        for name in ("dropped step", "merged instances", "reordered declaration", "lost site"):
            results[name] = "n/a"
        results["lost site"] = lost_site(calls, written, source, label)
        return results
    # A dropped step: the first step of the first nonempty path.
    path = next(row["path"] for row in target["items"] if row["path"])
    u = target["root"]
    mutated = Graph([Type(x.id, x.key, x.nominal, [s for s in x.steps if not (x.id == u and s[0] == path[0])], x.declares)
                     for x in g.types.values()])
    results["dropped step"] = "detected" if reproduce(mutated, [target], label) else "missed"
    # Merged instances: the declaring instance merged into another nominal
    # instance of the graph, which takes its steps and declarations.
    declaring = next(row["declaring"] for row in target["items"] if row["path"])
    other = next((x.id for x in g.types.values() if x.nominal and x.id not in (declaring, u)), None)
    if other is None:
        results["merged instances"] = "n/a"
    else:
        def remap(v):
            return other if v == declaring else v
        merged = []
        for x in g.types.values():
            if x.id == declaring:
                continue
            steps = [(k, kind, remap(v)) for k, kind, v in x.steps]
            declares = x.declares + (g[declaring].declares if x.id == other else [])
            if x.id == other:
                steps = steps + [(len(steps) + k, kind, remap(v)) for k, kind, v in g[declaring].steps]
            merged.append(Type(x.id, x.key, x.nominal, steps, declares))
        results["merged instances"] = "detected" if reproduce(Graph(merged), [target], label) else "missed"
    # A reordered declaration: two invariants of one type swapped, where a
    # carried set lists a type with two.
    # Preserve the written ordinals. Reversing the binder counts alone
    # can leave every rank eligible in the same position.
    results["reordered declaration"] = "n/a"
    for call in calls:
        items = call["items"]
        pos = next((i for i, (a, b) in enumerate(zip(items, items[1:]))
                    if a["path"] == b["path"] and a["rank"] != b["rank"]), None)
        if pos is not None:
            swapped = list(items)
            swapped[pos], swapped[pos + 1] = swapped[pos + 1], swapped[pos]
            wrong = dict(call, items=swapped)
            results["reordered declaration"] = "detected" if reproduce(g, [wrong], label) else "missed"
            break
    results["lost site"] = lost_site(calls, written, source, label)
    return results


def lost_site(calls, written, source, label):
    """One carried set the walk computed at a parameter's entry, which a
    written root always names, left out."""
    drop = next((c for c in calls if c.get("class") == "entry"), None)
    if drop is None:
        drop = next((c for c in calls if c.get("function_name") not in BY_RECORD), None)
    if drop is None:
        return "n/a"
    p, _ = reconcile([c for c in calls if c is not drop], written, source, label)
    return "detected" if p else "missed"


def dumps(paths, source):
    print("## extracted inputs")
    check(bool(paths), "no dumps to compare")
    header = ("input\trefusal\tforms\tcalls\troots\tV\tE\tD\tuses\tproductive\tdirect\tzero_calls\tanswers\tproved\tnot_proved"
              "\tunformed\tskipped\tconflicts\tcache_saving\twalk_prefixes")
    rows = []
    for path in paths:
        g, calls, written, forms, meta = load(path)
        label = meta["name"] if meta else os.path.basename(path)
        if meta:
            print(f"{label} extraction: refusal={str(meta['refusal'])[:400]} failures={meta['failures']}")
            check(bool(forms) or meta["refusal"] is not None, f"{label}: no recorded forms")
            check(not meta["failures"], f"{label}: some forms were not judged")
        problems = reproduce(g, calls, label)
        for p in problems[:20]:
            fail(f"{label}: {p}")
        check(not problems, f"{label}: {len(problems)} carried sets differ from the tool's walk")
        rec, unresolved = reconcile(calls, written, source, label)
        for p in rec[:20]:
            fail(f"{label}: {p}")
        check(not rec, f"{label}: {len(rec)} reconciliation mismatches")
        roots = sorted({c["root"] for c in calls})
        nodes, edges, pairs = set(), 0, 0
        for r in roots:
            nodes |= g.reachable(r)
        edges = sum(len(g[u].steps) for u in nodes)
        pairs = sum(len(g[u].declares) for u in nodes if g[u].nominal)
        productive = sum(len([i for i in c["items"] if i["path"]]) for c in calls)
        direct = sum(len([i for i in c["items"] if not i["path"]]) for c in calls)
        zero = sum(1 for c in calls if not c["items"])
        answers = [a for f in forms.values() for a in f.get("answers", [])]
        proved = sum(1 for a in answers if a["outcome"] == "proved")
        unformed = sum(listed(f.get("unformed", "[]")) for f in forms.values())
        skipped = sum(f.get("skipped", 0) for f in forms.values())
        per_type = collections.Counter(c["root"] for c in calls)
        prefixes_of = {c["root"]: c["prefixes"] for c in calls}
        saving = sum((n - 1) * prefixes_of[r] for r, n in per_type.items())
        total_prefixes = sum(c["prefixes"] for c in calls)
        conflicts = meta["conflicts"] if meta else ""
        check(not conflicts, f"{label}: types described differently: {conflicts[:200]}")
        print(f"{label} arms on {len(roots)} roots")
        references = {c["root"]: [item_of(i) for i in c["items"]] for c in calls}
        for r in roots:
            items = references[r]
            run_arms(g, r, items, f"{label} root {r}")
            if g.size(r)[0] <= 64:
                judge_candidates(g, r, items, f"{label} root {r}")
        m = mutations(g, calls, written, source, label)
        print(f"{label} mutations: " + ", ".join(f"{k} {v}" for k, v in m.items()))
        for k, v in m.items():
            check(v != "missed", f"{label}: mutation '{k}' was not detected")
        rows.append(f"{label}\t{(meta or {}).get('refusal') is not None}\t{len(forms)}\t{len(calls)}\t{len(roots)}\t{len(nodes)}"
                    f"\t{edges}\t{pairs}\t{len(calls)}\t{productive}\t{direct}\t{zero}\t{len(answers)}\t{proved}"
                    f"\t{len(answers) - proved}\t{unformed}\t{skipped}\t{bool(conflicts)}\t{saving}\t{total_prefixes}")
        print(f"{label} unresolved written roots: {unresolved}")
        firsts = [(f["function"], a) for f in forms.values() for a in f.get("answers", []) if a["outcome"] != "proved"]
        for function, a in firsts[:8]:
            print(f"{label} not proved: {function} {a['site']} order {a['order']} {a['outcome']} {a['payload']}")
        roles = collections.Counter(c["function_name"] for c in calls)
        print(f"{label} carried sets by boundary function: {dict(sorted(roles.items()))}")
        for r in roots:
            items = walk(g, r)
            Dr = len(reach_pairs(g, r, collections.Counter()))
            t = thresholds(items, Dr)
            if t["M"]:
                V, E, D = g.size(r)
                print(f"{label} root {r} {g[r].key}: V={V} E={E} D={D} M={t['M']} Dr={Dr} max_m={t['max_m']} "
                      f"K_A={t['A']} K_B={t['B']} K_C={t['C']} sites={per_type[r]}")
    print(header)
    for row in rows:
        print(row)


# ---------------------------------------------------------------- Lean

def lean_graph(name, g, root):
    ids = sorted(g.types)
    lines = [f"def {name} : CarryInputs σ where",
             "  steps := fun (t : Nat) => match t with"]
    for i in ids:
        t = g[i]
        if t.steps:
            parts = []
            for k, kind, v in t.steps:
                if kind == "index":
                    parts.append(f"PartStep.index {v}")
                elif kind == "payload":
                    parts.append(f'PartStep.payload "v{k}" "f{k}" {v}')
                elif kind == "inner":
                    parts.append(f'PartStep.field "inner" {v}')
                else:
                    parts.append(f'PartStep.field "f{k}" {v}')
            lines.append(f"    | {i} => ([{', '.join(parts)}] : List (PartStep Nat))")
    lines.append("    | _ => ([] : List (PartStep Nat))")
    lines.append("  declares := fun (t : Nat) => match t with")
    for i in ids:
        t = g[i]
        if t.declares and t.nominal:
            lines.append(f"    | {i} => [{', '.join(f'carryInv {own}' for own in t.declares)}]")
    lines.append("    | _ => []")
    lines.append(f"  instances := ({ids} : List Nat)")
    lines.append("  present := fun _ _ => []")
    lines.append(f'#eval reportCarry "{name}" {name} {root}')
    return "\n".join(lines)


LEAN_HEAD = """import Whitefoot.Carried
open Kernel

-- Generated by research/experiments/carried-invariants/graphs.py: the
-- model's executable `carried` on graphs whose types are numbers.

abbrev σ : RelSetting where
  Ty := Nat
  sameTy := fun a b => a == b
  named := fun _ => none
  int := fun _ _ => 0
  isInteger := fun _ => false
  unsigned := fun _ => false
  isEquality := fun _ => false
  variants := fun _ => none
  field := fun _ _ => none
  payloadField := fun _ _ _ => none
  accessible := fun _ _ => false
  referent := fun _ => none
  element := fun _ => none
  slot := fun _ _ _ => none
  hasMeasure := fun _ _ => false
  measure := fun _ _ _ => none
  History := Unit
  refValid := fun _ _ => false
  rowType := fun _ _ _ => none
  rowTotal := fun _ _ => false
  rowQuery := fun _ => false
  rowValue := fun _ _ _ _ => none
  constant := fun _ => none
  Carried := Unit
  carries := fun _ => []

/-- An invariant with `own` bound variables of its own. -/
def carryInv (own : Nat) : TypeInvariant :=
  if own = 0 then .rel "i" "b" (.bare (.name "b"))
  else .range "b" {
    name := "r"
    binders := (List.range own).map fun j =>
      { var := s!"x{j}", lo := .name "z", hi := .name "z" }
    guards := []
    concl := [] }

-- Use one line per result even when the list exceeds Lean's print width.
def reportCarry (label : String) (g : CarryInputs σ) (root : Nat) : IO Unit := do
  let start : CarryPath Nat := { path := [], tys := [root], last := root }
  let levels := reachLevels σ g (g.instances.length + 1) [start]
  let entries : List (List Nat) := (carried σ g root).map fun c =>
    c.owner :: c.rank :: c.places
  IO.println ("CARRY " ++ label ++ " " ++ toString levels.length ++ " " ++ toString entries)
"""


def lean_cases(dump_paths):
    cases = []
    for name, g, root, _ in matrix():
        cases.append((re.sub(r"[^A-Za-z0-9]", "_", name), g, root))
    for path in dump_paths:
        g, calls, _, _, meta = load(path)
        label = re.sub(r"[^A-Za-z0-9]", "_", (meta or {}).get("name", os.path.basename(path)))
        for r in sorted({c["root"] for c in calls if c["items"]}):
            sub = g.reachable(r)
            if len(sub) <= 40 and walk_size(g, r) <= 400:
                cases.append((f"{label}_root{r}", Graph([g[u] for u in sub]), r))
    return cases


def walk_size(g, root):
    c = collections.Counter()
    walk(g, root, rule="model", counters=c)
    return c["prefixes"]


def lean(out, dump_paths):
    cases = lean_cases(dump_paths)
    with open(out, "w") as handle:
        handle.write(LEAN_HEAD)
        for name, g, root in cases:
            handle.write("\n" + lean_graph("g_" + name, g, root) + "\n")
    print(f"wrote {len(cases)} graphs to {out}")


def lean_compare(dump_paths, log):
    got = {}
    with open(log) as handle:
        for line in handle:
            line = line.strip()
            if line.startswith("CARRY "):
                _, name, count, items = line.split(" ", 3)
                check(name not in got, f"{name}: duplicate result from Lean")
                got[name] = int(count), [(tuple(p), u, r) for u, r, *p in json.loads(items)]
    cases = lean_cases(dump_paths)
    print("## the model's carried against the tool")
    print("graph\titems\tmodel_prefixes\tinv2_prefixes\tagree")
    for name, g, root in cases:
        key = "g_" + name
        if not check(key in got, f"{key}: no value from Lean"):
            continue
        cm, ci = collections.Counter(), collections.Counter()
        model = walk(g, root, rule="model", counters=cm)
        inv2 = walk(g, root, counters=ci)
        count, items = got[key]
        same = items == model == inv2
        print(f"{key}\t{len(inv2)}\t{count}\t{ci['prefixes']}\t{same}")
        check(count == cm["prefixes"], f"{key}: Lean prefixes {count} / model rule {cm['prefixes']}")
        check(items == model, f"{key}: Lean {items} / tool's model rule {model}")
        if model != inv2:
            fail(f"{key}: the model and INV-2 carry other items: {model} / {inv2}")
    check(len(got) == len(cases), f"Lean gave {len(got)} values for {len(cases)} graphs")


# ------------------------------------------------------------ calibration

NUMBER = re.compile(r"(\w+): (\d+)")


def work_counters(text):
    out = collections.Counter()
    for match in NUMBER.finditer(text):
        out[match.group(1)] += int(match.group(2))
    check(set(out) == {"probes_root", "probes_below", "decided_by_probes", "splits", "shortcut", "calls", "literals"},
          f"incomplete Work record {text}")
    return out


def calibration_rows(rows, depths):
    wanted = [(n, flag) for n in depths for flag in (False, True)]
    actual = [(r["depth"], r["declared"]) for r in rows]
    check(bool(wanted) and actual == wanted, f"calibration depths {actual} / expected {wanted}")
    for r in rows:
        n = r["depth"]
        total = 2 ** n if r["declared"] else 0
        prefixes = 5 * 2 ** n - 3
        check(r["refusal"] is None, f"depth {n}: refusal {r['refusal']}")
        for role in ("pass", "need"):
            p = r[role]
            label = f"depth {n} declared={r['declared']} {role}"
            if not check(p is not None and p["calls"], f"{label}: missing form or entry"):
                continue
            check(p["calls"][0][1:] == [prefixes, total], f"{label}: entry {p['calls'][0]}")
            check(p["items"] == total, f"{label}: carried list length {p['items']} / {total}")
            check(p["facts"] == total, f"{label}: entry facts {p['facts']} / {total}")
            # At depth zero the declaration has an active checker record.
            # All positive depths owe only nonempty paths.
            goals = [total if n else 0] * (2 if role == "pass" else 0)
            check(p["goals"] == goals and p["answers"] == sum(goals),
                  f"{label}: goals {p['goals']}, answers {p['answers']} / expected {goals}")
            check(p["refuted"] == 0 and p["unformed"] == "[]",
                  f"{label}: {p['refuted']} not proved, unformed {p['unformed']}")


def calibration(path, depths):
    with open(path) as handle:
        rows = [json.loads(line) for line in handle if line.strip()]
    calibration_rows(rows, depths)
    print("## calibration sweep through the walk")
    for declared in (False, True):
        sub = sorted((r for r in rows if r["declared"] == declared), key=lambda r: r["depth"])
        print(f"### {'leaf invariant' if declared else 'no invariant'}")
        print("depth\trefusal\tpass_prefixes\titems\tfacts\tgoals\tanswers\trefuted\tlift_req\tlift_bytes\twalk_req\twalk_bytes\twork")
        series = collections.defaultdict(list)
        for r in sub:
            p = r.get("pass")
            if p is None:
                fail(f"depth {r['depth']}: pass has no form; refusal {r['refusal']}")
                continue
            entry = [c for c in p["calls"]]
            prefixes = entry[0][1] if entry else 0
            w = work_counters(p["work"])
            values = {"prefixes": prefixes, "items": p["items"], "facts": p["facts"], "goals": sum(p["goals"]),
                      "enumerate_req": p["enumerate"][0], "enumerate_bytes": p["enumerate"][1],
                      "answers": p["answers"], "lift_req": p["lift"][0], "lift_bytes": p["lift"][1],
                      "walk_req": p["walk"][0], "walk_bytes": p["walk"][1]}
            for key, value in w.items():
                values["work." + key] = value
            for key, value in values.items():
                series[key].append((r["depth"], value))
            print(f"{r['depth']}\t{r['refusal'] is not None}\t{prefixes}\t{p['items']}\t{p['facts']}\t{sum(p['goals'])}\t{p['answers']}"
                  f"\t{p['refuted']}\t{p['lift'][0]}\t{p['lift'][1]}\t{p['walk'][0]}\t{p['walk'][1]}\t{dict(w)}")
            if not declared:
                criterion(prefixes == 5 * 2 ** r["depth"] - 3, f"empty depth {r['depth']}: {prefixes} prefixes, 5·2^n−3 = {5 * 2 ** r['depth'] - 3}")
                for key in ("items", "facts", "goals", "answers", "lift_req", "lift_bytes"):
                    criterion(values[key] == 0, f"empty depth {r['depth']}: {key} = {values[key]}")
                criterion(all(v == 0 for v in w.values()), f"empty depth {r['depth']}: derivation work {dict(w)}")
        if declared:
            print("counter\tgrowth per doubling of M from depth 1")
            for key, points in sorted(series.items()):
                values = [v for d, v in points if d >= 1]
                rates = growth(values)
                if not rates:
                    print(f"{key}\tno adjacent positive depths")
                    continue
                worst = max(rates)
                print(f"{key}\t" + "\t".join(f"{x:.3f}" for x in rates) + f"\tmax {worst:.3f}")
                if key != "prefixes":
                    criterion(worst <= 2.2, f"calibration: {key} grows at most {worst:.3f} times when M doubles")


# ---------------------------------------------------------------- self-test

def selftest():
    """Each fixture's expected result, and a mutated copy that must fail."""
    print("## self-test")
    cases = 0
    g, root = mixed_binders()
    check(walk(g, root) == [((0, 0, 0), 0, 0)], "self-test: only the leaf fits two subscripts")
    g, root = blocked_fork(4)
    for arm in (bounded_stack, bounded_queue):
        c = collections.Counter()
        result, items, _ = arm(g, root, "A", 1, c)
        check(result == "refuse" and items == [((0,), 0, 0), ((1,), 0, 0)],
              f"self-test: {arm.__name__} refused without both fields")
        check_prefix_bound(g, root, items, c, arm.__name__)
    # Losing an observation must also fail when its callee's signature
    # is unavailable. The type is unknown but the position still exists.
    missing = [{"class": "launch", "point": [0, 1], "form": 0, "root": None}]
    problems, _ = reconcile([], missing, "", "self-test")
    check(bool(problems), "self-test: lost call with unknown root went undetected")

    def expect_fail(label, run, messages=()):
        nonlocal cases
        before = len(FAILURES)
        QUIET[0] += 1
        try:
            run()
        finally:
            QUIET[0] -= 1
        errors = FAILURES[before:]
        del FAILURES[before:]
        check(bool(errors), f"self-test: the mutated {label} was not caught")
        for msg in messages:
            check(any(msg in error for error in errors), f"{label}: missing failure {msg}")
        cases += 1

    expect_fail("missing sweep", lambda: calibration_rows([], [0]), ("calibration depths",))
    expect_fail("truncated work", lambda: work_counters("Work { shortcut: 0 }"), ("incomplete Work",))
    # The first sweep contains isolated allocations but no observed lift
    # count. Silently treating those rows as new measurements is a fault.
    with open(os.path.join(os.path.dirname(__file__), "first-sweep.jsonl")) as saved:
        old = [json.loads(line) for line in saved]
    expect_fail("missing lifts", lambda: calibration_rows(old, list(range(5))), ("missing lifts",))
    for n, old_count, scan in [(4, 160, 23), (5, 192, 28)]:
        g, root = fork(n)
        c = collections.Counter()
        bounded_stack(g, root, "A", 2, c)
        check(sum(v for k, v in c.items() if not k.startswith("+")) == old_count, "historical stack work")
        check(c.get("+reach") == scan, f"stack depth {n}: missing reachability scan of {scan}")
        check(c.get("+acyclic_edges") == 3 * n + 1, f"stack depth {n}: missing acyclicity edges")
        check(c.get("+seed") == 2 * n + 2 and c.get("+seed_decl") == 1, "missing declaration seeding")
        check(c.get("+collect") == 2 * n + 1 and c.get("+pair_decl") == 1, "missing pair collection")
    # Closed forms of the fork, and a fork with one more edge.
    g, root = fork(3)
    c = collections.Counter()
    items = walk(g, root, counters=c)
    check((g.size(root)[:2], c["prefixes"], len(nonempty(items))) == ((8, 10), 37, 8), "self-test: fork 3 closed forms")
    g.types[root].steps.append((2, "field", g.types[root].steps[0][2]))
    expect_fail("fork", lambda: check(walk(g, root) == items, "fork with an extra edge"))
    # Arms agree with the walk, and a list with one item dropped fails them.
    for name, g, root, _ in matrix():
        items = walk(g, root)
        run_arms(g, root, items, name)
        wrong = items[:-1] if items else [((), root, 0)]
        expect_fail(f"{name} reference", lambda: run_arms(g, root, wrong, name),
                    ("walk differs from", "pruned walk differs", "shared suffix list differs",
                     "ordered enumeration differs", "sorted stack walk differs"))
    # The model's rule and INV-2 on the array of nodes: one more prefix, the
    # same items; making the element's field another type changes the items.
    g, root = array_of_nodes()
    ci, cm = collections.Counter(), collections.Counter()
    check(walk(g, root, counters=ci) == walk(g, root, rule="model", counters=cm), "self-test: array of nodes items")
    check(ci["prefixes"] == cm["prefixes"] + 1, f"self-test: array of nodes prefixes {ci['prefixes']} / {cm['prefixes']}")
    # Thresholds on (3,1), and a bounded arm with a wrong stop rule.
    g, root = fields_of((3, 1))
    items = walk(g, root)
    t, _ = judge_candidates(g, root, items, "fields-3-1")
    check((t["A"], t["B"], t["C"]) == (4, 3, 2), f"self-test: (3,1) thresholds {t}")
    expect_fail("witness", lambda: check(valid_witness(g, root, "B", 3, 2, items, items), "witness under B at K=3"))
    # The cycle a prefix blocks: whole-graph need keeps the prefix, the
    # exact completion does not, and both give the walk's list.
    g, root = cycle_blocked()
    items = walk(g, root)
    check(items == [((0,), 1, 0), ((1, 0, 0), 1, 0)], f"self-test: blocked cycle items {items}")
    c = collections.Counter()
    verdict, out, _ = bounded_queue(g, root, "A", 10, c, acyclic=False)
    check(out == items and c["distances"] > 0, "self-test: exact completions on the blocked cycle")
    # The same shape with the back step to a second instance of A, which no
    # prefix holds: the walk then carries one item more.
    types = [Type(t.id, t.key, t.nominal, list(t.steps), list(t.declares)) for t in g.types.values()]
    copy = len(types)
    types.append(Type(copy, "A2", True, list(g[1].steps), [0]))
    types[2].steps = [(0, "inner", copy)]
    expect_fail("blocked cycle", lambda: check(walk(Graph(types), root) == items, "the back step to another instance"))
    print(f"self-test: {cases} mutated fixtures caught")


def main(argv):
    command = argv[1] if len(argv) > 1 else "selftest"
    if command == "selftest":
        selftest()
    elif command == "synthetic":
        deep = int(argv[argv.index("--deep") + 1]) if "--deep" in argv else 16
        synthetic(deep)
    elif command == "dumps":
        source = argv[argv.index("--source") + 1]
        paths = [p for p in argv[argv.index("--source") + 2:]]
        dumps(paths, source)
    elif command == "lean":
        lean(argv[2], argv[3:])
    elif command == "lean-compare":
        lean_compare(argv[3:], argv[2])
    elif command == "calibration":
        calibration(argv[2], [int(n) for n in argv[3].split(",")])
    else:
        raise SystemExit(f"unknown command {command}")
    held = sum(1 for ok, _ in VERDICTS if ok)
    print(f"{len(FAILURES)} failures; criteria: {held} hold, {len(VERDICTS) - held} fail")
    return 1 if FAILURES else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
