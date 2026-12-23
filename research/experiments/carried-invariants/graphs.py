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
  calibration F DEPTHS [both|empty|leaf]
                        check exactly the requested rows and growth rates
  need-only F DEPTHS    check the independent declared entry series only
  isolated F DEPTHS     check only the caller's list and lifting allocations
  duplicate F EXTRA     compare depth 1 with a discarded extra invocation
  batches METER         give the metered batch sizes to the plain executable
  paired DIR DEPTHS MODE  compare both executables, in smoke or elapsed mode

A graph is a list of types. A type has an id, whether it is nominal, its
owned-part steps in order, each (place, kind, target) with kind one of
field, payload, inner and index, and its declared invariants, each the
number of its own bound variables, in declaration order. An item is
(path of places, declaring id, rank). The walk follows the compiler's: a
path stops before a nominal type already on it, where arrays, buffers and
windows are not nominal, and an invariant is lifted where its own bound
variables and the path's subscripts number at most two.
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

    def reachable(self, root, counters=None):
        seen, stack = {root}, [root]
        while stack:
            steps = self.types[stack.pop()].steps
            if counters is not None:
                counters["+reach"] += 1 + len(steps)
            for _, _, v in steps:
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

    def acyclic(self, root, counters):
        state, order = {}, []

        def visit(u):
            stack = [(u, iter(self.types[u].steps))]
            state[u] = 1
            while stack:
                node, children = stack[-1]
                advanced = False
                for _, _, v in children:
                    counters["+acyclic_edges"] += 1
                    if state.get(v) == 1:
                        counters["+unfinished"] += len(stack)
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
    """The carried list of `root`, in order. The rule "inv2", also in
    `inv2_prefixes`, is the compiler's walk, which stops before a type marked
    nominal already on the path. The rule "model" is the Lean model's and
    INV-2's: it stops before any type already on the path."""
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
        counters["+seed"] += 1
        t = g[v]
        if t.nominal and t.declares:
            counters["+seed_decl"] += len(t.declares)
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
    nodes = g.reachable(root, counters)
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

def nominal_reach(g, nodes, counters):
    """The nominal types each node reaches by one or more steps."""
    reach = {}
    for u in nodes:
        counters["+nominal_scan"] += 1 + len(g[u].steps)
        seen, stack = set(), [v for _, _, v in g[u].steps]
        while stack:
            v = stack.pop()
            if v in seen:
                continue
            seen.add(v)
            counters["+nominal_scan"] += 1 + len(g[v].steps)
            stack.extend(w for _, _, w in g[v].steps)
        reach[u] = frozenset(v for v in seen if g[v].nominal)
        # Stored nominals already contribute to setup.
        counters["+filtered"] += len(seen) - len(reach[u])
    return reach


def walk_shared(g, root, counters):
    """Suffix states keyed by node, subscripts and the prefix's nominals
    that the node can still reach, shared between prefixes; the ordered
    list is read back through parent links, one link per prefix."""
    nodes = g.reachable(root, counters)
    req = needs(g, nodes, counters)
    if req.get(root, LIMIT + 1) > LIMIT:
        counters["probes"] += 1
        return [], 0
    reach = nominal_reach(g, nodes, counters)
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
        counters["+suffix_decl"] += len(t.declares)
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
        counters["+suffix_count"] += 1 + len(children)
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
    counters["+pair_start"] += 1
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
        counters["+collect"] += 1
        t = g[u]
        if t.nominal:
            for rank, own in enumerate(t.declares):
                counters["+pair_decl"] += 1
                if own + s <= LIMIT:
                    pairs.add((u, rank))
    return pairs


def fits(t, capacity, counters):
    if t.nominal:
        for own in t.declares:
            counters["+fit_decl"] += 1
            if own <= capacity:
                return True
    return False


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
            counters["+init"] += 1
            if fits(t, c, counters):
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
            counters["+adjust"] += 1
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
            if fits(t, left, counters):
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
    nodes = g.reachable(root, counters)
    dist = distances(g, nodes, counters)
    counters["probes"] += 1
    if dist.get((root, LIMIT), math.inf) == math.inf:
        return "admit", [], 0
    pairs = reach_pairs(g, root, counters)
    Dr = len(pairs)
    if acyclic is None:
        acyclic, order = g.acyclic(root, counters)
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
    nodes = g.reachable(root, counters)
    req = needs(g, nodes, counters)
    counters["probes"] += 1
    if req.get(root, LIMIT + 1) > LIMIT:
        return "admit", [], 0
    acyclic, order = g.acyclic(root, counters)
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
    acyclic, order = g.acyclic(root, counters)
    counters["setup"] += len(order)
    if not acyclic:
        return None
    def compare_pairs(a, b):
        counters["+pair_comparisons"] += 1
        return (a > b) - (a < b)

    pairs = sorted(reach_pairs(g, root, counters), key=functools.cmp_to_key(compare_pairs))
    Dr = len(pairs)

    def total_for(limit, wanted):
        memo = {}
        for u in order:  # children before parents
            for subs in range(LIMIT + 1):
                t = g[u]
                n = 0
                if t.nominal:
                    counters["+count_decl"] += len(t.declares)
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
        counters["+nonempty"] += 1 + len(g[root].steps)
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
    """Array<Node, 2> whose element's field is the same array type: the
    compiler's walk takes one more prefix than the model, and no more items."""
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
    check(pairs == set(multiplicities(items)), f"{label}: reachable pairs disagree with {Dr_walk} pairs from the list")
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
                check(Dr == Dr_walk, f"{label}: {arm} Dᵣ {Dr} != {Dr_walk}")
                if out is not None:
                    check_prefix_bound(g, root, out, c, f"{label}: {arm} {candidate} K={K}")
                    if verdict == "admit":
                        check(out == items, f"{label}: {arm} {candidate} K={K} changed the admitted list")
                if verdict == "refuse" and out is not None:
                    limit = K + 1 if candidate == "A" else K * Dr + 1
                    check(len(nonempty(out)) <= limit, f"{label}: {arm} exceeded witness bound {limit}")
                    check(not valid_witness(g, root, candidate, K, Dr, out[:-1], items),
                          f"{label}: {arm} continued after first excess")
                    check(valid_witness(g, root, candidate, K, Dr, out, items),
                          f"{label}: {arm} {candidate} K={K} witness is not an excess")
                    if arm == "queue":
                        check(out == items[:len(out)], f"{label}: ordered witness is not the list's first items")
                rows.append((candidate, K, arm, verdict, sum(c.values())))
    return t, rows


def adjacent(a, b, numerator):
    """Compare before rounding. Missing observations never bridge a gap."""
    if a is None or b is None:
        return None
    return 5 * b <= numerator * a


def series(label, by_depth, start, end, numerator):
    bad, missing, ratios = [], [], []
    for n in range(start, end):
        a, b = by_depth.get(n), by_depth.get(n + 1)
        ok = adjacent(a, b, numerator)
        if ok is None:
            missing.append(n)
            ratios.append("-")
            continue
        if not ok:
            bad.append(n)
        ratio = b / a if a else (1.0 if b == 0 else math.inf)
        ratios.append(f"{ratio:.4f}")
    maximum = max((float(r) for r in ratios if r != "-"), default=None)
    print(f"ratios {label} from={start} " + " ".join(ratios)
          + f" max={maximum} offending_from={bad} unmeasured_from={missing}")
    if bad or not missing:
        return criterion(not bad, label)
    return None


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


def original(c):
    return sum(v for key, v in c.items() if not key.startswith("+"))


def require_fork_charges(c, arm, n, declared):
    """Closed forms for the actual passes on this one graph family."""
    v, e = 2 * n + 2, 3 * n + 1
    expected = {}
    if arm != "saturated":
        expected.update({"construction": v + e, "+reach": v + e})
        if arm == "queue":
            expected.update({"+init": 3 * v, "+adjust": 2 * v})
            if declared:
                expected["+fit_decl"] = 3
        else:
            expected["+seed"] = v
            if declared:
                expected["+seed_decl"] = 1
    if arm == "saturated" or declared and arm in ("stack", "queue"):
        expected.update({"+acyclic_edges": e, "+pair_start": 1, "+collect": v - 1})
        if declared:
            expected["+pair_decl"] = 1
        if arm == "saturated":
            expected["+nonempty"] = 1 + (2 if n else 1)
            if declared:
                expected["+count_decl"] = 3
    for key, value in expected.items():
        check(c.get(key) == value, f"{arm} depth {n}: {key} expected {value}, got {c.get(key)}")


def empty_criteria():
    print("## empty variant by depth 0..12, + marks supplementary setup")
    for arm in ("prune", "shared", "queue", "stack", "saturated", "walk"):
        rows = []
        for n in range(13):
            g, root = fork(n, declared=False)
            c = collections.Counter()
            if arm == "walk":
                check(not walk(g, root, counters=c), "empty walk emitted items")
                check(c["prefixes"] == 5 * 2 ** n - 3, f"walk depth {n} empty prefixes")
            elif arm == "prune":
                check(not walk_pruned(g, root, c), "empty pruned walk emitted items")
            elif arm == "shared":
                check(walk_shared(g, root, c) == ([], 0), "empty suffix walk emitted items")
            elif arm == "saturated":
                check(saturated(g, root, "A", 2, c) == ("admit", 0), "empty saturation")
            else:
                run = bounded_queue if arm == "queue" else bounded_stack
                check(run(g, root, "A", 2, c) == ("admit", [], 0), f"empty {arm}")
            if arm != "walk":
                require_fork_charges(c, arm, n, False)
            if arm not in ("walk", "saturated"):
                check(c.get("probes") == 1, f"{arm} depth {n}: missing root probe")
                old = original(c)
                c["supplement"] = sum(c.values()) - old
                c["consumption"] = old - c["construction"]
                c["historical"] = old
                c["inclusive"] = old + c["supplement"]
            rows.append(c)
        outcomes = []
        for key in sorted(set().union(*rows)):
            values = {n: row[key] for n, row in enumerate(rows)}
            print(f"empty\t{arm}\t{key}\t" + "\t".join(map(str, values.values())))
            if arm not in ("walk", "saturated"):
                outcomes.append(series(f"empty {arm} {key}", values, 0, 12, 6))
        if outcomes:
            criterion(all(outcomes), f"empty {arm} all counters")


def first_refusals():
    rows = {}
    with open(os.path.join(os.path.dirname(__file__), "first-graphs.txt")) as saved:
        for line in saved:
            if line.startswith(("A\t", "B\t", "C\t")):
                candidate, k, arm, *values, _ = line.split("\t")
                rows[candidate, int(k), arm] = list(map(int, values))
    check(len(rows) == 27, "missing historical series")
    return rows


def criteria(deep):
    empty_criteria()
    saved = first_refusals()
    failed = collections.Counter()
    print("## refusal work by depth, component columns with + are additional charges")
    for (candidate, k, arm), first in sorted(saved.items()):
        label = f"{candidate} K={k} {arm}"
        rows = []
        for n in range(1, deep + 1):
            g, root = fork(n)
            c = collections.Counter()
            if arm == "saturated":
                verdict, dr = saturated(g, root, candidate, k, c)
                out = None
            else:
                run = bounded_queue if arm == "queue" else bounded_stack
                verdict, out, dr = run(g, root, candidate, k, c)
            require_fork_charges(c, arm, n, True)
            expected = "refuse" if 2 ** n > k else "admit"
            check(dr == 1 and verdict == expected, f"fork {n}: {label} gives {verdict} Dᵣ={dr}")
            if out is not None:
                # The first paths have the binary digits of their ordinals
                # as field choices, each followed by the one Box step.
                witness = [(tuple(step for bit in reversed(range(n))
                                  for step in ((i >> bit) & 1, 0)), 1, 0)
                           for i in range(min(2 ** n, k + 1))]
                check(out == witness, f"fork {n}: {label} invalid prefix {out}")
                check_prefix_bound(g, root, out, c, f"fork {n}: {label}")
            if n <= 16:
                check(original(c) == first[n - 1], f"{label} depth {n} historical counters changed")
            rows.append(c)
        old = {n: original(c) for n, c in enumerate(rows, 1)}
        full = {n: sum(c.values()) for n, c in enumerate(rows, 1)}
        keys = sorted(set().union(*rows))
        print(f"components {label}\tdepth\told\tfull\t" + "\t".join(keys))
        for n, c in enumerate(rows, 1):
            print(f"{candidate}\t{k}\t{arm}\t{n}\t{old[n]}\t{full[n]}\t" + "\t".join(str(c[key]) for key in keys))
        if deep >= 5:
            before = series(label + " original", old, 4, deep, 6)
            after = series(label + " inclusive", full, 4, deep, 6)
            failed["original"] += not before
            failed["inclusive"] += not after
            if before != after:
                print(f"CHANGED {label} original={before} inclusive={after}")
    if deep == 16:
        check(failed["original"] == 21, f"historical verdicts changed: {failed}")
        print(f"refusal failures out of 27: {dict(failed)}")


# ---------------------------------------------------------------- dumps

def check_links(meta, records, terms, origins, instances, bindings, uses):
    """Join by syntax occurrence and structural key, never by spelling."""
    label = meta.get("name", "control")
    lengths = {file: length for file, _, _, length, _ in records}

    def location(site):
        file, offset, path = site
        check(file in lengths and natural(offset) and offset < lengths[file] and path
              and all(map(natural, path)), f"{label} invalid written site {site}")
        return file, tuple(path)

    def function(key):
        return natural(key) and key < len(terms) and terms[key][0].startswith("fn ")

    check(meta.get("links", 0) == len(bindings) + len(uses), f"{label} missing or extra provenance link")
    for site in origins.values():
        location(site)
    members = {}
    for b in bindings:
        key = (b["group"], location(b["member"]))
        root = location(b["origin"])
        check(root[0] == key[1][0] and key[1][1][:len(root[1])] == root[1] and function(b["target"]),
              f"{label} invalid binding origin {b}")
        check(members.setdefault(key, b) == b, f"{label} conflicting binding for {key}")

    counts = collections.Counter()
    supplied, selected, unresolved = set(), set(), set()
    visited = set(instances.values())
    for use in uses:
        operation, phase = use["operation"], use["phase"]
        caller, callee = use["caller"], use["callee"]
        counts[phase, operation] += 1
        check(phase in ("symbolic", "concrete") and function(caller), f"{label} invalid caller {use}")
        site = location(use["site"])
        if operation in ("bound", "supply"):
            slot = use["slot"]
            check(natural(slot) and slot < len(terms[caller][1]) and terms[caller][1][slot] == callee,
                  f"{label} wrong supplied function {use}")
            if operation == "supply":
                supplied.add((phase, caller, slot, callee))
        else:
            check(operation == "call" and function(callee), f"{label} invalid call {use}")
            args = use["arguments"]
            check([(arg["slot"], arg["target"]) for arg in args] == list(enumerate(terms[callee][1])),
                  f"{label} changed ordered substitution at {site}")
            for arg in args:
                at = location(arg["at"])
                source = location(arg["source"])
                check(at[0] == site[0] and at[1][:len(site[1])] == site[1],
                      f"{label} argument outside the call at {site}")
                # A binding supplies its functions at the member declarations.
                # Decide which source is required before comparing locations.
                if "group" not in arg or not function(arg["target"]):
                    check(arg["source"] == arg["at"], f"{label} wrong argument source at {site}")
                    continue
                member = members.get((arg["group"], source))
                if not check(at != source and member and member["target"] == arg["target"]
                             and member["name"] == arg.get("name") and member["function"] == arg.get("function")
                             and member["member"] == arg["source"],
                             f"{label} missing or different binding member at {site}"):
                    continue
                counts[phase, "expanded members"] += 1
                if label == "indexed-store" and use["name"] == "priority_queue_heapify" and arg["name"] == "RecordDueOrder":
                    selected.add((phase, callee, arg["slot"], arg["target"]))
                    check_indexed_binding(meta, terms, origins, member, use, arg)
        for key in (caller, callee):
            if function(key) and key not in visited:
                unresolved.add(key)
    if label == "indexed-store":
        check(bool(selected) and selected <= supplied, f"{label} missing RecordDueOrder supply {selected - supplied}")
    meta["links_summary"] = (f"bindings={len(members)} uses={dict(sorted(counts.items()))} "
                             f"requested function keys outside snapshots={len(unresolved)}")


def check_indexed_binding(meta, terms, origins, member, use, arg):
    # Independent of the reported names and of term allocation order.
    file = "indexed-store.wf"
    path = next(p for p in meta["paths"].split() if os.path.basename(p) == file)
    with open(path, "rb") as source:
        data = source.read()

    def line(site):
        check(site[0] == file, f"wrong indexed-store source {site}")
        return data.count(b"\n", 0, site[1]) + 1

    decl = int(terms[arg["target"]][0].split()[1])
    sites = (origins[decl], member["origin"], member["member"], use["site"], arg["at"])
    check(tuple(map(line, sites)) == (103, 131, 132, 194, 194) and arg["function"] == "record_due_compare",
          f"wrong RecordDueOrder sites {sites}")


def load(path):
    types, calls, written, forms, inputs = [], [], [], {}, []
    units, terms, instances, nominal_keys, elements = [], [], {}, {}, {}
    origins = {}
    bindings, uses = [], []
    with open(path) as handle:
        for line in handle:
            row = json.loads(line)
            kind = row.pop("kind")
            if kind == "type":
                check(row["id"] == len(types), f"{path}: missing or repeated type id {row['id']}")
                steps = [(s["k"], s["kind"], s["to"]) for s in row["steps"]]
                check([s[0] for s in steps] == list(range(len(steps))), f"{path}: step ordinals of {row['key']}")
                for rank, d in enumerate(row["declares"]):
                    where = f"{path}: {row['key']} declaration {rank}"
                    check(natural(d.get("rank")) and rank == d["rank"], f"{where}: wrong declaration rank")
                    check(d.get("formed") in ("plain", "forall", "error"), f"{where}: missing or invalid formation")
                    check(natural(d["own"]) and (d["formed"] == "forall" or d["own"] == 0),
                          f"{where}: invalid binder count")
                types.append(Type(row["id"], row["key"], row["nominal"], steps, [d["own"] for d in row["declares"]]))
                types[-1].formed = [d.get("formed") for d in row["declares"]]
                if row["nominal"]:
                    nominal_keys[row["id"]] = row.get("term")
            elif kind == "unit":
                units.append(row)
            elif kind == "term":
                check(row["id"] == len(terms) and all(0 <= i < len(terms) for i in row["args"]),
                      f"{path}: missing or forward argument of term {row['id']}")
                terms.append((row["head"], tuple(row["args"])))
            elif kind in ("instance", "nominal"):
                origin = (row["file"], row["offset"], row["path"])
                decl = row["declaration"]
                check(origins.setdefault(decl, origin) == origin, f"{path}: conflicting origin for {decl}")
                if kind == "instance":
                    slot = (row["phase"], row["fid"])
                    key = row["key"]
                    check(0 <= key < len(terms) and terms[key][0] == f"fn {decl}", f"{path}: wrong key for {slot}")
                    check(instances.setdefault(slot, key) == key, f"{path}: conflicting instance {slot}")
            elif kind == "binding":
                bindings.append(row)
            elif kind == "use":
                uses.append(row)
            elif kind == "element":
                key = row["key"]
                check(0 <= key < len(terms) and elements.setdefault(row["index"], key) == key,
                      f"{path}: inconsistent element key")
            elif kind == "call":
                calls.append(row)
            elif kind == "written":
                written.append(row)
            elif kind == "form":
                check(row["form"] not in forms, f"{path}: duplicate form")
                forms[row["form"]] = row
            elif kind == "input":
                inputs.append(row)
            else:
                fail(f"{path}: unknown row kind {kind}")
    check(len(inputs) == 1, f"{path}: expected one input record")
    if inputs:
        meta = inputs[0]
        check(len(units) == 1 and units[0]["nodes"] > 0, f"{path}: missing or ambiguous written size")
        records = units[0]["records"] if units else []
        files = {row[0] for row in records}
        if units:
            check(len(records) == len(files) and 1 + sum(row[4] for row in records) == units[0]["nodes"],
                  f"{path}: records and bundle root do not cover the unit")
        sizes = collections.defaultdict(collections.Counter)
        for file, kind, module, length, nodes in records:
            check(kind in ("prelude", "interface", "implementation")
                  and all(map(natural, (module, length, nodes))), f"{path}: invalid source record {file}")
            sizes[kind].update(files=1, bytes=length, nodes=nodes)
        meta["records"] = {kind: dict(sizes[kind]) for kind in sorted(sizes)}
        check_links(meta, records, terms, origins, instances, bindings, uses)
        check(len(terms) == len(set(terms)), f"{path}: duplicated structural key")
        check(all(isinstance(i, int) and 0 <= i < len(terms) for i in nominal_keys.values()),
              f"{path}: missing nominal key")
        check(len(nominal_keys) == len(set(nominal_keys.values())), f"{path}: merged nominal keys")
        used = set()
        check(meta["forms"] == len(forms), f"{path}: missing forms")
        per_form = collections.Counter(c["form"] for c in calls)
        positions = collections.defaultdict(list)
        for w in written:
            check("gap" in w and (w["root"] is None or natural(w["root"]) and w["root"] < len(types)),
                  f"{path}: incomplete written root {w}")
            positions[w["form"]].append(w["position"])
        for index, form in forms.items():
            slot = (form.get("phase"), form["fid"])
            if check(slot in instances and slot[0] in ("symbolic", "concrete"), f"{path}: no instance of form {index}"):
                used.add((slot[0], instances[slot]))
            check(form.get("calls", 0) == per_form[index], f"{path}: missing calls of form {index}")
            check(positions[index] == list(range(form.get("positions", 0))),
                  f"{path}: lost or reordered written position of form {index}")
        check(len({(c["form"], c["ordinal"]) for c in calls}) == len(calls)
              and all(0 <= c["ordinal"] < per_form[c["form"]] for c in calls), f"{path}: missing or repeated site ordinal")
        check(all(c["form"] in forms for c in calls + written), f"{path}: unknown form")
        if units:
            meta["size"] = (f"nodes={units[0]['nodes']} files={len(files)} origins={len(origins)} "
                            f"terms={len(terms)} opaque={sum(head.startswith('other ') for head, _ in terms)} "
                            f"nominals={len(nominal_keys)} symbolic={sum(p == 'symbolic' for p, _ in used)} "
                            f"concrete={sum(p == 'concrete' for p, _ in used)} written={len(written)}")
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
    """Every resolved position needs a set. A gap supplies no match,
    even at a point with multiple arguments of the same type."""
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
        # Position has an identity even when its signature is unavailable.
        # -1 is the result (or construction/hold), distinct from parameter 0.
        sites = collections.defaultdict(dict)
        for row in expected:
            site = (row["class"], tuple(row["point"] or ()))
            slot = row["slot"]
            if slot in sites[site]:
                problems.append(f"form {form}: duplicate written slot {slot} at {site}")
            sites[site][slot] = row
            unresolved += row["root"] is None
            reason = row.get("gap")
            if reason not in (None, "unreachable") and (site[0] not in ("launch", "deliver")
                    or reason not in ("no-window", "no-path-type", "no-value-type")):
                problems.append(f"form {form}: invalid gap {reason} at {site}")

        # One traversal of the whole boundary per record, distinct from
        # the traversal at the boundary itself, even for identical types.
        groups = collections.defaultdict(list)
        for c in observed:
            point, guard = tuple(c["point"] or ()), c["guard"]
            extra = c["function_name"] in BY_RECORD
            if extra != (guard is not None) or c["class"] == "?":
                problems.append(f"form {form}: unexpected guard or caller {c['function_name']} at {point}")
                continue
            if extra and (len(point) != 2 or len(guard) != 2 or guard[0] != point[0]
                          or (tuple(guard) != point if c["class"] == "hold" else guard[1] <= point[1])):
                problems.append(f"form {form}: invalid record target {guard} from {point}")
                continue
            site = (c["class"], tuple(guard) if extra else point)
            groups[site, point if extra else None].append(c)
        for site in sites:
            groups.setdefault((site, None), [])
        for (site, record), observations in groups.items():
            wanted = {slot: row for slot, row in sites[site].items() if row.get("gap") is None}
            for c in observations:
                row = wanted.pop(c["slot"], None)
                if row is None or row["root"] not in (None, c["root"]):
                    problems.append(f"form {form}: {site} record {record} slot {c['slot']} type {c['root']} is no written root")
            for slot, row in wanted.items():
                problems.append(f"form {form}: written {site} record {record} slot {slot} type {row['root']} has no carried set")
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


def check_questions(calls, forms, label):
    # A declined goal has no answer slot. Its position in the sequence
    # and its original carried item still have to survive the replay.
    by_form = collections.defaultdict(list)
    for call in calls:
        seen = set()
        for q in call["questions"]:
            item = q["item"]
            check(natural(item) and item < len(call["items"]) and item not in seen
                  and q["point"] == call["point"] and q["goal"], f"{label} question without its path")
            seen.add(item)
            by_form[call["form"]].append(q)
    for index, form in forms.items():
        questions = sorted(by_form[index], key=lambda q: q["sequence"])
        check([q["sequence"] for q in questions] == list(range(len(questions))), f"{label} question order")
        drafts = [q for q in questions if q["draft"]]
        answered = [(q["point"], q["goal"]) for q in drafts if q["answered"]]
        check(answered == [(a["point"], a["claim"]) for a in form.get("answers", [])],
              f"{label} {index} answered claim changed")
        if label in ("derived", "derived-split") and form["function"] == "pass":
            declined = [q for q in drafts if not q["answered"]]
            check(len(drafts) == 5 and len(declined) == 4 and form["unformed"].count("RangeClause") == 4
                  and all("Clause {" in q["goal"] for q in declined), f"{label} missing range questions")
            print(f"{label} {len(drafts)} carried questions, {len(declined)} declined by One")


def owner_trace(path, calls, forms, label):
    """Map paths back to field names and compare the checked caller
    bindings in the coordinates of the original owner."""
    with open(path) as handle:
        nodes = {r["id"]: r for r in map(json.loads, handle) if r["kind"] == "type"}
    by_site = collections.defaultdict(list)
    sizes = collections.defaultdict(list)
    questions = collections.defaultdict(list)
    for call in calls:
        if not call["items"]:
            continue
        site = (forms[call["form"]]["function"], call["class"])
        sizes[site].append(len(call["items"]))
        if label in ("derived", "derived-split", "fork-whole", "fork-split") and call["class"] == "launch":
            check([q["item"] for q in call["questions"]] == list(range(len(call["items"]))),
                  f"{label} missing or reordered question at {site}")
            for q in call["questions"]:
                check(bool(q["mapped"]), f"{label} missing binding check")
                questions[site].append((q["sequence"], q["mapped"], q["answered"]))
        for item in call["items"]:
            node, labels = nodes[call["root"]], []
            for index in item["path"]:
                edge = node["steps"][index]
                labels.append(edge["label"])
                node = nodes[edge["to"]]
            check(node["id"] == item["declaring"], f"{label} declaring instance")
            clause = node["declares"][item["rank"]]
            by_site[site].append((labels, node["key"].split("#")[0], item["rank"], clause["spelling"]))
    answers = {f["function"]: (f["unformed"], [(a["order"], a["outcome"], a["payload"]) for a in f["answers"]])
               for f in forms.values() if any(site[0] == f["function"] for site in by_site)}
    print(f"{label} sites={dict(sizes)} answers={answers}")
    for site, trace in by_site.items():
        print(f"{label} {site} paths={trace}")
    if label in ("derived", "derived-split", "fork-whole", "fork-split"):
        forked = label.startswith("fork-")
        callee = "need" if forked else "look"
        positions = {(callee, "entry"), ("pass", "entry"), ("pass", "launch")}
        check(by_site.keys() == positions, f"{label} positions")
        groups = [2, 2] if forked else [1, 2, 2]
        if not label.endswith("-split"):
            groups = [sum(groups)]
        for site, counts in sizes.items():
            repeats = 2 if forked and site[1] == "launch" else 1
            check(counts == groups * repeats, f"{label} {site} item counts {counts}")
        check(set(answers) == {"pass", callee} and len(answers["pass"][1]) == (8 if forked else 1)
              and all(a[1] == "proved" for a in answers["pass"][1]), f"{label} relation answers")
        if forked:
            caller, = [f for f in forms.values() if f["function"] == "pass"]
            launches = [c["point"] for c in calls if c["form"] == caller["form"]
                        and c["class"] == "launch" and c["items"]]
            expected = [point for point, size in zip(launches, groups * 2) for _ in range(size)]
            check(len(set(map(tuple, launches))) == 2 and expected == [a["point"] for a in caller["answers"]],
                  f"{label} answers at the wrong launch")
    return by_site, answers, questions


def declaration_counts(g, nodes, seen, label):
    # A declaration can be in the owned graph but beyond the path
    # limit on every visit. A formation error is different again.
    declared = {(u, rank) for u in nodes for rank in range(len(g[u].declares))}
    failed = {(u, rank) for u, rank in declared if g[u].formed[rank] == "error"}
    check(not (failed & seen), f"{label}: no threshold for unformed declarations {sorted(failed & seen)}")
    return len(seen - failed), len(declared - failed - seen), sorted(failed)


def dumps(paths, source):
    print("## extracted inputs")
    check(bool(paths), "no dumps to compare")
    header = ("input\trefusal\tforms\tcalls\troots\tV\tE\tD\tuses\tproductive\tdirect\tzero_calls\tanswers\tproved\tnot_proved"
              "\tunformed\tskipped\tconflicts\tcache_saving\twalk_prefixes")
    rows, owners = [], {}
    for path in paths:
        g, calls, written, forms, meta = load(path)
        label = meta["name"] if meta else os.path.basename(path)
        if meta:
            print(f"{label} extraction: refusal={str(meta['refusal'])[:400]} failures={meta['failures']}")
            print(f"{label} inventory: {meta.get('size')}")
            print(f"{label} written records: {meta['records']}")
            print(f"{label} provenance: {meta['links_summary']}")
            check(bool(forms), f"{label}: no recorded forms")
            check(not meta["failures"], f"{label}: some forms were not judged")
        problems = reproduce(g, calls, label)
        for p in problems[:20]:
            fail(f"{label}: {p}")
        check(not problems, f"{label}: {len(problems)} carried sets differ from the tool's walk")
        rec, unresolved = reconcile(calls, written, source, label)
        check_questions(calls, forms, label)
        gaps = [w for w in written if w["gap"] is not None]
        reasons = collections.Counter((w["class"], w["gap"]) for w in gaps)
        print(f"{label} gaps by class and reason: {dict(sorted(reasons.items()))}")
        gap_roots = collections.Counter(w["root"] for w in gaps)
        for r, count in sorted(gap_roots.items(), key=lambda kv: str(kv[0])):
            items = walk(g, r) if r is not None else None
            print(f"{label} gap root {r} positions={count} "
                  f"signature items={len(items) if items is not None else 'unknown'}")
        for w in gaps[:5]:
            print(f"{label} gap {forms[w['form']]['function']} {w}")
        if label in ("derived", "derived-split", "fork-whole", "fork-split",
                     "fixture-need", "need-split", "fixture-twice", "twice-split"):
            if label not in ("fixture-need", "need-split"):
                check(meta["refusal"] is None, f"{label} refused")
            owners[label] = owner_trace(path, calls, forms, label)
        for p in rec[:20]:
            fail(f"{label}: {p}")
        if len(rec) > 20:
            for p in rec[20:]:
                if "is no written root" in p:
                    print(f"{label} unmatched observation: {p}")
        check(not rec, f"{label}: {len(rec)} reconciliation mismatches")
        roots = sorted({c["root"] for c in calls})
        nodes, edges, pairs = set(), 0, 0
        for r in roots:
            nodes |= g.reachable(r)
        edges = sum(len(g[u].steps) for u in nodes)
        pairs = sum(len(g[u].declares) for u in nodes if g[u].nominal)
        seen = {(i["declaring"], i["rank"]) for c in calls for i in c["items"]}
        selected, inactive_count, failed = declaration_counts(g, nodes, seen, label)
        print(f"{label} declaration pairs: formed and selected={selected} "
              f"formed and inactive={inactive_count} failed formation={failed}")
        if seen.intersection(failed):
            continue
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
    for before, after in (("derived", "derived-split"), ("fork-whole", "fork-split")):
        if before in owners and after in owners:
            check(owners[before] == owners[after], f"{before} paths or answers changed")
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
            fail(f"{key}: the model and the compiler's walk carry other items: {model} / {inv2}")
    check(len(got) == len(cases), f"Lean gave {len(got)} values for {len(cases)} graphs")


# ------------------------------------------------------------ calibration

NUMBER = re.compile(r"(\w+): (\d+)")


def work_counters(text):
    out = collections.Counter()
    for match in NUMBER.finditer(text):
        key = match.group(1)
        check(key not in out, f"repeated Work field {key}")
        out[key] = int(match.group(2))
    check(set(out) == {"probes_root", "probes_below", "decided_by_probes", "splits", "shortcut", "calls", "literals"},
          f"incomplete Work record {text}")
    return out


VARIANTS = {"empty": (False,), "leaf": (True,), "both": (False, True)}


def natural(n):
    return type(n) is int and n >= 0


def validate_lifts(p, label, role, depth, count):
    reading = p.get("lifts")
    if not check(isinstance(reading, dict), f"{label}: missing lifts"):
        return
    points = p["launches"]
    records = p["records"]
    direct = bool(count and depth == 0)
    check(len(points) == (2 if role == "pass" else 0), f"{label}: wrong number of calls")
    check(len(records) == (len(points) if direct else 0), f"{label}: wrong active obligations")
    for site in [p["entry"], *points, *records]:
        check(isinstance(site, list) and len(site) == 2 and all(map(natural, site)), f"{label}: invalid point")
    check(len(set(map(tuple, points))) == len(points), f"{label}: repeated call point")
    if direct:
        check(len(set(map(tuple, records))) == len(records), f"{label}: repeated active proof point")
        check(all(r[0] == p[0] and r[1] < p[1] for r, p in zip(records, points)),
              f"{label}: active proof must precede the call")
    expected = []
    if count:
        for consumer, point in [("fact", p["entry"]), *(("claim", at) for at in (records if direct else points))]:
            expected.append([consumer, point, count if direct else 0, 0 if direct else count])
    sites = reading.get("sites")
    if not check(isinstance(sites, list) and natural(reading.get("total")), f"{label}: malformed lift counters"):
        return
    for consumer, point, own, carried in sites:
        check(consumer in ("fact", "claim") and len(point) == 2 and all(map(natural, point))
              and natural(own) and natural(carried), f"{label}: invalid lift site")
    check(reading["total"] == sum(s[2] + s[3] for s in sites), f"{label}: lift total disagrees with sites")
    check(sites == expected, f"{label}: lift sites {sites} expected {expected}")


def calibration_rows(rows, depths, variants=VARIANTS["both"], plain=False, roles=("pass", "need")):
    wanted = [(n, flag) for n in depths for flag in variants]
    actual = [(r["depth"], r["declared"]) for r in rows]
    check(bool(wanted) and actual == wanted and depths == sorted(set(depths)),
          f"calibration depths {actual} / expected {wanted}")
    for r in rows:
        n = r["depth"]
        total = 2 ** n if r["declared"] else 0
        prefixes = 5 * 2 ** n - 3
        check(r["refusal"] is None, f"depth {n}: refusal {r['refusal']}")
        if not check(set(r) == {"depth", "declared", "refusal", *roles},
                     f"depth {n}: expected exactly the observations of {roles}"):
            continue
        for role in roles:
            p = r[role]
            label = f"depth {n} declared={r['declared']} {role}"
            if not check(p is not None and p["calls"], f"{label}: missing form or entry"):
                continue
            validate_lifts(p, label, role, n, total)
            # The same type occurs at entry and both launches. At n=0
            # the declaration also has a record before each launch.
            # The result at each delivery and the exit is unit.
            root, unit = [prefixes, total], [1, 0]
            launch = [root, root, unit] if n == 0 and total else [root, unit]
            expected = [root] + (2 * launch if role == "pass" else []) + [unit]
            check([c[1:] for c in p["calls"]] == expected, f"{label}: boundary sequence {p['calls']}")
            check(p["items"] == total, f"{label}: carried list length {p['items']} / {total}")
            check(p["facts"] == total, f"{label}: entry facts {p['facts']} / {total}")
            goals = [total if n else 0] * (2 if role == "pass" else 0)
            check(p["goals"] == goals and p["answers"] == sum(goals),
                  f"{label}: goals {p['goals']}, answers {p['answers']} / expected {goals}")
            check(p["refuted"] == 0 and p["unformed"] == "[]",
                  f"{label}: {p['refuted']} not proved, unformed {p['unformed']}")
            work = work_counters(p["work"])
            for phase in ("enumerate", "lift", "walk"):
                requests, size, samples = p[phase]
                allocation = [requests, size] == [None, None] if plain else natural(requests) and natural(size)
                check(allocation and all(map(natural, samples)), f"{label}: malformed {phase}")
            if not r["declared"]:
                check((plain or p["lift"][:2] == [0, 0]) and not any(work.values()), f"{label}: nonzero empty work")


def read_sweep(path):
    with open(path) as handle:
        return [json.loads(line) for line in handle if line.strip()]


PHASES = ("enumerate", "lift", "walk")


def batches(rows):
    # The scratch test visits need before pass.
    return [row[role][phase][2][0] for row in rows for role in ("need", "pass") for phase in PHASES]


def paired(meter, plain, depths, mode):
    start = len(FAILURES)
    check(mode in ("smoke", "elapsed"), "unknown sampling mode")
    calibration_rows(meter, depths)
    calibration_rows(plain, depths, plain=True)
    if len(FAILURES) != start:
        return
    for a, b in zip(meter, plain):
        for role in ("need", "pass"):
            left, right = a[role], b[role]
            label = f"depth={a['depth']} declared={a['declared']} {role}"
            semantics = lambda p: {k: v for k, v in p.items() if k not in PHASES}
            check(semantics(left) == semantics(right), f"{label}: different checker results")
            for phase in PHASES:
                x, y = left[phase][2], right[phase][2]
                if mode == "smoke":
                    check(not x and not y, "unexpected hosted timing")
                    continue
                if not check(len(x) == len(y) == 12 and min(x + y) > 0 and x[0] == y[0]
                             and x[0] <= 65536 and x[0].bit_count() == 1, f"{label} {phase}: mismatched batches"):
                    continue
                if QUIET[0]:
                    continue
                for side, values in (("meter", x), ("plain", y)):
                    readings = sorted(n / values[0] for n in values[1:])
                    print(f"{label} {phase} {side} batch={values[0]} ns min={readings[0]:.2f} "
                          f"median={readings[5]:.2f} max={readings[-1]:.2f}")


def isolated(rows, depths):
    """A separate request, disjoint from checker observations."""
    if not check(depths and depths == sorted(set(depths)) == [r["depth"] for r in rows],
                 "isolated depths do not match request"):
        return
    measured = collections.defaultdict(dict)
    for row in rows:
        n = row["depth"]
        p = row.get("isolated")
        if not check(row["declared"] is True and row["refusal"] is None and
                     set(row) == {"depth", "declared", "refusal", "isolated"} and
                     isinstance(p, dict) and set(p) == {"items", "enumerate", "lift"} and
                     p["items"] == 2 ** n, f"depth {n}: incomplete isolated caller"):
            continue
        for phase in ("enumerate", "lift"):
            requests, size, samples = p[phase]
            if check(natural(requests) and natural(size) and not samples, f"depth {n}: invalid isolated {phase}"):
                measured[phase + "_req"][n] = requests
                measured[phase + "_bytes"][n] = size
    if not QUIET[0] and not FAILURES:
        for key, values in sorted(measured.items()):
            series("isolated.pass." + key, values, 1, 12, 11)


def calibration(path, depths, variant, roles=("pass", "need")):
    rows = read_sweep(path)
    calibration_rows(rows, depths, VARIANTS[variant], roles=roles)
    if FAILURES:
        return
    print("## calibration sweep through the walk")
    measured = collections.defaultdict(dict)
    for r in rows:
        n = r["depth"]
        for role in roles:
            p = r[role]
            values = {"items": p["items"], "facts": p["facts"], "goals": sum(p["goals"]),
                      "answers": p["answers"], "lifts": p["lifts"]["total"]}
            for consumer in ("fact", "claim"):
                values["lifts." + consumer] = sum(a + b for k, _, a, b in p["lifts"]["sites"] if k == consumer)
            for phase in ("enumerate", "lift", "walk"):
                values[phase + "_req"], values[phase + "_bytes"] = p[phase][:2]
            for key, value in work_counters(p["work"]).items():
                values["work." + key] = value
            print(f"measured depth={n} declared={r['declared']} {role} prefixes={p['calls'][0][1]} "
                  f"sites={p['lifts']['sites']} {values}")
            if r["declared"] and n:
                for key, value in values.items():
                    measured[role + "." + key][n] = value
    if any(n > 0 and n + 1 in depths for n in depths):
        outcomes = [series(label, by_depth, 1, 12, 11) for label, by_depth in sorted(measured.items())]
        hypothesis = "need alone" if roles == ("need",) else "joint linearity"
        if False in outcomes:
            criterion(False, hypothesis + " (observed breach)")
        elif outcomes and None not in outcomes:
            criterion(True, hypothesis)
        else:
            print(hypothesis + " unmeasured over the full interval")


def duplicate_control(control, repeated):
    """Run on fresh depth-1 observations, including an actual extra claim
    lift in the second run. All mismatches must be specific to the lift."""
    good, bad = read_sweep(control), read_sweep(repeated)
    calibration_rows(good, [1])
    if FAILURES:
        return

    def detected(label, changed, expected):
        before = len(FAILURES)
        QUIET[0] += 1
        try:
            calibration_rows(changed, [1])
        finally:
            QUIET[0] -= 1
        errors = FAILURES[before:]
        del FAILURES[before:]
        check(len(errors) == 1 and expected in errors[0], f"{label}: unexpected failures {errors}")
        print(f"control {label} detected {errors}")

    changed = read_sweep(control)
    del changed[1]["need"]["lifts"]
    detected("missing lift count", changed, "missing lifts")
    changed = read_sweep(control)
    empty = changed[0]["pass"]
    empty["lifts"] = {"total": 1, "sites": [["fact", empty["entry"], 0, 1]]}
    detected("nonzero empty", changed, "lift sites")
    changed = read_sweep(control)
    lifts = changed[1]["pass"]["lifts"]
    lifts["total"] -= 1
    lifts["sites"][1][3] -= 1
    detected("lost claim lift", changed, "lift sites")
    detected("discarded duplicate", bad, "lift sites")
    actual = bad[1]["pass"]["lifts"]
    expected = good[1]["pass"]["lifts"]
    expected["total"] += 1
    expected["sites"][1][3] += 1
    check(actual == expected, "extra invocation must affect only the first claim")
    check(good == bad, "duplicate changed a list, semantic observation or isolated sample")


# ---------------------------------------------------------------- self-test

def selftest():
    """Each fixture's expected result, and a mutated copy that must fail."""
    print("## self-test")
    caught = 0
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
    missing = [{"class": "launch", "point": [0, 1], "form": 0, "slot": 0, "root": None}]
    problems, _ = reconcile([], missing, "", "self-test")
    check(bool(problems), "self-test: lost call with unknown root went undetected")

    def expect_fail(label, run, messages=()):
        nonlocal caught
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
        if len(FAILURES) == before:
            caught += 1

    # Only the function supplied by the group comes from its binding member.
    # The group's type and the separately written function come from the call.
    at = ["app.wf", 64, [1, 0]]
    plain = ["app.wf", 72, [1, 1]]
    binding = dict(group=0, name="Order", origin=["app.wf", 8, [0]], member=["app.wf", 16, [0, 0]],
                   function="compare", target=1)
    expanded = dict(group=0, name="Order", slot=1, target=1, at=at, source=binding["member"], function="compare")
    call = dict(operation="call", phase="concrete", caller=2, callee=3, site=["app.wf", 55, [1]], arguments=[
        dict(group=0, name="Order", slot=0, target=0, at=at, source=at),
        expanded, dict(slot=2, target=1, at=plain, source=plain, function="compare")])

    def group_links():
        terms = [("u64", ()), ("fn 1", ()), ("fn 2", ()), ("fn 3", (0, 1, 1))]
        check_links(dict(links=2), [["app.wf", "implementation", 0, 100, 12]], terms, {},
                    {1: 1, 2: 2, 3: 3}, [binding], [call])

    group_links()
    expanded["source"] = at
    expect_fail("binding member replaced by call argument", group_links, ("missing or different binding member",))

    import tempfile
    with tempfile.TemporaryDirectory() as directory:
        # A formal parameter can still be named when the argument has
        # no unique window. Only a reason established apart from the
        # observations can account for such a missing launch.
        with open(os.path.join(directory, "launch.rs"), "w") as handle:
            print("fn launch() {}", file=handle)
            print("fn requirement_goal() {}", file=handle)
        call = dict(form=0, point=[2, 1], file="launch.rs", line=1, root=7, slot=0, guard=None)
        position = dict(form=0, point=[2, 1], root=7, slot=0, **{"class": "launch"})
        gap = dict(position, gap="no-window")
        def matches(observed, expected):
            problems, unknown = reconcile(observed, expected, directory, "control")
            return not problems and unknown == 0
        check(matches([call], [position]), "resolved launch")
        both = [position, dict(position, slot=1)]
        check(matches([call, dict(call, slot=1)], both), "two identical argument types")
        check(not matches([call, dict(call)], both), "duplicate first argument hid missing second")
        record_call = dict(call, line=2, point=[2, 0], guard=[2, 1])
        check(matches([record_call, call], [position]), "record before its launch")
        check(not matches([dict(record_call, guard=[2, 5]), call], [position]), "record at absent launch")
        check(not matches([record_call, dict(record_call), call, dict(call, slot=1)], both),
              "record duplicated first argument and lost second")
        check(matches([], [gap]), "reference without a window counted as a lost launch")
        check(not matches([call], [gap]), "false window gap hid a call")
        check(not matches([], [dict(gap, gap="missing")]), "unclassified absence")
        check(not matches([], [gap, position]), "lost a second argument at a gap")
        path = os.path.join(directory, "missing-unit.jsonl")
        with open(path, "w") as handle:
            print(json.dumps(dict(kind="input", forms=1)), file=handle)
            print(json.dumps(dict(kind="form", form=0, fid=3, calls=0)), file=handle)
        expect_fail("missing inventory", lambda: load(path), ("written size", "instance of form"))
        with open(path, "w") as handle:
            print(json.dumps(dict(kind="input", forms=0)), file=handle)
            record = ["app.wf", "implementation", 0, 100, 5]
            print(json.dumps(dict(kind="unit", nodes=6, records=[record, record])), file=handle)
        expect_fail("duplicate written record", lambda: load(path), ("cover the unit",))
        # The order in the list is not a substitute for the original
        # declaration ordinals. Even two identical arities can be swapped.
        def declaration_dump(rank=0, formed="plain", own=0):
            with open(path, "w") as handle:
                for row in (dict(kind="input", forms=0),
                            dict(kind="unit", nodes=6, records=[record]),
                            dict(kind="term", id=0, head="Leaf", args=[]),
                            dict(kind="type", id=0, term=0, key="Leaf", nominal=True, steps=[],
                                 declares=[dict(rank=rank, own=own, formed=formed),
                                           dict(rank=1, own=0, formed="plain")])):
                    print(json.dumps(row), file=handle)
            return load(path)
        valid = declaration_dump()[0]
        check(declaration_counts(valid, [0], {(0, 1)}, "control") == (1, 1, []), "inactive declaration")
        invalid = declaration_dump(formed="error")[0]
        check(declaration_counts(invalid, [0], {(0, 1)}, "control") == (1, 0, [(0, 0)]), "failed formation")
        expect_fail("charging failed declaration", lambda: declaration_counts(invalid, [0], {(0, 0)}, "control"),
                    ("no threshold",))
        expect_fail("duplicate declaration rank", lambda: declaration_dump(rank=1), ("declaration rank",))
        expect_fail("missing formation", lambda: declaration_dump(formed=None), ("formation",))
        expect_fail("binders on plain declaration", lambda: declaration_dump(own=1), ("binder count",))
    expect_fail("missing sweep", lambda: calibration_rows([], [0]), ("calibration depths",))
    expect_fail("truncated work", lambda: work_counters("Work { shortcut: 0 }"), ("incomplete Work",))
    # The first sweep contains isolated allocations but no observed lift
    # count. Silently treating those rows as new measurements is a fault.
    with open(os.path.join(os.path.dirname(__file__), "first-sweep.jsonl")) as saved:
        old = [json.loads(line) for line in saved]
    expect_fail("missing lifts", lambda: calibration_rows(old, list(range(5))), ("missing lifts",))
    sweep = read_sweep(os.path.join(os.path.dirname(__file__), "supplementary-sweep.jsonl"))
    direct = [row for row in sweep if row["depth"] == 0 and row["declared"]]
    calibration_rows(direct, [0], (True,))
    # Move both observations together so the count and site list still agree.
    caller = direct[0]["pass"]
    caller["records"][1] = caller["lifts"]["sites"][2][1] = caller["records"][0]
    expect_fail("shared proof point", lambda: calibration_rows(direct, [0], (True,)), ("repeated active proof",))
    control = [row for row in sweep if row["depth"] == 1]
    missing_launch = json.loads(json.dumps(control))
    del missing_launch[-1]["pass"]["calls"][3]
    expect_fail("second launch", lambda: calibration_rows(missing_launch, [1]), ("boundary sequence",))
    partial = [dict(depth=1, declared=True, refusal=None, isolated={
        key: control[-1]["pass"][key] for key in ("items", "enumerate", "lift")})]
    expect_fail("isolated used as full", lambda: calibration_rows(partial, [1], (True,)), ("expected exactly",))
    expect_fail("lost isolated depth", lambda: isolated(partial, [1, 2]), ("isolated depths",))
    del partial[0]["isolated"]["lift"]
    expect_fail("lost isolated stage", lambda: isolated(partial, [1]), ("incomplete isolated caller",))
    changed_work = control[-1]["pass"]["work"] + " shortcut: 1"
    expect_fail("repeated Work field", lambda: work_counters(changed_work), ("repeated Work",))
    entry_only = [{k: v for k, v in row.items() if k != "pass"} for row in control]
    calibration_rows(entry_only, [1], roles=("need",))
    expect_fail("missing caller", lambda: calibration_rows(entry_only, [1]), ("expected exactly",))
    expect_fail("mixed roles", lambda: calibration_rows(control, [1], roles=("need",)), ("expected exactly",))
    plain = json.loads(json.dumps(control))
    for row in plain:
        for role in ("need", "pass"):
            for phase in PHASES:
                row[role][phase] = [None, None, []]
    paired(control, plain, [1], "smoke")
    expect_fail("missing batches", lambda: paired(control, plain, [1], "elapsed"), ("mismatched batches",))
    def independent_checks():
        fail("earlier control")
        paired(control, plain, [1], "elapsed")
    expect_fail("independent batch checks", independent_checks, ("earlier control", "mismatched batches"))
    for rows in (control, plain):
        for row in rows:
            for role in ("need", "pass"):
                for phase in PHASES:
                    row[role][phase][2] = [4] + [100] * 11
    check(batches(control) == [4] * 12, "batch plan")
    plain[0]["need"]["walk"][2][0] = 8
    expect_fail("changed batch", lambda: paired(control, plain, [1], "elapsed"), ("mismatched batches",))
    check(adjacent(0, 0, 6) and not adjacent(0, 1, 6), "zero denominator")
    check(adjacent(None, 1, 11) is None and adjacent(1, None, 11) is None, "missing observation")
    check(adjacent(5, 11, 11) and not adjacent(50000, 110001, 11), "2.2 exact and rounded breach")
    check(adjacent(160, 192, 6) and not adjacent(183, 220, 6), "1.2 exact and reachability control")
    print("A K=2 stack 4->5: 160->192 holds, adding only reachability 183->220 fails")
    for n, old_count, scan in [(4, 160, 23), (5, 192, 28)]:
        g, root = fork(n)
        c = collections.Counter()
        bounded_stack(g, root, "A", 2, c)
        check(sum(v for k, v in c.items() if not k.startswith("+")) == old_count, "historical stack work")
        check(c.get("+reach") == scan, f"stack depth {n}: missing reachability scan of {scan}")
        check(c.get("+acyclic_edges") == 3 * n + 1, f"stack depth {n}: missing acyclicity edges")
        check(c.get("+seed") == 2 * n + 2 and c.get("+seed_decl") == 1, "missing declaration seeding")
        check(c.get("+collect") == 2 * n + 1 and c.get("+pair_decl") == 1, "missing pair collection")
        for key in ("construction", "+reach", "+acyclic_edges", "+collect"):
            changed = c.copy()
            del changed[key]
            expect_fail(f"missing {key}", lambda: require_fork_charges(changed, "stack", n, True), (key,))
    g, root = fork(1, declared=False)
    c = collections.Counter()
    bounded_queue(g, root, "A", 2, c)
    require_fork_charges(c, "queue", 1, False)
    del c["construction"]
    expect_fail("empty construction", lambda: require_fork_charges(c, "queue", 1, False), ("construction",))
    check(not adjacent(3, 8, 6), "empty construction misclassified")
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
    # The model's rule and the compiler's walk on the array of nodes: one more
    # prefix in the walk, the same items; making the element's field another type changes the items.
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
    print(f"self-test: {caught} mutated fixtures caught")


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
        calibration(argv[2], [int(n) for n in argv[3].split(",")], argv[4] if len(argv) > 4 else "both")
    elif command == "need-only":
        calibration(argv[2], [int(n) for n in argv[3].split(",")], "leaf", roles=("need",))
    elif command == "isolated":
        isolated(read_sweep(argv[2]), [int(n) for n in argv[3].split(",")])
    elif command == "duplicate":
        duplicate_control(argv[2], argv[3])
    elif command == "batches":
        print(*batches(read_sweep(argv[2])))
        return 0
    elif command == "paired":
        meter, plain = (read_sweep(os.path.join(argv[2], name + ".jsonl")) for name in ("meter", "plain"))
        paired(meter, plain, [int(n) for n in argv[3].split(",")], argv[4])
    else:
        raise SystemExit(f"unknown command {command}")
    held = sum(1 for ok, _ in VERDICTS if ok)
    print(f"{len(FAILURES)} failures; criteria: {held} hold, {len(VERDICTS) - held} fail")
    return 1 if FAILURES else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
