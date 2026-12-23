"""Temporary (#1765): random programs of kinds the first comparison left out."""
import os, random, sys
MAIN = "\nfn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}\n"
CELL = "struct Cell {\n  a: u64;\n  b: u64;\n}\n\n"
RESET = "fn reset(cell: &Cell) -> result: unit writes(cell) {\n  set cell^.a = 0_u64;\n  return unit;\n}\n\n"
IDX = ["i", "j", "k"]
def when(rng): return f"n > {rng.randrange(6)}_u64"
def subject(params, row, req, body, result="unit", ret="unit"):
    c = " contract {\n" + "".join(f"  requires {r};\n" for r in req) + "}" if req else ""
    return f"fn subject({params}) -> result: {result} {row}{c} {{\n{body}  return {ret};\n}}\n"
def bounds(rng, names=IDX, limit=4, p=0.6):
    out = [f"{a} < {limit}_u64" for a in names]
    for x in range(len(names)):
        for y in range(x):
            if rng.random() < p: out.append(f"{names[y]} != {names[x]}")
    return out
def cursor(rng):
    """Holders that a round takes down a tree, joined with others, and an event above or beside them."""
    types = CELL + "struct Node {\n  value: u64;\n  cells: Array<Cell, 4>;\n  left: Option<Box<Node>>;\n  right: Option<Box<Node>>;\n}\n\n"
    wipe = "fn wipe(node: &Node) -> result: unit writes(node) {\n  set node^.left = None<Box<Node>>();\n  return unit;\n}\n\n"
    both = "fn both(one: &Node, other: &Node) -> result: unit writes(one), writes(other) {\n  set one^.value = 1_u64;\n  set other^.value = 2_u64;\n  return unit;\n}\n\n"
    H, roots = ["a", "b", "c"], ["first", "second", "&rows^[i]", "&rows^[j]"]
    def down(pad, holder=None):
        h, s = holder or rng.choice(H), rng.choice(H)
        side = rng.choice(["left", "right"])
        return f"{pad}match {s}^.{side} {{\n{pad}  Some(value: child) => {{\n{pad}    set {h} = &child^.inner;\n{pad}  }}\n{pad}  None() => {{\n{pad}  }}\n{pad}}}\n"
    def event(pad):
        h, g = rng.choice(H), rng.choice(H)
        cell = f"cells[{rng.choice(IDX)}]"
        return pad + rng.choice([f"wipe(node: {h});", f"wipe(node: {rng.choice(roots)});", f"both(one: {h}, other: {g});", f"both(one: {h}, other: {rng.choice(roots)});",
            f"set {h}^.{rng.choice(['left', 'right'])} = None<Box<Node>>();", f"set {h}^.value = 3_u64;", f"reset(cell: &{h}^.{cell});", f"set {h}^.{cell} = Cell(a: 1_u64, b: 2_u64);",
            f"swap(first: {h}, second: {g});", f"swap(first: {h}, second: {rng.choice(roots)});", "let gone = take_back(window: rows);", f"set k = {rng.randrange(3)}_u64;", "clear(window: rows);"]) + "\n"
    def bind(pad):
        text = f"set {rng.choice(H)} = {rng.choice(H + roots)};"
        return f"{pad}{text}\n" if rng.random() < 0.5 else f"{pad}if {when(rng)} {{\n{pad}  {text}\n{pad}}}\n"
    def use(pad):
        h = rng.choice(H + ["leaf"])
        return pad + (f"set leaf^ = 9_u64;" if h == "leaf" else rng.choice([f"set {h}^.value = 8_u64;", f"set {h}^.cells[k].b = 7_u64;"])) + "\n"
    body = "  set first^.value = 0_u64;\n  set second^.value = 0_u64;\n  set rows^[i].value = 0_u64;\n"
    body += "".join(f"  let {h} = {rng.choice(roots)};\n" for h in H)
    body += "".join(rng.choice([bind, down])("  ") for _ in range(rng.randrange(3)))
    body += f"  let leaf = &{rng.choice(H)}^.cells[{rng.choice(IDX)}].{rng.choice('ab')};\n"
    def loop(pad, depth):
        out = f"{pad}for (at_{depth} in 0_u64..3_u64) {{\n"
        for _ in range(rng.choice([1, 2, 3, 4])):
            out += rng.choice([down, down, bind, bind, use, use, event])(pad + "  ")
        if depth < 2 and rng.random() < 0.35: out += loop(pad + "  ", depth + 1)
        if rng.random() < 0.2: out += f"{pad}  if {when(rng)} {{\n{pad}    break;\n{pad}  }}\n"
        return out + f"{pad}}}\n"
    body += loop("  ", 0) if rng.random() < 0.85 else ""
    seen = "gone" in body
    for _ in range(rng.choice([0, 1, 1])):
        text = event("  ")
        if not (seen and "gone" in text): body += text
    body += use("  ")
    req = bounds(rng, IDX[:2], 2) + ["k < 4_u64", "2_u64 < rows^.len"]
    return types + RESET + wipe + both + subject("first: &Node, second: &Node, rows: &Slots<Node, 6>, n: u64, i: u64, j: u64, k: u64", "writes(first), writes(second), writes(rows)", req, body)
def projected(rng):
    """Indices read from fields, through joined references too, and writes of the field or of what holds it."""
    types = CELL + "struct Pick {\n  x: u64;\n  y: u64;\n}\n\nstruct Hold {\n  one: Pick;\n  two: Pick;\n  cells: Array<Cell, 4>;\n}\n\n"
    P = ["pick", "spare", "hold^.one", "hold^.two", "at^", "at^"]
    def index(): return rng.choice([f"{rng.choice(P)}.{rng.choice('xy')}"] * 3 + IDX)
    def cell(): return rng.choice(["cells^", "cells^", "hold^.cells"]) + "[%s]"
    def small(name): return f"{name} < 4_u64"
    def guard(pad, name, inner): return f"{pad}if {small(name)} {{\n" + inner(pad + "  ") + f"{pad}}}\n"
    count = [0]
    def write(pad):
        w = rng.choice(P)
        t = rng.choice([f"set {w}.{rng.choice('xy')} = {rng.randrange(4)}_u64;", f"set {w} = Pick(x: 0_u64, y: 1_u64);", f"set {rng.choice(IDX)} = {rng.randrange(4)}_u64;", "set at = &pick;", "set at = &hold^.two;", "set at = &spare;"])
        return f"{pad}{t}\n" if rng.random() < 0.6 else f"{pad}if {when(rng)} {{\n{pad}  {t}\n{pad}}}\n"
    def kill(pad):
        x = index()
        return guard(pad, x, lambda q: q + rng.choice([f"reset(cell: &{cell() % x});", f"set {cell() % x} = Cell(a: 5_u64, b: 6_u64);"]) + "\n")
    def fresh(pad):
        x, y = index(), index()
        def inner(q):
            out = f"{q}let q = &{cell() % x}.a;\n{q}if {small(y)} {{\n{q}  set q = &{cell() % y}.a;\n{q}}}\n"
            for _ in range(rng.choice([1, 2, 3])): out += rng.choice([write, kill, kill])(q)
            if rng.random() < 0.3: out += f"{q}for (z in 0_u64..2_u64) {{\n" + rng.choice([write, kill])(q + "  ") + f"{q}  set q^ = 4_u64;\n{q}}}\n"
            return out + f"{q}set q^ = 1_u64;\n"
        return guard(pad, x, inner)
    body = "  let pick = Pick(x: i, y: j);\n  let spare = Pick(x: 1_u64, y: k);\n  set hold^.cells[0_u64].a = 0_u64;\n  set cells^[0_u64].a = 0_u64;\n  let at = &pick;\n"
    body += f"  if {when(rng)} {{\n    set at = &{rng.choice(['hold^.one', 'spare', 'hold^.two'])};\n  }}\n"
    if rng.random() < 0.3: body += write("  ")
    body += fresh("  ")
    # Some guards that a proof of distinct indices needs.
    return types + RESET + subject("cells: &Array<Cell, 4>, hold: &Hold, n: u64, i: u64, j: u64, k: u64", "writes(cells), writes(hold)", bounds(rng) + [f"hold^.one.{a} != {b}" for a in "xy" for b in IDX if rng.random() < 0.3], body)
def rows(rng):
    """Callees whose rows name positions, runs and parts, given joined actuals."""
    callees = ["fn one(v: &Slots<u64, 8>, i: u64, j: u64) -> result: unit reads(v[i]), writes(v[j]) contract {\n  requires i < v^.len;\n  requires j < v^.len;\n} {\n  set v^[j] = v^[i];\n  return unit;\n}\n\n",
        "fn two(v: &Slots<u64, 8>, w: &Slots<u64, 8>, i: u64, j: u64) -> result: unit reads(v[i]), writes(w[j]) contract {\n  requires i < v^.len;\n  requires j < w^.len;\n} {\n  set w^[j] = v^[i];\n  return unit;\n}\n\n",
        "fn run(v: &Slots<u64, 8>, w: &Slots<u64, 8>, a: u64, b: u64, i: u64) -> result: unit reads(v[a..b]), writes(w[i]) contract {\n  requires a <= b;\n  requires b <= v^.len;\n  requires i < w^.len;\n} {\n  let part = &v^[a..b];\n  let size = part^.len;\n  set w^[i] = size;\n  return unit;\n}\n\n",
        "fn grow(v: &Slots<u64, 8>, w: &Slots<u64, 8>, i: u64) -> result: unit reads(w[i]), writes(v.next), writes(v.len) contract {\n  requires i < w^.len;\n  requires v^.len < 8_u64;\n} {\n  let kept = w^[i];\n  place_back(window: v, value: kept);\n  return unit;\n}\n\n",
        "fn put(first: &u64, second: &u64) -> result: unit writes(first), writes(second) {\n  set first^ = 1_u64;\n  set second^ = 2_u64;\n  return unit;\n}\n\n",
        "fn slice(first: &[u64], second: &[u64]) -> result: unit reads(first), writes(second) {\n  if 0_u64 < first^.len {\n    if 0_u64 < second^.len {\n      set second^[0_u64] = first^[0_u64];\n    }\n  }\n  return unit;\n}\n\n"]
    W = ["w0", "w1"]
    outer = "struct Wins {\n  w0: Slots<u64, 8>;\n  w1: Slots<u64, 8>;\n}\n\n"
    def window(): return f"wins^[{rng.choice(['x', 'y', '0_u64', '1_u64'])}].{rng.choice(W)}"
    def held(name): 
        out = f"  let {name} = &{window()};\n"
        for _ in range(rng.choice([0, 1, 1, 2])): out += f"  if {when(rng)} {{\n    set {name} = &{window()};\n  }}\n"
        return out
    def element(name): return f"{rng.choice(['p^', 'q^', window()])}[{rng.choice(IDX + ['0_u64', '1_u64'])}]"
    def span(): return f"{rng.choice(['p^', 'q^', window()])}[{rng.choice(['0_u64..1_u64', '1_u64..2_u64', '2_u64..2_u64', '0_u64..i', 'j..2_u64', 'i..2_u64'])}]"
    def win(): return rng.choice(["p", "q", "&" + window()])
    at = lambda: rng.choice(IDX + ["0_u64", "1_u64"])
    body = "  set wins^[0_u64].w0[0_u64] = 0_u64;\n" + held("p") + held("q")
    body += f"  let e = &{element('e')};\n  if {when(rng)} {{\n    set e = &{element('e')};\n  }}\n  let s = &{span()};\n  if {when(rng)} {{\n    set s = &{span()};\n  }}\n"
    calls = [lambda: f"one(v: {win()}, i: {at()}, j: {at()});", lambda: f"two(v: {win()}, w: {win()}, i: {at()}, j: {at()});", lambda: f"run(v: {win()}, w: {win()}, a: {rng.choice(['0_u64', 'j'])}, b: {rng.choice(['1_u64', '2_u64'])}, i: {at()});",
        lambda: f"grow(v: {win()}, w: {win()}, i: {at()});", lambda: f"put(first: e, second: &{element('e')});", lambda: f"slice(first: s, second: {rng.choice(['s', '&' + span()])});", lambda: "let gone = take_back(window: %s);" % win(), lambda: f"place_back(window: {win()}, value: 3_u64);"]
    for _ in range(rng.choice([1, 1, 2])): 
        line = rng.choice(calls)()
        if "gone" in line and "gone" in body: continue
        body += ("  " + line + "\n") if rng.random() < 0.7 else f"  for (z in 0_u64..1_u64) {{\n    {line}\n  }}\n"
    body += rng.choice(["  set e^ = 7_u64;\n", "", "  if 0_u64 < s^.len {\n    set s^[0_u64] = 5_u64;\n  }\n"])
    req = bounds(rng, limit=2, p=0.5) + ["x < 2_u64", "y < 2_u64"] + (["x != y"] if rng.random() < 0.5 else [])
    req += [f"{rng.choice([2, 3, 3, 3])}_u64 <= wins^[{a}].{w}.len" for a in ("0_u64", "1_u64", "x", "y") for w in W]
    req += [f"wins^[{a}].{w}.len < 8_u64" for a in ("0_u64", "1_u64", "x", "y") for w in W if rng.random() < 0.8]
    return "".join(callees) + outer + subject("wins: &Array<Wins, 2>, n: u64, i: u64, j: u64, k: u64, x: u64, y: u64", "writes(wins)", req, body)
def recursive(rng):
    """Recursive rows that leave out what a joined argument names."""
    F = ["f0", "f1", "f2"]
    types = "struct Leaf {\n  f0: u64;\n  f1: u64;\n  f2: u64;\n}\n\nstruct Tree {\n  f0: Leaf;\n  f1: Leaf;\n  f2: Leaf;\n  next: Option<Box<Tree>>;\n}\n\n"
    def joined(name, base, tail=""):
        out = f"  let {name} = &{base}.{rng.choice(F)}{tail};\n"
        for _ in range(rng.choice([1, 2])): out += f"  if {when(rng)} {{\n    set {name} = &{base}.{rng.choice(F)}{tail};\n  }}\n"
        return out
    def entries(root, deep):
        out = [f"{rng.choice(['writes', 'writes', 'writes', 'reads'])}({root}.{f}{'.' + rng.choice(F) if deep and rng.random() < 0.4 else ''})" for f in F if rng.random() < 0.6]
        if rng.random() < 0.3 and deep: out = [f"writes({root})"]
        return out
    ra, rb = entries("tree", True), entries("leaf", False)
    a = joined("leaf", "tree^") + "  if n > 0_u64 {\n    beta(leaf: leaf, tree: tree, n: n - 1_u64);\n  }\n"
    if rng.random() < 0.4: a += "  match tree^.next {\n    Some(value: child) => {\n      if n > 0_u64 {\n        alpha(tree: &child^.inner, n: n - 1_u64);\n      }\n    }\n    None() => {\n    }\n  }\n"
    b = joined("one", "leaf^") + "  set one^ = 1_u64;\n"
    b += rng.choice(["", "  if n > 0_u64 {\n    alpha(tree: tree, n: n - 1_u64);\n  }\n", joined("low", "tree^") + "  let seen = low^.f1;\n  if n > 0_u64 {\n    beta(leaf: low, tree: tree, n: n - 1_u64);\n  }\n"])
    row = lambda r: ", ".join(sorted(r, key=lambda e: e.split("(")[1])) or "pure"
    return types + f"fn alpha(tree: &Tree, n: u64) -> result: unit {row(ra)} {{\n{a}  return unit;\n}}\n\nfn beta(leaf: &Leaf, tree: &Tree, n: u64) -> result: unit {row(rb + entries('tree', False))} {{\n{b}  return unit;\n}}\n"
def states(rng):
    """Two targets of one statement that may be one object, and observations held below windows."""
    observe = "fn observe(value: &u64) -> result: u64 reads(value) contract {\n  requires held(value);\n} {\n  return value^;\n}\n\nfn watch(part: &[u64]) -> result: u64 reads(part) contract {\n  requires held(part);\n} {\n  return part^.len;\n}\n\n"
    ty = "struct State {\n  win: Slots<u64, 8>;\n  more: Slots<u64, 8>;\n  row: Array<Array<u64, 4>, 4>;\n  flag: u64;\n}\n\n"
    at = lambda: rng.choice(IDX + ["0_u64", "1_u64"])
    def leaf(s): return rng.choice([f"{s}^.win[{at()}]", f"{s}^.more[{at()}]", f"{s}^.row[{at()}][{at()}]", f"{s}^.row[{at()}][{at()}]", f"{s}^.flag"])
    def part(s): return rng.choice([f"{s}^.win[0_u64..1_u64]", f"{s}^.more[1_u64..2_u64]", f"{s}^.row[{at()}][1_u64..3_u64]", f"{s}^.row[{at()}][0_u64..1_u64]"])
    S = ["left", "right"] if rng.random() < 0.5 else ["left"]
    def event(pad):
        s = rng.choice(S)
        return pad + rng.choice([f"set {leaf(s)} = 1_u64;"] * 5 + [f"if {s}^.win.len < 8_u64 {{\n{pad}  place_back(window: &{s}^.win, value: 1_u64);\n{pad}}}", f"if 4_u64 < {s}^.more.len {{\n{pad}  let gone = take_back(window: &{s}^.more);\n{pad}}}", f"set {rng.choice(IDX)} = 1_u64;", f"set {s}^.row[{at()}] = array_filled::<u64, 4>(value: 1_u64);", "set q^ = 6_u64;"]) + "\n"
    pad = "      " if len(S) == 1 else "        "
    head = "  atomic left = &one^ {\n" if len(S) == 1 else rng.choice(["  atomic left = &one^, right = &two^ {\n", "  atomic left = &one^, right = &many^[i] {\n", "  atomic left = &many^[j], right = &many^[i] {\n"])
    inner = f"{pad}let q = &{leaf(S[0])};\n"
    for _ in range(rng.choice([1, 2])): inner += f"{pad}if {when(rng)} {{\n{pad}  set q = &{leaf(rng.choice(S))};\n{pad}}}\n"
    if rng.random() < 0.5: inner += event(pad)
    if rng.random() < 0.6: inner += f"{pad}let seen = observe(value: q);\n"
    else: inner += f"{pad}let r = &{part(S[0])};\n{pad}if {when(rng)} {{\n{pad}  set r = &{part(rng.choice(S))};\n{pad}}}\n{pad}let seen = watch(part: r);\n"
    for _ in range(rng.choice([1, 1, 2])): inner += event(pad)
    if "gone" in inner and inner.count("gone") > 1: inner = inner.replace("take_back", "take_back", 1)
    guards = "".join(f"{'  ' * (d + 2)}if 3_u64 < {s}^.win.len {{\n{'  ' * (d + 2)}  if 3_u64 < {s}^.more.len {{\n" for d, s in enumerate(S[:1]))
    if len(S) == 2: guards = "    if 3_u64 < left^.win.len {\n      if 3_u64 < left^.more.len {\n"; close = "      }\n    }\n"
    else: guards, close = "    if 3_u64 < left^.win.len {\n", "    }\n"
    if len(S) == 2: inner = inner.replace("right^.win[", "left^.win[").replace("right^.more[", "left^.more[")
    body = head + guards + inner + close + "  }\n"
    R = [r for r in ("one", "two", "many") if f"{r}^" in head]
    return ty + observe + subject("one: &Shared<State>, two: &Shared<State>, many: &Array<Shared<State>, 4>, n: u64, i: u64, j: u64, k: u64", ", ".join(f"reads({r})" for r in R) + " waits", bounds(rng), body)
if __name__ == "__main__":
    out, shard, count = sys.argv[1], sys.argv[2], int(sys.argv[3])
    os.makedirs(out, exist_ok=True)
    for family in (cursor, projected, rows, recursive, states):
        for i in range(count):
            rng = random.Random(f"{family.__name__}-{shard}-{i}")
            open(f"{out}/{family.__name__}--{shard}-{i}.wf", "w").write(family(rng) + MAIN)
