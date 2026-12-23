"""Temporary (#1765): random programs whose references name several joined places, one family for each rule."""
import os, random, sys
from pairs import BUMP, CELL, RESET, PUT, NODE, OBSERVE, FILL, MAIN

class Arena:
    """A random nest of structs and arrays over a leaf."""
    def __init__(self, rng, leaf, depth):
        self.rng, self.decls, self.count = rng, [], 0
        self.top = self.struct(leaf, depth)
    def struct(self, leaf, depth):
        kids = [self.make(leaf, depth - 1) for _ in range(1)] * 3 if depth > 1 else [(leaf, None)] * 3
        self.count += 1
        name = f"S{self.count}"
        self.decls.append(f"struct {name} {{\n" + "".join(f"  f{i}: {k[0]};\n" for i, k in enumerate(kids)) + "}\n\n")
        return name, ("struct", kids)
    def make(self, leaf, depth):
        if depth <= 0: return leaf, None
        if self.rng.random() < 0.55:
            ty, shape = self.make(leaf, depth - 1)
            return f"Array<{ty}, 4>", ("array", (ty, shape))
        return self.struct(leaf, depth)
    def text(self): return "".join(self.decls)

INDICES = [f"p{i}" for i in range(4)]
def step(rng, shape, wide, extra=()):
    if shape[0] == "struct":
        at = rng.randrange(3 if wide else 2)
        return f".f{at}", shape[1][at]
    index = rng.choice(INDICES + list(extra) + ["0_u64", "1_u64", "2_u64"])
    return f"[{index}]", shape[1]
def path(rng, node, extra=(), stop=0.0):
    text = ""
    while node[1] is not None and rng.random() >= stop:
        s, node = step(rng, node[1], True, extra)
        text += s
    return text, node
def descent(rng, name, base, node, pad, extra=(), tail=""):
    """A reference that takes one of several places, by levels or by whole paths."""
    lines, cond = [], lambda: f"n > {rng.randrange(6)}_u64"
    if rng.random() < 0.5:
        at, text = base, 0
        while node[1] is not None:
            ref = f"{name}{text}"
            arms = [step(rng, node[1], True, extra) for _ in range(rng.choice([1, 2, 2, 3]))]
            lines.append(f"let {ref} = &{at}{arms[0][0]};")
            for s, _ in arms[1:]:
                lines += [f"if {cond()} {{", f"  set {ref} = &{at}{s};", "}"]
            at, node, text = f"{ref}^", arms[0][1], text + 1
        lines.append(f"let {name} = &{at}{tail};")
    else:
        paths = [path(rng, node, extra)[0] for _ in range(rng.choice([2, 2, 3, 4]))]
        lines.append(f"let {name} = &{base}{paths[0]}{tail};")
        for p in paths[1:]:
            lines += [f"if {cond()} {{", f"  set {name} = &{base}{p}{tail};", "}"]
    return "".join(f"{pad}{line}\n" for line in lines)
def requires(rng, more=()):
    out = [f"{p} < 4_u64" for p in INDICES]
    for i in range(4):
        for j in range(i):
            if rng.random() < 0.55: out.append(f"{INDICES[j]} != {INDICES[i]}")
    for p in INDICES:
        for c in range(3):
            if rng.random() < 0.3: out.append(f"{p} != {c}_u64")
    return out + list(more)
PARAMS = "".join(f", {p}: u64" for p in INDICES)
def function(params, row, req, body, result="unit"):
    return f"fn subject({params}, n: u64{PARAMS}) -> result: unit {row} contract {{\n" + "".join(f"  requires {r};\n" for r in req) + f"}} {{\n{body}  return unit;\n}}\n"
def looped(rng, make):
    if rng.random() < 0.35:
        return "  for (k in 0_u64..4_u64) {\n" + make("    ", ("k",)) + "  }\n"
    return make("  ", ())

def ref2(rng):
    a = Arena(rng, "Cell", rng.choice([1, 2, 2, 3]))
    def make(pad, extra):
        p, node = path(rng, a.top, extra)
        return descent(rng, "q", "root^", a.top, pad, extra, ".a") + f"{pad}reset(cell: &root^{p});\n{pad}set q^ = 1_u64;\n"
    return CELL + a.text() + RESET + function(f"root: &{a.top[0]}", "writes(root)", requires(rng), looped(rng, make))
def eff2(rng):
    a = Arena(rng, "Cell", rng.choice([1, 2, 2, 3]))
    def make(pad, extra): return descent(rng, "q", "root^", a.top, pad, extra, ".a") + (f"{pad}set q^ = 1_u64;\n" if rng.random() < 0.3 else f"{pad}bump(value: q);\n")
    entries = set()
    for f in range(3):
        node, text = a.top[1][1][f], f"root.f{f}"
        if rng.random() < 0.25: continue
        if node[1] and node[1][0] == "struct" and rng.random() < 0.5:
            for g in range(3):
                if rng.random() < 0.8: entries.add(f"{text}.f{g}")
        elif node[1] and node[1][0] == "array" and rng.random() < 0.3:
            for g in range(3):
                if rng.random() < 0.7: entries.add(f"{text}[p{g}]")
        else: entries.add(text)
    row = ", ".join(f"writes({e})" for e in sorted(entries)) or "pure"
    return CELL + a.text() + BUMP + function(f"root: &{a.top[0]}", row, requires(rng), looped(rng, make))
def eff5(rng):
    a = Arena(rng, "Cell", rng.choice([1, 2, 2, 3]))
    def make(pad, extra):
        second = descent(rng, "r", "root^", a.top, pad, extra, rng.choice([".a", ".b"])) if rng.random() < 0.5 else ""
        other = "r" if second else "&root^" + path(rng, a.top, extra)[0] + ".a"
        return descent(rng, "q", "root^", a.top, pad, extra, ".a") + second + f"{pad}put(first: q, second: {other});\n"
    return CELL + a.text() + PUT + function(f"root: &{a.top[0]}", "writes(root)", requires(rng), looped(rng, make))
def op10(rng):
    windows, keeps = 2, rng.randrange(1, 4)
    # A write of the last element ends a reference below an element, and leaves one to an element to its bound.
    leaf, tail = rng.choice([("Cell", ".a"), ("u64", ""), ("u64", "")])
    touch = f"fn touch(window: &Slots<{leaf}, 8>) -> result: unit writes(window.last), writes(window.len) contract {{\n  requires {keeps}_u64 < window^.len;\n  ensures window^.len >= {keeps}_u64;\n}} {{\n  let gone = take_back(window: window);\n  return unit;\n}}\n\n"
    need = rng.randrange(1, 5)
    def make(pad, extra):
        texts = [f"root^.w{rng.randrange(windows)}[{rng.choice(INDICES)}]{tail}" for _ in range(rng.choice([2, 3, 4]))]
        out = "".join(f"{pad}let r{i} = &{text};\n" for i, text in enumerate(texts)) + f"{pad}let q = r0;\n"
        out += "".join(f"{pad}if n > {rng.randrange(6)}_u64 {{\n{pad}  set q = r{i};\n{pad}}}\n" for i in range(1, len(texts)))
        for _ in range(rng.choice([1, 1, 2])):
            w = rng.randrange(windows)
            if rng.random() < 0.7:
                out += f"{pad}touch(window: &root^.w{w});\n"
                continue
            out += pad + rng.choice([f"let gone{_} = take_back(window: &root^.w{w});", f"let gone{_} = take_back(window: &root^.w{w});", f"let gone{_} = remove_at(window: &root^.w{w}, index: 0_u64);", f"clear(window: &root^.w{w});"]) + "\n"
        return out + f"{pad}set q^ = 1_u64;\n"
    req = [f"{p} < {rng.randrange(1, need + 1)}_u64" for p in INDICES] + [f"{need + rng.randrange(1, 3)}_u64 < root^.w{w}.len" for w in range(windows)]
    return CELL + "struct W {\n" + "".join(f"  w{w}: Slots<{leaf}, 8>;\n" for w in range(windows)) + "}\n\n" + touch + function("root: &W", "writes(root)", req, make("  ", ()))
def op11(rng):
    def place(): return rng.choice(["rows^", "more^"]) + f"[{rng.choice(INDICES)}]"
    def make(pad, extra):
        out = f"{pad}let q = &{place()};\n"
        for _ in range(rng.choice([1, 2])):
            at = place()
            out += f"{pad}match {at}.next {{\n{pad}  Some(value: child) => {{\n{pad}    set q = &child^.inner;\n{pad}  }}\n{pad}  None() => {{\n{pad}  }}\n{pad}}}\n"
        if rng.random() < 0.5: return out + f"{pad}swap(first: &{place()}, second: q);\n"
        return out + f"{pad}let r = &{place()};\n{pad}if n > 2_u64 {{\n{pad}  set r = &{place()};\n{pad}}}\n{pad}swap(first: q, second: r);\n"
    body = looped(rng, make)
    used = [r for r in ("rows", "more") if f"{r}^" in body.split("swap")[1] or f"&{r}^" in body or f"match {r}^" in body]
    return NODE + function("rows: &Array<Node, 4>, more: &Array<Node, 4>", ", ".join(f"writes({r})" for r in used), requires(rng), body)
def share2(rng):
    a = Arena(rng, "Shared<u64>", rng.choice([1, 2, 2, 3]))
    pad = "  "
    second = descent(rng, "r", "root^", a.top, pad) if rng.random() < 0.6 else ""
    other = "r^" if second else "root^" + path(rng, a.top)[0]
    body = descent(rng, "q", "root^", a.top, pad) + second + f"  atomic source = &q^, target = &{other} {{\n    set target^ = target^ +wrap source^;\n  }}\n"
    return a.text() + function(f"root: &{a.top[0]}", "reads(root) waits", requires(rng), body)
def hold1(rng):
    a = Arena(rng, "u64", rng.choice([1, 2, 2, 3]))
    pad = "    "
    def write():
        if rng.random() < 0.3:
            return f"{pad}for (k in {rng.randrange(3)}_u64..4_u64) {{\n{pad}  set current^{path(rng, a.top, ('k', 'k'))[0]} = 7_u64;\n{pad}}}\n"
        return f"{pad}set current^{path(rng, a.top)[0]} = 7_u64;\n"
    body = "  atomic current = &state^ {\n" + (write() if rng.random() < 0.5 else "") + descent(rng, "q", "current^", a.top, pad) + f"{pad}let seen = observe(value: q);\n" + write() + "  }\n"
    return a.text() + OBSERVE + function(f"state: &Shared<{a.top[0]}>", "reads(state) waits", requires(rng), body)

def keys(rng):
    """References to entries that follow one of several joined key sets."""
    def place(extra=()): return "sets^.spare" if rng.random() < 0.15 else f"sets^.w{rng.randrange(2)}[{rng.choice(INDICES + list(extra))}]"
    def event(pad):
        roll = rng.random()
        if roll < 0.15: return f"{pad}clear(window: &sets^.w{rng.randrange(2)});\n"
        return f"{pad}key_set_insert(keys: &{place()}, key: &names[0_u64..1_u64]);\n"
    def make(pad, extra):
        count = rng.choice([2, 2, 3, 4])
        out = "".join(f"{pad}let s{i} = &{place()};\n" for i in range(count)) + f"{pad}let q = &m^[s0^];\n"
        for i in range(1, count):
            out += f"{pad}if n > {rng.randrange(6)}_u64 {{\n{pad}  set q = &m^[s{i}^];\n{pad}}}\n"
        roll = rng.random()
        if roll < 0.35: return out + event(pad) + f"{pad}let seen = q^.len;\n"
        if roll < 0.7: return out + f"{pad}let seen = fill(entries: q, keys: &{place()});\n"
        return out + f"{pad}if 0_u64 < q^.len {{\n{pad}  let slot = &q^[0_u64];\n" + event(pad + "  ") + f"{pad}  match slot^ {{\n{pad}    Some(value: byte) => {{\n{pad}      let seen = byte^;\n{pad}    }}\n{pad}    None() => {{\n{pad}    }}\n{pad}  }}\n{pad}}}\n"
    return FILL + "struct Sets {\n  w0: Slots<KeySet, 8>;\n  w1: Slots<KeySet, 8>;\n  spare: KeySet;\n}\n\n" + function("m: &ConcurrentHashMap<u8>, sets: &Sets", "reads(m), writes(sets)", requires(rng, [f"4_u64 < sets^.w{w}.len" for w in range(2)]), looped(rng, make))

def payload(rng):
    """A payload selected again inside an arm, through the matched reference or an alias of it."""
    a = Arena(rng, "Option<u64>", rng.choice([1, 2, 2, 3]))
    def event(pad):
        roll = rng.random()
        if roll < 0.3: return f"{pad}set {rng.choice(INDICES)} = {rng.randrange(4)}_u64;\n"
        if roll < 0.5: return f"{pad}if n > {rng.randrange(6)}_u64 {{\n{pad}  set {rng.choice(INDICES)} = {rng.randrange(4)}_u64;\n{pad}}}\n"
        if roll < 0.6: return f"{pad}set q = r;\n"
        if roll < 0.7: return f"{pad}if n > {rng.randrange(6)}_u64 {{\n{pad}  set {rng.choice('qr')} = {rng.choice('qr')};\n{pad}}}\n"
        if roll < 0.8: return f"{pad}set {rng.choice('qr')} = &root^{path(rng, a.top)[0]};\n"
        if roll < 0.9: return f"{pad}set root^{path(rng, a.top)[0]} = None<u64>();\n"
        return f"{pad}for (z in 0_u64..2_u64) {{\n{pad}  set {rng.choice(INDICES)} = z;\n{pad}}}\n"
    def some(pad, count): return "".join(event(pad) for _ in range(rng.randrange(count)))
    def make(pad, extra):
        out = descent(rng, "q", "root^", a.top, pad, extra) + f"{pad}let r = q;\n" + some(pad, 3)
        use = f"{pad}    let v = &{rng.choice('qr')}^.Some.value;\n"
        if rng.random() < 0.3: use = f"{pad}    for (y in 0_u64..2_u64) {{\n" + some(pad + "      ", 2) + use.replace(pad + "    let", pad + "      let") + f"{pad}      set v^ = 1_u64;\n{pad}    }}\n"
        else: use += f"{pad}    set v^ = 1_u64;\n"
        return out + f"{pad}match {rng.choice(['q^', '&q^', 'r^'])} {{\n{pad}  None() => {{\n{pad}  }}\n{pad}  Some(..) => {{\n" + some(pad + "    ", 3) + use + f"{pad}  }}\n{pad}}}\n"
    return a.text() + function(f"root: &{a.top[0]}", "writes(root)", requires(rng), looped(rng, make))
def rewrite(rng):
    """A write the row does not name, sometimes as an index parameter lost the value its row names."""
    a = Arena(rng, "Array<u64, 2>", rng.choice([2, 2, 3]))
    lost = "".join(f"  set {p} = {rng.randrange(4)}_u64;\n" for p in INDICES if rng.random() < 0.4)
    names = []
    def rows(node, text, deep):
        if node[1] is None or (deep and rng.random() < 0.3):
            if rng.random() < 0.85: names.append(text)
        elif node[1][0] == "struct":
            for f in range(3): rows(node[1][1][f], f"{text}.f{f}", True)
        else:
            for p in INDICES:
                if rng.random() < 0.8: rows(node[1][1], f"{text}[{p}]", True)
    rows(a.top, "root", False)
    def make(pad, extra):
        out = descent(rng, "q", "root^", a.top, pad, extra)
        kind = rng.randrange(4)
        if kind == 0: return out + f"{pad}set q^[0_u64] = 1_u64;\n"
        if kind == 1: return out + f"{pad}let run = &q^[0_u64..1_u64];\n{pad}set run^[0_u64] = 1_u64;\n"
        if kind == 2: return out + f"{pad}let one = &q^[1_u64];\n{pad}bump(value: one);\n"
        return out + f"{pad}let one = &q^[1_u64];\n{pad}set one^ = 1_u64;\n"
    row = ", ".join(f"writes({name})" for name in names) or "pure"
    return a.text() + BUMP + function(f"root: &{a.top[0]}", row, requires(rng), lost + looped(rng, make))

if __name__ == "__main__":
    out, count = sys.argv[1], int(sys.argv[2])
    os.makedirs(out, exist_ok=True)
    for family in (ref2, eff2, eff5, op10, op11, share2, hold1, keys, payload, rewrite):
        for i in range(3 * count if family is op10 else count):
            rng = random.Random(f"{family.__name__}-{i}")
            open(f"{out}/{family.__name__}-{i}.wf", "w").write(family(rng) + MAIN)
