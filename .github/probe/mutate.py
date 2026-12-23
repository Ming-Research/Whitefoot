"""Temporary (#1765): the repository's own programs with joins, rounds, aliases and other operands put in at random."""
import glob, os, random, re, sys
PICK = "\nfn choose_some(n: u64) -> result: Bool pure {\n  return n == 3_u64;\n}\n"
REF = re.compile(r"^( *)let (\w+) = (&.+);$")
ALIAS = re.compile(r"^( *)let (\w+) = (\w+);$")
SIMPLE = re.compile(r"^( +)(set |[a-z_:]+\(|let \w+ = ).*;$")
HEAD = re.compile(r"^fn ")
def functions(lines):
    out, at = [], None
    for i, line in enumerate(lines):
        if HEAD.match(line): at = i
        if line == "}" and at is not None: out.append((at, i)); at = None
    return out
class Program:
    def __init__(self, rng, text):
        self.rng, self.lines, self.n = rng, text.rstrip("\n").split("\n"), 0
    def cond(self, pad):
        self.n += 1
        return [f"{pad}let when_{self.n} = choose_some(n: {self.n % 5}_u64);"], f"when_{self.n}"
    def body(self):
        found = [f for f in functions(self.lines) if any("&" in l or re.search(r"\w\^", l) for l in self.lines[f[0]:f[1]])]
        return self.rng.choice(found) if found else None
    def names(self, lo, hi):
        text = "\n".join(self.lines[lo:hi])
        return sorted(set(re.findall(r"\blet (\w+) =", text)) | set(re.findall(r"[(,] ?(\w+): u64", self.lines[lo])) | set(re.findall(r"\((\w+) in ", text)))
    def refs(self, lo, hi):
        text = "\n".join(self.lines[lo:hi])
        found = re.findall(r"(?<!: )&\w[\w^.\[\]]*(?:\[[^\[\];]*\])?[\w^.]*", text)
        names = [m[2] for l in self.lines[lo:hi] for m in [REF.match(l)] if m] + re.findall(r"(\w+): &", self.lines[lo])
        return sorted(set(found)), names
    def vary(self, expr, lo, hi):
        """Another place much like `expr`."""
        rng, text = self.rng, "\n".join(self.lines)
        parts = list(re.finditer(r"\[([^\[\]]+)\]|\.(\w+)|^&(\w+)", expr))
        if not parts: return expr
        part = rng.choice(parts)
        if part[1]:
            if ".." in part[1]:
                a, b = part[1].split("..", 1)
                new = rng.choice([f"0_u64..{b}", f"{a}..{a}", f"0_u64..1_u64", f"1_u64..2_u64"])
            else: new = rng.choice(["0_u64", "1_u64", "2_u64"] + self.names(lo, hi))
            return expr[:part.start(1)] + new + expr[part.end(1):]
        if part[2]:
            fields = sorted(set(re.findall(r"^  (?:readonly )?(\w+): ", text, re.M)))
            return expr[:part.start(2)] + rng.choice(fields or [part[2]]) + expr[part.end(2):]
        roots = sorted(set(re.findall(r"(\w+): &", self.lines[lo])) | set(self.names(lo, hi)))
        return expr[:part.start(3)] + rng.choice(roots or [part[3]]) + expr[part.end(3):]
    def join(self, lo, hi):
        spots = [(i, m) for i in range(lo, hi) for m in [REF.match(self.lines[i]) or ALIAS.match(self.lines[i])] if m]
        if not spots: return
        i, m = self.rng.choice(spots)
        pad, name, expr = m[1], m[2], m[3]
        found, names = self.refs(lo, i)
        out = []
        for _ in range(self.rng.choice([1, 1, 2, 3])):
            other = self.vary(expr, lo, i) if expr[0] == "&" and self.rng.random() < 0.7 else self.rng.choice([*found, *names, expr])
            head, c = self.cond(pad)
            out += head + [f"{pad}if {c} {{", f"{pad}  set {name} = {other};", f"{pad}}}"]
        self.lines[i + 1:i + 1] = out
    def lift(self, lo, hi):
        """A borrow inside a call through a joined local reference instead."""
        spots = [i for i in range(lo + 1, hi) if re.match(r"^ +(let \w+ = |set [^=]+ = )?[\w:]+\(.*&", self.lines[i]) and self.lines[i].endswith(";")]
        if not spots: return self.join(lo, hi)
        i = self.rng.choice(spots)
        line = self.lines[i]
        found = list(re.finditer(r": (&\w[\w^.]*(?:\[[^\[\]]*\][\w^.]*)*)(?=[,)])", line))
        if not found: return self.join(lo, hi)
        m, pad = self.rng.choice(found), re.match(" *", line)[0]
        self.n += 1
        name = f"lifted_{self.n}"
        self.lines[i] = line[:m.start(1)] + name + line[m.end(1):]
        out = [f"{pad}let {name} = {m[1]};"]
        for _ in range(self.rng.choice([1, 1, 2])):
            head, c = self.cond(pad)
            out += head + [f"{pad}if {c} {{", f"{pad}  set {name} = {self.vary(m[1], lo, i)};", f"{pad}}}"]
        self.lines[i:i] = out
    def simple(self, lo, hi, lets=False):
        spots = [i for i in range(lo + 1, hi) for m in [SIMPLE.match(self.lines[i])] if m and (lets or m[2] != "let " and not m[2].startswith("let"))]
        return self.rng.choice(spots) if spots else None
    def wrap(self, lo, hi):
        i = self.simple(lo, hi)
        if i is None: return
        pad = re.match(" *", self.lines[i])[0]
        if self.rng.random() < 0.5:
            head, c = self.cond(pad)
            head.append(f"{pad}if {c} {{")
        else:
            self.n += 1
            head = [f"{pad}for (round_{self.n} in 0_u64..2_u64) {{"]
        self.lines[i:i + 1] = head + ["  " + self.lines[i], f"{pad}}}"]
    def turn(self, lo, hi):
        """The statements after a reference's formation in a round that rebinds it."""
        spots = [(i, m) for i in range(lo, hi) for m in [REF.match(self.lines[i])] if m]
        if not spots: return
        i, m = self.rng.choice(spots)
        end = i + 1
        while end < hi and self.lines[end].startswith(m[1]) and not re.match(rf"^{m[1]}(return|let|\}})", self.lines[end]): end += 1
        found, names = self.refs(lo, i + 1)
        self.n += 1
        back = f"{m[1]}  set {m[2]} = {self.rng.choice([self.vary(m[3], lo, i), *names])};"
        inner = ["  " + l for l in self.lines[i + 1:end]]
        self.lines[i + 1:end] = [f"{m[1]}for (round_{self.n} in 0_u64..2_u64) {{"] + (inner + [back] if self.rng.random() < 0.6 else [back] + inner) + [f"{m[1]}}}"]
    def move(self, lo, hi):
        i, j = self.simple(lo, hi), self.simple(lo, hi, True)
        if i is None or j is None: return
        line = re.match(" *", self.lines[j])[0] + self.lines[i].strip()
        keep = self.rng.random() < 0.5
        self.lines[j:j] = [line]
        if not keep: del self.lines[i + (j <= i)]
    def index(self, lo, hi):
        spots = [(i, m) for i in range(lo + 1, hi) for m in re.finditer(r"\[(\w+)\]", self.lines[i])]
        if not spots: return
        i, m = self.rng.choice(spots)
        new = self.rng.choice(["0_u64", "1_u64"] + self.names(lo, hi))
        self.lines[i] = self.lines[i][:m.start(1)] + new + self.lines[i][m.end(1):]
    def require(self, lo, hi):
        spots = [i for i in range(lo, hi) if self.lines[i].startswith("  requires ")]
        if spots and sum(1 for i in spots) > 1: del self.lines[self.rng.choice(spots)]
    def rewrite(self, lo, hi):
        names = re.findall(r"[(,] ?(\w+): u64", self.lines[lo]) + re.findall(r"^ +let (\w+) = \d+_u64;", "\n".join(self.lines[lo:hi]), re.M)
        j = self.simple(lo, hi, True)
        if names and j is not None: self.lines[j:j] = [f"{re.match(' *', self.lines[j])[0]}set {self.rng.choice(names)} = {self.rng.randrange(3)}_u64;"]
    def alias(self, lo, hi):
        spots = [(i, m) for i in range(lo, hi) for m in [REF.match(self.lines[i])] if m]
        if not spots: return
        i, m = self.rng.choice(spots)
        self.n += 1
        for at in range(i + 1, hi):
            if self.rng.random() < 0.5: self.lines[at] = re.sub(rf"\b{m[2]}\b(?!:)", f"alias_{self.n}", self.lines[at])
        self.lines[i + 1:i + 1] = [f"{m[1]}let alias_{self.n} = {m[2]};"]
def mutant(rng, text):
    p = Program(rng, text)
    kinds = [p.join] * 6 + [p.lift] * 5 + [p.turn] * 3 + [p.wrap, p.wrap, p.move, p.move, p.index, p.require, p.rewrite, p.alias, p.alias]
    for _ in range(rng.choice([1, 2, 2, 3, 4])):
        f = p.body()
        if f is None: break
        rng.choice(kinds)(*f)
    text = "\n".join(p.lines) + "\n"
    return text + (PICK if p.n else "")
if __name__ == "__main__":
    repo, out, shard, count = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4])
    os.makedirs(out, exist_ok=True)
    seeds = []
    for path in sorted(glob.glob(f"{repo}/tests/conformance/cases/*.wf") + glob.glob(f"{repo}/tests/programs/*.wf")):
        text = open(path).read()
        if text.count("\n") < 220 and any(REF.match(l) or re.search(r": &\w", l) for l in text.split("\n")):
            weight = 6 if re.match(r"(ref|eff5|op1[012]|hold|share|own7|win|set|eff2|range|ent5|fn10|par)", os.path.basename(path)) else 1
            seeds += [path] * weight
    print(len(set(seeds)), "seeds")
    for i in range(count):
        rng = random.Random(f"{shard}-{i}")
        path = rng.choice(seeds)
        open(f"{out}/{os.path.basename(path)[:-3]}--{shard}-{i}.wf", "w").write(mutant(rng, open(path).read()))
