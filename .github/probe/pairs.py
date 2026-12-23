"""Temporary (#1765): small accepted and rejected sources whose failing pair is not the first arm."""
import sys, os
CELL = "struct Cell {\n  a: u64;\n  b: u64;\n}\n\n"
ROW = CELL + "struct Row {\n  left: Cell;\n  right: Cell;\n  other: Cell;\n}\n\n"
RESET = "fn reset(cell: &Cell) -> result: unit writes(cell) {\n  set cell^.a = 0_u64;\n  return unit;\n}\n\n"
BUMP = "fn bump(value: &u64) -> result: unit writes(value) {\n  set value^ = 1_u64;\n  return unit;\n}\n\n"
PUT = "fn put(first: &u64, second: &u64) -> result: unit writes(first), writes(second) {\n  set first^ = 1_u64;\n  set second^ = 2_u64;\n  return unit;\n}\n\n"
OBSERVE = "fn observe(value: &u64) -> result: u64 reads(value) contract {\n  requires held(value);\n} {\n  return value^;\n}\n\n"
NODE = "struct Node {\n  value: u64;\n  next: Option<Box<Node>>;\n}\n\n"
MAIN = "\nfn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}\n"
def pick(first, second, pad="  "):
    return f"{pad}let chosen = {first};\n{pad}let other = {second};\n{pad}if n > 0_u64 {{\n{pad}  set chosen = other;\n{pad}}}\n"
def fn(name, params, row, requires, body):
    c = " contract {\n" + "".join(f"  requires {r};\n" for r in requires) + "}" if requires else ""
    return f"fn {name}({params}) -> result: unit {row}{c} {{\n{body}  return unit;\n}}\n"
B = ["i < 4_u64", "j < 4_u64", "k < 4_u64"]
P = {}
def pair(name, make, good, bad):
    P[name + "-accepted"] = make(good) + MAIN
    P[name + "-rejected"] = make(bad) + MAIN
pair("ref2-fields", lambda f: ROW + RESET + fn("keep", "row: &Row, n: u64", "writes(row)", [],
     pick("&row^.left.a", "&row^.right.a") + f"  reset(cell: &row^.{f});\n  set chosen^ = 1_u64;\n"), "other", "right")
pair("ref2-indices", lambda r: CELL + RESET + fn("keep", "cells: &Array<Cell, 4>, n: u64, i: u64, j: u64, k: u64", "writes(cells)", B + r,
     pick("&cells^[i].a", "&cells^[j].a") + "  reset(cell: &cells^[k]);\n  set chosen^ = 1_u64;\n"), ["i != k", "j != k"], ["i != k"])
TRIM = "fn trim(window: &Slots<u64, 8>) -> result: unit writes(window.last), writes(window.len) contract {\n  requires 2_u64 < window^.len;\n  ensures window^.len >= 2_u64;\n} {\n  let last = take_back(window: window);\n  return unit;\n}\n\n"
pair("op10-window", lambda b: TRIM + fn("shrink", "window: &Slots<u64, 8>, n: u64, i: u64, j: u64", "writes(window)", ["2_u64 < window^.len", "i < 1_u64", f"j < {b}_u64"],
     pick("&window^[i]", "&window^[j]") + "  trim(window: window);\n  set chosen^ = 1_u64;\n"), 2, 3)
pair("eff2-row", lambda r: ROW + BUMP + fn("store", "row: &Row, n: u64", r, [],
     pick("&row^.left.a", "&row^.right.a") + "  bump(value: chosen);\n"), "writes(row.left), writes(row.right)", "writes(row.left)")
pair("eff5-fields", lambda f: ROW + PUT + fn("both", "row: &Row, n: u64", "writes(row)", [],
     pick("&row^.left.a", "&row^.right.a") + f"  put(first: chosen, second: &row^.{f}.a);\n"), "other", "right")
pair("eff5-indices", lambda r: PUT + fn("both", "cells: &Array<u64, 4>, n: u64, i: u64, j: u64, k: u64", "writes(cells)", B + r,
     pick("&cells^[i]", "&cells^[j]") + "  put(first: chosen, second: &cells^[k]);\n"), ["i != k", "j != k"], ["i != k"])
DOWN = "  let chosen = spare;\n  match %s.next {\n    Some(value: child) => {\n      set chosen = &child^.inner;\n    }\n    None() => {\n    }\n  }\n"
pair("op11-ancestor", lambda f: NODE + fn("exchange", "root: &Node, spare: &Node, third: &Node", "writes(root), writes(spare), writes(third)", [],
     "  set third^.value = 0_u64;\n" + DOWN % "root^" + f"  swap(first: {f}, second: chosen);\n"), "third", "root")
pair("op11-indices", lambda r: NODE + fn("exchange", "rows: &Array<Node, 4>, spare: &Node, j: u64, k: u64", "writes(rows), writes(spare)", B[1:] + r,
     DOWN % "rows^[j]" + "  swap(first: &rows^[k], second: chosen);\n"), ["j != k"], [])
ATOMIC = "  atomic source = &chosen^, target = &shards^[%s] {\n    set target^ = target^ +wrap source^;\n  }\n"
pair("share2-indices", lambda r: fn("pour", "shards: &Array<Shared<u64>, 4>, n: u64, i: u64, j: u64, k: u64", "reads(shards) waits", B + r,
     pick("&shards^[i]", "&shards^[j]") + ATOMIC % "k"), ["i != k", "j != k"], ["i != k"])
pair("share2-same", lambda k: fn("pour", "shards: &Array<Shared<u64>, 4>, n: u64, i: u64, j: u64, k: u64", "reads(shards) waits", B + ["i != j", "i != k", "j != k"],
     pick("&shards^[i]", "&shards^[j]") + ATOMIC % k), "k", "j")
def held(ty, params, requires, first, second, write):
    return OBSERVE + fn("sample", f"state: &Shared<{ty}>, n: u64{params}", "reads(state) waits", requires,
        "  atomic current = &state^ {\n" + pick(first, second, "    ") + "    let seen = observe(value: chosen);\n" + write + "  }\n")
pair("hold1-fields", lambda f: ROW + held("Row", "", [], "&current^.left.a", "&current^.right.a", f"    set current^.{f}.a = seen;\n"), "other", "right")
pair("hold1-indices", lambda r: held("Array<u64, 4>", ", i: u64, j: u64, k: u64", B + r, "&current^[i]", "&current^[j]", "    set current^[k] = seen;\n"), ["i != k", "j != k"], ["i != k"])
pair("hold1-loop", lambda s: held("Array<u64, 4>", "", [], "&current^[0_u64]", "&current^[1_u64]", f"    for (at in {s}_u64..4_u64) {{\n      set current^[at] = seen;\n    }}\n"), 2, 1)
LOCAL = ("  for (at in 0_u64..4_u64) {\n    let spare = Cell(a: 0_u64, b: 0_u64);\n    let chosen = &cells^[i].a;\n    if at > n {\n      set chosen = &spare.a;\n    }\n    let k = at;\n%s  }\n")
def local(guard):
    use = ["reset(cell: &cells^[k]);", "set chosen^ = 1_u64;"]
    if True:
        body = f"    if k != {'i' if guard else 'n'} {{\n" + "".join(f"      {u}\n" for u in use) + "    }\n"
    else:
        body = "".join(f"    {u}\n" for u in use)
    return CELL + RESET + fn("walk", "cells: &Array<Cell, 4>, n: u64, i: u64", "writes(cells)", B[:1], LOCAL % body)
pair("ref2-local", local, True, False)
NAMES = "const names: Array<u8, 2> =[97_u8, 98_u8];\n\n"
FILL = NAMES + "fn fill(entries: &Entries<u8>, keys: &KeySet) -> result: u64 reads(entries), writes(keys) {\n  key_set_insert(keys: keys, key: &names[0_u64..1_u64]);\n  return entries^.len;\n}\n\n"
def keyed(prelude, use):
    return lambda r: prelude + fn("choose", "m: &ConcurrentHashMap<u8>, sets: &Slots<KeySet, 4>, n: u64, i: u64, j: u64, k: u64", "reads(m), writes(sets)",
        [f"{p} < sets^.len" for p in "ijk"] + r, "  let one = &sets^[i];\n  let two = &sets^[j];\n" + pick("&m^[one^]", "&m^[two^]") + use)
pair("ref2-keys", keyed(NAMES, "  key_set_insert(keys: &sets^[k], key: &names[0_u64..1_u64]);\n  let seen = chosen^.len;\n"), ["i != k", "j != k"], ["i != k"])
pair("eff5-keys", keyed(FILL, "  let seen = fill(entries: chosen, keys: &sets^[k]);\n"), ["i != k", "j != k"], ["i != k"])
if __name__ == "__main__":
    os.makedirs(sys.argv[1], exist_ok=True)
    for name, text in P.items():
        open(os.path.join(sys.argv[1], name + ".wf"), "w").write(text)
