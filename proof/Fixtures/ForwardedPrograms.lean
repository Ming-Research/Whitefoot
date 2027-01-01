import Fixtures.ProgramStates

/-!
# Whole programs that forward a window under a partial row (#2292)

The verdicts expected here are the compiler's on the same text (`--check`).
Each program is read from its text alone.
Each control weakens one clause, and the refusal is to be at the call or the
return that needs it.

The last part asks one question of the parameter's own length and of the
forwarded one. Both read one measure of one version, so by STATE-6 every
judgment of a clause answers alike, whichever of the two spells it.
-/

namespace Kernel.ReadProgram.Fixtures

open Kernel.Modules.Fixtures.Forms (demand)
open Kernel.ObligationProblem (derivesHeld)

/-- Each form of a requirement over the length alone. -/
private def domains := "fn gap(w: &Slots<u64, 4>) -> n: u64 reads(w.len) contract {
  requires w^.len -defined 2_u64;
} {
  return w^.len;
}

fn least(w: &Slots<u64, 4>) -> n: u64 reads(w.len) contract {
  requires imin(w^.len, 3_u64) < 2_u64;
} {
  return w^.len;
}

fn parity(w: &Slots<u64, 4>) -> n: u64 reads(w.len) contract {
  requires iand(w^.len, 1_u64) == 0_u64;
} {
  return w^.len;
}

fn either(w: &Slots<u64, 4>) -> n: u64 reads(w.len) contract {
  requires bor(w^.len == 0_u64, w^.len == 2_u64);
} {
  return w^.len;
}

fn scaled(w: &Slots<u64, 4>) -> n: u64 reads(w.len) contract {
  requires 2_u64 * w^.len <= 5_u64;
} {
  return w^.len;
}

fn every(w: &Slots<u64, 4>, q: &Array<u64, 4>) -> n: u64 reads(w.len), reads(q) contract {
  requires forall small(k in 0_u64..w^.len): q^[k] < 5_u64;
} {
  let a = q^[0_u64];
  return w^.len;
}

fn below(w: &Slots<u64, 4>, q: &Array<u64, 4>) -> n: u64 reads(w.len), reads(q) contract {
  requires forall small(k in 0_u64..4_u64) when k < w^.len: q^[k] < 5_u64;
} {
  let a = q^[0_u64];
  return w^.len;
}

fn by_gap(p: &Slots<u64, 4>) -> n: u64 reads(p.len) contract {
  requires p^.len -defined 2_u64;
} {
  let n = gap(w: p);
  return n;
}

fn by_least(p: &Slots<u64, 4>) -> n: u64 reads(p.len) contract {
  requires imin(p^.len, 3_u64) < 2_u64;
} {
  let n = least(w: p);
  return n;
}

fn by_parity(p: &Slots<u64, 4>) -> n: u64 reads(p.len) contract {
  requires iand(p^.len, 1_u64) == 0_u64;
} {
  let n = parity(w: p);
  return n;
}

fn by_either(p: &Slots<u64, 4>) -> n: u64 reads(p.len) contract {
  requires bor(p^.len == 0_u64, p^.len == 2_u64);
} {
  let n = either(w: p);
  return n;
}

fn by_scaled(p: &Slots<u64, 4>) -> n: u64 reads(p.len) contract {
  requires 2_u64 * p^.len <= 5_u64;
} {
  let n = scaled(w: p);
  return n;
}

fn by_every(p: &Slots<u64, 4>, q: &Array<u64, 4>) -> n: u64 reads(p.len), reads(q) contract {
  requires forall small(k in 0_u64..p^.len): q^[k] < 5_u64;
} {
  let n = every(w: p, q: q);
  return n;
}

fn by_below(p: &Slots<u64, 4>, q: &Array<u64, 4>) -> n: u64 reads(p.len), reads(q) contract {
  requires forall small(k in 0_u64..4_u64) when k < p^.len: q^[k] < 5_u64;
} {
  let n = below(w: p, q: q);
  return n;
}

fn main() -> result: unit pure {
  return unit;
}
"

/-- Calls of the table's rows, with two windows and with two writes in turn. -/
private def windows := "fn join(d: &Slots<u64, 4>, s: &Slots<u64, 4>) -> result: unit writes(d.free), writes(d.len), writes(s.filled), writes(s.len) contract {
  requires s^.len <= d^.cap - d^.len;
  ensures d^.len >= entry(s)^.len;
  ensures s^.len == 0_u64;
} {
  append(destination: d, source: s);
  return unit;
}

fn part(s: &Slots<u64, 4>, i: u64, d: &Slots<u64, 4>) -> result: unit writes(s.filled), writes(s.len), writes(d.free), writes(d.len) contract {
  requires i <= s^.len;
  requires s^.len - i <= d^.cap - d^.len;
  ensures s^.len == i;
  ensures d^.len >= entry(d)^.len;
} {
  split_off(source: s, index: i, destination: d);
  return unit;
}

fn reset(p: &Slots<u64, 4>) -> result: unit writes(p.filled), writes(p.len) contract {
  ensures p^.len == 0_u64;
  ensures p^.cap == entry(p)^.cap;
} {
  clear(window: p);
  return unit;
}

fn front(p: &Slots<u64, 4>) -> made: u64 writes(p.filled), writes(p.len), writes(p.next) contract {
  requires p^.len > 0_u64;
  ensures p^.len == entry(p)^.len;
} {
  let x = remove_at(window: p, index: 0_u64);
  insert_at(window: p, index: 0_u64, value: 5_u64);
  return x;
}

fn twice(p: &Slots<u64, 4>) -> made: u64 writes(p.last), writes(p.len) contract {
  requires p^.len >= 2_u64;
  ensures p^.len + 2_u64 == entry(p)^.len;
} {
  let x = take_back(window: p);
  let y = take_back(window: p);
  return y;
}

fn ring(p: &Ring<u64, 4>) -> made: u64 writes(p.last), writes(p.len) contract {
  requires p^.len >= 1_u64;
  ensures p^.len + 1_u64 == entry(p)^.len;
  ensures p^.head == entry(p)^.head;
} {
  let x = take_back(window: p);
  return x;
}

fn main() -> result: unit pure {
  return unit;
}
"

/-- Other ways to pass the window on. -/
private def references := "struct Stack {
  slots: Slots<u64, 4>;
  count: u64;
}

fn copied(p: &Slots<u64, 4>) -> made: u64 writes(p.last), writes(p.len) contract {
  requires p^.len > 0_u64;
  ensures p^.len + 1_u64 == entry(p)^.len;
} {
  let r = &p^;
  let x = take_back(window: r);
  return x;
}

fn chosen(c: u64, p: &Slots<u64, 4>, q: &Slots<u64, 4>) -> made: u64 writes(p.last), writes(p.len), writes(q.last), writes(q.len) contract {
  requires p^.len > 0_u64;
  requires q^.len > 0_u64;
} {
  let r = &p^;
  if c == 0_u64 {
    set r = &q^;
  }
  let x = take_back(window: r);
  return x;
}

fn branch(c: u64, p: &Slots<u64, 4>) -> made: u64 writes(p.last), writes(p.len) contract {
  requires p^.len > 1_u64;
} {
  if c == 0_u64 {
    let x = take_back(window: p);
  }
  let y = take_back(window: p);
  return y;
}

fn field(s: &Stack) -> made: u64 writes(s.slots.last), writes(s.slots.len) contract {
  requires s^.slots.len >= 1_u64;
  ensures s^.slots.len + 1_u64 == entry(s)^.slots.len;
} {
  let x = take_back(window: &s^.slots);
  return x;
}

fn holder(t: &Stack) -> made: u64 writes(t.slots.last), writes(t.slots.len) contract {
  requires 1_u64 <= t^.slots.len;
  ensures t^.slots.len + 1_u64 == entry(t)^.slots.len;
} {
  let x = field(s: t);
  return x;
}

fn inner(w: &Slots<Slots<u64, 4>, 2>, j: u64) -> made: u64 writes(w[j].last), writes(w[j].len) contract {
  requires j < w^.len;
  requires w^[j].len > 0_u64;
} {
  let x = take_back(window: &w^[j]);
  return x;
}

fn outer(p: &Slots<Slots<u64, 4>, 2>, i: u64) -> made: u64 writes(p[i].last), writes(p[i].len) contract {
  requires i < p^.len;
  requires p^[i].len >= 1_u64;
} {
  let x = inner(w: p, j: i);
  return x;
}

fn main() -> result: unit pure {
  return unit;
}
"

/-- A quotient and a forwarded length in one requirement. Only the contracts
name the window, so its length alone is known. -/
private def quotient := "fn need(n: u64, w: &Slots<u64, 4>) -> r: u64 pure contract {
  requires bor(n <= 3_u64, w^.len == 0_u64);
} {
  return n;
}

fn by(x: u64, p: &Slots<u64, 4>) -> r: u64 pure contract {
  requires bor(x <= 7_u64, p^.len == 0_u64);
} {
  let n = x / 2_u64;
  let r = need(n: n, w: p);
  return r;
}

fn main() -> result: unit pure {
  return unit;
}
"

/-- A certificate over a copy of the parameter. -/
private def step := "fn f(p: &Slots<u64, 4>) -> n: u64 reads(p.len) contract {
  requires p^.len > 1_u64;
} {
  let r = &p^;
  invariant some: r^.len > 0_u64 {
    use (r^.len > 1_u64);
  }
  return r^.len;
}

fn main() -> result: unit pure {
  return unit;
}
"


/-- The caller states the row of its own length again before it forwards the
window. Both reads are of the version its requirement speaks of. -/
private def again := "fn least(w: &Slots<u64, 4>) -> n: u64 reads(w.len) contract {
  requires imin(w^.len, 3_u64) < 2_u64;
} {
  return w^.len;
}

fn restated(p: &Slots<u64, 4>) -> n: u64 reads(p.len) contract {
  requires imin(p^.len, 3_u64) < 2_u64;
} {
  invariant kept: imin(p^.len, 3_u64) < 2_u64;
  let n = least(w: p);
  return n;
}

fn main() -> result: unit pure {
  return unit;
}
"

/-- Other rows over a place read twice. Each function states a requirement again,
of the same reads, where only the part its row names is known. -/
private def rereads := "struct Stack {
  slots: Slots<u64, 4>;
  count: u64;
}

fn pair(p: &Slots<u64, 4>, q: &Slots<u64, 4>) -> n: u64 reads(p.len), reads(q.len) contract {
  requires imin(p^.len, q^.len) < 2_u64;
} {
  invariant kept_pair: imin(p^.len, q^.len) < 2_u64;
  if p^.len < 2_u64 {
    return p^.len;
  }
  return q^.len;
}

fn member(s: &Stack) -> n: u64 reads(s.slots.len) contract {
  requires imin(s^.slots.len, 3_u64) < 2_u64;
} {
  invariant kept_member: imin(s^.slots.len, 3_u64) < 2_u64;
  return s^.slots.len;
}

fn number(s: &Stack) -> n: u64 reads(s.count) contract {
  requires imin(s^.count, 3_u64) < 2_u64;
} {
  invariant kept_number: imin(s^.count, 3_u64) < 2_u64;
  return s^.count;
}

fn element(w: &Slots<Slots<u64, 4>, 2>, j: u64) -> n: u64 reads(w[j].len) contract {
  requires j < w^.len;
  requires imin(w^[j].len, 3_u64) < 2_u64;
} {
  invariant kept_element: imin(w^[j].len, 3_u64) < 2_u64;
  return w^[j].len;
}

fn head(r: &Ring<u64, 4>) -> n: u64 reads(r.head) contract {
  requires imin(r^.head, 3_u64) < 2_u64;
} {
  invariant kept_head: imin(r^.head, 3_u64) < 2_u64;
  return r^.head;
}

fn through(p: &Slots<u64, 4>) -> n: u64 reads(p.len) contract {
  requires imin(p^.len, 3_u64) < 2_u64;
} {
  let r = &p^;
  invariant kept_through: imin(r^.len, 3_u64) < 2_u64;
  return r^.len;
}

fn before(p: &Slots<u64, 4>) -> n: u64 writes(p.last), writes(p.len) contract {
  requires p^.len > 0_u64;
  requires imin(p^.len, 3_u64) == 2_u64;
  ensures imin(entry(p)^.len, 3_u64) == 2_u64;
} {
  let x = take_back(window: p);
  return x;
}

fn main() -> result: unit pure {
  return unit;
}
"

/-- The window forwarded is a part of what the caller has, and the requirement
is a row over its length. -/
private def parts := "struct Stack {
  slots: Slots<u64, 4>;
  count: u64;
}

fn least(w: &Slots<u64, 4>) -> n: u64 reads(w.len) contract {
  requires imin(w^.len, 3_u64) < 2_u64;
} {
  return w^.len;
}

fn of_member(s: &Stack) -> n: u64 reads(s.slots.len) contract {
  requires imin(s^.slots.len, 3_u64) < 2_u64;
} {
  let n = least(w: &s^.slots);
  return n;
}

fn of_element(v: &Slots<Slots<u64, 4>, 2>, j: u64) -> n: u64 reads(v[j].len) contract {
  requires j < v^.len;
  requires imin(v^[j].len, 3_u64) < 2_u64;
} {
  let n = least(w: &v^[j]);
  return n;
}

fn main() -> result: unit pure {
  return unit;
}
"

/-- Each function states of another window, part, element, measure or version what
its requirement says of the first. -/
private def others := "struct Stack {
  left: Slots<u64, 4>;
  right: Slots<u64, 4>;
}

fn window(p: &Slots<u64, 4>, q: &Slots<u64, 4>) -> n: u64 reads(q.len) contract {
  requires imin(p^.len, 3_u64) < 2_u64;
} {
  invariant other_window: imin(q^.len, 3_u64) < 2_u64;
  return q^.len;
}

fn field(s: &Stack) -> n: u64 reads(s.right.len) contract {
  requires imin(s^.left.len, 3_u64) < 2_u64;
} {
  invariant other_field: imin(s^.right.len, 3_u64) < 2_u64;
  return s^.right.len;
}

fn element(w: &Slots<Slots<u64, 4>, 2>, i: u64, j: u64) -> n: u64 reads(w[j].len) contract {
  requires i < w^.len;
  requires j < w^.len;
  requires imin(w^[i].len, 3_u64) < 2_u64;
} {
  invariant other_element: imin(w^[j].len, 3_u64) < 2_u64;
  return w^[j].len;
}

fn measure(r: &Ring<u64, 4>) -> n: u64 reads(r.len) contract {
  requires imin(r^.head, 3_u64) < 2_u64;
} {
  invariant other_measure: imin(r^.len, 3_u64) < 2_u64;
  return r^.len;
}

fn version(p: &Slots<u64, 4>) -> n: u64 writes(p.last), writes(p.len) contract {
  requires p^.len > 0_u64;
  requires imin(p^.len, 3_u64) == 2_u64;
} {
  let x = take_back(window: p);
  invariant other_version: imin(p^.len, 3_u64) == 2_u64;
  return x;
}

fn main() -> result: unit pure {
  return unit;
}
"

/-- Ways to a length that end at the place the requirement's row reads:
another name of a subscript, a subscript set after the reference is formed, a part
of a part, and a loop. -/
private def routes := "struct Stack {
  slots: Slots<u64, 4>;
  count: u64;
}

struct Shelf {
  stacks: Slots<Stack, 2>;
  spare: u64;
}

fn least(w: &Slots<u64, 4>) -> n: u64 reads(w.len) contract {
  requires imin(w^.len, 3_u64) < 2_u64;
} {
  return w^.len;
}

fn full(w: &Slots<u64, 4>) -> n: u64 reads(w.len) contract {
  requires imin(w^.len, 3_u64) == 2_u64;
} {
  return w^.len;
}

fn other_name(v: &Slots<Slots<u64, 4>, 2>, j: u64) -> n: u64 reads(v) contract {
  requires j < v^.len;
  requires imin(v^[j].len, 3_u64) < 2_u64;
} {
  let k = j;
  let n = least(w: &v^[k]);
  return n;
}

fn held_index(i: u64, j: u64, v: &Slots<Slots<u64, 4>, 2>) -> n: u64 reads(v) contract {
  requires i < v^.len;
  requires j < v^.len;
  requires imin(v^[i].len, 3_u64) < 2_u64;
} {
  let k = i;
  let r = &v^[k];
  set k = j;
  let n = least(w: r);
  return n;
}

fn deep(b: &Shelf, j: u64) -> n: u64 reads(b.stacks[j].slots.len) contract {
  requires j < b^.stacks.len;
  requires imin(b^.stacks[j].slots.len, 3_u64) < 2_u64;
} {
  let n = least(w: &b^.stacks[j].slots);
  return n;
}

fn repeated(s: &Stack) -> n: u64 reads(s.slots.len) contract {
  requires imin(s^.slots.len, 3_u64) < 2_u64;
} {
  let n = 0_u64;
  for (k in 0_u64..2_u64) {
    set n = least(w: &s^.slots);
  }
  return n;
}

fn main() -> result: unit pure {
  return unit;
}
"

/-- The like, where the row is of another place or another version. -/
private def astray := "struct Stack {
  slots: Slots<u64, 4>;
  count: u64;
}

struct Shelf {
  stacks: Slots<Stack, 2>;
  spare: u64;
}

fn least(w: &Slots<u64, 4>) -> n: u64 reads(w.len) contract {
  requires imin(w^.len, 3_u64) < 2_u64;
} {
  return w^.len;
}

fn full(w: &Slots<u64, 4>) -> n: u64 reads(w.len) contract {
  requires imin(w^.len, 3_u64) == 2_u64;
} {
  return w^.len;
}

fn joined(c: u64, p: &Slots<u64, 4>, q: &Slots<u64, 4>) -> n: u64 reads(p.len), reads(q.len) contract {
  requires imin(p^.len, 3_u64) < 2_u64;
} {
  let r = &p^;
  if c == 0_u64 {
    set r = &q^;
  }
  let n = least(w: r);
  return n;
}

fn moved(i: u64, j: u64, v: &Slots<Slots<u64, 4>, 2>) -> n: u64 reads(v) contract {
  requires i < v^.len;
  requires j < v^.len;
  requires imin(v^[i].len, 3_u64) < 2_u64;
} {
  let k = i;
  set k = j;
  let m = least(w: &v^[k]);
  return m;
}

fn maybe_same(i: u64, j: u64, v: &Slots<Slots<u64, 4>, 2>) -> n: u64 writes(v) contract {
  requires i < v^.len;
  requires j < v^.len;
  requires v^[i].len > 0_u64;
  requires imin(v^[j].len, 3_u64) == 2_u64;
} {
  let x = take_back(window: &v^[i]);
  let m = full(w: &v^[j]);
  return m;
}

fn other_shelf(b: &Shelf, i: u64, j: u64) -> n: u64 reads(b.stacks[j].slots.len) contract {
  requires i < b^.stacks.len;
  requires j < b^.stacks.len;
  requires imin(b^.stacks[i].slots.len, 3_u64) < 2_u64;
} {
  let n = least(w: &b^.stacks[j].slots);
  return n;
}

fn main() -> result: unit pure {
  return unit;
}
"

/-- A loop that removes one element each round. Only its invariant gives the
length at the call, so the length the invariant states is the one the call asks. -/
private def drained := "fn drain(p: &Slots<u64, 2>) -> result: unit writes(p.last), writes(p.len) contract {
  requires p^.len == 2_u64;
} {
  for (
    i in 0_u64..2_u64,
    invariant left: p^.len + i == 2_u64
  ) {
    let x = take_back(window: p);
  }
  return unit;
}

fn main() -> result: unit pure {
  return unit;
}
"

/-- What is not as expected of a text with one line changed. -/
private def verdict (text old new : String) (expected : List (String × String)) : List String :=
  if !old.isEmpty && (text.splitOn old).length != 2 then [s!"{old}: not one line"] else
    let got := refused (bundle (if old.isEmpty then text else text.replace old new))
    if got == expected then [] else [s!"{old} => {new}: {got}, not {expected}"]

#eval demand (verdict drained "" "" [])
-- The weaker invariant holds in every round and leaves the window possibly empty.
#eval demand (verdict drained "invariant left: p^.len + i == 2_u64" "invariant left: p^.len + i <= 2_u64"
  [("requirement", "let x = take_back(window: p);")])

/-- A requirement of the caller weakened to nothing. -/
private def nothing := "requires p^.len >= 0_u64;"

#eval demand (verdict domains "" "" [])
#eval demand <| [
    ("requires p^.len -defined 2_u64;", "let n = gap(w: p);"),
    ("requires imin(p^.len, 3_u64) < 2_u64;", "let n = least(w: p);"),
    ("requires iand(p^.len, 1_u64) == 0_u64;", "let n = parity(w: p);"),
    ("requires bor(p^.len == 0_u64, p^.len == 2_u64);", "let n = either(w: p);"),
    ("requires 2_u64 * p^.len <= 5_u64;", "let n = scaled(w: p);"),
    ("requires forall small(k in 0_u64..p^.len): q^[k] < 5_u64;", "let n = every(w: p, q: q);"),
    ("requires forall small(k in 0_u64..4_u64) when k < p^.len: q^[k] < 5_u64;", "let n = below(w: p, q: q);")].flatMap
  fun (old, call) => verdict domains old nothing [("requirement", call)]

#eval demand (verdict windows "" "" [])
-- One control weakens a requirement in each of four functions, to judge the program once.
#eval demand <|
  let text := [("requires s^.len <= d^.cap - d^.len;", "requires s^.len <= d^.cap;"),
      ("requires s^.len - i <= d^.cap - d^.len;", "requires s^.len - i <= d^.cap;"),
      ("requires p^.len > 0_u64;", nothing), ("requires p^.len >= 1_u64;", nothing)].foldl
    (fun text (old, new) => text.replace old new) windows
  let expected := [("requirement", "append(destination: d, source: s);"),
    ("requirement", "split_off(source: s, index: i, destination: d);"),
    ("requirement", "let x = remove_at(window: p, index: 0_u64);"), ("requirement", "let x = take_back(window: p);")]
  let got := refused (bundle text)
  if got.length == expected.length && expected.all got.contains then [] else [s!"windows: {got}, not {expected}"]
#eval demand (verdict windows "requires p^.len >= 2_u64;" "requires p^.len >= 1_u64;"
  [("requirement", "let y = take_back(window: p);")])
#eval demand (verdict windows "ensures p^.len + 2_u64 == entry(p)^.len;" "ensures p^.len + 1_u64 == entry(p)^.len;"
  [("state", "return y;")])

#eval demand (verdict references "" "" [])
#eval demand <| [
    ("requires p^.len > 0_u64;\n  ensures", nothing ++ "\n  ensures", "let x = take_back(window: r);"),
    ("requires q^.len > 0_u64;", "requires q^.len >= 0_u64;", "let x = take_back(window: r);"),
    ("requires p^.len > 1_u64;", "requires p^.len > 0_u64;", "let y = take_back(window: p);"),
    ("requires s^.slots.len >= 1_u64;", "requires s^.slots.len >= 0_u64;", "let x = take_back(window: &s^.slots);"),
    ("requires 1_u64 <= t^.slots.len;", "requires 0_u64 <= t^.slots.len;", "let x = field(s: t);"),
    ("requires p^[i].len >= 1_u64;", "requires p^[i].len >= 0_u64;", "let x = inner(w: p, j: i);")].flatMap
  fun (old, new, line) => verdict references old new [("requirement", line)]

-- The direct read of the row, before the forwarded one, and each alone.
#eval demand (verdict again "" "" [])
#eval demand (verdict again "reads(p.len)" "reads(p)" [])
#eval demand (verdict again "  invariant kept: imin(p^.len, 3_u64) < 2_u64;\n" "" [])
#eval demand (verdict again "requires imin(p^.len, 3_u64) < 2_u64;" nothing
  [("requirement", "let n = least(w: p);"), ("state", "invariant kept: imin(p^.len, 3_u64) < 2_u64;")])

#eval demand (verdict rereads "" "" [])
#eval demand (verdict (((rereads.replace "reads(s.slots.len)" "reads(s)").replace "reads(s.count)" "reads(s)").replace
  "reads(w[j].len)" "reads(w)") "" "" [])
#eval demand (verdict parts "" "" [])
#eval demand (verdict ((parts.replace "reads(s.slots.len)" "reads(s)").replace "reads(v[j].len)" "reads(v)") "" "" [])
#eval demand (verdict parts "requires imin(s^.slots.len, 3_u64) < 2_u64;" "requires s^.slots.len >= 0_u64;"
  [("requirement", "let n = least(w: &s^.slots);")])
#eval demand (verdict parts "requires imin(v^[j].len, 3_u64) < 2_u64;" "requires v^[j].len >= 0_u64;"
  [("requirement", "let n = least(w: &v^[j]);")])
#eval demand <|
  let expected := [("window", "imin(q^.len, 3_u64) < 2_u64;"), ("field", "imin(s^.right.len, 3_u64) < 2_u64;"),
    ("element", "imin(w^[j].len, 3_u64) < 2_u64;"), ("measure", "imin(r^.len, 3_u64) < 2_u64;"),
    ("version", "imin(p^.len, 3_u64) == 2_u64;")].map fun (f, clause) => ("state", s!"invariant other_{f}: {clause}")
  let got := refused (bundle others)
  if got.length == expected.length && expected.all got.contains then [] else [s!"others: {got}, not {expected}"]

#eval demand (verdict routes "" "" [])
#eval demand <|
  let expected := ["let n = least(w: r);", "let m = least(w: &v^[k]);", "let m = full(w: &v^[j]);",
    "let n = least(w: &b^.stacks[j].slots);"].map (("requirement", ·))
  let got := refused (bundle astray)
  if got.length == expected.length && expected.all got.contains then [] else [s!"astray: {got}, not {expected}"]

/-! ## A step that the basis makes redundant [PRF-1, DER-3] -/

private def stepOf (text : String) : Option (Bool × Bool × String) := stepVerdict (bundle text) true

/-- The proof splits the requirement's disjunction, so the step is needed. -/
private def split := step.replace "requires p^.len > 1_u64;" "requires bor(p^.len > 1_u64, p^.len == 1_u64);"
  |>.replace "use (r^.len > 1_u64);" "use (r^.len >= 1_u64);"

-- The copy of the parameter forwards the length, the parameter reads it directly.
#eval demand <| [("redundant", step, (false, true, "PRF-1 redundant")), ("needed", split, (false, false, "accepted"))].flatMap
  fun (what, text, expected) => [("forwarded", text), ("direct", text.replace "r^" "p^")].filterMap fun (how, text) =>
    if stepOf text == some expected then none else some s!"{what}, {how}: {repr (stepOf text)}"

/-! ## One answer for the two spellings of one length -/

private def questions (a b : Term) : List (String × Stated) :=
  let n (k : Int) := Term.lit 64 false k
  let row (r : String) (x y : Term) := Term.row r [] (.cons x (.cons y .nil))
  let i := Term.name "i"
  let j := Term.name "j"
  [("equal", .rel (.cmp .eq a b)), ("at most", .rel (.cmp .le a b)), ("positive", .rel (.cmp .lt (n 0) a)),
   ("above one", .rel (.cmp .lt (n 1) a)), ("above two", .rel (.cmp .lt (n 2) a)),
   ("no difference", .rel (.cmp .eq (.sub a b) (n 0))), ("sum", .rel (.cmp .eq (.add a b) (.mul (n 2) a))),
   ("product", .rel (.cmp .eq (.mul a b) (.mul b a))), ("domain atom", .rel (.defined "-defined" a (n 1))),
   ("domain of both", .rel (.defined "-defined" a b)), ("domain query", .rel (.bare (.row "cvt.defined" ["u64", "u8"] (.cons a .nil)))),
   ("row", .rel (.cmp .le (row "imin" a (n 3)) b)), ("same row", .rel (.cmp .eq (row "imin" a (n 3)) (row "imin" b (n 3)))),
   ("row of both", .rel (.cmp .eq (row "imin" a b) (row "imin" b b))),
   ("either", .rel (.truth2 .bor (.cmp .eq a (n 0)) (.cmp .lt (n 0) b))),
   ("negation", .rel (.truth1 .bnot (.cmp .eq a (n 0)))), ("defined", .rel (.paired a b)),
   ("range", .range ⟨"", [⟨"i", n 0, a⟩], [], [.cmp .lt i b]⟩),
   ("guard", .range ⟨"", [⟨"i", n 0, n 4⟩], [.cmp .lt i a], [.cmp .lt i b]⟩),
   ("two binders", .range ⟨"", [⟨"i", n 0, a⟩, ⟨"j", i, b⟩], [], [.cmp .lt j a]⟩)]

/-- Rows of a row and of arithmetic, which no source writes. Each is an integer
only where a premise says so. -/
private def composed (a : Term) : List (String × Stated) :=
  let n (k : Int) := Term.lit 64 false k
  let low (what : String) (x : Term) := (what, Stated.rel (.cmp .lt (.row "imin" [] (.cons x (.cons (n 3) .nil))) (n 2)))
  [low "a row" (.row "iand" [] (.cons a (.cons (n 1) .nil))), low "a sum" (.add a (n 1)), low "another sum" (.add a (n 2)),
   low "a difference" (.sub a (n 1)), low "a product" (.mul a a)]

/-- How many forwarded lengths a program's calls read, and each question a judgment
answers otherwise of them than of the parameter's own length. -/
private def answers (text : String) : Nat × List String := Id.run do
  let b := builtOf given (bundle text)
  let o := outerOf b
  let .ok ps := readPointsChecked b o [] | return (0, ["unread"])
  let prm := ps.code.base.params
  let I := chapterInput b o prm
  let c := srcCode prm (stateParams b o prm I) b.source
  let mut count := 0
  let mut bad := []
  for (p, before, info) in c.owedCalls do
    let some st := stateAt c ObligationProblem.derives p | bad := bad ++ [s!"{p.fn} {p.pos}: no state"]
    let st := st.applyAll before
    let (view, args) := callArgView st info
    for (x, arg) in info.contract.params.zip args do
      let some r := info.refs.lookup x | continue
      let some t := st.singleTarget (st.canon r) | continue
      let some d := st.known.lookup t.root | continue
      if !t.path.isEmpty || t.projection.isSome || !view.measureKnown t.root [] "len" then continue
      count := count + 1
      let own := Term.measure (.deref (.name d.parameter)) "len"
      let passed := Term.measure (.deref arg) "len"
      let judgments : List (String × (Stated → Bool)) :=
        [("derives", derivesHeld view []), ("basis", basisDecides view), ("rows", fun s => rowDerives view (.entails [] s))]
      for (what, ask) in judgments do
        for ((name, direct), others) in (questions own own).zip
            ((questions passed passed).zip ((questions own passed).zip (questions passed own))) do
          let expected := ask direct
          let got := [others.1.2, others.2.1.2, others.2.2.2].map ask
          unless got.all (· == expected) do
            bad := bad ++ [s!"{p.fn} {p.pos} {x}: {what} of {name} is {expected}, forwarded {got}"]
        if what != "basis" && !(ask (.rel (.cmp .eq own passed))) then
          bad := bad ++ [s!"{p.fn} {p.pos} {x}: {what} does not equate the two lengths"]
      -- One length of each program is enough for these.
      if count > 1 then continue
      for ((what, premise), k) in (composed own ++ composed passed).zipIdx do
        for ((goalOf, goal), l) in (composed own ++ composed passed).zipIdx do
          if derivesHeld view [premise] goal != (k % 5 == l % 5) then
            bad := bad ++ [s!"{p.fn} {p.pos} {x}: {goalOf} ({l}) from {what} ({k}) is not {k % 5 == l % 5}"]
  return (count, bad)

#eval demand <| [("domains", domains, 7), ("references", references, 3), ("quotient", quotient, 1), ("again", again, 1)].flatMap fun (what, text, least) =>
  let (count, bad) := answers text
  (if count < least then [s!"{what}: only {count} forwarded lengths"] else []) ++ bad.map (s!"{what}: " ++ ·)

end Kernel.ReadProgram.Fixtures
