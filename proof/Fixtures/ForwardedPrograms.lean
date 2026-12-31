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

/-- A quotient and a forwarded length in one requirement. -/
private def quotient := "fn need(n: u64, w: &Slots<u64, 4>) -> r: u64 reads(w.len) contract {
  requires bor(n <= 3_u64, w^.len == 0_u64);
} {
  return w^.len;
}

fn by(x: u64, p: &Slots<u64, 4>) -> r: u64 reads(p.len) contract {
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

/-- What is not as expected of a text with one line changed. -/
private def verdict (text old new : String) (expected : List (String × String)) : List String :=
  if !old.isEmpty && (text.splitOn old).length != 2 then [s!"{old}: not one line"] else
    let got := refused (bundle (if old.isEmpty then text else text.replace old new))
    if got == expected then [] else [s!"{old} => {new}: {got}, not {expected}"]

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
#eval demand <| [
    ("requires s^.len <= d^.cap - d^.len;", "requires s^.len <= d^.cap;", "requirement", "append(destination: d, source: s);"),
    ("requires s^.len - i <= d^.cap - d^.len;", "requires s^.len - i <= d^.cap;", "requirement",
      "split_off(source: s, index: i, destination: d);"),
    ("requires p^.len > 0_u64;", nothing, "requirement", "let x = remove_at(window: p, index: 0_u64);"),
    ("requires p^.len >= 2_u64;", "requires p^.len >= 1_u64;", "requirement", "let y = take_back(window: p);"),
    ("requires p^.len >= 1_u64;", nothing, "requirement", "let x = take_back(window: p);"),
    ("ensures p^.len + 2_u64 == entry(p)^.len;", "ensures p^.len + 1_u64 == entry(p)^.len;", "state", "return y;")].flatMap
  fun (old, new, why, line) => verdict windows old new [(why, line)]

#eval demand (verdict references "" "" [])
#eval demand <| [
    ("requires p^.len > 0_u64;\n  ensures", nothing ++ "\n  ensures", "let x = take_back(window: r);"),
    ("requires q^.len > 0_u64;", "requires q^.len >= 0_u64;", "let x = take_back(window: r);"),
    ("requires p^.len > 1_u64;", "requires p^.len > 0_u64;", "let y = take_back(window: p);"),
    ("requires s^.slots.len >= 1_u64;", "requires s^.slots.len >= 0_u64;", "let x = take_back(window: &s^.slots);"),
    ("requires 1_u64 <= t^.slots.len;", "requires 0_u64 <= t^.slots.len;", "let x = field(s: t);"),
    ("requires p^[i].len >= 1_u64;", "requires p^[i].len >= 0_u64;", "let x = inner(w: p, j: i);")].flatMap
  fun (old, new, line) => verdict references old new [("requirement", line)]

-- The direct read of the row, before the forwarded one.
#eval demand (verdict again "" "" [])
#eval demand (verdict again "requires imin(p^.len, 3_u64) < 2_u64;" nothing
  [("requirement", "let n = least(w: p);"), ("state", "invariant kept: imin(p^.len, 3_u64) < 2_u64;")])
#eval demand <| [again.replace "  let n = least(w: p);\n  return n;" "  return p^.len;",
    again.replace "  invariant kept: imin(p^.len, 3_u64) < 2_u64;\n" ""].flatMap fun t =>
  verdict t "" "" [] ++ verdict (t.replace "reads(p.len)" "reads(p)") "" "" []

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
  return (count, bad)

#eval demand <| [("domains", domains, 7), ("windows", windows, 9), ("references", references, 3), ("quotient", quotient, 1),
    ("whole", windows.replace "writes(p.last), writes(p.len)" "writes(p)", 9)].flatMap fun (what, text, least) =>
  let (count, bad) := answers text
  (if count < least then [s!"{what}: only {count} forwarded lengths"] else []) ++ bad.map (s!"{what}: " ++ ·)

/-! ## A quotient's instances beside a forwarded length [DER-1]

The instances of the quotient's clause are chosen from the literals of the
question (`selectedFamilies`), which reads the forwarded length. -/

private def quotientCalls (text : String) : List Bool := Id.run do
  let b := builtOf given (bundle text)
  let o := outerOf b
  let .ok ps := readPointsChecked b o [] | return []
  let prm := ps.code.base.params
  let I := chapterInput b o prm
  let c := srcCode prm (stateParams b o prm I) b.source
  return c.owedCalls.map fun (p, before, info) =>
    (callRejection rowDerives (stateAt c rowDerives p) before info).isNone

#eval demand <| [(quotient, [true]), (quotient.replace "x <= 7_u64" "x <= 8_u64", [false])].filterMap fun (text, expected) =>
  if quotientCalls text == expected then none else some s!"quotient: {quotientCalls text}, not {expected}"

#eval show IO Unit from do
  let alone := (quotient.replace "bor(n <= 3_u64, w^.len == 0_u64)" "n <= 3_u64").replace "bor(x <= 7_u64, p^.len == 0_u64)" "x <= 7_u64"
  let whole := quotient.replace "reads(p.len)" "reads(p)"
  let half := quotient.replace "bor(n <= 3_u64, w^.len == 0_u64)" "bor(n <= 3_u64, n == 90_u64)" |>.replace "bor(x <= 7_u64, p^.len == 0_u64)" "x <= 7_u64"
  let fwd := quotient.replace "bor(x <= 7_u64, p^.len == 0_u64)" "x <= 7_u64"
  let got := [("partial", quotient), ("whole", whole), ("alone", alone), ("either", half), ("no premise", fwd)].map fun (n, t) =>
    (n, quotientCalls t, refused (bundle t))
  throw (IO.userError s!"diagnostic: {got}")

end Kernel.ReadProgram.Fixtures
