import Fixtures.ProgramStates

/-!
# Whole programs that forward a window under a partial row (#2292)

The verdicts expected here are the compiler's on the same text (`--check`),
recorded in `S5-PREMISES/2113.md`. Each program is read from its text alone.
Each control weakens one clause, and the refusal is to be at the call or the
return that needs it.

The last part asks one question of the parameter's own length and of the
forwarded one. Both read one measure of one version, so by STATE-6 every
judgment of a clause answers alike, whichever of the two spells it.
-/

namespace Kernel.ReadProgram.Fixtures

open Kernel.Modules.Fixtures.Forms (demand)
open Kernel.ObligationProblem (derivesHeld)

private def domains := include_str "Forwarded/domains.wf"
private def windows := include_str "Forwarded/windows.wf"
private def references := include_str "Forwarded/references.wf"
private def quotient := include_str "Forwarded/quotient.wf"
private def step := include_str "Forwarded/step.wf"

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

end Kernel.ReadProgram.Fixtures
