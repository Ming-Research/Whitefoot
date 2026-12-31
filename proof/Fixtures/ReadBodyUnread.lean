import Fixtures.ReadBodies
import Whitefoot.ReadBodies.Unread

/-!
# The forms the bodies leave unread

One program for each form, with the statement the list names. A program that
has none of them has an empty list.
-/

namespace Kernel.ReadBodies.Fixtures

open Kernel
open Kernel.Modules.Fixtures.Forms (file headText mainText)
open OwnFixture (expectEq expectNone)

local instance unreadTyDecEq : DecidableEq Ty := Ty.decEq

/-- The name of a form without what it holds. -/
def kindOf : Unread → String
  | .untyped _ => "untyped"
  | .order => "order"
  | .guardCall => "guardCall"
  | .arrayLength => "arrayLength"
  | .key => "key"
  | .entryPlace => "entryPlace"
  | .callee _ => "callee"
  | .form _ => "form"

/-- The unread forms of a text's bodies, each with the statement it is in. -/
def listed {T : Type} [DecidableEq T] (whole : String) (inp : Inputs T) : List (String × String) :=
  (unreadForms inp fun _ a b => some ⟨file, a, b⟩).map fun u =>
    (kindOf u.form, (u.site.map fun s => String.ofList ((whole.toList.drop s.start).take (s.stop - s.start))).getD "")

/-- Programs with the forms left unread. -/
def leaving : List (String × List (String × String)) := [
  ("fn f(p: &Array<u64, 3>, xs: Array<u8, 2>) -> result: u64 reads(p) { return p^[xs.len]; }",
    [("order", "return p^[xs.len];")]),
  ("fn f(xs: Array<u8, 2>) -> result: u64 pure { let r = &xs.len; return r^; }",
    [("arrayLength", "let r = &xs.len;")]),
  ("fn f(xs: Array<Array<u8, 2>, 1>) -> result: u64 pure { return xs[0_u64].len; }",
    [("arrayLength", "return xs[0_u64].len;")]),
  ("fn f(a: u64) -> result: u64 pure { let b = a; return b; }", []),
  ("fn f(c: Shared<u64>) -> result: unit pure waits { atomic v = &c { set v^ = 1_u64; } return unit; }",
    [("untyped", "atomic v = &c { set v^ = 1_u64; }")]),
  ("fn f(p: &Array<u64, 4>, b: &Array<u64, 4>, k: u64) -> result: u64 reads(p), reads(b) { let a = 1_u64; return p^[b^[k]]; }",
    [("order", "return p^[b^[k]];")]),
  ("fn f(p: &Array<u64, 4>) -> result: u64 reads(p) { let n = p^.len; return n; }",
    [("arrayLength", "let n = p^.len;")]),
  ("fn f(p: &Slots<u64, 4>) -> result: u64 reads(p) { return p^[0_u64..2_u64].len; }",
    []),
  ("fn f(s: &Segments<u64>, i: u64) -> result: u64 reads(s) { return s^[i].len; }", []),
  ("fn f(p: &Paged<u64>, k: u64) -> result: u64 reads(p) { return p^.pages[k].len; }", []),
  ("fn f(m: &ConcurrentHashMap<u8>, keys: KeySet) -> result: unit reads(m) { let e = &m^[keys]; return unit; }",
    [("key", "let e = &m^[keys];")]),
  ("fn f(p: &Paged<u64>) -> result: u64 reads(p) { return p^.pages.len; }",
    []),
  ("fn f(p: &u64) -> result: u64 reads(p) { let a = 1_u64; return entry(p)^; }",
    [("entryPlace", "return entry(p)^;")]),
  ("struct Two { left: Box<u64>; right: Box<u8>; } fn g(a: Box<u64>) -> result: u64 pure { return 1_u64; } " ++
      "fn h(a: Box<u8>) -> result: u64 pure { return 2_u64; } " ++
      "fn f(p: Two, q: Two) -> (x: u64, y: u64) pure { return g(a: move p.left), h(a: move q.right); }",
    [("form", "return g(a: move p.left), h(a: move q.right);")])]

#eval expectNone "programs whose unread forms are not the listed ones" <| leaving.filterMap fun (text, forms) =>
  match inputsOf text with
  | none => some s!"no program: {text}\n"
  | some inp =>
    let got := listed (headText ++ text ++ mainText) inp
    if got == forms then none else some s!"{text}: {got}\n"

/-- Check the range step emitted for this expression. A missing body, a
different capture order or a missing final measure fails even a negative case. -/
private def inlineLength (lo hi : Nat) (ordered bounded : Bool) (result : Option Nat) : Bool := Id.run do
  let lower := s!"{lo}_u64"
  let upper := s!"{hi}_u64"
  let some inp := inputsOf ("fn f(p: &Array<u64, 2>) -> result: u64 pure { return p^[" ++
    lower ++ ".." ++ upper ++ "].len; }") | return false
  let .ok r := readBodies inp | return false
  let some (some b) := r.parts.lookup "f" | return false
  let [(i, _, _, a), (j, _, _, z)] := b.captures | return false
  if i == j || a.tokens.map (·.text) != [lower] || z.tokens.map (·.text) != [upper] then return false
  let base : Place := ⟨.constant "array", []⟩
  let st : Store := { roots := [(base.root, .owned (.fullArray [u64V 7, u64V 8]))] }
  let val := fun (s : Sym) => if s == i then lo else hi
  return b.body.nodes.any fun n => n.evs.any fun ev =>
    match ev with
    | .ret [.leaf (.use p (.bare none))] _ | .init _ (.leaf (.use p (.bare none))) =>
      match p.steps with
      | [.deref, step@(.range _ x y), .measure m] =>
        let sel := Sel.one base
        x == i && y == j && m == Layout.len &&
          sel.stepShaped inp.tc val st step == ordered &&
          sel.stepBound inp.tc val st step == bounded &&
          ((formationStep inp.tc val st sel step).bind fun s => s.len? st) == result
      | _ => false
    | _ => false

#guard inlineLength 1 2 true true (some 1)
#guard inlineLength 2 2 true true (some 0)
#guard inlineLength 2 1 false true none
#guard inlineLength 1 3 true false none

/-! ## Forms the records leave without types

The record holds no atomic statement, so the types of this program are written
by hand: its guard calls a function. -/

def guardText : String := "\n".intercalate (
  "fn is_set(index: u64) -> result: Bool pure {\n  return index != 0_u64;\n}\n" :: firstCaseLines.map fun l =>
    if l == "  atomic value = &cell when value^ != 0_u64 {" then "  atomic value = &cell when is_set(index: value^) {" else l) ++ "\n"

def guardInputs : Option (Inputs String) := (FirstCaseProbe.sourceOf guardText).map fun src =>
  { firstInputs with src, sigs := firstInputs.sigs ++ [("is_set", { params := [("index", "u64", .own)], results := ["bool"] })] }

#eval expectEq "a call in a guard" (guardInputs.elim [] (listed guardText))
  [("guardCall", "atomic value = &cell when is_set(index: value^) {\n    set value^ = 2_u64;\n  }")]

/-! ## A function without a signature -/

#eval expectEq "a function whose signature is not given"
  ((inputsOf "fn f(a: u64) -> result: u64 pure { return a; }").elim [] fun inp =>
    (unreadBodies { inp with sigs := inp.sigs.filter (·.1 != "f") }).map fun u => (u.fn, kindOf u.why))
  [("f", "callee")]

end Kernel.ReadBodies.Fixtures
