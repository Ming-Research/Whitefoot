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
  | .runLength => "runLength"
  | .key => "key"
  | .pages => "pages"
  | .entryPlace => "entryPlace"
  | .callee _ => "callee"
  | .form _ => "form"

/-- The unread forms of a text's bodies, each with the statement it is in. -/
def listed {T : Type} [DecidableEq T] (whole : String) (inp : Inputs T) : List (String × String) :=
  (unreadForms inp fun _ a b => some ⟨file, a, b⟩).map fun u =>
    (kindOf u.form, (u.site.map fun s => String.ofList ((whole.toList.drop s.start).take (s.stop - s.start))).getD "")

/-- Single-handle inputs for these fixtures. The row reader has no default
authority even for one handle. Keep the missing-authority control below. -/
private def oneHandle (ro : Bool) (inp : Inputs Ty) : Inputs Ty :=
  { inp with prm := { inp.prm with
      readOnlyTarget := fun _ _ i => if i == 0 then some ro else none
      settles := fun _ _ i => if i == 0 then some false else none } }

private def stateAssignment : String :=
  "fn f(c: Shared<u64>) -> result: unit pure waits { atomic v = &c { set v^ = 1_u64; } return unit; }"

private def stateAssignmentRead : Bool := Id.run do
  let some inp := (inputsOf stateAssignment).map (oneHandle false) | return false
  let some tys := inp.types "f" | return false
  if tys.binding [0, 0] "v" != some (Ty.u64, .ref) then return false
  let .ok r := readBodies inp | return false
  let some i := inp.index "f" | return false
  let some b := r.prog[i]? | return false
  let v := binderName "v" [0, 0]
  let evs := b.nodes.flatMap (·.evs)
  let opened := evs.any fun
    | .atomicBegin x _ _ => x == v
    | _ => false
  let written := evs.any fun
    | .assign p _ => p == ⟨.binding v, [.deref]⟩
    | _ => false
  return opened && written && (judged (some inp)).isEmpty

#guard stateAssignmentRead

/-- The block of shared-read-neg-helper-write with the handle supplied as
a parameter. Check the substituted row before the complete Reader projects
writes to handles. The read control must still contain the call. -/
private def helperAccess (writes : Bool) : Bool := Id.run do
  let helper := if writes then
      "writes(state.ready) { set state^.ready = True(); return unit; }"
    else "reads(state.ready) { let seen = state^.ready; return unit; }"
  let text := "struct State { ready: Bool; } fn change(state: &State) -> result: unit " ++ helper ++
    " fn f(view: SharedRead<State>) -> result: unit pure waits {" ++
    " atomic observed = &view { change(state: observed); } return unit; }"
  let some inp := (inputsOf text).map (oneHandle true) | return false
  let .ok r := readBodies inp | return false
  let some i := inp.index "f" | return false
  let some j := inp.index "change" | return false
  let some b := r.prog[i]? | return false
  let x := binderName "observed" [0, 0]
  let evs := b.nodes.flatMap (·.evs)
  let opened := evs.any fun
    | .atomicBegin y h _ => y == x && h.root == .binding "view"
    | _ => false
  return opened && evs.any fun
    | .call k [.ref p] ws _ _ =>
      k == j && p == ⟨.binding x, [.deref]⟩ &&
        ws == (if writes then [⟨.binding x, [.deref, .field 0]⟩] else [])
    | _ => false

#guard helperAccess true
#guard helperAccess false

/-- Programs with the forms left unread. -/
def leaving : List (String × List (String × String)) := [
  ("fn f(p: &Array<u64, 3>, xs: Array<u8, 2>) -> result: u64 reads(p) { return p^[xs.len]; }",
    [("order", "return p^[xs.len];")]),
  ("fn f(xs: Array<u8, 2>) -> result: u64 pure { let r = &xs.len; return r^; }",
    [("arrayLength", "let r = &xs.len;")]),
  ("fn f(xs: Array<Array<u8, 2>, 1>) -> result: u64 pure { return xs[0_u64].len; }",
    [("arrayLength", "return xs[0_u64].len;")]),
  ("fn f(a: u64) -> result: u64 pure { let b = a; return b; }", []),
  -- Without readOnlyTarget, atomicChoice still has no authority to open c.
  (stateAssignment,
    [("untyped", "atomic v = &c { set v^ = 1_u64; }")]),
  ("fn f(p: &Array<u64, 4>, b: &Array<u64, 4>, k: u64) -> result: u64 reads(p), reads(b) { let a = 1_u64; return p^[b^[k]]; }",
    [("order", "return p^[b^[k]];")]),
  ("fn f(p: &Array<u64, 4>) -> result: u64 reads(p) { let n = p^.len; return n; }",
    [("arrayLength", "let n = p^.len;")]),
  ("fn f(p: &Slots<u64, 4>) -> result: u64 reads(p) { return p^[0_u64..2_u64].len; }",
    [("runLength", "return p^[0_u64..2_u64].len;")]),
  ("fn f(m: &ConcurrentHashMap<u8>, keys: KeySet) -> result: unit reads(m) { let e = &m^[keys]; return unit; }",
    [("key", "let e = &m^[keys];")]),
  ("fn f(p: &Paged<u64>) -> result: u64 reads(p) { return p^.pages.len; }",
    [("pages", "return p^.pages.len;")]),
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
