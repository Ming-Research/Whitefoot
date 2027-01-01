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
  | .guardCall => "guardCall"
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

/-- Only the helper boundary and body differ. Keep the actual owner,
view and statement positions of shared-read-neg-helper-write. -/
private def helperAccess (writes : Bool) : Bool := Id.run do
  let original := include_str "../../tests/conformance/cases/shared-read-neg-helper-write.wf"
  let text := if writes then original else
    (original.replace "writes(state.ready)" "reads(state.ready)").replace
      "set state^.ready = True();" "let seen = state^.ready;"
  let some inp := (inputsFrom text).map (oneHandle true) | return false
  let .ok r := readBodies inp | return false
  let some i := inp.index "main" | return false
  let some j := inp.index "change" | return false
  let some b := r.prog[i]? | return false
  let some cb := r.prog[j]? | return false
  let x := binderName "observed" [4, 0]
  let evs := b.nodes.flatMap (·.evs)
  let opened := evs.any fun
    | .atomicBegin y h _ => y == x && h.root == .binding (binderName "view" [3])
    | _ => false
  return opened && evs.any fun
    | .call k [.ref p] ws _ _ =>
      let selected : RPlace Ty := ⟨.binding x, [.deref, .field 0]⟩
      k == j && p == ⟨.binding x, [.deref]⟩ &&
        (substRow cb [.ref p] 0).any (fun (_, kind, path) =>
          path == selected && (kind == .writes) == writes) &&
        ws == (if writes then [selected] else [])
    | _ => false

#guard helperAccess true
#guard helperAccess false

/-- SHARE-2 needs both the formation and the write when a local reference
is used. Keep the paths as chapter 7 sees them before reference resolution. -/
private def observedWrite (indirect : Bool) : Bool := Id.run do
  let body := if indirect then "let part = &seen^.count; set part^ = 1_u64;"
    else "set seen^.count = 1_u64;"
  let text := "struct State { count: u64; } fn f(view: SharedRead<State>) -> result: unit pure waits {" ++
    " atomic seen = &view { " ++ body ++ " } return unit; }"
  let some inp := (inputsOf text).map (oneHandle true) | return false
  let .ok r := readBodies inp | return false
  let some i := inp.index "f" | return false
  let some b := r.prog[i]? | return false
  let evs := b.nodes.flatMap (·.evs)
  let seen := binderName "seen" [0, 0]
  let part := binderName "part" [0, 0, 0]
  let field : RPlace Ty := ⟨.binding seen, [.deref, .field 0]⟩
  let formed := evs.any fun
    | .formRef x p => x == part && p == field
    | _ => false
  let stored := evs.any fun
    | .assign p _ => p == (if indirect then ⟨.binding part, [.deref]⟩ else field)
    | _ => false
  let closed := evs.any fun
    | .atomicEnd x => x == seen
    | _ => false
  return formed == indirect && stored && closed

#guard observedWrite false
#guard observedWrite true

/-- The second binding is the changing target. The first belongs to the
same block and is visible in the guard. -/
private def twoHandles : Bool := Id.run do
  let some inp := inputsOf ("fn f(view: SharedRead<u64>, cell: Shared<u64>) -> result: unit pure waits {" ++
    " atomic seen = &view, current = &cell when seen^ == 1_u64 { set current^ = 2_u64; } return unit; }")
    | return false
  let some tys := inp.types "f" | return false
  let prm := { inp.prm with
    readOnlyTarget := fun _ _ i => [true, false][i]?
    settles := fun _ _ i => [true, false][i]? }
  let .ok r := readBodies { inp with prm } | return false
  let some i := inp.index "f" | return false
  let some b := r.prog[i]? | return false
  return tys.binding [0, 0] "seen" == some (Ty.u64, .ref) &&
    tys.binding [0, 0] "current" == some (Ty.u64, .ref) &&
    (tys.binding [1] "current").isNone &&
    (b.nodes.flatMap (·.evs)).any fun
      | .atomicBegin x _ g =>
        x == binderName "current" [0, 0] && g.before == 1 &&
        g.beside.map Prod.fst == [binderName "seen" [0, 0]] && !g.guard.isEmpty
      | _ => false

#guard twoHandles

/-- Programs with the forms left unread. The length of a fixed array is a
stored word [TYPE-12], so a program with one leaves nothing. -/
def leaving : List (String × List (String × String)) := [
  ("fn f(p: &Array<u64, 3>, xs: Array<u8, 2>) -> result: u64 reads(p) { return p^[xs.len]; }",
    []),
  ("fn f(xs: Array<u8, 2>) -> result: u64 pure { let r = &xs.len; return r^; }", []),
  ("fn f(xs: Array<Array<u8, 2>, 1>) -> result: u64 pure { return xs[0_u64].len; }", []),
  ("fn f(a: u64) -> result: u64 pure { let b = a; return b; }", []),
  -- Without readOnlyTarget, atomicChoice still has no authority to open c.
  (stateAssignment,
    [("untyped", "atomic v = &c { set v^ = 1_u64; }")]),
  ("fn f(p: &Array<u64, 4>, b: &Array<u64, 4>, k: u64) -> result: u64 reads(p), reads(b) { let a = 1_u64; return p^[b^[k]]; }",
    []),
  ("fn f(p: &Array<u64, 4>) -> result: u64 reads(p) { let n = p^.len; return n; }", []),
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
    []),
  ("struct Two { left: Box<u64>; right: Box<u8>; } fn g(a: Box<u64>) -> result: u64 pure { return 1_u64; } " ++
      "fn h(a: Box<u8>) -> result: u64 pure { return 2_u64; } " ++
      "fn f(p: Two, q: Two) -> (x: u64, y: u64) pure { return h(a: move q.right), g(a: move p.left); }",
    []),
  ("struct Two { left: Box<u64>; right: Box<u8>; } " ++
      "fn f(p: Two, q: Two) -> (x: Box<u64>, y: Box<u8>) pure { return move p.left, move q.right; }",
    [])]

#eval expectNone "programs whose unread forms are not the listed ones" <| leaving.filterMap fun (text, forms) =>
  match inputsOf text with
  | none => some s!"no program: {text}\n"
  | some inp =>
    let got := listed (headText ++ text ++ mainText) inp
    if got == forms then none else some s!"{text}: {got}\n"

/-! ## Two calls with the same result type (#2293) -/

private def lookPair (index : String) :=
  "nocopy struct Token { number: u64; } nocopy struct Slot { k: u64; token: Token; } " ++
  "fn look(at: &u64, token: Token) -> made: u64 reads(at) { return at^ +wrap token.number; } " ++
  "fn pair(v: &Array<u64, 3>, s: Slot, s2: Slot) -> (a: u64, b: u64) reads(v) { " ++
  "return look(at: &v^[s2.k], token: move s.token), look(at: &v^[" ++ index ++ "], token: move s2.token); }"

/-- The reader must reach the second call even when its argument comparison
will reject it. Each captured offset names the slot of its own saving row. -/
private def lookOffsets (index : String) : Option (List (SPos × Nat × Option String)) := do
  let inp ← inputsOf (lookPair index)
  let r ← (readBodies inp).toOption
  let b ← (r.parts.lookup "pair").bind id
  b.captures.mapM fun (sym, pos, phase, _) => do
    let .at i := sym | none
    let offset ← b.body.offsets[i]?
    let root := offset.bind fun (p, _) =>
      match p.root with
      | .binding x => some x
      | _ => none
    return (pos, phase, root)

#eval expectEq "only the first look saves an offset" (lookOffsets "1_u64")
  (some [([0], 21, some "#held0@[0]@[0]"), ([0], 23, none)])

#eval expectEq "the repeated offset belongs to its own call" (lookOffsets "s2.k")
  (some [([0], 21, some "#held0@[0]@[0]"), ([0], 23, some "#held0@[1]@[0]")])

/-! ## A guard that calls a function

Keep the first case's hand-written types to isolate guardCall [#2454]. -/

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
