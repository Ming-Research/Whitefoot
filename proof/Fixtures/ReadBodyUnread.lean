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
    [("runLength", "return p^[0_u64..2_u64].len;")]),
  ("fn f(m: &ConcurrentHashMap<u8>, keys: KeySet) -> result: unit reads(m) { let e = &m^[keys]; return unit; }",
    []),
  ("fn f(m: &ConcurrentHashMap<u8>, ks: &KeySet) -> result: unit reads(m), reads(ks) { let e = &m^[ks^]; return unit; }",
    []),
  ("fn f(m: &ConcurrentHashMap<u8>, a: &Array<u8, 2>) -> result: unit reads(m), reads(a) { let e = &m^[&a^[0_u64..1_u64]]; return unit; }",
    []),
  ("fn f(m: &ConcurrentHashMap<u8>, k: &[u8]) -> result: unit reads(m), reads(k) { let e = &m^[k]; return unit; }",
    []),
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

/-- Compare a REF-4 borrow with the operand captured when the same
borrow supplies a map key. Both readers must preserve its selector. -/
private def selectedOrigin (storage selector : String) (keyed : Bool) : Option (RPlace Ty) := do
  let expr := if keyed then "&m^[" ++ selector ++ "]" else selector
  let inp ← inputsOf ("fn f(m: &ConcurrentHashMap<u8>, s: &" ++ storage ++
    ", i: u64) -> result: unit reads(m), reads(s) { let e = " ++ expr ++ "; return unit; }")
  guard (unreadBodies inp).isEmpty
  let .ok bodies := readBodies inp | none
  let some (some part) := bodies.parts.lookup "f" | none
  let [ev] := (part.body.nodes.flatMap (·.evs)).filter (fun
    | .formRef .. | .formRange .. => true
    | _ => false) | none
  -- A standalone slice stores its endpoints on the event.
  let p ← match ev with
    | .formRef _ p => pure p
    | .formRange _ base lo hi => do
      let t ← part.body.placeTy inp.tc base
      pure (base.extend [.range t lo hi])
    | _ => none
  if keyed then
    let [.deref, .key k] := p.steps | none
    let [(i, q)] := part.body.directKeys | none
    guard (i == k)
    return q
  else
    return p

#eval expectEq "segment, all segments and one page keep the ordinary borrow as key origin"
  ([("Segments<u8>", "&s^[i]"), ("Segments<u8>", "&s^.all"), ("Paged<u8>", "&s^.pages[i]")].map
    fun (storage, selector) =>
      let plain := selectedOrigin storage selector false
      (plain.any RPlace.formsRange, selectedOrigin storage selector true == plain))
  [(true, true), (true, true), (true, true)]

#eval expectEq "a non-byte segment and a paged slice are borrows but cannot supply byte keys"
  ([("Segments<u64>", "&s^[i]"), ("Paged<u8>", "&s^[0_u64..1_u64]")].map
    fun (storage, selector) =>
      ((selectedOrigin storage selector false).isSome, (selectedOrigin storage selector true).isSome))
  [(true, false), (true, false)]

/-- Compare the whole access sequence, including each subject and
the position of the final write. -/
private def sameAccesses : List (SAccess Ty) → List (SAccess Ty) → Bool
  | [], [] => true
  | a :: xs, b :: ys =>
    a.kind == b.kind && decide (a.locs = b.locs) && a.updateTarget == b.updateTarget &&
      a.place == b.place && decide (a.subject = b.subject) && sameAccesses xs ys
  | _, _ => false

/-- Read the selector from the source event, including the reads that
resolve it. The library declaration follows the convention of ReadCases. -/
private def setReads (text : String) (selector : RPlace Ty) (through : Bool) : Bool := Id.run do
  let whole := headText ++ text ++ mainText
  let some inp := inputsWith whole "fn key_set_new_at(capacity: u64) -> result: KeySet pure { loop { } }" []
    | return false
  let .ok bodies := readBodies inp | return false
  let some (some part) := bodies.parts.lookup "f" | return false
  let [(i, q)] := part.selections | return false
  let [e] := (part.body.nodes.flatMap (·.evs)).filter (fun
    | .formEntries .. => true
    | _ => false) | return false
  let .formEntries r m keys sym := e | return false
  let c := ctxAt inp.tc (fun _ _ => false) part.body 0
  let accesses := evAccesses oneRead c {} 0 e
  let bindings := if through then ["m", "ks"] else ["m"]
  let expected : List (SAccess Ty) := bindings.map (fun x => ⟨.read, [bindingLoc x], false, none, none⟩) ++
    [⟨.read, resolve {} selector, false, some selector, none⟩, ⟨.write, [bindingLoc r], false, none, none⟩]
  return (unreadBodies inp).isEmpty && q == selector && keys == selector && sym == i &&
    m == ⟨.binding "m", [.deref]⟩ && sameAccesses accesses expected

#eval expectEq "a set is read once after its map and any reference binding"
  [setReads "fn f(m: &ConcurrentHashMap<u8>, keys: KeySet) -> result: unit reads(m) { let e = &m^[keys]; return unit; }"
     ⟨.binding "keys", []⟩ false,
   setReads "fn f(m: &ConcurrentHashMap<u8>, ks: &KeySet) -> result: unit reads(m), reads(ks) { let e = &m^[ks^]; return unit; }"
     ⟨.binding "ks", [.deref]⟩ true,
   setReads ("fn f(m: &ConcurrentHashMap<u8>) -> result: unit reads(m) { " ++
     "let keys = key_set_new(capacity: 0_u64); let e = &m^[keys]; return unit; }")
     ⟨.binding (binderName "keys" [0]), []⟩ false]
  [true, true, true]

/-- Compare the accesses of a source borrow, including the suffix after
an empty key. The two endpoint bindings occur only in the direct case. -/
private def byteReads (text : String) (saved : Bool) (width : Nat) : Bool := Id.run do
  let some inp := inputsOf text | return false
  let .ok bodies := readBodies inp | return false
  let some (some part) := bodies.parts.lookup "f" | return false
  let [e] := (part.body.nodes.flatMap (·.evs)).filter (fun
    | .formRef .. => true
    | _ => false) | return false
  let .formRef r p := e | return false
  let [.deref, .key i] := p.steps | return false
  let some fn := bodies.parts.findIdx? (·.1 == "f") | return false
  let [(_, pos, phase, _)] := (bodies.capturesAt fn).filter (·.1 == i) | return false
  let some (owner, _) := bodies.nodeAt "f" (pos, phase) | return false
  if owner != fn then return false
  let some q := part.body.keyOperand? i | return false
  let c := ctxAt inp.tc (fun _ _ => false) part.body 0
  let got := evAccesses ⟨fun _ => width, false⟩ c {} 0 e
  let read (x : String) : SAccess Ty := ⟨.read, [bindingLoc x], false, none, none⟩
  let before := if saved then
      [read "m", { (read "k") with subject := some (.key ⟨some "k", i, none⟩) }]
    else [read "m", read "a", read "lo", read "hi"]
  let after : SAccess Ty := ⟨.write, [bindingLoc r], false, none, none⟩
  let bytes := (got.drop before.length).take width
  return sameAccesses (got.take before.length) before &&
    bytes.length == width && bytes.zipIdx.all (fun (a, n) =>
      match a.subject with
      | some (.key k) => k.sym == i && k.byte == some n && a.kind == .read &&
          a.place.isNone && !a.updateTarget && decide (a.locs = resolve {} q)
      | _ => false) &&
    sameAccesses (got.drop (before.length + width)) [after]

#eval expectEq "a direct byte key reads its base and endpoints, a saved key its holder"
  ([0, 1, 2].map fun n =>
    (byteReads "fn f(m: &ConcurrentHashMap<u8>, a: &Array<u8, 2>, lo: u64, hi: u64) -> result: unit reads(m), reads(a) { let e = &m^[&a^[lo..hi]]; return unit; }" false n,
     byteReads "fn f(m: &ConcurrentHashMap<u8>, k: &[u8]) -> result: unit reads(m), reads(k) { let e = &m^[k]; return unit; }" true n))
  [(true, true), (true, true), (true, true)]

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
