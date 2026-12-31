import Fixtures.MemberProbe.Programs
import Whitefoot.ConcurrencyProof.SourceStarts
import Whitefoot.ConcurrencyProof.CellTargetAccess
import Whitefoot.StateProof.Basics

/-! # One binding address at two different cell types

The input is a host outcome. Both branches make the first source call of
the root, with the same local name and declaration position in its body.
The launch and its cell come from the source rows. -/

namespace CellDomains

open Kernel DerivedSites

def worker (name ty : String) : List String :=
  ["fn " ++ name ++ "() -> result: unit pure {", "  let s = 0_" ++ ty ++ ";"] ++
  times 2 ["    set s = s +wrap 1_" ++ ty ++ ";"] ++ ["  return unit;", "}"]

def source : Source := programOf (["alias exit_status = std::process::exit_status;"] ++
  worker "small" "u8" ++ worker "large" "u64" ++ [
    "fn main() -> status: std::process::ExitStatus pure {",
    "  let n = choose();",
    "  if n == 0_u64 {", "    small();", "  } else {", "    large();", "  }",
    "  return exit_status(code: 0_u8);", "}"])

def code : Started SiteCode :=
  let base := MemberProbe.codeOf source
  let prm := { base.params with
    callee := fun src path => if path == ["choose"] then .external "choose" else base.params.callee src path
    target := fun _ _ => some { name := "choose", params := [], copy := true, kind := .host "choose" [] false }
    discarded := fun _ _ => some [secondCaseWalk] }
  ⟨siteCodeOf { base with params := prm }, {}, EntryStart.formed_empty⟩

def input (n : Int) : Env :=
  { inputs := { hostOutcome := fun _ _ => .owned (.int 64 false n) } }

/-- The operation and the initial value checked by the probe come from the
very row to which the source theorem applies. -/
def checked {r : StrandReach} {pt : SourcePt} {act : ActId} {s t : Store}
    {evs : List RowEvent} {ms : List (SourcePt × List (String × Held))}
    {cell : Cell} {next : SourcePt}
    (row : execRow r (Code.rowAt code pt act) s [] = .ok t evs (.overlap ms [cell] next)) :
    {x : CellPart // x.In [cell] ∧ x.family.Lawful (Varied.sourceDomain x) ∧
      Segments.Legal (Varied.sourceDomain x) x.family x.family.initialCopy ∧
      ∃ site d, code.code.siteAt pt = some site ∧
        (site.cells code.code.base.params code.code.base.source)[x.index]? = some d ∧
        x.cell = .binding (homeIn pt.inside act d.root) d.root ∧ x.sub = [] ∧
        d.family = x.family ∧ d.how.family? = some x.family} :=
  let one := (SourceDomains.declarations (c := code) row).1
  let part : (cell.part 0).In [cell] := Cell.part_in (i := 0) rfl (one cell (by simp))
  let law := SourceDomains.lawful (c := code) row part
  ⟨cell.part 0, part, law, Segments.legal_initial law,
    CellTargetAccess.selected (code := code.code) (pt := pt) (act := act) row part⟩

def value (bits : Nat) (j : Bool) : Option Held :=
  some (.owned (.int bits false (if j then 1 else 0)))

/-- Keep the stores whose initialization the comparison proves. Even a
successful store write at a different width cannot serve as a start. -/
def alternatives {r : StrandReach} {pt : SourcePt} {act : ActId} {s t : Store}
    {evs : List RowEvent} {ms : List (SourcePt × List (String × Held))}
    {cell : Cell} {next : SourcePt} {x : CellPart} {e : Owned} {op : Owned → Owned → Owned}
    (row : execRow r (Code.rowAt code pt act) s [] = .ok t evs (.overlap ms [cell] next))
    (part : x.In [cell]) (post : Machine SourcePt) (bits : Nat)
    (size : bits = 8 ∨ bits = 64) (fam : x.family = .op e op)
    (width : Varied.cellTypeOf e = CellTy.int bits false)
    (stores : Bool → Store) (put : ∀ j, post.store.put x.cell (value bits j) = some (stores j)) :
    {u : Bool → Store //
      Varied.Progress (Varied.orderedAt x (Varied.sourceDomain x)) some none
        (Varied.replace post u) (Varied.replace post u) ∧
      ∀ other, other ≠ bits → ∀ j, ¬ x.family.Starts (Varied.sourceDomain x) (value other j)} := by
  have domain : Varied.sourceDomain x = Varied.CellTy.Values (.int bits false) := by
    unfold Varied.sourceDomain
    rw [fam]
    exact congrArg Varied.CellTy.Values width
  have legal (j : Bool) : x.family.Starts (Varied.sourceDomain x) (value bits j) := by
    rw [domain, fam]
    exact HasType.int bits false (if j then 1 else 0) (by
      rcases size with h | h <;> rw [h] <;> cases j <;> decide)
  have init := SourceDomains.ordered (c := code) (m := post) row part (value bits) legal put
  refine ⟨stores, init.2.2, ?_⟩
  intro other ne j bad
  rw [domain, fam] at bad
  have typed : Varied.CellTy.Values (.int bits false) (.int other false (if j then 1 else 0)) := bad
  exact ne (CellTy.int.inj (Varied.typeOf_typed typed)).1

def probe {r : StrandReach} {pt : SourcePt} {act : ActId} {s t : Store}
    {evs : List RowEvent} {ms : List (SourcePt × List (String × Held))}
    {cell : Cell} {next : SourcePt} {x : CellPart}
    (row : execRow r (Code.rowAt code pt act) s [] = .ok t evs (.overlap ms [cell] next))
    (part : x.In [cell]) (post : Machine SourcePt) (bits : Nat) : Except String Nat := do
  if size : bits = 8 ∨ bits = 64 then
    match fam : x.family with
    | .mark _ => throw "expected an operation"
    | .op e _ =>
      if width : Varied.cellTypeOf e = CellTy.int bits false then
        match left : post.store.put x.cell (value bits false), right : post.store.put x.cell (value bits true) with
        | some a, some b =>
          let stores := fun j : Bool => if j then b else a
          let pair := alternatives (pt := pt) (act := act) row part post bits size fam width stores
            (by intro j; cases j; exact left; exact right)
          -- Keep the number and address fixed. The store accepts the other
          -- width, but its actual lookup cannot initialize this launch.
          let other := if bits = 8 then 64 else 8
          have different : other ≠ bits := by
            rcases size with h | h <;> simp [other, h]
          for j in [false, true] do
            match put : post.store.put x.cell (value other j) with
            | none => throw "wrong-width control could not be stored"
            | some u =>
              let rejected : {s : Store // ¬ x.family.Starts (Varied.sourceDomain x) (s.get? x.cell)} :=
                ⟨u, by rw [StateProof.get?_put_self put]; exact pair.property.2 other different j⟩
              unless rejected.val.get? x.cell == value other j do
                throw "wrong-width control changed during storage"
          let some (.owned v) := (pair.val true).get? x.cell | throw "replacement missing"
          unless (pair.val false).get? x.cell == some (.owned (.int bits false 0)) &&
              (pair.val true).get? x.cell == some (.owned (.int bits false 1)) do
            throw "replacement changed"
          let .int actual false := Varied.cellTypeOf v | throw "expected unsigned value"
          return actual
        | _, _ => throw "replacement failed"
      else throw "the domain of the launch differs from the declaration"
  else throw "unexpected declaration width"

def launch (env : Env) : Nat → Machine SourcePt → Except String (Place × Nat × Nat)
  | 0, _ => .error "no launch within the fixture"
  | fuel + 1, m => do
    let some st := m.strand? [] | throw "no root strand"
    let some f := st.frames.head? | throw "no frame"
    let some post := stepBy code env.inOrder m [] | throw s!"no step in {f.point.fn} at {f.point.pos}"
    match ran : execRow st.reach (Code.rowAt code f.point f.act) m.store [] with
    | .ok store _ (.overlap ms [cell] _) =>
      let some site := code.code.siteAt f.point | throw "missing source site"
      let [decl] := site.cells code.code.base.params source | throw "expected one declared cell"
      let .op _ (.int bits false) := decl.how | throw "expected unsigned accumulation"
      let zero := some (Held.owned (.int bits false 0))
      let declared := checked (pt := f.point) (act := f.act) ran
      let x := declared.val
      unless ms.length == 2 && post.members.length == 2 && post.members.all (fun p => !p.2.taken) &&
          f.act == ([], 1) && cell.cell == Place.binding f.act (binderName "s" [0]) &&
          store.get? cell.cell == zero && x.family.initialCopy == zero &&
          st.reached x.cell == Place.binding (homeIn f.point.inside f.act decl.root) decl.root &&
          m.store.get? (st.reached x.cell) == zero do
        throw s!"wrong launch in {f.point.fn} at {reprStr f.act}"
      let some active := post.strand? [] | throw "missing starter"
      let first :: second :: _ := active.frames | throw "missing member frames"
      let [a, b] := ms | throw "expected two entries"
      let count := m.counts f.origin
      let child := fun (i : Nat) => f.origin ++ [count.started + i]
      let key := fun (i : Nat) => (child i, (⟨f.origin, count.sites, i, false⟩ : MemberKey))
      unless post.members == m.members ++ [key 0, key 1] &&
          first.origin == child 0 && first.act == (child 0, 0) && first.point == a.1 &&
          second.origin == child 1 && second.act == (child 1, 0) && second.point == b.1 &&
          active.pending.isEmpty && post.store.get? x.cell == zero && m.store.get? x.cell == zero do
        throw "wrong ordered entry"
      let width ← probe (pt := f.point) (act := f.act) ran declared.property.1 post bits
      return (cell.cell, bits, width)
    | _ => launch env fuel post

#eval show IO Unit from do
  let .ok (p, a, left) := launch (input 0) 80 (Machine.start code)
    | throw <| IO.userError s!"small: {reprStr (launch (input 0) 80 (Machine.start code))}"
  let .ok (q, b, right) := launch (input 1) 80 (Machine.start code)
    | throw <| IO.userError s!"large: {reprStr (launch (input 1) 80 (Machine.start code))}"
  unless p == q && a == 8 && b == 64 do
    throw <| IO.userError s!"expected one address at u8 and u64, got {reprStr (p, a, q, b)}"

  unless left == a && right == b do
    throw <| IO.userError s!"wrong start widths: u{left} for u{a}, u{right} for u{b}"

theorem no_common_domain (p : Place) (T : Place → Owned → Prop)
    (small : T p = Varied.CellTy.Values (.int 8 false))
    (large : T p = Varied.CellTy.Values (.int 64 false)) : False := by
  have zero : T p (.int 8 false 0) := by
    rw [small]
    exact .int 8 false 0 (by decide)
  rw [large] at zero
  cases zero

end CellDomains
