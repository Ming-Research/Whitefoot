import Fixtures.ProgramSource
import Whitefoot.ReadProgram.Boundaries
import Whitefoot.SuppliedConditions

/-!
# The boundaries of a program's functions

Each expected entry is written from [EFF-1], [WIN-2] and [REF-4], by the type
the entry's parameter has.
-/

namespace Kernel.ReadProgram.Fixtures

open Kernel.ReadRecords (instanceName)

/-- Rows that name a field, an element, a measure, a part of a window and a
range, and a parameter of a type argument's type. -/
def rows : SourceProgram := bundle
  "struct Pair {\n  low: u64;\n  high: u64;\n}\n\nfn field(p: &Pair) -> result: unit reads(p.low), writes(p.high) {\n  return unit;\n}\n\nfn push<T>(w: &Slots<T, 4>, x: T) -> result: unit writes(w.len), writes(w.next) {\n  return unit;\n}\n\nfn element(xs: &Array<Pair, 3>, i: u64, j: u64) -> result: unit reads(xs[i].low), writes(xs[i..j]) {\n  return unit;\n}\n\nfn bare(xs: &Array<Pair, 3>) -> result: unit writes(xs) {\n  return unit;\n}\n\nfn main() -> result: unit pure {\n  let w = slots_new::<u8, 4>();\n  push::<u8>(w: &w, x: 1_u8);\n  return unit;\n}\n"

def named_ (src : SourceProgram) (fn : String) : Option Callable :=
  (builtOf given src).callables.find? (·.inst.fn.name == fn)

def entriesOf (src : SourceProgram) (fn : String) : Option (List Entry × List RowRegion) :=
  (named_ src fn).map fun c => (c.row.map (·.entry), c.row.map (·.region))

#guard entriesOf rows "field" == some
  ([⟨.reads, "p", [.field "low"], false⟩, ⟨.writes, "p", [.field "high"], false⟩],
   [{ path := [.field "low"] }, { path := [.field "high"] }])
#guard entriesOf rows "push" == some
  ([⟨.writes, "w", [.measure "len"], false⟩, ⟨.writes, "w", [.part .next], false⟩],
   [{ path := [], selection := .measure "len" }, { path := [], selection := .window "next" }])
#guard entriesOf rows "element" == some
  ([⟨.reads, "xs", [.index "i", .field "low"], false⟩, ⟨.writes, "xs", [.range "i" "j"], false⟩],
   [{ path := [.index "i", .field "low"] }, { path := [], selection := .interval "i" "j" }])
#guard entriesOf rows "bare" == some ([⟨.writes, "xs", [], false⟩], [{ path := [] }])
-- a type parameter is the instance's type
#guard (named_ rows "push").map (·.params.map (·.2.text)) == some ["&Slots<u8, 4>", "u8"]
#guard ((builtOf given rows).unreadCallables.map (·.form)) == []

-- a declared field of a measure's name is the field
#guard entriesOf (bundle
  "struct Own {\n  len: u64;\n}\n\nfn f(p: &Own) -> result: unit writes(p.len) {\n  return unit;\n}\n\nfn main() -> result: unit pure {\n  return unit;\n}\n") "f" ==
  some ([⟨.writes, "p", [.field "len"], false⟩], [{ path := [.field "len"] }])

-- a name that is no field, measure or part of its type is unread
#guard ((builtOf given (bundle
  "struct Pair {\n  low: u64;\n}\n\nfn f(p: &Pair) -> result: unit reads(p.next) {\n  return unit;\n}\n\nfn main() -> result: unit pure {\n  return unit;\n}\n")).unreadCallables.map (·.form)) ==
  [.unreadRow]

/-! ## Contracts, of one result and of several -/

def contracts : SourceProgram := bundle
  "fn one<const n: u64>(x: u64) -> result: u64 pure contract {\n  requires x < n;\n  ensures result == x;\n} {\n  return x;\n}\n\nfn two(xs: &Slots<u8, 4>) -> (a: u64, b: u64) reads(xs) contract {\n  requires xs^.len < 3_u64;\n  ensures a < b;\n} {\n  return 0_u64, 1_u64;\n}\n\nfn main() -> result: unit pure {\n  let k = one::<9>(1_u64);\n  return unit;\n}\n"

def contractOf (src : SourceProgram) (fn : String) : Option Contract :=
  let b := builtOf given src
  (b.callables.find? (·.inst.fn.name == fn)).bind fun c => c.contract b.parts (b.relationInput.relSetting) some

def oneAt : Modules.Inst := ⟨.decl (bundleModuleOf contracts) "one", [[.const 9]], []⟩

#guard (contractOf contracts "one").map (fun c => (c.params, c.result, c.requires.length, c.ensures.length)) ==
  some (["x"], "result", 1, 1)
#guard (contractOf contracts "one").any fun c => c.requires.any fun
  | .rel (.cmp .lt (.name "x") (.name n)) => n == constantName (.parameter oneAt "n")
  | _ => false
-- a measure of a parameter is read as one, and each result as a field of the one value a call gives
#guard (contractOf contracts "two").any fun c => c.result.endsWith " results"
#guard (contractOf contracts "two").any fun c => c.requires.any fun
  | .rel (.cmp .lt (.measure _ "len") (.lit 64 false 3)) => true
  | _ => false
#guard (contractOf contracts "two").any fun c => c.ensures.any fun e =>
  match e.body with
  | .rel (.cmp .lt (.field (.name x) "a") (.field (.name y) "b")) => x == c.result && y == c.result
  | _ => false
#guard ((builtOf given contracts).unreadCallables.map (·.form)) == []

def boundaryOf_ (src : SourceProgram) (fn : String) : Option (Boundary Ty RelClause) :=
  let b := builtOf given src
  (b.callables.find? (·.inst.fn.name == fn)).bind b.boundary?

-- chapter 9 has each result as an own ordinal, and its clauses read them from the one value a call gives
#guard (boundaryOf_ contracts "two").map (fun d => (d.params.map (·.mode), d.results.length, d.requires.length, d.supplied)) ==
  some ([.ref], 2, 1, false)
#guard (boundaryOf_ contracts "two").any fun d => d.ensures.length == 1 && d.ensures.all fun e =>
  match e.stated with
  | .rel (.cmp .lt (.field (.name x) "a") (.field (.name y) "b")) => e.results == [x] && x == y
  | _ => false
#guard (boundaryOf_ contracts "one").any fun d => d.requires.any fun r =>
  r.closed.contains "x" && r.closed.contains (constantName (.parameter oneAt "n"))

/-! ## A function that no record defines -/

def outside : SourceProgram := modules
  "fn run() -> result: unit pure {\n  let x = 1_u64;\n  let y = pkg::a::probe(p: &x);\n  return unit;\n}\n"
  "public fn probe(p: &u64) -> result: u64 writes(p) waits contract {\n  ensures result < 9_u64;\n} doc \"Asks.\";\n" ""
  "" ""

#guard (named_ outside "probe").map (fun c => (c.bodied, c.waits, c.row.map (·.entry), c.unread.length)) ==
  some (false, true, [⟨.writes, "p", [], false⟩], 0)
#guard (contractOf outside "probe").map (·.ensures.length) == some 1
-- it is no function of the source
#guard (named_ outside "probe").any fun c => ((builtOf given outside).source.fn? c.name).isNone

/-! ## The functions a call may name, by one name -/

/-- Each function of a program with no source body: its name, the declaration
found by it, and the types its row writes. -/
def suppliedIn (src : SourceProgram) : List (String × Option (List (String × Bool) × String × List String)) :=
  let b := builtOf given src
  let o := outerOf b
  let I := b.relationInput
  let own : MT → Option I.chapterSetting.Ty := some
  let found (n : String) := (declarationOf? b o I.chapterSetting own n).map fun (sig, ty, written) =>
    (sig.params.map fun (x, _, r) => (x, r), MT.text ty, written.map MT.text)
  ((functionsOf b o fun _ => none).filter (·.boundary.supplied)).map fun f => (f.name, found f.name)

/-- One library function at two instances, and a function of a host module. -/
def supplies : SourceProgram := modules
  "fn run() -> result: unit pure {\n  let v = slots_new::<u8, 4>();\n  let w = slots_new::<u64, 4>();\n  place_back(window: &v, value: 1_u8);\n  place_back(window: &w, value: 2_u64);\n  let x = 1_u64;\n  let y = pkg::a::probe(p: &x);\n  return unit;\n}\n"
  "public fn probe(p: &u64) -> result: u64 writes(p) doc \"Asks.\";\n" "" "" ""

#guard (suppliedIn supplies).length == 5
#guard ((suppliedIn supplies).map (·.1)).eraseDups.length == 5
-- the window's own row writes its length and the next slot, at the type of each instance
#guard ["u8", "u64"].all fun t => (suppliedIn supplies).any fun x =>
  x.2 == some ([("window", true), ("value", false)], "unit", ["u64", t])
#guard (suppliedIn supplies).any fun x =>
  x.1 == instanceName ⟨.decl moduleA "probe", [], []⟩ && x.2 == some ([("p", true)], "u64", ["u64"])
-- a function of the source is no supplied one, and keeps the body it is given
#guard (functionsOf (builtOf given contracts) (outerOf (builtOf given contracts)) fun _ => none).map (·.name) ==
  ["main", instanceName ⟨.decl (bundleModuleOf contracts) "two", [], []⟩, instanceName oneAt]
#guard
  let b := builtOf given contracts
  let own : MT → Option b.relationInput.chapterSetting.Ty := some
  (declarationOf? b (outerOf b) b.relationInput.chapterSetting own "main").isNone

end Kernel.ReadProgram.Fixtures

namespace Kernel.ReadProgram.Fixtures

/-- The signature trusted at entry and the declaration seen by the caller
share a context. Only the latter gets the routed invariant of Meter. -/
private def closeCounts (bounded : Bool) : Option (Nat × Nat × Nat × Nat) := do
  let inv := if bounded then "  invariant small(m): m.inner <= 9_u8;\n" else ""
  let src := bundle ("struct Meter {\n  inner: u8;\n" ++ inv ++
    "}\n\nfn main() -> result: unit pure waits {\n  let made = Meter(inner: 5_u8);\n" ++
    "  let h = shared_new::<Meter>(value: made);\n  let r = shared_close::<Meter>(shared: move h);\n  return unit;\n}\n")
  let b := builtOf given src
  let o := outerOf b
  let prm := rowInputs b o (selectedOf b)
  let I := chapterInput b o prm
  let (a, s) ← o.apps.find? (·.1.name == "shared_close")
  let target ← o.calls.findSome? fun c =>
    (prm.target c.caller c.offset).filter fun t => t.name == a.id
  guard target.closes
  let (sig, ty, writes) ← declarationOf? b o I.chapterSetting some a.id
  let d ← (stateParams b o prm I).declared a.id
  guard (writes.isEmpty && sig.fn == target.name && sig.ctx.supplied && d.ctx.supplied)
  let names := fun (ps : List (String × MT)) => ps.map fun (x, t) => (x, MT.text t)
  guard (names sig.ctx.params == names d.ctx.params && names sig.ctx.results == names d.ctx.results)
  guard (sig.ctx.written == d.ctx.written && sig.ctx.consts == d.ctx.consts && MT.text ty == MT.text d.resultTy)
  let extra := Prelude.closedInvariants I.chapterSetting ty
  let promised := sig.contract.promising (if target.closes then extra else [])
  guard (d.contract.ensures.all fun e => match e.route, e.body with
    | some r, .rel (.cmp .le (.field (.name x) "inner") (.lit 8 false 9)) =>
      r.variant == "Some" && r.binds.any fun p => p.field == "value" && p.bound == x
    | _, _ => false)
  guard s.contract.ensures.isEmpty
  return (extra.length, sig.contract.ensures.length, d.contract.ensures.length, promised.ensures.length)

#guard closeCounts false == some (0, 0, 0, 0)
#guard closeCounts true == some (1, 0, 1, 1)
#eval closeCounts true

end Kernel.ReadProgram.Fixtures
