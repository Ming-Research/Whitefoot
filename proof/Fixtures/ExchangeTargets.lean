import Fixtures.OwnershipProbes
import Fixtures.OwnershipCounterexamples
import Fixtures.Chapter6Testing
import Whitefoot.ExchangeOf
import Whitefoot.TypeProof.Storage

/-! Probe: exchanges run through the fixtures' ordinary lowering. -/

namespace ExchangeTargets

open Kernel OwnFixture OwnCounter

section
open Kernel.Modules Kernel.Modules.Fixtures Kernel.Modules.Fixtures.Chapter6Testing
/-- `fn f(a: &t, b: &u) writes(a), writes(b) { swap(first: a, second: b); }` -/
private def source (t u : TyW) : List (String × List String) :=
  let call := callW (here "swap") (cat 102 118)
    [("first", rd "a" (cat 105 109)), ("second", rd "b" (cat 112 117))]
  let p := constructed [unitGeneric "f" [] 100 [stmt (.call call) (cat 102 119)]
    [{ name := "a", kind := "&", ty := t }, { name := "b", kind := "&", ty := u }]
    [.lit "writes", .binder "a", .lit "writes", .binder "b"], mainWith []]
  (moduleReports fixtureParams l3Fixture p Kernel.Modules.Fixtures.bundleModule).map fun x => (x.2.rule, x.2.payload)

private def sourceTypesDiffer := source (tyP "u64") (tyP "u8")
private def sourceCopy := source (tyP "u64") (tyP "u64")

end

private def leafNode : Owned := strct [storage 0 1 0 [none]]
private def over (v : Owned) : Owned := strct [storage 1 1 0 [some v]]
private def below : RPlace T := at_ "x" [.field 0, .index "Slots<WinNode>" 0]
private def bound : List (Nat × Query T) := [(0, .ltLen 0 (at_ "x" [.field 0]))]

private def direct (v : Owned) (p q : RPlace T) : Lowered :=
  { prog := [{
      locals := [("x", "WinNode", .own)],
      nodes := [
        nd [.init "x" (.leaf (lit v))] [1],
        nd [.swap p q, .scopeExit []] [2],
        nd [.scopeExit [["x"]]] [3],
        nd [retStatus 0] []] }],
    facts := bound }

private def viaRef (v : Owned) (p q : RPlace T) : Lowered :=
  { prog := [{
      locals := [("x", "WinNode", .own), ("r", "WinNode", .ref)],
      nodes := [
        nd [.init "x" (.leaf (lit v))] [1],
        nd [.formRef "r" below] [2],
        nd [.swap p q, .scopeExit []] [3],
        nd [.scopeExit [["x", "r"]]] [4],
        nd [retStatus 0] []] }],
    facts := bound }

private def joined (inside : Bool) (p q : RPlace T) : Lowered :=
  { prog := [{
      locals := [("x", "WinNode", .own), ("y", "WinNode", .own), ("go", "bool", .own), ("r", "WinNode", .ref)],
      nodes := [
        nd [.init "x" (.leaf (lit (over (over leafNode)))), .init "y" (.leaf (lit leafNode)),
          .init "go" (.leaf (lit (bool inside)))] [1],
        nd [.branch (B "go")] [2, 3],
        nd [.formRef "r" below] [4],
        nd [.formRef "r" (B "y")] [4],
        nd [.swap p q, .scopeExit []] [5],
        nd [.scopeExit [["x", "y", "go", "r"]]] [6],
        nd [retStatus 0] []] }],
    facts := bound }

private def pairOf (t u : T) (v w : Owned) : Lowered :=
  { prog := [{
      locals := [("x", t, .own), ("y", u, .own)],
      nodes := [
        nd [.init "x" (.leaf (lit v)), .init "y" (.leaf (lit w))] [1],
        nd [.swap (B "x") (B "y"), .scopeExit []] [2],
        nd [.scopeExit [["x", "y"]]] [3],
        nd [retStatus 0] []] }] }

private def out1 (a b : Nat) : Owned := strct [strct [u a], u b]

private def fieldEnding (i j : Nat) : Lowered :=
  { prog := [{
      locals := [("rows", "Array<Outer>", .own)],
      nodes := [
        nd [.init "rows" (.leaf (lit (full [out1 1 2, out1 3 4])))] [1],
        nd [.call 1 [.ref (B "rows"), .own (lit (u i)), .own (lit (u j))] [B "rows"] none false] [2],
        nd [.scopeExit [["rows"]]] [3],
        nd [retStatus 0] []] },
      { params := [("rows", "Array<Outer>", .ref), ("i", "u64", .own), ("j", "u64", .own)],
        row := [rowWrites "rows"], syms := [(100, "i"), (101, "j")],
        nodes := [
          nd [.swap (via "rows" [.index "Array<Outer>" 100, .field 0])
            (via "rows" [.index "Array<Outer>" 101, .field 0]), .scopeExit []] [1],
          nd [retUnit] []] }],
    facts := [(1, .ltLen 100 ⟨.refParam "rows", []⟩), (1, .ltLen 101 ⟨.refParam "rows", []⟩)] }

private def verdicts (L : Lowered) : List String :=
  (List.range L.prog.length).flatMap fun fn =>
    match L.prog[fn]? with
    | none => []
    | some b => (List.range b.nodes.length).flatMap fun j =>
      match nodeAt? cells L.prog L.pr fn j with
      | some (c, a, node) => node.evs.flatMap fun
        | .swap p q => (resolve a p).flatMap fun l => (resolve a q).map fun m =>
            s!"{reprStr (judgeLoc c.tc c.proves l m)} copy {(b.placeTy cells p).map cells.copy}"
        | _ => []
      | none => []

private def judged (L : Lowered) : List Bool :=
  (List.range L.prog.length).flatMap fun fn =>
    match L.prog[fn]? with
    | none => []
    | some b => (List.range b.nodes.length).flatMap fun j =>
      match nodeAt? cells L.prog L.pr fn j with
      | some (c, a, node) => node.evs.filterMap fun
        | .swap p q => some (judgeOp11 (exchangeOf c ((b.placeTy cells p).any cells.copy) a p q)).accepts
        | _ => none
      | none => []

/-- `r` names `x` or `x.w[0]`; both operands go through it. -/
private def oneCapture : Lowered :=
  { prog := [{
      locals := [("x", "WinNode", .own), ("go", "bool", .own), ("r", "WinNode", .ref)],
      nodes := [
        nd [.init "x" (.leaf (lit (over (over leafNode)))), .init "go" (.leaf (lit (bool true)))] [1],
        nd [.branch (B "go")] [2, 3],
        nd [.formRef "r" below] [4],
        nd [.formRef "r" (B "x")] [4],
        nd [.swap (via "r") (via "r"), .scopeExit []] [5],
        nd [.scopeExit [["x", "go", "r"]]] [6],
        nd [retStatus 0] []] }],
    facts := bound }

/-- `f(a: &WinNode, b: &WinNode) writes(a), writes(b)` exchanges its parameters' referents. -/
private def twoParams (told : Bool) : Lowered :=
  { prog := [{
      locals := [("x", "WinNode", .own), ("y", "WinNode", .own)],
      nodes := [
        nd [.init "x" (.leaf (lit leafNode)), .init "y" (.leaf (lit (over leafNode)))] [1],
        nd [.call 1 [.ref (B "x"), .ref (B "y")] [B "x", B "y"] none false] [2],
        nd [.scopeExit [["x", "y"]]] [3],
        nd [retStatus 0] []] },
      { params := [("a", "WinNode", .ref), ("b", "WinNode", .ref)], row := [rowWrites "a", rowWrites "b"],
        nodes := [nd [.swap (via "a") (via "b"), .scopeExit []] [1], nd [retUnit] []] }],
    facts := if told then apartBoth 1 ⟨.refParam "a", []⟩ ⟨.refParam "b", []⟩ else [] }

/-- `f(&x.0, &x)` with `writes(a), writes(b.1)` exchanges `a^` and `b^.1`. -/
private def besideParam : Lowered :=
  { prog := [{
      locals := [("x", "OuterPair", .own)],
      nodes := [
        nd [.init "x" (.leaf (lit (strct [out1 1 2, out1 3 4])))] [1],
        nd [.call 1 [.ref (at_ "x" [.field 0]), .ref (B "x")] [at_ "x" [.field 0], at_ "x" [.field 1]] none false] [2],
        nd [.scopeExit [["x"]]] [3],
        nd [retStatus 0] []] },
      { params := [("a", "Outer", .ref), ("b", "OuterPair", .ref)], row := [rowWrites "a", rowWrites "b" [.field 1]],
        nodes := [nd [.swap (via "a") (via "b" [.field 1]), .scopeExit []] [1], nd [retUnit] []] }],
    facts := apartBoth 1 ⟨.refParam "a", []⟩ ⟨.refParam "b", [.field 1]⟩ }

section
local instance : DecidableEq Ty := Ty.decEq

private def groupTy := Ty.named (.program Kernel.bundleModule "Group") [] [] []
private def mapTy := Ty.prelude "ConcurrentHashMap" [groupTy]
private def entriesTy := Ty.prelude "Entries" [groupTy]
private def groupCells := L3.actualCells (Inventory.of [("Group", {
  fields := [{ name := "keys", ty := keySetTy }] })]) (fun _ => none)

/-- `entries = &m^[k]`, `swap(&entries^[8], &entries^[9])`, with `k` the set of an entry of `m` or a local. -/
private def entrySwap (inside : Bool) : String :=
  let c : Ctx Ty := {
    tc := groupCells
    body := { params := [("m", mapTy, .own), ("keys", keySetTy, .own)], locals := [("entries", entriesTy, .ref)] }
    node := 0
    pr := fun _ q => match q with
      | .ltLen .. | .variant .. => true
      | _ => false }
  let set : RPlace Ty := if inside then ⟨.binding "m", [.key 1, .payload 1 0, .field 0]⟩ else ⟨.binding "keys", []⟩
  let entry := fun i => (⟨.binding "entries", [.deref, .index entriesTy i]⟩ : RPlace Ty)
  let (s, formed) := evStep c (entryState c.body) (.formEntries "entries" ⟨.binding "m", []⟩ set 7)
  let e := Ev.swap (entry 8) (entry 9)
  s!"\nentries, set inside {inside}: formed {formed.length} step {(evStep c s e).2.map (·.rule)} apart {argumentsApart c s e} " ++
  s!"op11 {(judgeOp11 (exchangeOf c false s (entry 8) (entry 9))).accepts} " ++
  s!"old {(accessRejection c (writeEffect c s (entry 8)) (entry 9)).isNone}"

end

private def row1 (name : String) (L : Lowered) : String :=
  s!"\n{name}: rejections {rejectionsOf L}; formed {programFormed cells L.pr L.prog}; argsApart " ++
  s!"{programArgsApart cells L.pr L.prog}; missed {premisesMissed L}; unrealized {firstUnrealized L}; " ++
  s!"exit {(checkRun L).exit}; findings {(checkRun L).findings.length}; pairs {verdicts L}; op11 {judged L}"

#eval show IO Unit from IO.println (String.join [
  row1 "root,below deep" (direct (over (over leafNode)) (B "x") below),
  row1 "root,below shallow" (direct (over leafNode) (B "x") below),
  row1 "below,root deep" (direct (over (over leafNode)) below (B "x")),
  row1 "below,root shallow" (direct (over leafNode) below (B "x")),
  row1 "x,r^ deep" (viaRef (over (over leafNode)) (B "x") (via "r")),
  row1 "r^,x deep" (viaRef (over (over leafNode)) (via "r") (B "x")),
  row1 "r^,x shallow" (viaRef (over leafNode) (via "r") (B "x")),
  row1 "joined r^,x inside" (joined true (via "r") (B "x")),
  row1 "joined r^,x outside" (joined false (via "r") (B "x")),
  row1 "joined x,r^ outside" (joined false (B "x") (via "r")),
  row1 "types differ" (pairOf "WinNode" "Slots<u64>" leafNode (full [u 1])),
  row1 "copy" (pairOf "u64" "u64" (u 1) (u 2)),
  row1 "bindings" (pairOf "WinNode" "WinNode" leafNode (over leafNode)),
  row1 "field ending 0 1" (fieldEnding 0 1),
  row1 "field ending 1 1" (fieldEnding 1 1),
  row1 "one capture" oneCapture,
  row1 "same slot" swapSamePlace.low,
  s!"\nsource types differ: {sourceTypesDiffer}",
  s!"\nsource copy: {sourceCopy}",
  row1 "two parameters told" (twoParams true),
  row1 "two parameters untold" (twoParams false),
  row1 "beside parameter" besideParam,
  entrySwap true, entrySwap false])

end ExchangeTargets
