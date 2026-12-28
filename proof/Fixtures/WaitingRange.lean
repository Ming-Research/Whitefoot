import Fixtures.HandleTransfers

/-!
# Resolving an indexed handle in a single atomic begin

Compare the source offset (the range's length) with the ownership
node's selection (the first element of that range). Only the range
starting at slot one makes them agree in this execution.
-/

namespace WaitingRange

open Kernel Fixture FirstCaseProbe OwnFixture OwnCounter

private def prm : RowParams :=
  { firstCaseParams with
    measure := fun _ _ => some .elements
    subscript := fun _ _ => some (subscriptOf "Array<Shared>") }

private def source : Option (Source × SourceFn × Tree) := do
  let tree ← DeclaredPlaces.treeOf ("fn test(table: Array<Shared<u64>, 2>, k: &[Shared<u64>]) -> result: u64 reads(k) waits {\n" ++
    "  atomic value = &table[k^.len] {\n    return value^;\n  }\n}\n")
  let src := readSource tree
  let fn ← src.fn? "test"
  let (_, p) ← (atomicTargets (← stmtAt fn.body [0])).head?
  return (src, fn, p)

private def edge : Option Bool := do
  let (src, _, _) ← source
  let ty ← firstCaseTyOf ["Shared", "<", "u64", ">"]
  let params := { stateParamsOf prm src with exprTy := fun _ _ _ => some (.owned ty) }
  return ((srcCode prm params src).transfers firstCaseDerives).any fun (q, st, acts) =>
    q == SPt.of (sp "test" [0]) && st.isSome && match acts with
    | .read _ "k" [] :: .lengthOf .. :: .read _ "table" _ :: .atomic .. :: _ => true
    | _ => false

#guard edge == some true

private def tc : TypeCells T :=
  { cells with
    elem := fun t => if t == "Array<Shared>" || t == "Range<Shared>" then some "Shared" else cells.elem t
    rangeKind := fun t => if t == "Array<Shared>" || t == "Range<Shared>" then some .contiguous else cells.rangeKind t
    run := fun t => t == "Range<Shared>" || cells.run t
    noValue := fun t => t == "Range<Shared>" || cells.noValue t }

private def binder := binderName "value" [0, 0]

private def path : RPlace T := via "k" [.index "Range<Shared>" 0]

private def beginRow (src : Source) (fn : SourceFn) (p : Tree) (act : ActId) : Row Pt :=
  withHandles prm src act (scopeAt fn [0]) 80 [p] fun os =>
    match os with
    | [o] => .write (Place.binding act binder) (.ref ⟨.state o, []⟩)
        (.finish (.atomicBegin o {} (0, 6)))
    | _ => .outside "expected one handle"

private def program (src : Source) (fn : SourceFn) (p : Tree) (lo : Nat) : Lowered :=
  let hi := Sym.at (lo + 1)
  let body : Body T :=
    { locals := [("a", "Shared", .own), ("b", "Shared", .own), ("slots", "RingSlots", .own),
        ("table", "Array<Shared>", .own), ("k", "Range<Shared>", .ref), (binder, "u64", .ref)]
      nodes := [
        nd [.share "a" (.leaf (lit (u 0))) "u64"] [1],
        nd [.share "b" (.leaf (lit (u 1))) "u64"] [2],
        nd [.init "slots" (.agg false 0 [mv (B "a"), mv (B "b")])] [3],
        nd [.init "table" (.agg false 0 [lit (u 2), lit (u 2), lit (u 0), mv (B "slots")])] [4],
        nd [.formRange "k" (B "table") lo hi] [5],
        nd [.atomicBegin binder path []] [6],
        nd [.atomicEnd binder] [7],
        nd [.scopeExit [[binder, "k", "table", "slots", "b", "a"]]] [8],
        nd [retStatus 0] []] }
  let L : Lowered :=
    { prog := [body],
      facts := [(0, .le lo hi), (0, .leLen hi (B "table")), (0, .ltLen 0 (via "k"))] }
  { L with ins := [(0, (analyzeBody tc (L.pr 0) body).pass.ins)]
           patch := [((0, 5), fun row => match row with
             | .read ⟨.binding act _, _⟩ _ => beginRow src fn p act
             | _ => .outside "missing holder read")] }

private def check (lo : Nat) : Option (List Bool) := do
  let (src, fn, p) ← source
  let L := program src fn p lo
  let (m, f, res) ← stepAt L (0, 5)
  let .ok _ _ (.atomicBegin o ..) := res | none
  let (st, _) ← rootFrame m
  let (c, a, _) ← nodeAt? tc L.prog L.pr 0 5
  let val : Valuation := fun i => i.own
  let sa ← (resolveAccesses (keyWidths val) c a path).head?
  let .read q _ := beginRow src fn p f.act | none
  let h ← m.store.get? q
  let next ← stepBy L {} m []
  let .read r more := beginRow src fn p f.act | none
  let arrival : ArrivalAt firstCaseStateSetting :=
    { store := next.store, entry := m.store, history := ValidityDigest.ofTrace next.trace,
      place := placesAt m.store [] f.act referentBinding, took := fun _ => none }
  let current ← arrival.store.get? (← arrival.place "k")
  guard (sameHeld (some current) (next.store.get? r) &&
    firstCaseStateSetting.refValid arrival.history r.root)
  let .atomic held .. := (← next.strand? []).mode | none
  guard (next.ended.isNone && held == o)
  let .read slot _ := more current | none
  let .owned (.handle again) ← next.store.get? slot | none
  let .owned (.handle other) ← next.store.get? ((Place.binding f.act "table").below [Layout.slots, 0]) | none
  guard (other != o)
  let acc : Access := { kind := .read, place := q }
  return [accepted tc L.pr L.prog, programPlacesNamed tc L.pr L.prog,
    q == Place.binding f.act "k" && h.targets.isSome && sameHeld (some h) (some current),
    accessMatches tc val m.store m.store f.act [] acc sa,
    accessHeld c val m.store m.store (stackRootTy L.prog { node := some } st.frames m.store) f.act [] acc sa,
    Kernel.refValid next.trace r.root, !(Kernel.refValid #[] r.root),
    slot == (Place.binding f.act "table").below [Layout.slots, 1] && again == o,
    stepRealizes tc val L.prog { node := some } L.pr 0 5 m.store f.act (stepStoreBefore L m) st.frames res]

private def diagnose : Option (List OwnRejection × List Bool) := do
  let (src, fn, p) ← source
  let L := program src fn p 1
  let (m, f, .ok store evs ctl) ← stepAt L (0, 5) | none
  let (st, _) ← rootFrame m
  let (c, a, node) ← nodeAt? tc L.prog L.pr 0 5
  let val : Valuation := fun i => i.own
  let before := stepStoreBefore L m
  let rt := stackRootTy L.prog { node := some } st.frames
  let acts := nodeAccesses (keyWidths val) c a node.evs
  let caps := nodeCaptures c val f.act before a node.evs
  return (checkOwnership tc L.pr L.prog, [
    accessesHeld c val m.store before rt f.act evs acts,
    accessesMatch tc val m.store before f.act ctl.pendingDest (RowEvent.accesses evs) acts,
    controlMatches c 0 L.prog { node := some } val a node.evs store f.act ctl,
    stepLeaves c L.prog val m.store f.act before a node store evs ctl,
    fitsAfter c store f.act a node.evs ctl.pendingDest,
    refBindsMatch c val m.store store f.act a node.evs evs caps,
    writesMatchSources (keyWidths val) c before (RowEvent.accesses evs) a node.evs ctl,
    rowSources c L.prog val m.store rt f.act before ⟨a, 0, 0, []⟩ node.evs])
#eval diagnose
#eval check 1
#eval check 0
#guard check 1 == some (List.replicate 9 true)
#guard check 0 == some (List.replicate 8 true ++ [false])

end WaitingRange
