import Whitefoot.Attempts
import Whitefoot.OwnProofs.CallAccess
import Whitefoot.OwnProofs.RowPart
import Fixtures.KeyFixture

/-! # An update takes storage before a later argument forms a byte key -/

namespace KeyUpdateTesting
open Kernel OwnFixture OwnCounter KeyFixture

private def pages := "Paged<u8>"
private def tc : TypeCells T := { cells with
  elem := fun t => if t == pages then some "u8" else cells.elem t
  pageSize := fun t => if t == pages then 4 else cells.pageSize t
  window := fun t => t == pages || cells.window t
  rangeKind := fun t => if t == pages then some .run else cells.rangeKind t }
private def entry := at_ "table" [.key 5]
private def page (x : String) := at_ x [.page pages 1]
private def update : Ev T := .update (B "data") 1 [.own (bare entry)] []
private def caller (x : String) : Body T := {
  params := [("data", pages, .own), ("other", pages, .own), ("table", "Map<u8>", .own)]
  offsets := operands [(5, page x)]
  nodes := [nd [update] [1], nd [retStatus 0] []] }
private def keep : Body T := {
  params := [("old", pages, .own), ("seen", "Option<u8>", .own)], results := [pages]
  nodes := [nd [.ret [.leaf (mv (B "old"))] none] []] }
private def pr := fun (_ _ : Nat) (_ : Query T) => false
private def ctx (x : String) := ctxAt tc (pr 0) (caller x) 0
private def live := entryState (caller "data")

private def checks (x : String) :=
  let c := ctx x
  let prog := [caller x, keep]
  [targetConsumed c (B "data"), (evStep c live update).2.isEmpty,
   (laterArgumentRejections c live update).isEmpty, argumentsApart c live update,
   programArgsApart tc pr prog, programPlacesNamed tc pr prog, callsTyped tc prog,
   accepted tc pr prog]

private def act : ActId := ([], 0)
private def data := Place.binding act "data"
private def value : Held := .owned (storage 1 4 0 [some (.int 8 false 97), none, none, none])
private def before : Store := { acts := [act], roots := [
  (data.root, value), ((Place.binding act "other").root, value),
  ((Place.binding act "table").root, .owned (.emptyMap 0))] }
private def after := before.setRoot data.root none
private def rt (r : Root) := if r == (Place.binding act "table").root then some "Map<u8>" else some pages
private def acc (x : String) : Access := { kind := .read, place := (Place.binding act x).below [Layout.len] }
private def extent (x : String) := wordRead (resolve live (B x)) (B x) Layout.len
private def val : Valuation := fun i => if i == 5 then Sparse.index [97] else 0

#guard ["data", "other"].all fun x =>
  sameAccesses ((resolveAccesses oneRead (ctx x) live entry).take 1) [extent x]

private def progress (x : String) :=
  let a := acc x
  [accessMatches tc val before after act [] a (extent x),
   accessHeld (ctx x) val before after rt act [] a (extent x),
   data.overlaps a.place, (after.get? a.place).isSome]

#eval expectEq "the target and later map argument are distinct"
  (["data", "other"].map checks) [[true,true,false,false,false,true,true,false], List.replicate 8 true]

#eval expectEq "the page's length word disappears only under the taken target"
  (["data", "other"].map progress) [[true, true, true, false], [true, true, false, true]]


#eval expectEq "a copy target leaves its descriptor readable"
  (laterArgumentRejections { ctx "data" with tc := { tc with copy := fun _ => true } }
    live update).isEmpty true

private def take : Access := { kind := .consume, place := data, updateTarget := true }
-- Start at the cut after evaluating the literal page index.
private def next (x : String) : Row Unit :=
  withDescriptor ⟨.node "place" [], some (.node "atom" []), .page 4, tc.subscript pages⟩
    { place := Place.binding act x } (.owned (u 0)) fun h =>
      match h with
      | .range _ ps _ => Row.readKeyBytes ps fun key =>
        .read ((Place.binding act "table").entry key) fun _ => .finish (.goto ())
      | _ => .outside "expected a range"
private def prefixRow (x : String) : Row Unit := .consume data (fun _ => next x) true
private def prior : List RowEvent := [.access take (some value)]

private theorem took (x : String) : RowAdvance {} (prefixRow x) before take prior (next x) after :=
  .consume rfl rfl rfl rfl

private theorem stopped : ¬ (next "data").StartsDefined {} after := by
  change ¬ ∃ added row t, RowAdvance {} (next "data") after (acc "data") added row t
  rintro ⟨_, _, _, step⟩
  cases step with
  | read _ _ get => cases get

private theorem available : (next "other").StartsDefined {} after := by
  exact ⟨_, _, _, .read (v := .owned (u 1)) rfl rfl rfl⟩

private def runs (x : String) : Bool :=
  match execRow {} (prefixRow x) before [] with
  | .ok _ _ _ => true
  | _ => false

#eval expectEq "the page of the other binding still supplies its byte"
  [runs "data", runs "other"] [false, true]

private def trace (x : String) :=
  let c := ctx x
  [CallAccess.targetAccess c live (B "data")] ++
    resolveAccesses oneRead c live entry ++ valueRead oneRead c live entry

private def tested (x : String) :=
  let c := ctx x
  let prog := [caller x, keep]
  [namesFormed prog, programFormed tc pr prog, rowsCover tc pr prog,
   refArgsApart tc pr prog, writesFromRows prog, tailArgsFromParams tc pr prog,
   liveFit tc before (caller x) act [] live,
   accessMatches tc val before before act [data] take (CallAccess.targetAccess c live (B "data")),
   accessHeld c val before before rt act [] take (CallAccess.targetAccess c live (B "data")),
   readsKept (update.captures.filterMap c.body.keyVar?) (trace x),
   (trace x).all (accessUnderRow c []),
   accessHeld c val before after rt act prior (acc x) (extent x)]

#eval expectEq "the attempted read follows a real take"
  (["data", "other"].map tested) (List.replicate 2 (List.replicate 12 true))

end KeyUpdateTesting
