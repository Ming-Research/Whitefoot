import Fixtures.StatementInstances
import Fixtures.CallForms
import Fixtures.ChapterSetting
import Fixtures.DeclaredPlaces
import Fixtures.MapMeasures
import Fixtures.StatePlacesTesting
import Whitefoot.RowActsStatements.Common
import Whitefoot.Safety
import Whitefoot.StateProof.Header.Differs
import Whitefoot.StateProof.Header.NamedEntries
import Whitefoot.StateProof.Header.KeyReach
import Whitefoot.StateProof.Header.SparseOverlay
import Whitefoot.StateTypesProof

/-!
# A loop that selects a map's entries by a rebound key set [PRE-1, MSR-1, REF-1, REF-2]

The first program is `walk` of the conformance case, as its file writes it. Its
two rounds each select entries, read the length borrowed before the round, and
borrow the length of the new selection. The run of the rows is compared with the
symbolic code of the same source, header and all, at every arrival. The answers
are worked out by hand from the draft: a reference keeps the place it was formed
with, so both rounds read the length of the first selection, and the length
borrowed in the second round is that of the other set.

`walk` runs as the entry function of its source, its arguments references to a
caller's map and key sets. The smaller programs change one thing each. The case's
`main` runs from its start as far as the rows take it.
-/

namespace SelectionLoop

open Kernel Fixture DeclaredPlaces

/-! ## A payload write under a wildcard entry [STATE-3, STATE-5]

As in eff1-pos-entries-indexed-payload-row-one-object, the selected
entry holds Some(7), then Some(41). At the slot sequence the changed
path has two steps, any key followed by the payload. It cannot name
the slot sequence itself or the tag of the entry. -/

section
open StateProof

private def at97 (v : Int) : Sparse :=
  .cell (Sparse.index [97]) (.full (.int 8 false v) .nil) (.nil false)

private def cellsAt97 (v : Int) : Owned := .keyed (at97 v)

/-- The first insertion succeeds where a finite walk of old cells
cannot list the key, even for the empty byte string. -/
example (i : Nat) :
    ReachesWithKeys (.emptyMap 0) [Layout.slots, i] ∧
      ¬ HeaderPlaces.ListedIn (some (.emptyMap 0)) [Layout.slots, i] := by
  obtain ⟨_, set⟩ := Option.isSome_iff_exists.mp (show ((Owned.emptyMap 0).setAt [Layout.slots, i]
    (some (.agg false 1 (.full (.int 8 false 7) .nil)))).isSome = true by rfl)
  have reach := setAt_reaches set
  refine ⟨reach, fun listed => ?_⟩
  have mem := reach.listed.mp listed [Layout.slots] i (List.prefix_refl _) (.nil false) rfl
  exact List.not_mem_nil mem

/- A wildcard payload update preserves the variant even when the other
table contains a new entry, a removal or a consumed slot. -/
example : (at97 7).overlay (at97 41) (Sparse.payloadFrom []) = some (at97 41) := by rfl

private def emptySlots : Sparse := .nil false
private def consumed : Sparse := .cell (Sparse.index [97]) .nil emptySlots

example : emptySlots.overlay (at97 41) (Sparse.payloadFrom []) = some emptySlots := by rfl
example : (at97 7).overlay emptySlots (Sparse.payloadFrom []) = some (at97 7) := by rfl
example : consumed.overlay (at97 41) (Sparse.payloadFrom []) = some consumed := by rfl
example : (at97 7).overlay consumed (Sparse.payloadFrom []) = some (at97 7) := by rfl

private def beside97 (v : Int) : Sparse :=
  .cell (Sparse.index [97]) (.full (.int 8 false v) .nil)
    (.cell 0 (.full (.int 8 false 9) .nil) emptySlots)

example : (beside97 7).overlay (at97 41) (Sparse.payloadFrom []) = some (beside97 41) := by rfl

/- Whole entries can be added and removed. A raw integer cannot occupy
an Option slot. -/
example : emptySlots.overlay (at97 41) (fun _ b => b) = some (at97 41) := by rfl
example : (at97 7).overlay emptySlots (fun _ b => b) = some emptySlots := by rfl
example : (at97 7).overlay emptySlots (fun _ _ => some (.int 8 false 41)) = none := by rfl

/- A suffix below the payload replaces only the selected field. -/
private def pairAtZero (x y : Int) : Sparse :=
  .cell 0 (.full (.agg false 0 (.full (.int 8 false x) (.full (.int 8 false y) .nil))) .nil) emptySlots

example : (pairAtZero 7 9).overlay (pairAtZero 41 42) (Sparse.payloadFrom [0]) =
    some (pairAtZero 41 9) := by rfl

example : (cellsAt97 7).setAt [Sparse.index [97], 0] (some (.int 8 false 41)) =
    some (cellsAt97 41) := by rfl

example : (cellsAt97 7).at? [Sparse.index [97]] ≠ (cellsAt97 41).at? [Sparse.index [97]] ∧
    ((cellsAt97 7).at? [Sparse.index [97]]).bind Owned.tag? =
    ((cellsAt97 41).at? [Sparse.index [97]]).bind Owned.tag? := by
  constructor
  · change some (Owned.agg false 1 (.full (.int 8 false 7) .nil)) ≠
      some (Owned.agg false 1 (.full (.int 8 false 41) .nil))
    intro eq
    cases eq
  · rfl

/-- Even admitting every change below any entry cannot relate these
two contents in the aggregate-only header comparison. -/
example (N R : PlaceSet) (above : ¬ N []) :
    ¬ DiffersAt N R (cellsAt97 7) (cellsAt97 41) := by
  intro d
  rcases d.plain (fun _ _ _ eq => by cases eq) with here | eq
  · exact above here
  · unfold cellsAt97 at eq
    cases eq

/-- The converse problem for the overlay. Even taking every listed
part checks nothing below the keyed node when reach requires aggregates. -/
example (N : PlaceSet) (above : ¬ N []) :
    TakesAt N (cellsAt97 7) (cellsAt97 41) := by
  intro p listed reaches _
  cases p with
  | nil => exact (above listed).elim
  | cons i rest =>
    obtain ⟨_, _, _, at_, _⟩ := reaches [] i ⟨rest, rfl⟩
    change some (cellsAt97 7) = _ at at_
    unfold cellsAt97 at at_
    cases at_

example : takeFrom (cellsAt97 41) (cellsAt97 7) [Sparse.index [97], 0] = cellsAt97 7 := by
  rfl

end

private def path : System.FilePath :=
  "../tests/conformance/cases/share2-pos-entries-length-reference-across-loop-rounds-one-object.wf"

/-! ## The types the source writes -/

private def mapT : Ty := Ty.prelude "ConcurrentHashMap" [Ty.u8]
private def keysT : Ty := Ty.prelude "KeySet"
private def viewT : Ty := Ty.prelude "Entries" [Ty.u8]
private def entryT : Ty := Ty.option Ty.u8
private def sharedT : Ty := Ty.prelude "Shared" [mapT]
private def exitT : Ty := .named (.host "std::process::ExitStatus") [] [] []
private def stateT : Ty := ChapterSettingCases.ownTy "State"
private def bytesT : MT := .ref (.run false Ty.u8)
private def one (t : Ty) : MT := .ref (.one t)

/-- The types of the names and expressions of `walk`, and of the small programs, by
their text. -/
private def walkTypes : List (String × MT) :=
  [("m", one mapT), ("&m^", one mapT), ("m^", .owned mapT), ("spare", .owned keysT), ("movespare", .owned keysT)] ++
  ["first", "second", "chosen"].flatMap (fun x => [(x, one keysT), ("&" ++ x ++ "^", one keysT), (x ++ "^", .owned keysT)]) ++
  ["m^[first^]", "m^[second^]", "m^[chosen^]", "s^.users[first^]", "s^.other[second^]", "es^"].map (·, .owned viewT) ++
  ["before", "fresh", "es", "more", "picked", "&m^[first^]", "&m^[second^]", "&m^[chosen^]"].map (·, one viewT) ++
  ["&s^.users[first^]", "&s^.other[second^]"].map (·, one viewT) ++
  ["length", "word", "&before^.len", "&fresh^.len", "&es^.len"].map (·, one Ty.u64) ++
  ["length^", "word^", "before^.len", "fresh^.len", "es^.len", "seen", "extra", "third", "i", "#lower", "#upper", "0_u64",
    "1_u64", "2_u64", "5_u64", "size(es:before)", "fetch(word:length)", "total(run:bytes)",
    "size(es:picked)", "fill(es:picked)", "fill(es:es)"].map (·, .owned Ty.u64) ++
  ["slot", "&before^[0_u64]", "&es^[0_u64]", "&more^[0_u64]"].map (·, one entryT) ++
  ["slot^", "held", "before^[0_u64]", "es^[0_u64]", "None<u8>()"].map (·, .owned entryT) ++
  [("run", bytesT), ("bytes", bytesT), ("s", one stateT), ("s^", .owned stateT)] ++
  ["s^.users", "s^.other"].flatMap fun x => [(x, .owned mapT), ("&" ++ x, one mapT)]

/-- Those of the case's `main`. -/
private def mainTypes : List (String × MT) :=
  [("store_map", .owned mapT), ("movestore_map", .owned mapT), ("map_new::<u8>(capacity:2_u64)", .owned mapT),
   ("store", .owned sharedT), ("&store", one sharedT),
   ("shared_new::<ConcurrentHashMap<u8>>(value:movestore_map)", .owned sharedT),
   ("keys", .owned keysT), ("other", .owned keysT), ("&keys", one keysT), ("&other", one keysT),
   ("key_set_new(capacity:1_u64)", .owned keysT), ("names", .owned (Ty.prelude "Array" [Ty.u8] [.lit 2])),
   ("t", one mapT), ("t^", .owned mapT), ("length", .owned Ty.u64), ("length==2_u64", .owned Ty.bool),
   ("walk(m:t,first:&keys,second:&other)", .owned Ty.u64), ("std::process::exit_status(code:seen)", .owned exitT)] ++
  ["seen", "0_u8", "7_u8", "9_u8"].map (·, .owned Ty.u8) ++
  ["0_u64", "1_u64", "2_u64"].map (·, .owned Ty.u64) ++
  ["Some<u8>(value:7_u8)", "Some<u8>(value:9_u8)"].map (·, .owned entryT) ++
  ["&names[0_u64..1_u64]", "&names[1_u64..2_u64]"].flatMap fun k =>
    [(k, .ref (.run false Ty.u8)), ("t^[" ++ k ++ "]", .owned entryT), ("key_set_insert(keys:&keys,key:" ++ k ++ ")", .owned Ty.u64),
     ("key_set_insert(keys:&other,key:" ++ k ++ ")", .owned Ty.u64)]

private def textOf (t : Tree) : String := String.join (t.tokens.map (·.text))

/-- A function's types: those of the case's `main`, which alone has no parameters, or `walk`'s. -/
private def typesOf (f : SourceFn) : List (String × MT) := if f.params.isEmpty then mainTypes else walkTypes

private def bindingTy (f : SourceFn) (b : String) : Option MT := (typesOf f).lookup (b.takeWhile (· != '@')).toString

/-! ## The readings -/

/-- How the reader answers at a subscript of a map: a `KeySet` place selects by
the set and a borrow of a byte run by the bytes. A literal subscript selects an
entry of a selection by its offset. -/
private def keyOf (_ : Source) (s : Tree) : Option KeyOffset :=
  match s.kids with
  | [_, .node "atom" [.node "place" _], _] => some .set
  | [_, .node "atom" [.node "borrow_expr" _], _] => some .bytes
  | _ => none

private def selecting (prm : RowParams) : RowParams :=
  { prm with
    subscript := fun src s => if (keyOf src s).isSome then none else prm.subscript src s
    key := keyOf, measure := fun _ s => if textOf s == ".len" then some .entries else none
    step := fun src s => match textOf s with
      | ".users" => some 0
      | ".other" => some 1
      | _ => prm.step src s }

private def rows : RowParams := selecting { Fixture.params with callee := CallForms.callee }

/-- Each effect row reads its parameters' referents whole, and `fill` writes its own.
The rows of the small programs' `main` name the parameters they write (`program`, `given`).
`State` has two maps. -/
private def input : ChapterInput :=
  { ChapterSettingCases.input with
    inv := Inventory.of [("State", { fields := [{ name := "users", ty := mapT }, { name := "other", ty := mapT }] })]
    rowPaths := fun _ _ => [{ path := [] }]
    rowWrites := fun f => match f with
      | "fill" => [("es", { path := [] })]
      | "main" => ["m", "first", "second", "es", "more"].map fun x => (x, { path := [] })
      | _ => [] }

private def σ : StateSetting := input.chapterSetting

private def plain (params : List String) : Contract := { params, result := "result", requires := [], ensures := [] }

private def declared : String → Option (DeclaredFn σ)
  | "map_new" => some ⟨["capacity"], plain ["capacity"], .owned mapT, {}⟩
  | "shared_new" => some ⟨["value"], plain ["value"], .owned sharedT, {}⟩
  | "key_set_new" => some ⟨["capacity"], plain ["capacity"], .owned keysT, {}⟩
  | "key_set_insert" => some ⟨["keys", "key"], plain ["keys", "key"], .owned Ty.u64, {}⟩
  | "std::process::exit_status" => some ⟨["code"], plain ["code"], .owned exitT, {}⟩
  | "walk" => some ⟨["m", "first", "second"], plain ["m", "first", "second"], .owned Ty.u64, {}⟩
  | "main" => some ⟨[], plain [], .owned exitT, {}⟩
  | "size" | "fill" => some ⟨["es"], plain ["es"], .owned Ty.u64, { params := [("es", one viewT)] }⟩
  | "fetch" => some ⟨["word"], plain ["word"], .owned Ty.u64, { params := [("word", one Ty.u64)] }⟩
  | "total" => some ⟨["run"], plain ["run"], .owned Ty.u64, { params := [("run", bytesT)] }⟩
  | _ => none

private def isRef : MT → Bool
  | .ref _ => true
  | _ => false

/-- The kind of range a reference parameter of the type names, if any [PRE-1, REF-4]. -/
private def rangeOf (t : MT) : Option RangeMode :=
  if t.same (one viewT) then some .run else if t.same bytesT then some .contiguous else none

private def reading : SourceStateParams σ where
  entry f := (f.params.mapM fun x => (bindingTy f x).map fun t => (x, t, isRef t)).map fun params =>
    { fn := f.name, params, contract := plain f.params, ctx := {}
      ranges := params.filterMap fun (x, t, _) => (rangeOf t).map (x, ·) }
  declared := declared
  litTy
    | .int b s _ => some (.owned (.int b s))
    | .unit => some (.owned .unit)
    | _ => none
  exprTy f _ e := (typesOf f).lookup (textOf e)
  refOf
    | .owned t => some (one t)
    | _ => none
  stateOf t := if t.same (.owned sharedT) then some (.owned mapT) else none
  headerInvariants _ _ := []
  localInvariant _ _ := none
  separation _ _ := none
  rowReading st r args := (readOccurrence MT.ownedTy? st r args).map (.occurrence (Inventory.of []) [])

/-- The function of a source as its entry function. -/
private def alone (src : Source) (name : String) : Option Source :=
  (src.fn? name).map fun f => { src with fns := [{ f with name := "main" }] }

private def spec (src : Source) : FactsSpec σ :=
  { src, sym := Kernel.srcCode rows reading src, derives := ObligationProblem.derives, hist := ValidityDigest.ofTrace,
    referent := referentBinding }

/-! ## The start -/

private def lent (x : String) : Place := .binding ([], 0) x
private def table := lent "table"

/- The same header path reaches an absent key and a stored one. Neither
a slot in the lengths table nor the field below an entry is the entry. -/
private def entryNames (cover : Bool) : List Bool :=
  let loc : HeaderLoc := { root := "table", steps := [.run .entries], mode := some .run, cover }
  let m := Owned.emptyMap 0
  let q := (table.entry [97]).path
  let names := fun w => loc.namesEntry σ false w (.owned mapT) (.owned entryT)
  let put := m.setAt q (some (.agg false 1 (.full (.int 8 false 7) .nil)))
  [names m q, names m (table.entry []).path, put.any (fun w => names w q),
   names m [Layout.lengths, Sparse.index [97]], names m (q ++ [0]),
   loc.namesEntry σ false m (.owned mapT) (.owned Ty.u8) q]

#eval OwnFixture.expectEq "selected entry before and after a header cover"
  ([false, true].map entryNames) (List.replicate 2 [true, true, true, false, false, false])

/-- The caller holds two empty maps, a set `first` of two keys or of the keys given and a
set of one, a `State` of two empty maps, and two bytes. `spare` is a set it gives away,
`es` the entries of `first` in one map and `more` those of the other set in the other. -/
private def start (f : SourceFn) (first : Prelude.KeySet) : EntryStart :=
  { caller := [("table", .emptyMap 0), ("far", .emptyMap 0), ("two", first.owned), ("single", MapMeasures.oneKey.owned),
      ("state", .agg false 0 (Parts.ofList [some (.emptyMap 0), some (.emptyMap 0)])),
      ("raw", ChapterSettingCases.storage 2 2 0 (ChapterSettingCases.full [97, 98]))],
    args := ([("m", Held.ref table), ("first", .ref (lent "two")), ("second", .ref (lent "single")),
      ("es", (Sel.entries table first).capture [lent "two"]),
      ("more", (Sel.entries (lent "far") MapMeasures.oneKey).capture [lent "single"]), ("spare", .owned MapMeasures.oneKey.owned), ("s", .ref (lent "state")),
      ("bytes", .range (lent "raw").run ([0, 1].map fun i => (lent "raw").below [Layout.slots, i]) [])]).filter
        fun x => f.params.contains x.1 }

private def runOf (src : Source) (first : Prelude.KeySet := MapMeasures.twoKeys) : List (Machine SourcePt) :=
  match src.fn? "main" with
  | some f => FirstCaseProbe.picked ({ source := src, params := rows } : SourceCode) {} 900
      (startWith ({ source := src, params := rows } : SourceCode) (start f first))
  | none => []

private def root (x : String) (pos : SPos) : Root := .binding ([], 1) (binderName x pos)

/-- The point the root context is about to run. -/
private def at_ (m : Machine SourcePt) : Option SourcePt := ((m.strand? []).bind (·.frames.head?)).map (·.point)

private def ending (ms : List (Machine SourcePt)) : Option (List Held) := ms.getLast?.bind (·.ended)

/-- The length of a selection of `n` entries of the map by the set at `keys`. -/
private def lengthOf (n : Nat) (keys : String) : Held := .ref (table.below [Layout.lengths, n]) [lent keys]

/-- A value as a message shows it: a number, or a reference's places and key sets. -/
private def shown : Option Held → String
  | none => "nothing"
  | some (.owned (.int _ _ n)) => toString n
  | some h => s!"{reprStr (h.targets.getD [])} by {reprStr h.selectors}"

private def shownEnding : Option (List Held) → String
  | some [h] => shown (some h)
  | some hs => s!"{hs.length} results"
  | none => "nothing"

/-! ## The case's `walk` -/

/-- `seen` and `length` where a round has read the old length and is to borrow
the new one, in the order of the rounds, and then at the return. -/
private def readings (ms : List (Machine SourcePt)) : List (String × String) :=
  [[4, 0, 2], [5]].flatMap fun pos => (ms.filter fun m => !m.ended.isSome && (at_ m).any fun p => p.pos == pos && p.phase == 0).map fun m =>
    (shown (m.store.root? (root "seen" [3])), shown (m.store.root? (root "length" [2])))

private def expected : List (String × String) :=
  [lengthOf 2 "two", lengthOf 2 "two", lengthOf 1 "single"].map fun h => ("2", shown (some h))

/-- The run with another reference in `length` where the loop has ended, which the
symbolic code must refuse: the exit status alone does not see it. -/
private def mistaken (h : Held) (ms : List (Machine SourcePt)) : List (Machine SourcePt) :=
  ms.map fun m =>
    if (at_ m).any (·.pos == [5]) then { m with store := m.store.setRoot (root "length" [2]) (some h) } else m

/-- The expressions and bindings of a function whose types the source fixes and
the reading does not give. -/
private def untyped (src : Source) (f : SourceFn) : List String :=
  let wrong := fun (x : Option MT × Option MT) => match x with
    | (some a, some b) => !a.same b
    | _ => true
  let exprs := (typedExprs f).filterMap fun (pos, e) => do
    let t ← fixedType rows reading src (bindingTy f) (fun _ => none) f pos e
    guard (wrong (t, reading.exprTy f pos e))
    return textOf e
  let binds := (statementsOf f).flatMap fun (pos, s) => (introduced rows reading src f pos s).filterMap fun (b, t) =>
    if wrong (t, bindingTy f b) then some b else none
  let all := typeEquations rows reading src f (bindingTy f) fun _ => none
  exprs ++ binds ++ if exprs.isEmpty && binds.isEmpty && all.any wrong then ["another equation"] else []

/-! ## What the premises ask of a key

`PlacesRead` and `TypesRead` have clauses of a map's bracket alone. The theorems that
take them speak of this program only if its reading meets those too. -/

/-- `KeyOperand` of an offset `a` of the kind `k`. -/
private def operandOk (sp : SourceStateParams σ) (f : SourceFn) (pos : SPos) (a : Tree) (k : KeyOffset) : Bool :=
  (operandTy sp f pos a).any fun t =>
    match k with
    | .set => σ.rangeCells.any fun tc => tc.keySet t
    | .bytes => ((σ.referent t).bind σ.element).any fun u => σ.sameTy u (σ.int 8 false)

/-- `EntriesTyped` of a borrow of the type `ty`. -/
private def entriesOk (sp : SourceStateParams σ) (f : SourceFn) (pos : SPos) (m set : Tree) (ty : σ.Ty) : Bool :=
  let found : Option Bool := do
    let tc ← σ.rangeCells
    let map ← (sp.exprTy f pos (borrowOf m)).bind σ.referent
    let keys ← (sp.exprTy f pos (borrowOf set)).bind σ.referent
    let own ← sp.exprTy f pos (placeExpr set)
    let el ← tc.elem map
    let selected ← (σ.referent ty).bind tc.entryView
    return σ.sameTy own keys && tc.keySet keys && tc.keyed map && σ.sameTy selected el
  found.getD false

/-- The keyed brackets of a function's places, and the borrows by a key set. -/
private def keyedParts (prm : RowParams) (src : Source) (f : SourceFn) : List String × List String :=
  (((typedExprs f).flatMap fun (_, e) => match e.kids with
      | [.node "atom" [p]] => (p.kids.filter fun s => (prm.key src s).isSome).map textOf
      | _ => []).eraseDups,
    ((typedExprs f).filterMap fun (_, e) =>
      ((borrowedOutright e).bind (entriesBorrow? (prm.key src))).map fun _ => textOf e).eraseDups)

/-- What fails of these clauses in a function: of `PlacesRead`, `places` at each step
(`StepSelects`, with `KeySelects`), `keys` and `sets`, and of `TypesRead`, `entries`. -/
private def keyProblems (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) : List String :=
  (typedExprs f).flatMap fun (pos, e) =>
    let place := match e.kids with
      | [.node "atom" [p]] =>
        let selects := match placeBase? f pos p with
          | some (b, held, steps) => match Kernel.baseTy σ (bindingTy f) b held with
            | some t => StatePlacesTesting.stepsProblems prm src σ (fun _ => []) t steps
            | none => [s!"no type of {b}"]
          | none => []
        selects ++ p.kids.zipIdx.flatMap fun (s, i) => match prm.key src s, s.kids with
          | some k, .leaf _ :: a :: _ =>
            (if operandOk sp f pos a k then [] else [s!"offset {textOf s}"]) ++
              if k == .set && i + 1 != p.kids.length then [s!"a step after {textOf s}"] else []
          | _, _ => []
      | _ => []
    let entries := match (borrowedOutright e).bind (entriesBorrow? (prm.key src)), sp.exprTy f pos e with
      | some (m, set), some ty => if entriesOk sp f pos m set ty then [] else [s!"entries {textOf e}"]
      | _, _ => []
    place ++ entries

/-! ## The case's `main` -/

private def picks : List CallForms.Pick :=
  [("map_new", [Ty.u8], []), ("shared_new", [mapT], []), ("key_set_new", [], []), ("key_set_insert", [], []),
   ("key_set_insert", [], []), ("key_set_new", [], []), ("key_set_insert", [], [])]

/-- How the run of the whole program ends, or where and why it first stops. `store` is the
position of the statement that binds the shared object's handle. -/
private def mainRun (text : String) (store : SPos) : List String :=
  match CallForms.link text picks [("main", binderName "store" store)] (typed := selecting) with
  | none => ["the program does not link"]
  | some l =>
    match Kernel.run l.code (CallForms.answering [(([], 0), statusV 7)]) 4000 with
    | .ended h m => [if CallForms.wrongStatus m.trace.toList then "the host is passed another status"
        else s!"ended with {reprStr (resultStatus h)}"]
    | .outOfFuel _ => ["out of fuel"]
    | .stopped stops m => stops.map fun (s, why) =>
        let place := match ((m.strand? s).bind (·.frames.head?)).map (·.point) with
          | some (.source p) => s!"{p.fn} at {p.pos}"
          | _ => "inside a supplied function"
        match why with
        | .stuck text => s!"{place}: {text}"
        | other => s!"{place}: {reprStr other}"

/-- Whether the state has acts that evaluate the place of each write under a byte key,
and that read it, where the reader classifies brackets by `key`. -/
private def keyedActs (key : Source → Tree → Option KeyOffset) (src : Source) : List (Bool × Bool) := Id.run do
  let some f := src.fn? "main" | return []
  let rd : ActReads σ := { names := [("t", "t"), ("names", "names")], litTy := reading.litTy
                           exprTy := reading.exprTy f [], key := key src }
  return (typedExprs f).filterMap fun (_, e) =>
    match e.kids with
    | [.node "atom" [p]] =>
      if (textOf p).startsWith "t^[" then
        some ((placeActs rd "x" 60 p).isSome, (atomActs rd "x" 60 (.node "atom" [p])).isSome)
      else none
    | _ => none

/-- The case, its `walk` alone, and its text. -/
private def loaded : IO (Source × Source × String) := do
  let text ← IO.FS.readFile path
  let some tree := treeOf text | throw (IO.userError "the case does not parse")
  let src := readSource tree
  let some walk := alone src "walk" | throw (IO.userError "no walk")
  return (src, walk, text)

#eval show IO Unit from do
  let (src, _, _) ← loaded
  OwnFixture.expectEq "the types of the case" (src.fns.map fun f => (f.name, untyped src f)) [("walk", []), ("main", [])]

#eval show IO Unit from do
  let (src, _, _) ← loaded
  OwnFixture.expectEq "the keyed brackets of the case and the borrows by a key set" (src.fns.map (keyedParts rows src))
    [(["[first^]", "[chosen^]"], ["&m^[first^]", "&m^[chosen^]"]),
      (["[&names[0_u64..1_u64]]", "[&names[1_u64..2_u64]]"], [])]
  OwnFixture.expectEq "what the premises ask of a key" (src.fns.map (keyProblems rows reading src)) [[], []]

/-- Whether a problem is found in a function of the case under another reading. -/
private def finds (src : Source) (name problem : String) (prm : RowParams) (sp : SourceStateParams σ := reading) : Bool :=
  (src.fn? name).any fun f => (keyProblems prm sp src f).contains problem

/-- The reading with the type `t` for the expressions of this text. -/
private def retyped (text : String) (t : MT) : SourceStateParams σ :=
  { reading with exprTy := fun f pos e => if textOf e == text then some t else reading.exprTy f pos e }

private def calls (k : KeyOffset) : RowParams := { rows with key := fun src s => (keyOf src s).map fun _ => k }

#eval show IO Unit from do
  let (src, _, _) ← loaded
  OwnFixture.expectEq "readings that do not meet what the premises ask of a key"
    [finds src "walk" "offset [chosen^]" (calls .bytes),
     finds src "main" "offset [&names[0_u64..1_u64]]" (calls .set),
     finds src "walk" "key [chosen^]" { rows with subscript := Fixture.params.subscript },
     finds src "main" "key [&names[0_u64..1_u64]]" { rows with subscript := Fixture.params.subscript },
     finds src "walk" "entries &m^[chosen^]" rows (retyped "&m^[chosen^]" (one Ty.u64)),
     finds src "walk" "entries &m^[chosen^]" rows (retyped "&m^" (one keysT)),
     finds src "walk" "entries &m^[chosen^]" rows (retyped "&chosen^" (one mapT))] (List.replicate 7 true)

#eval show IO Unit from do
  let (_, walk, _) ← loaded
  let ms := runOf walk
  OwnFixture.expectEq "the two rounds and the end, and the result" (readings ms, shownEnding (ending ms)) (expected, "2")

#eval show IO Unit from do
  let (_, walk, _) ← loaded
  let ms := runOf walk
  let F := spec walk
  let code : SourceCode := { source := walk, params := rows }
  let wrong := [lengthOf 2 "single", lengthOf 1 "two", lengthOf 2 "two"].map fun h =>
    (coverProblems code F (mistaken h ms)).isEmpty
  OwnFixture.expectEq "the code of walk, the states along the run, and another last length"
    (codeProblems rows walk F.sym F.derives, coverProblems code F ms, wrong) ([], [], [false, false, false])

#eval show IO Unit from do
  let (src, _, _) ← loaded
  OwnFixture.expectEq "acts of a byte key" (keyedActs keyOf src) [(false, false), (false, false)]
  -- The same places with no key in their brackets have acts, so the key is what leaves them out.
  OwnFixture.expectEq "acts of the same places without a key" (keyedActs (fun _ _ => none) src) [(true, true), (true, true)]

#eval show IO Unit from do
  let (_, _, text) ← loaded
  OwnFixture.expectEq "the run of main" (mainRun text [1]) ["main at [3]: the name names is not in scope"]
  -- The rows do not read a named constant yet. With its bytes in a binding of `main` the rest is run.
  let head := "fn main() -> status: std::process::ExitStatus pure waits {\n"
  let bound := (text.replace "const names: Array<u8, 2> =[97_u8, 98_u8];\n" "").replace head
    (head ++ "  let names = array_filled::<u8, 2>(value: 97_u8);\n  set names[1_u64] = 98_u8;\n")
  OwnFixture.expectEq "the run of main with the bytes in a binding" (mainRun bound [3]) ["ended with some 7"]

/-! ## What ends a selection -/

private def programOf (params row : String) (body : List String) : String :=
  s!"fn main({params}) -> result: u64 {row} \{\n" ++ "\n".intercalate body ++ "\n}\n"

private def program : List String → String :=
  programOf "m: &ConcurrentHashMap<u8>, first: &KeySet, second: &KeySet, spare: KeySet" "writes(m), writes(first), writes(second)"

private def opened : List String :=
  ["  let chosen = first;", "  let before = &m^[chosen^];", "  let length = &before^.len;"]

/-- What a program's run shows of the two references: whether each is valid where
the function returns, and what fails of the states along the run and of its code. -/
private def outcome (body : List String) : Option ((Bool × Bool) × List String × List String) := do
  let src := readSource (← treeOf (program body))
  let ms := runOf src
  let _ ← ending ms
  let m ← (ms.filter fun m => !m.ended.isSome).getLast?
  let valid := fun (x : String) (i : Nat) => (ValidityDigest.ofTrace m.trace).valid (root x [i])
  let F := spec src
  return ((valid "before" 1, valid "length" 2), coverProblems { source := src, params := rows } F ms,
    codeProblems rows src F.sym F.derives)

private def ends (change : List String) := outcome (opened ++ change ++ ["  return 0_u64;"])

#eval OwnFixture.expectEq "binding the set's name again" (ends ["  set chosen = second;"]) (some ((true, true), [], []))
#eval OwnFixture.expectEq "writing another set" (ends ["  set second^ = move spare;"]) (some ((true, true), [], []))
#eval OwnFixture.expectEq "writing the selecting set" (ends ["  set first^ = move spare;"]) (some ((false, false), [], []))

#eval OwnFixture.expectEq "a step after a key set"
  ((treeOf (program ["  let held = m^[first^][0_u64];", "  return 0_u64;"])).map fun tree =>
    let src := readSource tree
    src.fns.map fun f => (keyProblems rows reading src f).contains "a step after [first^]") (some [true])

/-! ## One entry of a selection -/

/-- What fails of a program's run and of its code. -/
private def problemsOf (text : String) : Option (List String × List String) := do
  let src := readSource (← treeOf text)
  let ms := runOf src
  let F := spec src
  return ((if (ending ms).isSome then [] else ["the run does not end"]) ++
    coverProblems { source := src, params := rows } F ms, codeProblems rows src F.sym F.derives)

/-- What the code of a program lacks. -/
private def refusal (text : String) : List String :=
  match treeOf text with
  | none => ["no program"]
  | some tree =>
    let src := readSource tree
    let F := spec src
    codeProblems rows src F.sym F.derives

/-- Whether the code lacks the transfer that follows the statement before `pos`. -/
private def refusedBefore (pos : SPos) (text : String) : Bool :=
  (refusal text).contains s!"main at {pos}, phase 0: the transfer into it is not formed in the states before it"

/-- A statement that reads, writes or refers to the first entry of the selection `x`. -/
private def uses (x : String) : List String :=
  [s!"  let held = {x}^[0_u64];", s!"  set {x}^[0_u64] = None<u8>();", s!"  let slot = &{x}^[0_u64];"]

private def given (body : List String) : String :=
  programOf "es: &Entries<u8>, more: &Entries<u8>" "writes(es), writes(more)" (body ++ ["  return 0_u64;"])

-- The write is no change of what the two references name [REF-2].
#eval OwnFixture.expectEq "the references after a write of an entry"
  ((outcome (opened ++ ["  let slot = &before^[0_u64];", "  set slot^ = None<u8>();", "  return 0_u64;"])).map (·.1))
  (some (true, true))
-- Both the incoming selection and a fresh selection must cover each access.
#eval OwnFixture.expectEq "an entry of a parameter" ((uses "es").map fun s => problemsOf (given [s]))
  (List.replicate 3 (some ([], [])))
#eval OwnFixture.expectEq "an entry selected of a map"
  ((uses "before").map fun s => problemsOf (program (opened ++ [s, "  return 0_u64;"])))
  (List.replicate 3 (some ([], [])))

/-! A loop's header saves the reference to an entry of one of two selections. -/

private def entryLoop (body : List String) : String :=
  given (["  let slot = &es^[0_u64];", "  for @each (i in 0_u64..2_u64) {"] ++ body ++ ["  }"])

#eval OwnFixture.expectEq "an entry read and rebound"
  (problemsOf (entryLoop ["    let held = slot^;", "    set slot = &more^[0_u64];"])) (some ([], []))
#eval OwnFixture.expectEq "an entry written through and rebound"
  (problemsOf (entryLoop ["    set slot^ = None<u8>();", "    set slot = &more^[0_u64];"])) (some ([], []))
-- An entry is no `u64`, so its reference cannot become one to a length.
#eval OwnFixture.expectEq "an entry's reference bound to a length"
  (refusedBefore [1, 0, 1] (entryLoop ["    set slot = &es^.len;", "    let held = slot^;"])) true

/-! ## A length that a loop's header saves -/

private def lengthLoop (write : List String) : String :=
  program (["  let before = &m^[first^];", "  let length = &before^.len;", "  for @each (i in 0_u64..2_u64) {",
    "    let fresh = &m^[second^];"] ++ write ++ ["    set length = &fresh^.len;", "  }", "  return 0_u64;"])

#eval OwnFixture.expectEq "a length rebound" (problemsOf (lengthLoop [])) (some ([], []))
#eval OwnFixture.expectEq "a length written through" (refusedBefore [2, 0, 2] (lengthLoop ["    set length^ = 5_u64;"])) true

/-! The maps are two fields of one state, so the header describes `length` by the
prefix they share, which is no single shape [REF-1]. -/

private def twoMaps (write : List String) : String :=
  programOf "s: &State, first: &KeySet, second: &KeySet" "writes(s), reads(first), reads(second)"
    (["  let before = &s^.users[first^];", "  let length = &before^.len;", "  let seen = 0_u64;",
      "  for @each (i in 0_u64..2_u64) {", "    let fresh = &s^.other[second^];", "    set seen = length^;"] ++ write ++
      ["    set length = &fresh^.len;", "  }", "  return seen;"])

#eval OwnFixture.expectEq "lengths of two maps of one state" (problemsOf (twoMaps [])) (some ([], []))
#eval OwnFixture.expectEq "one of them written through"
  (refusedBefore [3, 0, 3] (twoMaps ["    set length^ = 5_u64;"])) true

/-! ## Selected entries as an argument

`size` takes a selection, `fetch` an ordinary reference and `total` a run that no key
set selects. -/

private def helpers : String :=
  "fn size(es: &Entries<u8>) -> result: u64 reads(es.len) {\n  return es^.len;\n}\n\n" ++
  "fn fetch(word: &u64) -> result: u64 reads(word) {\n  return word^;\n}\n\n" ++
  "fn total(run: &[u8]) -> result: u64 pure {\n  return 1_u64;\n}\n\n" ++
  "fn fill(es: &Entries<u8>) -> result: u64 writes(es) {\n  return 1_u64;\n}\n\n"

private def calling : String :=
  helpers ++ programOf "m: &ConcurrentHashMap<u8>, first: &KeySet, bytes: &[u8]" "reads(m), reads(first), reads(bytes)"
    ["  let before = &m^[first^];", "  let length = &before^.len;", "  let extra = fetch(word: length);",
     "  let third = total(run: bytes);", "  let seen = size(es: before);", "  return seen;"]

/-- The values the bindings named `x` of the callees have along the run. -/
private def received (ms : List (Machine SourcePt)) (x : String) : List Held :=
  (ms.flatMap fun m => m.store.roots.filterMap fun
    | (.binding a y, h) => if y == x && a != ([], 1) then some h else none
    | _ => none).eraseDups

private def arguments (first : Prelude.KeySet) : Option (List Bool × String × List String) := do
  let src := readSource (← treeOf calling)
  let ms := runOf src first
  let selected := (Sel.entries table first).capture [lent "two"]
  return ([received ms "es" == [selected], received ms "word" == [lengthOf first.keys.length "two"],
      received ms "run" == [.range (lent "raw").run ([0, 1].map fun i => (lent "raw").below [Layout.slots, i]) []]],
    shownEnding (ending ms), coverProblems { source := src, params := rows } (spec src) ms)

#eval OwnFixture.expectEq "a selection, a word and a run as arguments"
  ([{}, MapMeasures.oneKey, MapMeasures.twoKeys].map arguments)
  (["0", "1", "2"].map fun n => some ([true, true, true], n, []))
#eval OwnFixture.expectEq "the code of the calls" (refusal calling) []

/-! A callee may read or write a selection passed directly or saved by a header. -/

private def direct (callee : String) : String :=
  helpers ++ programOf "m: &ConcurrentHashMap<u8>, first: &KeySet" "writes(m), reads(first)"
    ["  let picked = &m^[first^];", s!"  let third = {callee}(es: picked);", "  return 0_u64;"]

#eval OwnFixture.expectEq "a selection read by a callee" (refusal (direct "size")) []
#eval OwnFixture.expectEq "a selection written by a callee" (problemsOf (direct "fill")) (some ([], []))

private def passing (callee : String) : String :=
  helpers ++ programOf "m: &ConcurrentHashMap<u8>, first: &KeySet, second: &KeySet" "writes(m), reads(first), reads(second)"
    ["  let picked = &m^[first^];", "  for @each (i in 0_u64..2_u64) {", s!"    let third = {callee}(es: picked);",
     "    set picked = &m^[second^];", "  }", "  return 0_u64;"]

#eval OwnFixture.expectEq "a saved selection read by a callee" (refusal (passing "size")) []
#eval OwnFixture.expectEq "a saved selection written by a callee" (problemsOf (passing "fill")) (some ([], []))
#eval OwnFixture.expectEq "a parameter's selection written by a callee"
  (refusal (helpers ++ given ["  let third = fill(es: es);"])) []

/-- What each parameter's declaration, the entry signature and the type tables say of a
range: by the rows and by the state, with the element type the state and part L4 give. -/
private def declaredRanges : Option (List (List String × Bool × Bool)) := do
  let src := readSource (← treeOf helpers)
  return src.decls.map fun d =>
    let f := readFn d
    let written := writtenRanges d
    let signed := (reading.entry f).map (·.ranges)
    (f.rangeParams, written.map (·.1) == f.rangeParams, signed.any fun ranges => decide (ranges = written))

#eval OwnFixture.expectEq "the ranges the declarations write" declaredRanges
  (some [(["es"], true, true), ([], true, true), (["run"], true, true), (["es"], true, true)])

private def elementIs (t u : MT) : Bool := (σ.element t).any fun e => MT.same e u

#guard elementIs (.owned viewT) (.owned entryT) && input.cells.rangeElem? viewT == some entryT &&
  input.cells.elem viewT == some entryT && input.cells.entryView viewT == some entryT
#guard (σ.element (.owned Ty.u64)).isNone && (input.cells.rangeElem? Ty.u64).isNone
#guard elementIs (.owned (.run false Ty.u8)) (.owned Ty.u8)

/-! ## A selected range at the read before borrowing its length (#2272)

Compare the binding and its copy against the actual selection. Keep the
source's run flag separate from the filtered target's capture mode. -/

local instance : DecidableEq σ.Ty := inferInstanceAs (DecidableEq MT)

private def selectionRead (copy : Bool) : Except String (List String × List String × List (String × Bool)) := do
  let body := ["  let before = &m^[first^];"] ++
    (if copy then ["  let es = before;", "  let length = &es^.len;"] else ["  let length = &before^.len;"]) ++
    ["  return length^;"]
  let some tree := treeOf (program body) | throw "no tree"
  let src := readSource tree
  let some fn := src.fn? "main" | throw "no entry"
  let F := spec src
  let ms := runOf src
  let some [h] := ending ms | throw s!"stopped at {reprStr (ms.getLast?.bind at_)}"
  unless h.same (.owned (.int 64 false 2)) do throw "wrong returned length"
  let pos : SPos := if copy then [2] else [1]
  let first :: rest := ms | throw "no initial machine"
  let code : SourceCode := { source := src, params := rows }
  let trace := rest.foldl (init := [factsStart F first]) fun ks next =>
    match ks with
    | [] => []
    | k :: _ =>
      let arrivals := stepArrivals k.prev next
      factsFrom F k.records (withReturns code F.sym k arrivals) k.problems arrivals next :: ks
  let k :: next :: _ := trace.reverse.dropWhile (fun k =>
      !(at_ k.prev).any fun p => p.pos == pos && p.phase == 0) | throw "missing length row"
  let some f := StatementInstances.atPoint k.prev | throw "missing frame"
  let some g := StatementInstances.atPoint next.prev | throw "missing successor"
  let some st := stateAt F.sym F.derives (SPt.of f.point) | throw "missing state"
  let [edge] := (symEdgesOf rows reading src fn f.point).filter (·.dst == g.point) | throw "missing unique edge"
  let .read name r [] :: _ := edge.acts | throw "missing whole read"
  let act : Act σ := .read name r []
  let (stmt, rd, fuel, _, _) :: _ := rowReads rows reading src fn f.point | throw "missing reading"
  let some p := stmt.own.find? (·.prod == "place") | throw "missing place"
  let some (.read ref rootName [] :: _, q) := placeActs rd (name.dropEnd " reference".length).toString fuel p
    | throw "no reference path"
  unless ref == name && rootName == r && q.through == some name && q.root.isNone do throw "different read"
  let some rp := q.referent | throw "no fixed referent"
  let arrival := fun (k : FactsCarry) (f : Frame SourcePt) =>
    arrivalRead σ F.hist F.referent (some k.records) [] f k.prev
  let witness := fun (k : FactsCarry) (f : Frame SourcePt) =>
    witnessValuation src (arrival k f) f.act f.point ((k.wits.lookup f.act).getD { last := f.point })
  let a := arrival k f
  let taken := StatementInstances.takeActs (σ := σ) (witness next g) st [act] a (witness k f)
  let some (b, v) := taken | throw "read not taken"
  let T := st.perform act
  let memo := evalAll σ v T
  let [t] := (T.targetsOf T.nodes.length ref).filter (RefTarget.selected v memo) | throw "no unique target"
  let expected := some ((Sel.entries table MapMeasures.twoKeys).capture [lent "two"])
  return (codeProblems rows src F.sym F.derives, coverProblems code F ms,
    [("the read is formed", act.formedIn st), ("its valuation is covered", StatementInstances.coversB T b v),
     ("the fixed path has a wild step", rp.path.contains (.index "*")), ("the fixed referent is a run", rp.run),
     ("the target has the fixed root", t.root == rp.root), ("the target is a run", t.capture.isRun),
     ("the store holds the selection", sameHeld ((a.place r).bind a.store.get?) expected),
     ("the read gives the selection", sameHeld (contentIn memo (T.canon ref)) expected)])

private def expectRead (what : String) (copy : Bool)
    (expected : List String × List String × List (String × Bool)) : IO Unit :=
  match selectionRead copy with
  | .ok result => OwnFixture.expectEq what result expected
  | .error reason => throw (IO.userError s!"{what}: {reason}")

/- The source names the entries by a step that stands for any of them, without saying
that they are a run. The target selected along the run is one. -/
private def selectionFacts : List (String × Bool) :=
  [("the read is formed", true), ("its valuation is covered", true), ("the fixed path has a wild step", true),
   ("the fixed referent is a run", false), ("the target has the fixed root", true), ("the target is a run", true),
   ("the store holds the selection", true), ("the read gives the selection", true)]

#eval expectRead "the length of the selection" false ([], [], selectionFacts)
#eval expectRead "the length through a copy" true ([], [], selectionFacts)

end SelectionLoop
