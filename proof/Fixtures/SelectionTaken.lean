import Fixtures.ChapterSetting
import Fixtures.DeclaredPlaces
import Fixtures.MapMeasures
import Fixtures.NumberChecks
import Fixtures.RowActsInstances
import Whitefoot.DescribeProof.Expressions.SelectedEntries
import Whitefoot.DescribeStatements.References
import Whitefoot.StateProof.Header.NamedPlaces

/-!
# The act that selects a map's entries, taken as the row takes it [PRE-1, REF-1, REF-2]

The program is one borrow `&m^[first^]`, whose map and set both lie behind
references that carry a key set of their own. Its acts come from the source, once
with the root behind each reference known and once without. `taken` applies the
state's theorem (`entries_named`) to them. The value it gives is compared with the
row's, and with what part L4 records of the same formation. The expected order of
the key sets is the map's, those the set is reached with, and the set itself.
-/

namespace SelectionTaken

open Kernel Fixture FormsProof

private def σ : StateSetting :=
  { ChapterSettingCases.input.chapterSetting with rowPaths := fun _ _ => [{ path := [] }] }

private def one (t : Ty) : MT := .ref (.one t)
private def mapT := Ty.prelude "ConcurrentHashMap" [Ty.u8]
private def keysT := Ty.prelude "KeySet"
private def view : σ.Ty := one (Ty.prelude "Entries" [Ty.u8])

private def act : ActId := ([], 0)
private def at_ (x : String) : Place := .binding act x
private def table := at_ "table"
private def chosen := at_ "keys"

/-! ## The acts of the source -/

private def text : String :=
  "fn walk(m: &ConcurrentHashMap<u8>, first: &KeySet) -> result: u64 reads(m), reads(first) {\n" ++
    "  let before = &m^[first^];\n  return 0_u64;\n}\n"

private def typeOf (e : Tree) : Option MT :=
  [("&m^", one mapT), ("&first^", one keysT), ("&m^[first^]", view), ("m^", .owned mapT), ("first^", .owned keysT)].lookup
    (String.join (e.tokens.map (·.text)))

private def keyOf (s : Tree) : Option KeyOffset :=
  match s.kids with
  | [_, .node "atom" [.node "place" _], _] => some .set
  | _ => none

private def borrow : Option (Source × SourceFn × Tree) := do
  let src := readSource (← DeclaredPlaces.treeOf text)
  let f ← src.fn? "walk"
  let (_, e) ← (typedExprs f).find? fun x => x.1 == [0] && (borrowedOutright x.2).isSome
  let [atom] := e.kids | none
  return (src, f, atom)

/-- The acts of the borrow, with the root behind each reference known or not. -/
private def acts (known : Bool) : List (Act σ) :=
  match borrow with
  | none => []
  | some (_, f, atom) =>
    let rd : ActReads σ :=
      { names := scopeAt f [0], referent := if known then referentAt f [0] else fun _ => none
        place := if known then referentPlaceAt f [0] else fun _ => none
        litTy := fun _ => none, exprTy := typeOf, key := keyOf }
    match atomActs rd "x" 60 atom with
    | some (made, _) => made
    | none => []

/-- The act that selects, which ends them. -/
private abbrev pick : Act σ := .entries "x" "x length" "x map" "x set" view (.name "x count")

/-- How each act goes, by its form. -/
private def forms (known : Bool) : List String :=
  (acts known).map fun
    | .form n root [] _ _ => s!"{n} from {root}"
    | .read _ x [] => s!"read {x}"
    | .refPart n _ [] _ => s!"{n} through a reference"
    | .measureThrough n x [] m => s!"{n}: {m} of {x}"
    | .entries n len m s _ (.name e) => s!"{n} of {m} by {s}, {len} is {e}"
    | _ => "another act"

#eval OwnFixture.expectEq "acts" ([true, false].map forms)
  [["read m", "x map from m^", "read first", "x set from first^", "x count: len of x set",
    "x of x map by x set, x length is x count"],
   ["read m", "x map through a reference", "read first", "x set through a reference", "x count: len of x set",
    "x of x map by x set, x length is x count"]]

/-! ## The state and the arrival -/

private def signature : EntrySig σ :=
  { fn := "walk", params := [("m", one mapT, true), ("first", one keysT, true)],
    contract := { params := ["m", "first"], result := "result", requires := [], ensures := [] }, ctx := {} }

/-- The state in which both references are formed and the length is read. -/
private def before (known : Bool) : State σ := (stateAtEntry σ signature).applyAll (acts known).dropLast

/-- The references the bindings `m` and `first` hold, each with a key set of its own. -/
private def held : List (String × Held) := [("m", .ref table [at_ "a"]), ("first", .ref chosen [at_ "b"])]

private def selection (ks : Prelude.KeySet) : Held := (Sel.entries table ks).capture [at_ "a", at_ "b", chosen]

/-- The slot sequence of this map is sparse. Even though every key
has an entry, a proof requiring an aggregate at each prefix fails. -/
example (key : Prelude.MapKey) :
    ¬ StateProof.NamedPlaces.Stands (some (.emptyMap 0)) [Layout.slots, Sparse.index key] := by
  intro stands
  obtain ⟨_, _, _, at_, _⟩ := stands [Layout.slots] (Sparse.index key) [] rfl
  change some (Owned.keyed (.nil false)) = _ at at_
  cases at_

/-- One selected but absent entry. Its default is None. Writing Some
must change that slot and leave the empty byte string's entry alone. -/
private def selectedSlot : List Bool :=
  let loc : HeaderLoc := { root := "table", steps := [.run .entries], mode := some .run }
  let src : RangeSource := ⟨"table", "picked", none, [loc]⟩
  let path := (table.entry [97]).path
  let m := Owned.emptyMap 0
  let val := Owned.agg false 1 (.full (.int 8 false 7) .nil)
  let put := m.setAt path (some val)
  let cap := selection MapMeasures.oneKey
  [m.at? path == some (.agg false 0 .nil),
   put.any fun w => w.at? path == some val && w.at? (table.entry []).path == some (.agg false 0 .nil),
   loc.namesEntry σ false m (.owned mapT) (.owned (Ty.option Ty.u8)) path,
   src.within σ (some table) none (some cap) (some view) (some (.owned mapT)) (some m),
   m.writeAt path (some val) == put]

#eval OwnFixture.expectEq "a selected entry in a sparse version" selectedSlot [true, true, true, true, true]

/-- The store with the set `keys` and the references `held`. -/
private def store (keys : Owned) (held : List (String × Held)) : Store :=
  { acts := [act], roots := [(table.root, .owned (.emptyMap 0)), (chosen.root, .owned keys)] ++
      held.map fun (x, h) => ((at_ x).root, h) }

/-- The two references the acts form, each what the holder it is formed through has. -/
private def temporaries (held : List (String × Held)) : List (String × Held) :=
  [("x map", "m"), ("x set", "first")].filterMap fun (x, holder) => (held.lookup holder).map (x, ·)

private def values (keys : Owned) (held : List (String × Held)) (own : List (String × Held) := []) : SValuation :=
  { base := fun x => if x == entryVerName "m^" then some (.emptyMap 0) else if x == entryVerName "first^" then some keys else none
    own := fun x => List.lookup x (held.map (fun e => ("&" ++ e.1, e.2)) ++ temporaries held ++ own)
    place := fun x => some (if x == "m^" then table else if x == "first^" then chosen else at_ x)
    took := fun _ => none }

private def binding (x : String) (h : Held) (valid : Bool := true) : LastBinding :=
  ⟨(at_ x).root, h.targets.getD [], h.support, valid⟩

private def arrival (keys : Owned) (held : List (String × Held)) : ArrivalAt σ :=
  { store := store keys held, entry := store keys held, history := held.map fun (x, h) => binding x h
    place := (values keys held).place, took := fun _ => none }

/-! ## The theorem -/

/-- What `entries_named` takes, each part by a name: `map` refers to `p` with the key
sets `ms`, and the set to `q` with `ss`. -/
private def parts (st : State σ) (a : ArrivalAt σ) (v : SValuation) (p q : Place) (ms ss : List Place)
    (keys : Prelude.KeySet) : List (String × Bool) :=
  [("well formed", st.WellFormed), ("act formed", pick.formedIn st),
   ("entries typed", (σ.referent view).any fun target =>
      captureTyped σ target (some .run) a.store p ((Sel.entries p keys).capture (ms ++ ss ++ [q]))),
   ("map there", (ownedAt a.store p).isSome), ("keys", decide ((ownedAt a.store q).bind Prelude.KeySet.ofOwned = some keys)),
   ("count typed", σ.typed (.int 64 false (Int.ofNat keys.keys.length)) (σ.int 64 false)),
   ("one map", (NumberChecks.target st v "x map").isSome),
   ("map valid", referenceValid st a v "x map"), ("set valid", referenceValid st a v "x set"),
   ("map", decide (contentIn (evalAll σ v st) (st.canon "x map") = some (.ref p ms))),
   ("set", decide (contentIn (evalAll σ v st) (st.canon "x set") = some (.ref q ss))),
   ("count", decide (contentIn (evalAll σ v st) (st.canon "x count") =
      some (.owned (.int 64 false (Int.ofNat keys.keys.length)))))]

/-- The act is taken, and its name stands for the entries in the set's order, with the
key sets of both references and the set itself. -/
theorem taken (laws : StateLaws σ) {st : State σ} {a : ArrivalAt σ} {v : SValuation} {p q : Place} {ms ss : List Place}
    {keys : Prelude.KeySet} (h : (parts st a v p q ms ss keys).all (·.2) = true) :
    ∃ last, ActsTaken σ st [pick] a a (· = v) last ∧
      ∀ w, last w → contentIn (evalAll σ w (st.perform pick)) ((st.perform pick).canon "x") =
        some ((Sel.entries p keys).capture (ms ++ ss ++ [q])) := by
  simp only [parts, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨well, formed, typed, stored, there, counted, one, validMap, validSet, map, set, count⟩ := h
  obtain ⟨target, refers, typed⟩ := (Option.any_eq_true _ _).1 typed
  obtain ⟨t, one⟩ := Option.isSome_iff_exists.1 one
  exact entries_named laws well formed refers stored there typed counted fun u is _ => by
    rw [show u = v from is]
    exact ⟨⟨t, NumberChecks.target_one one⟩, validMap, validSet, map, set, count⟩

private def faults (known : Bool) (ks : Prelude.KeySet) (ms ss : List Place) (keys : Prelude.KeySet) : List String :=
  ((parts (before known) (arrival ks.owned held) (values ks.owned held) table chosen ms ss keys).filter (!·.2)).map (·.1)

private def sets : List Prelude.KeySet := [{}, MapMeasures.oneKey, MapMeasures.twoKeys]

#eval OwnFixture.expectEq "premises, by a known root and through a reference"
  ([true, false].map fun known => sets.map fun ks => faults known ks [at_ "a"] [at_ "b"] ks)
  (List.replicate 2 (List.replicate 3 []))

/-- As many keys as `twoKeys`, and others. -/
private def twoOthers : Prelude.KeySet := ⟨5, 37, [[1], [2]]⟩

-- A key set left out on either side, and another set of the same size.
#eval OwnFixture.expectEq "other premises"
  ([true, false].map fun known => [faults known {} [] [at_ "b"] {}, faults known {} [at_ "a"] [] {},
    faults known MapMeasures.twoKeys [at_ "a"] [at_ "b"] twoOthers])
  (List.replicate 2 [["map"], ["set"], ["keys"]])

/-! ## The row, and part L4 -/

private def rowOf (s : Store) : Option (RowResult Unit) := do
  let (src, f, atom) ← borrow
  let prm : RowParams := { Fixture.params with key := fun _ => keyOf }
  let row : Row Unit := withAtom prm src act (scopeAt f [0]) 60 atom fun h => .write (at_ "result") h (.finish (.goto ()))
  return execRow {} row s []

private def rowGives (s : Store) : Option Held :=
  match rowOf s with
  | some (.ok t _ _) => t.root? (at_ "result").root
  | _ => none

/-- The selection part L4 captures for the same formation, with its key sets
(`captureSelection`, `captureSelectors`). -/
private def recorded (ks : Prelude.KeySet) : Option Held := do
  let c : Ctx OwnFixture.T := { tc := OwnFixture.cells, pr := fun _ _ => true, body := MapMeasures.counting, node := 0 }
  let e : Ev OwnFixture.T := .formEntries "picked" (OwnFixture.via "m") (OwnFixture.via "ks") 9
  let captures : CaptureState OwnFixture.T := ⟨{}, 0, 0, []⟩
  let val : Kernel.Valuation := fun _ => ks.capture
  let now := store ks.owned (held ++ [("ks", .ref chosen [at_ "b"])])
  let (_, sel, _) ← captureSelection c val act captures (some now) e "picked"
  return sel.capture (captureSelectors c val act captures (some now) e "picked")

#eval OwnFixture.expectEq "the row's selection, and the one part L4 records"
  (sets.map fun ks => (rowGives (store ks.owned held) == some (selection ks), recorded ks == some (selection ks)))
  (List.replicate 3 (true, true))
#guard rowGives (store MapMeasures.twoKeys.owned held) != some (selection twoOthers) &&
  recorded MapMeasures.twoKeys != some (selection twoOthers)

-- The source forms a nonempty selection without borrowing its length.
-- Only the last act lies outside the held-reference induction.
#eval OwnFixture.expectEq "selection and length are independent premises"
  ([true, false].map fun known =>
    let xs := acts known
    (rowGives (store MapMeasures.oneKey.owned held) == some (selection MapMeasures.oneKey),
      (stateAtEntry σ signature).formsNoLength xs, xs.dropLast.any Act.selectsEntries, xs.any Act.selectsEntries))
  (List.replicate 2 (true, true, false, true))

/-! ## What stops both -/

/-- Where the row stops, and whether the holder the acts reach the map through is there
and valid, the one they reach the set through is, the set's place holds a key set, and the act that selects is taken. -/
private def stopped (known : Bool) (keys : Owned) (held : List (String × Held)) : String × List Bool :=
  let st := before known
  let v := values keys held [("x", selection MapMeasures.oneKey)]
  let a := arrival keys held
  let row := match rowOf (store keys held) with
    | some (.stuck why) => why
    | some _ => "no stop"
    | none => "no program"
  (row, [(rootSource st a "m^").isSome, (rootSource st a "first^").isSome,
    ((ownedAt a.store chosen).bind Prelude.KeySet.ofOwned).isSome,
    mapEntriesAt σ st v a "x" "x map" "x set" view (st.canonTerm (.name "x count"))])

private def noPlace := "a read of a place that does not exist, holds no value or does not admit it"

#eval OwnFixture.expectEq "stops of the row and of the acts"
  ([true, false].map fun known =>
    let keys := MapMeasures.oneKey.owned
    [stopped known keys held, stopped known keys (held.drop 1), stopped known keys (held.take 1),
      stopped known (.int 64 false 3) held])
  (List.replicate 2 [("no stop", [true, true, true, true]), (noPlace, [false, true, true, false]),
    (noPlace, [true, false, true, false]), ("the selecting key set is malformed", [true, true, false, false])])

/-- Whether the act that selects is taken where `map` is what the store has at the map's
place. The set has no key, so nothing is read of the map. -/
private def pickedIn (known : Bool) (map : Option Owned) : Bool :=
  let ks : Prelude.KeySet := {}
  let full := store ks.owned held
  let s := { full with roots := (full.roots.drop 1) ++ (map.map fun o => (table.root, Held.owned o)).toList }
  let a := { arrival ks.owned held with store := s, entry := s }
  mapEntriesAt σ (before known) (values ks.owned held [("x", selection ks)]) a "x" "x map" "x set" view
    ((before known).canonTerm (.name "x count"))

#eval OwnFixture.expectEq "an empty selection asks for the map"
  ([true, false].map fun known => (pickedIn known (some (.emptyMap 0)), pickedIn known none))
  (List.replicate 2 (true, false))

/-! ## A key inserted after the selection -/

/-- `kept` holds the selection; the set then gets one more key, and `kept` is read
again. The selection and its length stay those of the keys at formation, every fact of
the state holds in the new store, the one about the length among them, and the
reference is no longer valid. -/
private def inserted (known : Bool) (ks : Prelude.KeySet) : List (String × Bool) :=
  let grown := (((({} : Prelude.MapInputs).insert ks [5]).map (·.1)).getD {})
  let st := (before known).applyAll [pick, .declare "kept" "kept" "x" "kept first"]
  let holds := held ++ [("kept", selection ks)]
  let own := [("x", selection ks), ("grown", Held.owned grown.owned)]
  let v := values ks.owned held own
  let write : Act σ := .write "first^" [] (.value "grown") "first^ next"
  let given := st.addNode "grown" (.val .own) (MT.owned keysT)
  let later := (given.perform write).perform (.read "again" "kept" [])
  let count := fun x => contentIn (evalAll σ v later) (later.canon x) == some (.owned (.int 64 false ks.keys.length))
  let now := fun (keys : Owned) (valid : Bool) =>
    ({ store := store keys holds, entry := store ks.owned held
       history := held.map (fun (x, h) => binding x h) ++ [binding "kept" (selection ks) valid]
       place := v.place, took := v.took } : ArrivalAt σ)
  let ended := ValidityDigest.ends (.write chosen) (binding "kept" (selection ks))
  let covered := fun (st : State σ) (a : ArrivalAt σ) => (checkCovers σ st a v (fun _ => "")).problems.isEmpty
  [("one more key", grown.keys == ks.keys ++ [[5]]),
   ("formed", st.actsFormed [.read "again" "kept" []]), ("covered before", covered st (now ks.owned true)),
   ("write formed", write.formedIn given),
   ("covered after", covered later (now grown.owned !ended)),
   ("not covered by the old set", !covered later (now ks.owned !ended)),
   ("entries", contentIn (evalAll σ v later) (later.canon "again") == some (selection ks)),
   ("length", count "x length" && count "x count"),
   ("fact", later.facts.any (·.id == "x:formation")),
   ("valid before", let st := st.perform (.read "again" "kept" []); referenceValid st (now ks.owned true) v "again"),
   ("ended after", ended && !referenceValid later (now grown.owned !ended) v "again")]

#eval OwnFixture.expectEq "a key inserted into the selecting set"
  ([true, false].map fun known => sets.map fun ks => ((inserted known ks).filter (!·.2)).map (·.1))
  (List.replicate 2 (List.replicate 3 []))

/-! ## The selecting set inside the first exchange destination

Use a real match and length test in the row. The symbolic probe below
checks holder identity, independently of the machine run. -/

private def swapSource : Option Source := do
  let tree ← DeclaredPlaces.treeOf (
    "fn main(m: ConcurrentHashMap<KeySet>, spare: Option<KeySet>) -> result: u64 pure {\n" ++
    "  match &spare {\n" ++
    "    Some(value: keys) => {\n" ++
    "      let entries = &m[keys^];\n" ++
    "      if 0_u64 < entries^.len {\n" ++
    "        swap(first: &spare, second: &entries^[0_u64]);\n" ++
    "      }\n" ++
    "    }\n" ++
    "    None() => { return 0_u64; }\n" ++
    "  }\n" ++
    "  return 1_u64;\n}\n")
  return readSource tree

private def swapRows : RowParams :=
  { Fixture.params with
    key := fun _ s => keyOf s
    subscript := fun src s => if (keyOf s).isSome then none else Fixture.params.subscript src s
    measure := fun _ s => if String.join (s.tokens.map (·.text)) == ".len" then some .entries else none }

private def swapTrace (input : Option Prelude.KeySet) : Option (Bool × Bool × Bool) := do
  let src ← swapSource
  let code : SourceCode := { source := src, params := swapRows }
  let empty := Owned.agg false 0 .nil
  let spare := match input with
    | none => empty
    | some ks => Owned.agg false 1 (.full ks.owned .nil)
  let start : EntryStart := { args := [("m", .owned (.emptyMap 0)), ("spare", .owned spare)] }
  let ms := FirstCaseProbe.picked code {} 80 (Machine.startAt (Code.entry code) [] start)
  let result ← ms.getLast?.bind (·.ended)
  let selection := (Sel.entries (at_ "m") (input.getD {})).capture [(at_ "spare").below [0]]
  let formed := ms.any fun m => m.store.roots.any fun pair => pair.2 == selection
  let f ← src.fn? "main"
  let (pos, _) ← (typedExprs f).find? fun pair =>
    (String.join (pair.2.tokens.map (·.text))).startsWith "swap("
  let entries ← (scopeAt f pos).lookup "entries"
  let left := at_ "spare"
  let right := (at_ "m").entry [97]
  let entered := fun (m : Machine SourcePt) =>
    ((m.strand? []).bind (·.frames.head?)).any fun frame =>
      frame.point.pos == pos && frame.point.phase == 0
  guard (ms.any entered == (!(input.getD {}).keys.isEmpty))
  let exchanged := (ms.zip ms.tail).any fun (m, next) => Id.run do
    if !entered m then return false
    let some held := m.store.get? (at_ entries) | return false
    let some (.inl destination) := derefStep held (.index 0) | return false
    if destination != right then return false
    let some (.owned x) := m.store.get? left | return false
    let some (.owned y) := m.store.get? destination | return false
    let some (.owned tableValue) := m.store.get? (at_ "m") | return false
    let events := next.trace.toList.drop m.trace.size
    let accesses := events.filterMap fun e =>
      match e.kind with
      | .access a => if a.place == left || a.place == right then some (a.kind, a.place) else none
      | _ => none
    let before := ValidityDigest.ofTrace m.trace
    let bindingRoot := (at_ entries).root
    let some i := events.findIdx? (fun e => match e.kind with
      | .access a => a.kind == .write && a.place == left
      | _ => false) | return false
    let reads := (events.take i).foldl ValidityDigest.step before
    let middle := (events.take (i + 1)).foldl ValidityDigest.step before
    let after := ValidityDigest.ofTrace next.trace
    -- Retain the address and both values from the same arrival. No
    -- lookup through entries is needed between the two writes.
    let some mid := m.store.put left (some (.owned y)) | return false
    let some final := mid.put destination (some (.owned x)) | return false
    let some updated := tableValue.setAt destination.path (some x) | return false
    -- Isolate the ordinary reread test from the unformed map offset.
    -- Use the machine's binding, store and history at each cut.
    let ty := one (Ty.prelude "Entries" [keysT])
    let st := (({} : State σ).addNode "saved" (.val .own) ty).applyAll
      [.declare "entries" entries "saved" "entries version", .read "again" entries []]
    let v := values spare [] [("saved", held)]
    let reread := fun store history =>
      referenceValid st { store, entry := m.store, history, place := v.place, took := v.took } v "again"
    return tableValue.at? destination.path == some y &&
      mid.get? (at_ "m") == some (.owned tableValue) &&
      next.store.get? (at_ "m") == some (.owned updated) &&
      updated.at? ((at_ "m").entry []).path == some empty &&
      reread m.store reads && !reread mid middle && !reread final after &&
      before.valid bindingRoot && reads.valid bindingRoot &&
      !middle.valid bindingRoot && !after.valid bindingRoot &&
      (middle.range bindingRoot).isSome && middle.range bindingRoot == before.range bindingRoot &&
      mid.get? left == some (.owned empty) && mid.get? right == some (.owned empty) &&
      mid.get? (at_ entries) == some held && final.get? (at_ entries) == some held &&
      final.get? left == next.store.get? left && final.get? right == next.store.get? right &&
      held == selection && held.endedBy (.write left) &&
      !held.endedBy (.write right) &&
      m.store.get? left == some (.owned spare) && m.store.get? right == some (.owned empty) &&
      accesses == [(.read, left), (.read, right), (.write, left), (.write, right)] &&
      next.store.get? left == some (.owned empty) && next.store.get? right == some (.owned spare)
  let expected : Int := if input.isSome then 1 else 0
  return (result == [.owned (.int 64 false expected)], formed, exchanged)

#guard swapTrace none == some (true, false, false)
#guard swapTrace (some {}) == some (true, true, false)
#guard swapTrace (some MapMeasures.oneKey) == some (true, true, true)

/-- Calculate the actual holder lists at the two writes. Only the
payload binding and declarations are supplied here. The borrow and
exchange acts are derived from the two expressions in the parsed arm. -/
private def swapHolders : Option (Bool × Bool × Bool × List Bool) := do
  let src ← swapSource
  let f ← src.fn? "main"
  let spelled := fun (e : Tree) => String.join (e.tokens.map (·.text))
  let (atPick, e) ← (typedExprs f).find? fun pair => spelled pair.2 == "&m[keys^]"
  let [atom] := e.kids | none
  let (atSwap, swap) ← (typedExprs f).find? fun pair => (spelled pair.2).startsWith "swap("
  let [.node "call" ck] := swap.kids | none
  let (p, q) ← exchangedPlaces ck
  let mty := Ty.prelude "ConcurrentHashMap" [keysT]
  let ety := Ty.prelude "Entries" [keysT]
  let rd := fun pos => ({
    names := scopeAt f pos, referent := referentAt f pos, place := referentPlaceAt f pos
    key := keyOf
    litTy := fun w => match w with
      | .int bits sign _ => some (.owned (.int bits sign))
      | .unit => some (.owned .unit)
      | _ => none
    exprTy := fun x => [("&m", one mty), ("&keys^", one keysT), ("&m[keys^]", one ety)].lookup (spelled x)
  } : ActReads σ)
  let keys ← (rd atPick).names.lookup "keys"
  let entries ← (rd atSwap).names.lookup "entries"
  let (pickActs, _) ← atomActs (rd atPick) "selection" 60 atom
  let (swapActs, _) ← exchangeActs (rd atSwap) 60 "swap" p q
  let sig : EntrySig σ := {
    fn := "main", params := [("m", .owned mty, false), ("spare", .owned (Ty.option keysT), false)]
    contract := { params := ["m", "spare"], result := "result", requires := [], ensures := [] }, ctx := {} }
  let bound := (stateAtEntry σ sig).applyAll
    [.form "payload" "spare" [.payload "Some" "value"] (one keysT) none,
     .declare "keys" keys "payload" "keys version"]
  let selected := (bound.applyAll pickActs).perform (.declare "entries" entries "selection" "entries version")
  let priorActs := swapActs.take (swapActs.length - 3)
  let [first, .through ref path (.value "swap operand 0") ver, .lit "swap" .unit _] :=
    swapActs.drop priorActs.length | none
  let .write "spare" [] (.value "swap operand 1") _ := first | none
  let [.read "swap operand 0" "spare" [], second] := priorActs.drop (priorActs.length - 2) | none
  match second with
  | .readThrough "swap operand 1" source steps => guard (source == ref && steps == path)
  | .read "swap operand 1" _ _ => pure ()
  | _ => none
  let beforeWrite := selected.applyAll priorActs
  let afterWrite := beforeWrite.perform first
  let expected := [(entries, "entries version")]
  let [target] := afterWrite.targetsOf afterWrite.nodes.length ref | none
  let .entries _ _ := target.capture | none
  let secondWrite : Act σ := .through ref path (.value "swap operand 0") ver
  let prefixActs := priorActs.take (priorActs.length - 1)
  return (beforeWrite.holdersOf ref == expected, afterWrite.holdersOf ref == expected,
    afterWrite.rootVer "spare" != beforeWrite.rootVer "spare",
    [target.capture.isRun, afterWrite.fromMap target, afterWrite.offsetHeld target path,
     selected.actsFormed prefixActs, second.formedIn (selected.applyAll prefixActs),
     first.formedIn beforeWrite, secondWrite.formedIn afterWrite, selected.actsFormed swapActs])

-- The local selection is a map run. Its element has no version offset.
-- The second read fails formation already. Performing unformed acts
-- above only inspects the holder names and does not establish an edge.
#guard swapHolders == some (true, true, true, [true, true, false, true, false, false, false, false])

end SelectionTaken
