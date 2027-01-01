import Fixtures.ChapterInput
import Fixtures.DeclaredPlaces
import Fixtures.MapMeasures
import Whitefoot.StateTypes
import Whitefoot.Realizes

namespace Review2416Spare
open Kernel Fixture

private def at_ (x : String) := Place.binding ([],0) x
private def keys := (at_ "spare").below [0]
private def entry := (at_ "m").entry [0,255]
private def untouched := (at_ "m").entry []
private def saved := (Sel.entries (at_ "m") MapMeasures.twoKeys).capture [keys]
private def someKeys := Owned.agg false 1 (.full MapMeasures.twoKeys.owned .nil)
private def empty := Owned.agg false 0 .nil
private def s : Store := { acts := [([],0)], roots := [
  ((at_ "m").root,.owned (.emptyMap 0)), ((at_ "spare").root,.owned someKeys),
  ((at_ (entryName "m")).root,.owned (.emptyMap 0)), ((at_ (entryName "spare")).root,.owned someKeys),
  ((at_ "entries").root,saved)] }

-- The second offset selects a nonempty key. Writing a different
-- entry does not end this capture, but overwriting its selector does.
#guard derefStep saved (.index 1) == some (.inl entry)
#guard saved.selectors == [keys] && (at_ "spare").covers keys
#guard saved.endedBy (.write (at_ "spare")) && !saved.endedBy (.write untouched)

private def exchanged : Bool := Id.run do
  let row : Row Unit := .exchange (at_ "spare") entry (.finish (.goto ()))
  let .ok t evs _ := execRow {} row s [] | return false
  return t.get? (at_ "spare") == some (.owned empty) &&
    t.get? entry == some (.owned someKeys) && t.get? untouched == some (.owned empty) &&
    t.get? (at_ "entries") == some saved &&
    (RowEvent.accesses evs).map (fun a => (a.kind,a.place)) ==
      [(.read,at_ "spare"),(.read,entry),(.write,at_ "spare"),(.write,entry)]

#guard exchanged

-- This dependency arose locally. Neither owned argument carries
-- selectors. This concerns EntryKey alone, with no claim of a formed edge.
private def body : Body String := { params := [("m","map",.own), ("spare","option",.own)] }

example : ¬ EntryKey s body ([],0) keys := by
  rintro ⟨x, mem, e, get, sel⟩
  simp only [body,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · change some (Held.owned (.emptyMap 0)) = some e at get
    cases get
    cases sel
  · change some (Held.owned someKeys) = some e at get
    cases get
    cases sel

private def σ : StateSetting :=
  { ChapterSettingCases.input.chapterSetting with rowPaths := fun _ _ => [{ path := [] }] }

private def one (t : Ty) : MT := .ref (.one t)
private def keysT := Ty.prelude "KeySet"

private def keyOf (s : Tree) : Option KeyOffset :=
  match s.kids with
  | [_, .node "atom" [.node "place" _], _] => some .set
  | _ => none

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

/-- Calculate the actual holder lists at the two writes. Only the
payload binding and declarations are supplied here. The borrow and
exchange acts are derived from the two expressions in the parsed arm. -/
private structure Cuts where
  beforeWrite : State σ
  afterWrite : State σ
  ref : String
  path : SPath
  target : RefTarget
  checks : List Bool

private def swapHolders : Option Cuts := do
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
  return ⟨beforeWrite, afterWrite, ref, path, target, [beforeWrite.holdersOf ref == expected, afterWrite.holdersOf ref == expected,
    afterWrite.rootVer "spare" != beforeWrite.rootVer "spare",
    !afterWrite.temporaryReference (afterWrite.canon ref),
    target.capture.isRun, afterWrite.fromMap target, State.startsAtOffset path,
     selected.actsFormed prefixActs, second.formedIn (selected.applyAll prefixActs),
     first.formedIn beforeWrite, secondWrite.formedIn afterWrite, selected.actsFormed swapActs]⟩

-- Both reads and writes must form. The sole holder still names the
-- reference at the second write, so it cannot be used as a temporary.
#guard swapHolders.map (·.checks) == some (List.replicate 12 true)

/-- At the intermediate cut no choice of valuation or final store
can make an ordinary indirect write through this ended holder. -/
theorem ended_write {st : State σ} {ref name ver : String} {a : ArrivalAt σ}
    (only : st.holdersOf ref = [(name, ver)])
    (bound : st.temporaryReference (st.canon ref) = false)
    (placed : a.place name = some (at_ name))
    (ended : σ.refValid a.history (at_ name).root = false)
    (v : SValuation) (b : ArrivalAt σ) (path : SPath) (version : String) :
    ¬ ActTaken σ st v a b (.through ref path (.value "swap operand 0") version) := by
  rintro ⟨_, _, _, _, _, _, valid, _⟩
  simp only [referenceValid, bound, Bool.false_and, Bool.or_false] at valid
  obtain ⟨r, mem, p, found, live, _⟩ := heldReferenceValid_source valid (by simp [only])
  rw [only, List.mem_singleton] at mem
  subst r
  cases Option.some.inj (placed.symm.trans found)
  exact Bool.noConfusion (ended.symm.trans live)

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
    let some cuts := swapHolders | return false
    unless cuts.checks.all id && cuts.afterWrite.holdersOf cuts.ref == [(entries, "entries version")] do return false
    unless !σ.refValid middle bindingRoot do return false
    -- Check an ordinary reread separately from the saved destination.
    -- Use the machine's binding, store and history at each cut.
    let ty := one (Ty.prelude "Entries" [keysT])
    let st := (({} : State σ).addNode "saved" (.val .own) ty).applyAll
      [.declare "entries" entries "saved" "entries version", .read "again" entries []]
    let v : SValuation := {
      base := fun _ => none, own := fun x => if x == "saved" then some held else none
      place := fun x => some (at_ x), took := fun _ => none }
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

/-- Check the two cuts with the same captured selection and entry versions.
The machine provides both histories. The symbolic prefix uses the supplied
payload binding of swapHolders, so this does not check a complete Reader. -/
private def cutProblems : Option (List String) := do
  let cuts ← swapHolders
  let src ← swapSource
  let f ← src.fn? "main"
  let (pos, _) ← (typedExprs f).find? fun pair =>
    (String.join (pair.2.tokens.map (·.text))).startsWith "swap("
  let entries ← (scopeAt f pos).lookup "entries"
  let code : SourceCode := { source := src, params := swapRows }
  let table := Owned.emptyMap 0
  let spare := Owned.agg false 1 (.full MapMeasures.oneKey.owned .nil)
  let start : EntryStart := { args := [("m", .owned table), ("spare", .owned spare)] }
  let initial := Machine.startAt (Code.entry code) [] start
  let ms := FirstCaseProbe.picked code {} 80 initial
  let (m, next) ← (ms.zip ms.tail).find? fun (m, _) =>
    ((m.strand? []).bind (·.frames.head?)).any fun frame =>
      frame.point.pos == pos && frame.point.phase == 0
  let held ← m.store.get? (at_ entries)
  let left := at_ "spare"
  let .inl right ← derefStep held (.index 0) | none
  let old ← m.store.get? right
  let mid ← m.store.put left (some old)
  let events := next.trace.toList.drop m.trace.size
  let i ← events.findIdx? fun e => match e.kind with
    | .access a => a.kind == .write && a.place == left
    | _ => false
  let history := fun n => (events.take n).foldl ValidityDigest.step (ValidityDigest.ofTrace m.trace)
  let v : SValuation := {
    base := fun x => [(entryVerName "m", table), (entryVerName "spare", spare)].lookup x
    own := fun x => if x == "selection" then some held else none
    place := fun x => some (at_ x), took := fun _ => none }
  let arrival := fun store n => ({
    store, entry := initial.store, history := history n
    place := v.place, took := v.took } : ArrivalAt σ)
  let a := arrival m.store i
  let b := arrival mid (i + 1)
  let check := fun (st : State σ) (atCut : ArrivalAt σ) (live : Bool) =>
    let memo := evalAll σ v st
    let t := cuts.target
    let r := st.canon cuts.ref
    let source := t.capture.source r
    let src := st.rangeSource t.root source
    let path := cuts.path.canonical st.canon
    let steps := t.capture.below ++ path
    let version := (st.rootVer src.root).bind (contentValue memo)
    let raw := src.address σ (contentIndex memo) (v.place src.root)
      (src.projection.bind (contentIn memo)) (contentIn memo src.ref) (st.tyOf src.ref) version steps
    let selected := ((st.tyOf r).bind σ.referent).bind fun ty =>
      selectedPlace σ atCut.store (contentIndex memo) ty held path
    let slot := [Layout.slots, Sparse.index [97]]
    let address := rangeAddress σ st v src steps
    let tests := [
      ("target", t.selected v memo),
      ("machine slot", selected == some right),
      ("version slot", raw == some (right, slot)),
      ("named location", heldWithin σ st v t source),
      ("typed entry replacement", version.any fun w =>
        (w.writeAt slot (some spare)).any fun new =>
          new.at? slot == some spare && new.at? [Layout.slots, Sparse.index []] == some empty),
      (if version.any (·.partAt slot) then "range address" else "range address rejected by partAt",
        address == some (right, slot)),
      ("left value", contentIn memo (st.canon "swap operand 0") == some (.owned spare)),
      ("right value", contentIn memo (st.canon "swap operand 1") == some old),
      ("selection", contentIn memo (st.canon cuts.ref) == some held),
      ("address", throughPlace σ st v atCut.store cuts.ref cuts.target cuts.path == some right),
      ("validity", referenceValid st atCut v cuts.ref == live)]
    (checkCovers σ st atCut v (fun _ => "")).problems ++ (tests.filter (!·.2)).map (·.1)
  return ((check cuts.beforeWrite a true).map ("before " ++ ·)) ++
    ((check cuts.afterWrite b false).map ("after " ++ ·))

#eval OwnFixture.expectEq "spare exchange cuts" cutProblems (some [])

end Review2416Spare
