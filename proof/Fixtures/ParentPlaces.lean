import Fixtures.RunSlots
import Fixtures.CallPremises
import Whitefoot.DescribeProof.SavedPlaces.Prefix
import Whitefoot.Interface.Relations

/-!
# The places of what a reference was taken of [REF-1, REF-2]

A place found through a reference to a part is compared with the locations of the
reference the part was taken of (`throughPlace`, `Capture.source`), also where no
binding holds that one any longer. What is asked here speaks of the part's binding
alone: after each act of each edge of whole programs, for each binding whose
reference is valid and has a known place, whether the locations of what it was
taken of name each place that one holds (`heldWithin`).

`Slots` checks that a location names a slot by the steps of the type alone: a
vacant slot and one the version has no room for are named like a full one, and a
part that is no slot is not. `Split` and `Page` supply the acts, the
arrival and the valuation, since `takeAct` follows no program with a window or a
page: a window cut below the end of the run, which ends the reference to the run
and keeps the element's, and an element of a page.
-/

namespace ParentPlaces

open Kernel Fixture DeclaredPlaces StatementInstances ArrivalMoments SelectedReferences RunSlots

/-- A reference to a part, at a moment of a run. -/
structure Part where
  /-- Whether a binding holds the reference it was taken of. -/
  parentHeld : Bool
  parentRun : Bool
  /-- Whether the root is what a parameter refers to. -/
  ofParameter : Bool
  /-- Whether the locations of what it was taken of name the places of that. -/
  within : Bool
  /-- Whether they would with one more field step, the control. -/
  altered : Bool
  deriving BEq, Repr

/-- `heldWithin` with the locations changed. -/
def withinOf {σ : StateSetting} (alter : HeaderLoc → HeaderLoc) (st : State σ) (v : SValuation) (t : RefTarget)
    (ref : String) : Bool :=
  let memo := evalAll σ v st
  let src := st.writeSource (fun x => (st.locationsOf t x).map alter) t.root ref
  !t.entriesLength && (st.rootVer t.root).any fun ver =>
    src.within σ (v.place t.root) (src.projection.bind (contentIn memo)) (contentIn memo src.ref) (st.tyOf src.ref)
      (st.tyOf ver) (contentValue memo ver)

/-- The references to parts that valid bindings hold. A binding whose one
selected target is not unique is an error, since the statement asks for one. -/
def partsAt {σ : StateSetting} (st : State σ) (a : ArrivalAt σ) (v : SValuation) : Except String (List Part) := do
  let memo := evalAll σ v st
  let found ← st.roots.mapM fun (root, ver) => show Except String (List Part) from do
    let some p := a.place root | return []
    if !σ.refValid a.history p.root || !st.placesKnown ver || ((st.tyOf ver).bind σ.referent).isNone ||
      (contentIn memo ver).isNone then return []
    match (st.targetsOf st.nodes.length ver).filter (RefTarget.selected v memo) with
    | [t] =>
      let parent := t.capture.source ver
      if parent == ver then return []
      return [{ parentHeld := !(st.holdersOf parent).isEmpty
                parentRun := match contentIn memo parent with
                  | some (.range ..) => true
                  | _ => false
                ofParameter := (st.formal? t.root).isSome, within := heldWithin σ st v t parent
                altered := withinOf (fun l => { l with steps := l.steps ++ [.place (.field "other")] }) st v t parent }]
    | ts => .error s!"{root} selects {ts.length} targets"
  return found.flatten

def partsAlong (text : String) : Except String (List Part) := do
  let r ← followRun DeclaredPlaces.params text
  let found ← r.carries.zipIdx.mapM fun ((k, i) : FactsCarry × Nat) => show Except String (List Part) from do
    let some f := atPoint k.prev | return []
    let st ← r.stateOf f
    let here ← partsAt st (r.read k f) (r.value k f)
    let some fn := r.src.fn? f.point.fn | .error s!"no function {f.point.fn}"
    let some (k', g) := (r.carries.drop (i + 1)).findSome? (fun (k' : FactsCarry) =>
      (atPoint k'.prev).bind fun g => if g.act == f.act then some (k', g) else none) | return here
    let edges := (symEdgesOf r.prm r.params r.src fn f.point).filter fun (e : SymEdge (tracedOf r.d)) =>
      e.dst == g.point
    let found ← edges.mapM fun (e : SymEdge (tracedOf r.d)) => do
      let found ← (List.range e.acts.length).mapM fun n => show Except String (List Part) from do
        let some (b, w) := takeActsWith recorded (r.value k' g) st (e.acts.take (n + 1)) (r.read k f) (r.value k f)
          | .error s!"act {n} at {f.point.fn} {f.point.pos} is not taken"
        partsAt (st.applyAll (e.acts.take (n + 1))) b w
      return found.flatten
    return here ++ found.flatten
  return found.flatten

/-! ## Programs -/

def reading (body : List String) : String := program "" (lines (four :: body))
def taken := ["let s = &v[0_u64..4_u64];", "let x = &s^[0_u64];"]
def away := "set s = &v[1_u64..3_u64];"
def readX := ["let e = x^;", "let g = e;"]

/-- The program of the item: the run is held by nothing where `x^` is read. -/
def rebound := reading (taken ++ [away] ++ readX)
def ofPartOfRun := reading (["let s = &v[0_u64..4_u64];", "let r = &s^[1_u64..4_u64];", "let x = &r^[0_u64];",
  "set r = &v[0_u64..1_u64];", away, "set x^ = 9_u64;"] ++ readX)
/-- The field is recorded as a part of the run the element is of, not of `y`. -/
def fieldBelow := program pairDecl (lines (["let c = Pair(left: 1_u64, right: 2_u64);",
  "let v = array_filled::<Pair, 4>(value: c);", "let s = &v[0_u64..4_u64];", "let y = &s^[0_u64];",
  "let x = &y^.right;", "set y = &v[2_u64];", away, "set v[3_u64] = c;", "set x^ = 9_u64;"] ++ readX))
/-- A loop's header saves `y`, so the field after it is taken of one place. -/
def ofSaved := program pairDecl (lines (["let c = Pair(left: 1_u64, right: 2_u64);",
  "let v = array_filled::<Pair, 4>(value: c);", "let s = &v[0_u64..4_u64];", "let y = &s^[0_u64];"] ++
  twice "i" ["set y^.left = 9_u64;", "set y = &s^[i];"] ++
  ["let x = &y^.right;", "set y = &v[2_u64];", "set v[3_u64] = c;", "set x^ = 9_u64;"] ++ readX))
def inBranch := reading (taken ++ ["if 0_u64 < v[0_u64] {", "  " ++ away, "}"] ++ readX)
/-- The arms take the element of different runs, and both runs are left. -/
def fromBranches := reading (["let s = &v[0_u64..4_u64];", "let r = &v[1_u64..3_u64];", "let x = &s^[0_u64];",
  "if 0_u64 < v[0_u64] {", "  set x = &r^[1_u64];", "}", away, "set r = &v[0_u64..1_u64];", "set x^ = 9_u64;"] ++ readX)
def acrossLoop := reading (taken ++ twice "i" ["set x^ = 9_u64;", away] ++ readX)
def bump := "fn bump(part: &u64) -> made: u64 writes(part) {\n  set part^ = 7_u64;\n  return 3_u64;\n}\n\n"
def acrossCall := program bump (lines ([four] ++ taken ++ [away, "let k = bump(part: &v[3_u64]);", "let h = bump(part: x);"] ++ readX))
/-- Below a run a parameter was given, whose row writes it all. -/
def belowParameter := program ("fn work(part: &[u64]) -> made: u64 writes(part) contract {\n  requires 3_u64 <= part^.len;\n} {\n" ++
    "".intercalate (lines (["let s = &part^[0_u64..3_u64];", "let x = &s^[0_u64];", "set s = &part^[1_u64..2_u64];"] ++
      twice "i" ["set x^ = 9_u64;", "set part^[2_u64] = 8_u64;"] ++ ["let e = x^;"]) |>.map (· ++ "\n")) ++
    "  return e;\n}\n\n")
  (lines ([four, "work(part: &v[1_u64..4_u64]);"] ++ reads))

/-- The run is the one the parameter was given, which the parameter still holds. -/
def ofParameterRun := program ("fn work(part: &[u64]) -> made: u64 writes(part) contract {\n  requires 3_u64 <= part^.len;\n} {\n" ++
    "".intercalate (lines ["let r = part;", "let x = &r^[0_u64];", "set r = &part^[1_u64..2_u64];", "set part^[2_u64] = 8_u64;",
      "set x^ = 9_u64;", "let e = x^;", "return e;"] |>.map (· ++ "\n")) ++ "}\n\n")
  (lines ([four, "work(part: &v[1_u64..4_u64]);"] ++ reads))
/-- The field is taken once nothing holds the run. -/
def fieldAfter := program pairDecl (lines (["let c = Pair(left: 1_u64, right: 2_u64);",
  "let v = array_filled::<Pair, 4>(value: c);", "let s = &v[0_u64..4_u64];", "let y = &s^[0_u64];", away,
  "let x = &y^.right;", "set x^ = 9_u64;"] ++ readX))

/-- Each of a program's parts is within, at a moment where nothing holds what it
was taken of among them, and none is with the locations changed. -/
def expectWithin (what text : String) (seen : List (Part → Bool)) : IO Unit := do
  let found := DeclaredPlaces.problems what text ++ unfinished what text
  if !found.isEmpty then throw (IO.userError ("\n".intercalate found))
  expectRun what (fun ps => ps.all (fun p => p.within && !p.altered) && (seen.all fun f => ps.any f)) (partsAlong text)

def left (p : Part) : Bool := !p.parentHeld && p.parentRun

#eval expectWithin "rebound" rebound [left, (·.parentHeld)]
#eval expectWithin "ofPartOfRun" ofPartOfRun [left]
#eval expectWithin "fieldBelow" fieldBelow [left]
#eval expectWithin "ofSaved" ofSaved [fun p => !p.parentHeld && !p.parentRun]
#eval expectWithin "inBranch" inBranch [left]
#eval expectWithin "fromBranches" fromBranches [left]
#eval expectWithin "acrossLoop" acrossLoop [left]
#eval expectWithin "acrossCall" acrossCall [left]
#eval expectWithin "belowParameter" belowParameter [fun p => left p && p.ofParameter]
#eval expectWithin "ofParameterRun" ofParameterRun [fun p => p.parentRun && p.ofParameter]
#eval expectWithin "fieldAfter" fieldAfter [left]

end ParentPlaces

/-! ## Which slots a location names -/

namespace ParentPlaces.Slots

open Kernel RelProbe StateProbe StateCounter
open StateCounter.CallValues (slots list)
open StateCounter.CallPremises

/-- The run of the first two parts of the field `field` of the window a parameter
refers to. -/
def run (w : Owned) (field : Nat := Layout.slots) : Bool :=
  let l : HeaderLoc := { root := "p^", steps := [.run .range], mode := some .contiguous }
  let src : RangeSource := ⟨"p^", "run", none, [l]⟩
  let slot := fun k => (pl "xs").below [field, k]
  src.within formals (some (pl "xs")) none (some (.range (pl "xs").run [slot 0, slot 1])) (some (T.ref list))
    (some list) (some w)

#guard run (slots [7, 8] 4)
-- The last of them taken: the slot is vacant, and named still.
#guard run (slots [7] 4)
-- With room for one slot only, the second is named too: a location says where a
-- place lies, and a write or a read at it finds its own room.
#guard run (slots [7] 1)
-- Parts beside the slots are not within, whatever the window has.
#guard !run (slots [7, 8] 4) Layout.len

end ParentPlaces.Slots

/-! ## A window cut below the end of the run [OP-10, REF-2] -/

namespace ParentPlaces.Split

open Kernel RelProbe StateProbe StateCounter
open StateCounter.HeaderChanges (slotsTy)
open StateCounter.CallValues (tables caller calling slots list)
open PreludeCallsTesting (exec borrow value word here)
open SelectedReferences (expectRun)

def slot (k : Nat) : Place := (pl "x0").below [Layout.slots, k]
def source := slots [7, 8] 4
def destination := slots [4] 6

/-- `s = &x0[0..2]` and `x = &s^[0]`. -/
def taken : List (Act tables) :=
  [.lit "zero" (u 0) u64, .lit "two" (u 2) u64,
   .formRange "run" "size" "x0" [] (T.ref list) (.interval .contiguous "zero" "two" none) (lit 2),
   .declare "s" "s" "run" "s start", .refPart "item" "run" [.index "zero"] (T.ref u64),
   .declare "x" "x" "item" "x start"]

def held : List (String × Held) :=
  [("s", .range (pl "x0").run [slot 0, slot 1]), ("x", .ref (slot 0))]

/-- The two windows after the machine's split at an index, and the references
no event of the call ends. -/
def ran (at_ : Nat) : Option (Owned × Owned × List Root) := do
  let (_, m) ← exec "split_off" [slotsTy, slotsTy] [("x0", source), ("x1", destination)]
    [borrow "x0", value (word at_), borrow "x1"]
  let some (.owned a) := m.store.get? (here "x0") | none
  let some (.owned b) := m.store.get? (here "x1") | none
  let events := (m.trace.toList.filter fun e =>
    match e.kind with
    | .access a => a.writes
    | _ => false).drop 2
  let ends := fun (p : Place) => events.any fun e => (invEvOf (fun _ => none) e).any fun ev => invalidates machineRel ev p
  return (a, b, (held.filter fun (_, h) => !(h.targets.getD []).any ends).map fun (r, _) => rootOf r)

/-- What is judged after a split: the parts, whether the references to the run
and to the element are valid, and whether the slot past the index is vacant in
the version and in the store. -/
structure After where
  parts : List Part
  run : Bool
  element : Bool
  vacant : Bool
  deriving BEq, Repr

def judged (at_ : Nat) : Except String After := do
  let some (a, b, kept) := ran at_ | .error "the split has no execution"
  let base := caller list [source, destination] [Int.ofNat at_]
  if !base.actsFormed taken then .error "the acts are not formed"
  let st := base.applyAll taken
  let arrival := fun (x y : Owned) (history : List Root) =>
    let s := storeOf ([("x0", .owned x), ("x1", .owned y)] ++ held)
    ({ store := s, entry := s, history, took := fun _ => none, place := fun r => some (pl r) } : ArrivalAt tables)
  let own := [("run", Held.range (pl "x0").run [slot 0, slot 1]), ("size", o 2), ("called", .owned .unit)]
  let v : SValuation :=
    { base := fun _ => none, own := fun x => some ((own.lookup x).getD (.owned source)), took := fun _ => none,
      place := fun r => some (pl r) }
  let first := arrival source destination [rootOf "s", rootOf "x"]
  let before := (checkCovers tables st first v (fun _ => "")).problems
  if !before.isEmpty then .error s!"before: {before}"
  if !(calling "split_off" list).formedIn st then .error "the call is not formed"
  let now := callContinuation tables st (calling "split_off" list)
  let last := arrival a b kept
  let after := (checkCovers tables now last v (fun _ => "")).problems
  if !after.isEmpty then .error s!"after: {after}"
  let some ver := now.rootVer "x0" | .error "no version"
  let some w := contentValue (evalAll tables v now) ver | .error "no content"
  return { parts := ← partsAt now last v, run := heldReferenceValid now last v "run",
           element := heldReferenceValid now last v "item",
           vacant := (w.at? [Layout.slots, 1]).isNone && (a.at? [Layout.slots, 1]).isNone && w == a }

-- The reference to the run has ended, its second slot is vacant, and the
-- element's place is within the run.
#eval expectRun "a split past the element"
  (fun r => !r.run && r.element && r.vacant && r.parts.length == 1 && r.parts.all fun p => p.within && !p.altered) (judged 1)
-- A split at the element ends its reference too, so nothing is asked of it.
#eval expectRun "a split at the element" (fun r => !r.element && r.parts.isEmpty) (judged 0)

end ParentPlaces.Split

/-! ## An element of a page [REF-4] -/

namespace ParentPlaces.Page

open Kernel RelProbe StateProbe StateCounter
open StateCounter.EqualExtents (refTy)
open SelectedReferences (expectRun)

/-- `x` is the first element of the second page, and `s`, which had that page,
holds the first one. -/
def judged : Except String (List Part) := do
  let σ := TerminalIndex.env true
  let page := RangeChoice.cap "xs" [2, 3]
  let other := RangeChoice.cap "xs" [0, 1]
  let slot : Place := (pl "xs").below [Layout.slots, 2]
  let v : SValuation :=
    { base := fun _ => none, own := fun x => [("run", page), ("size", o 2), ("other", other), ("count", o 2)].lookup x,
      took := fun _ => none, place := fun r => some (pl r) }
  let arrival := fun (s : List (String × Held)) =>
    let store := storeOf ([("xs", Held.owned TerminalIndex.full)] ++ s)
    ({ store, entry := store, history := s.map fun (r, _) => rootOf r, took := fun _ => none,
       place := fun r => some (pl r) } : ArrivalAt σ)
  let base := ({} : State σ).applyAll
    [.lit "data" TerminalIndex.full T.wordStorage, .declare "xs" "xs" "data" "xs0", .lit "zero" (u 0) u64, .lit "one" (u 1) u64]
  let acts : List (Act σ) :=
    [.formRange "run" "size" "xs" [] refTy (.page "one") (lit 2), .declare "s" "s" "run" "s start",
     .refPart "item" "run" [.index "zero"] (T.ref u64), .declare "x" "x" "item" "x start",
     .formRange "other" "count" "xs" [] refTy (.page "zero") (lit 2), .write "s" [] (.value "other") "s next"]
  if !base.actsFormed acts then .error "the acts are not formed"
  let last := arrival [("s", other), ("x", .ref slot)]
  if !rangeAt σ base v (arrival []) "run" "xs" [] refTy (.page "one") (lit 2) then .error "the page is another one"
  let st := base.applyAll acts
  let problems := (checkCovers σ st last v (fun _ => "")).problems
  if !problems.isEmpty then .error s!"{problems}"
  partsAt st last v

#eval expectRun "an element of a page"
  (fun ps => ps.length == 1 && ps.all fun p => left p && p.within && !p.altered) judged

end ParentPlaces.Page

/-! ## The statement as it is used

`throughPlace` compares only a part, whose capture is not plain. The hypotheses
speak of the part's reference alone. A changed statement fails here. -/

namespace Kernel.DescribeProof.SavedPlaces

open StateProof StateProof.Extend StateProof.Growing HeldReferences

example {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    {s : StrandId} {f : Frame SourcePt}
    (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src)
    (types : WithNumbers.TypesStep R src)
    (trace : ReadsTrace (R.setting src) (R.history src))
    (point : ∀ inputs, R.Standing src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs →
      HoldsInState R src SavedAt (SPt.of f.point) (R.reading src m prior s f) inputs)
    (step : ∀ st xs act ys, (SPt.of f.point, some st, xs ++ act :: ys) ∈
      (R.symbolic src).transfers (R.derives src) → NamesAct (st.applyAll xs) act)
    {T : State (R.setting src)} {a b : ArrivalAt (R.setting src)} {held out : SValuation → Prop}
    {pre post : List (Act (R.setting src))}
    (listed : (SPt.of f.point, some T, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src))
    (origin : EdgeFrom R src m prior s f T a held)
    (taken : ActsTaken (R.setting src) T pre a b held out)
    {w : SValuation} (output : out w) (cover : CoversUnder (R.setting src) (T.applyAll pre) b w) :
    let S := T.applyAll pre
    ∃ made, ∀ (ref : String) (t : RefTarget) (g : Held),
      (heldReferenceValid S b w ref = true ∧ S.holdersOf ref ≠ []) ∨ S.canon ref ∈ madeAfter T made pre →
      S.placesKnown (S.canon ref) = true →
      ((S.tyOf (S.canon ref)).bind (R.setting src).referent).isSome = true →
      (S.targetsOf S.nodes.length (S.canon ref)).filter
        (RefTarget.selected w (evalAll (R.setting src) w S)) = [t] →
      contentIn (evalAll (R.setting src) w S) (S.canon ref) = some g →
      t.writable = true → t.capture ≠ .plain →
      heldWithin (R.setting src) S w t (t.capture.source (S.canon ref)) = true := by
  obtain ⟨made, _, within_⟩ :=
    source_within_prefix know accepts types trace point step listed origin taken output cover
  exact ⟨made, fun _ _ _ available known refer one content writes _ => within_ available known refer one content writes⟩

end Kernel.DescribeProof.SavedPlaces

#print axioms Kernel.DescribeProof.SavedPlaces.source_within_prefix
