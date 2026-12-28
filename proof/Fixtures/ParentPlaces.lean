import Fixtures.RunSlots
import Fixtures.CallPremises

/-!
# The places of what a reference was taken of [REF-1, REF-2]

A place found through a reference to a part is compared with the locations of the
reference the part was taken of (`throughPlace`, `Capture.source`), also where no
binding holds that one any longer. What is asked here speaks of the part's binding
alone: after each act of each edge of whole programs, for each binding whose
reference is valid and has a known place, whether the locations of what it was
taken of name each place that one holds (`heldWithin`).

`Slots` has the one fact of the store this rests on beside the kept tags: how
many slots there are above the part.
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
  (st.rootVer t.root).any fun ver =>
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

end ParentPlaces

/-! ## How many slots there are -/

namespace ParentPlaces.Slots

open Kernel RelProbe StateProbe StateCounter
open StateCounter.CallValues (slots list)
open StateCounter.CallPremises

/-- The run of the first two slots of the window a parameter refers to. -/
def run (w : Owned) : Bool :=
  let l : HeaderLoc := { root := "p^", steps := [.run .range], mode := some .contiguous }
  let src : RangeSource := ⟨"p^", "run", none, [l]⟩
  let slot := fun k => (pl "xs").below [Layout.slots, k]
  src.within formals (some (pl "xs")) none (some (.range (pl "xs").run [slot 0, slot 1])) (some (T.ref list))
    (some list) (some w)

#guard run (slots [7, 8] 4)
-- The last of them taken: the slot is vacant, and named still.
#guard run (slots [7] 4)
-- With the same tags and the same first element, but no second slot, the run
-- is not within. That the first element is there still does not show it.
#guard !run (slots [7] 1)

end ParentPlaces.Slots
