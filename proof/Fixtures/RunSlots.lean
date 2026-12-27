import Fixtures.SelectedReferences
import Fixtures.HeaderFactsTesting
import Whitefoot.ChapterSetting

/-!
# Where the elements of a run a reference variable holds lie

The third clause of `SelectsReferences` (`Whitefoot/DescribeStatements.lean`)
says that each element of a run a root's version holds lies in a slot of the
storage the selected target's path names below its root (`RunInSlots`). Here it is decided at
each point of real runs, of runs taken of another reference, saved by a loop's
header and by the header of a loop after it, and empty.

A ring has no range step [REF-4], so no reference holds a run of one. What the
clause asks does not depend on which offset a slot has, and so not on where a
ring's elements begin.

The fourth clause says that each subscript on the path of the selected target is
a value of `u64` (`SubscriptsCounted`), and is decided of the same roots of runs
with a literal, a loop's binder and a header's own subscript, below a parameter
and below a run. Of the same targets it is decided that a path below a
parameter's referent leads to one place in the version and in the store
(`leadsAlike`), and that the header's own target gives its holder the reference
the store has (`RefTarget.given`), as `HeadersLedAlike`
(`Whitefoot/HeaderStatements.lean`) says; `StoreWays.lean` has a state that
covers an arrival where a path does not lead to one place.

The fifth says that a root whose reference has only known places holds a value,
also once its use has ended. It is decided of every such root of runs that move
the owner a reference refers into, before a loop that binds the reference again
and in one that does not.
-/

namespace RunSlots

open Kernel Fixture DeclaredPlaces StatementInstances ArrivalMoments SelectedReferences

/-- A run a reference variable holds at a point of a run. -/
structure HeldRun where
  size : Nat
  /-- Whether the selected target is one a header saved. -/
  saved : Bool
  /-- Whether it is an interval taken of another reference. -/
  ofReference : Bool
  /-- Whether its path starts at the elements a range parameter captured. -/
  ofParameter : Bool
  /-- Whether the target's path leads to storage that has slots beside its
  measures. The run a parameter was given is of a type that has none: each
  place below it counts as a slot. -/
  placed : Bool
  inSlots : Bool
  /-- Whether the path would lead to the words of the length in place of the
  elements, and they would lie so. -/
  words : Bool
  deriving BEq, Repr

/-- The word beside the slot a place is. -/
def wordBeside (q : Place) : Place := ⟨q.root, q.path.dropLast.dropLast ++ [Layout.len]⟩

/-- The runs the third clause speaks of at an arrival. -/
def heldRuns {σ : StateSetting} [DecidableEq σ.Ty] (st : State σ) (a : ArrivalAt σ) (v : SValuation) : List HeldRun :=
  let memo := evalAll σ v st
  st.roots.flatMap fun (root, ver) =>
    let found : Option (List HeldRun) := do
      let _ ← (st.tyOf ver).bind σ.referent
      guard (st.readsTarget ver && st.placesKnown ver)
      let p ← a.place root
      guard (σ.refValid a.history p.root)
      let .range _ es _ ← contentIn memo ver | none
      let selected : List RefTarget := (st.targetsOf st.nodes.length ver).filter (RefTarget.selected v memo)
      return selected.map fun (t : RefTarget) =>
        let base := (st.rootVer t.root).bind st.tyOf
        let below := { t with projection := st.projectionOf t.root }
        let parent := below.projection.bind (contentIn memo)
        let past := below.past σ (contentIndex memo) (v.place t.root) parent base
        let slotted := fun (es : List Place) => es.all fun q =>
          below.inSlot σ (contentIndex memo) (v.place t.root) parent base q
        { size := es.length, saved := t.capture.isSaved
          ofReference := match t.capture with
            | .interval _ _ _ (some _) => true
            | _ => false
          ofParameter := t.projection.isSome && t.path.isEmpty
          placed := es.any fun q => (past q).any fun (el, _) => (σ.element el).isSome && !(σ.slotsPath el).isEmpty
          inSlots := slotted es, words := slotted (es.map wordBeside) && es.all fun q => (past (wordBeside q)).isSome }
    found.getD []

/-- `heldRuns` at each point where an activation executes a row next. -/
def runsAlong (text : String) : Except String (List HeldRun) := do
  let r ← followRun DeclaredPlaces.params text
  let found ← r.carries.mapM fun (k : FactsCarry) => do
    let some f := atPoint k.prev | return []
    let st ← r.stateOf f
    return heldRuns st (r.read k f) (r.value k f)
  return found.flatten

def lines (body : List String) : List String := body.map ("  " ++ ·)
def twice (i : String) (body : List String) : List String := [s!"for ({i} in 0_u64..2_u64) \{"] ++ lines body ++ ["}"]
def four := "let v = array_filled::<u64, 4>(value: 1_u64);"
def reads := ["let e = v[0_u64];", "let g = e;"]

/-- A run taken of another reference to a run. -/
def resliced := program "" (lines ([four, "let s = &v[0_u64..3_u64];", "let r = &s^[1_u64..3_u64];", "set r^[0_u64] = 9_u64;"] ++ reads))

/-- A run a loop's header saves, taken of itself in the loop, which a second loop
does again. -/
def savedTwice := program "" (lines ([four, "let r = &v[0_u64..4_u64];"] ++
  twice "i" ["set r^[0_u64] = 9_u64;", "set r = &r^[0_u64..3_u64];"] ++
  twice "j" ["set r^[0_u64] = 8_u64;", "set r = &r^[0_u64..2_u64];"] ++ reads))

/-- An empty run, taken of one that a header saved, and saved by the next. -/
def emptied := program "" (lines ([four, "let r = &v[0_u64..2_u64];"] ++
  twice "i" ["set r = &r^[1_u64..1_u64];", "set r = &v[2_u64..4_u64];"] ++ ["set r = &r^[1_u64..1_u64];"] ++
  twice "j" ["let n = r^.len;", "set r = &v[0_u64..0_u64];"] ++ reads))

/-- A run of a parameter, sliced in a loop. -/
def ofParameter := program ("fn work(part: &[u64]) -> made: u64 writes(part) {\n" ++
    "".intercalate (lines (["let r = part;"] ++ twice "i" ["set r^[0_u64] = 9_u64;", "set r = &r^[1_u64..r^.len];"]) |>.map (· ++ "\n")) ++
    "  return 3_u64;\n}\n\n")
  (lines ([four, "work(part: &v[0_u64..4_u64]);"] ++ reads))

/-- A run of the array that an element of a parameter's run is, in one borrow and
through a reference to the element. The parameter is given the rows of the grid
from `first` on, and `at_` is the element's offset among them. -/
def ofElement (forms : List String) (rows : Nat := 2) (first : Nat := 0) (at_ : Nat := 1) := program ("fn edit(part: &[Array<u64, 4>], i: u64) -> made: u64 writes(part)" ++
    " contract {\n  requires i < part^.len;\n} {\n" ++
    "".intercalate (lines (forms ++ ["set tail^[0_u64] = 9_u64;", "return tail^[1_u64];"]) |>.map (· ++ "\n")) ++ "}\n\n")
  (lines ([four, s!"let grid = array_filled::<Array<u64, 4>, {rows}>(value: v);",
    s!"let x = edit(part: &grid[{first}_u64..{rows}_u64], i: {at_}_u64);"] ++ reads))

/-- Each run lies in slots, and some run is as `seen` asks. Where the path
leads to such storage, words of the length in their place would not lie so.
`called` says that the run also has the runs a parameter was given. -/
def expectSlots (what text : String) (seen : List (HeldRun → Bool)) (called : Bool := false) : IO Unit :=
  expectRun what (fun rs => rs.all (fun r => r.inSlots && (r.size == 0 || (if r.placed then !r.words else called))) &&
    seen.all fun f => rs.any f) (runsAlong text)

#eval expectSlots "resliced" resliced [fun r => r.ofReference && r.size == 2]
#eval expectSlots "savedTwice" savedTwice
  [fun r => r.saved && r.size == 4, fun r => r.saved && r.size == 3, fun r => r.saved && r.size == 2]
#eval expectSlots "emptied" emptied [fun r => r.saved && r.size == 0, fun r => r.ofReference && r.size == 0]
#eval expectSlots "ofParameter" ofParameter [fun r => r.ofParameter && r.saved] (called := true)
#eval expectSlots "ofElement" (ofElement ["let tail = &part^[i][1_u64..3_u64];"])
  [fun r => r.placed && !r.ofReference && r.size == 2] (called := true)
#eval expectSlots "ofElement, through a reference" (ofElement ["let slot = &part^[i];", "let tail = &slot^[1_u64..3_u64];"])
  [fun r => r.ofReference && r.size == 2] (called := true)
-- The element's offset is the number of the part that holds an array's slots, and
-- not its slot in the grid. A target that read its path from the place of the
-- parameter's run, and not from the elements passed, would take the one for the
-- other.
#eval expectSlots "ofElement, at the number of a part" (ofElement ["let slot = &part^[i];", "let tail = &slot^[1_u64..3_u64];"] 5 1 3)
  [fun r => r.placed && r.ofReference && r.size == 2] (called := true)
#eval expectSlots "a run of a run of an element, at the number of a part"
  (ofElement ["let run = &part^[i][0_u64..4_u64];", "let tail = &run^[1_u64..3_u64];"] 5 1 3)
  [fun r => r.placed && r.ofReference && r.size == 2, fun r => r.placed && !r.ofReference && r.size == 4] (called := true)

end RunSlots

/-! ## The subscripts on a reference's path -/

namespace RunSlots.Subscripts

open Kernel Fixture DeclaredPlaces StatementInstances ArrivalMoments SelectedReferences

/-- The path of the target a reference variable selects at a point of a run. -/
structure HeldPath where
  subscripts : Nat
  /-- Whether a loop's header gave the reference the target. -/
  ofHeader : Bool
  /-- Whether it goes through what a reference parameter refers to. -/
  ofParameter : Bool
  /-- Whether it is of an element of a run. -/
  ofRun : Bool
  counted : Bool
  /-- Whether the same numbers would count at another width. -/
  narrow : Bool
  /-- Whether the target gives the place by its path. -/
  plain : Bool
  led : Bool
  /-- Whether the target alone gives the reference the place holds. -/
  gives : Bool
  deriving BEq, Repr

/-- The paths the fourth clause of `SelectsReferences` speaks of at an arrival. -/
def heldPaths {σ : StateSetting} [DecidableEq σ.Ty] (st : State σ) (a : ArrivalAt σ) (v : SValuation) : List HeldPath :=
  let memo := evalAll σ v st
  st.roots.flatMap fun (root, ver) =>
    let found : Option (List HeldPath) := do
      let ty ← (st.tyOf ver).bind σ.referent
      guard (st.readsTarget ver && st.placesKnown ver)
      let p ← a.place root
      guard (σ.refValid a.history p.root)
      let h ← contentIn memo ver
      -- The value the version holds, whose own input has the selectors.
      let value := match (st.node? ver).map (·.kind) with
        | some (.ver (.value x)) => x
        | _ => ver
      let selected : List RefTarget := (st.targetsOf st.nodes.length ver).filter fun t =>
        t.selected v memo && targetAt σ st v a.store t h ty
      return selected.map fun (t : RefTarget) =>
        let counts := fun (bits : Nat) => t.path.subscripts.all fun x =>
          match contentIn memo x with
          | some (.owned (.int b s z)) =>
            (bits != 64 || (b == 64 && !s)) && typedHeld σ (.owned (.int bits false z)) (σ.int 64 false)
          | _ => false
        { subscripts := t.path.subscripts.length, ofHeader := t.choice.isSome
          ofParameter := (st.formal? t.root).isSome
          ofRun := match t.capture with
            | .element .. => true
            | _ => false
          counted := counts 64, narrow := counts 32, plain := t.capture == .plain
          led := leadsAlike σ st v a t.root t.path
          gives := sameHeld (some h) (t.given σ v memo st.tyOf value) }
    found.getD []

def pathsAlong (text : String) : Except String (List HeldPath) := do
  let r ← followRun DeclaredPlaces.params text
  let found ← r.carries.mapM fun (k : FactsCarry) => do
    let some f := atPoint k.prev | return []
    let st ← r.stateOf f
    return heldPaths st (r.read k f) (r.value k f)
  return found.flatten

/-- A literal, a loop's binder, and the subscript a header gives for either. -/
def written := program "" (lines ([four, "let r = &v[1_u64];"] ++ twice "i" ["set r^ = 9_u64;", "set r = &v[i];"] ++
  ["set r^ = 8_u64;"] ++ reads))

/-- The same below a parameter. -/
def ofParameter := program ("fn work(part: &Array<u64, 4>) -> made: u64 writes(part) {\n" ++
    "".intercalate (lines (["let r = &part^[1_u64];"] ++ twice "i" ["set r^ = 9_u64;", "set r = &part^[i];"]) |>.map (· ++ "\n")) ++
    "  return 3_u64;\n}\n\n")
  (lines ([four, "work(part: &v);"] ++ reads))

/-- The same where the loop writes the elements of two parameters, so the
header's versions of both take them from the store. -/
def acrossParameters := program ("fn work(part: &Array<u64, 4>, other: &Array<u64, 4>) -> made: u64 " ++
    "writes(part), writes(other) {\n" ++
    "".intercalate (lines (["let r = &part^[1_u64];"] ++
      twice "i" ["set other^[i] = 8_u64;", "set r^ = 9_u64;", "set r = &part^[i];"]) |>.map (· ++ "\n")) ++
    "  return 3_u64;\n}\n\n")
  (lines ([four, "let w = array_filled::<u64, 4>(value: 2_u64);", "work(part: &v, other: &w);"] ++ reads))

/-- An element of a run of an array that is itself an element. -/
def belowRun := program "" (lines ([four, "let w = array_filled::<Array<u64, 4>, 2>(value: v);", "let k = 1_u64;",
  "let s = &w[k][0_u64..3_u64];", "let r = &s^[1_u64];", "set r^ = 9_u64;", "let e = w[k][1_u64];", "let g = e;"]))

def expectCounted (what text : String) (seen : List (HeldPath → Bool)) : IO Unit :=
  expectRun what (fun ps => ps.all (fun p => p.counted && p.led && (p.subscripts == 0 || !p.narrow)) &&
    seen.all fun f => ps.any f) (pathsAlong text)

#eval expectCounted "written" written
  [fun p => p.subscripts == 1 && !p.ofHeader, fun p => p.subscripts == 1 && p.ofHeader]
#eval expectCounted "ofParameter" ofParameter
  [fun p => p.ofParameter && p.subscripts == 1 && !p.ofHeader,
   fun p => p.ofParameter && p.subscripts == 1 && p.ofHeader && p.gives]
#eval expectCounted "acrossParameters" acrossParameters
  [fun p => p.ofParameter && p.subscripts == 1 && p.ofHeader && p.plain && p.gives]
#eval expectCounted "belowRun" belowRun [fun p => p.ofRun && p.subscripts == 1, fun p => !p.ofRun && p.subscripts == 1]

/-- The entry of a map under a key is no element: a type with keys has none, so
no path through one leads to a place, and the clause asks nothing of the key. -/
theorem key_leads_nowhere (I : ChapterInput) {t : Ty} (keyed : I.cells.keyed t = true) (key : String) (rest : SPath) :
    I.element (.owned t) = none ∧ pathTy I.chapterSetting (.owned t) (.index key :: rest) = none := by
  have none_ : I.element (.owned t) = none := by simp [ChapterInput.element, keyed]
  refine ⟨none_, ?_⟩
  have none' : I.chapterSetting.element (.owned t) = none := none_
  simp [pathTy, none']

end RunSlots.Subscripts

/-! ## The value a reference variable keeps -/

namespace RunSlots.Values

open Kernel Fixture DeclaredPlaces StatementInstances ArrivalMoments SelectedReferences

/-- A root at a point of a run. -/
structure HeldRoot where
  /-- Whether every path to the point gives it a known place (`placesKnown`),
  which no version but a reference's has. -/
  known : Bool
  /-- Whether its binding is valid. -/
  valid : Bool
  /-- Whether a loop's header gave it a target. -/
  ofHeader : Bool
  present : Bool
  deriving BEq, Repr

def heldRoots {σ : StateSetting} [DecidableEq σ.Ty] (st : State σ) (a : ArrivalAt σ) (v : SValuation) : List HeldRoot :=
  let memo := evalAll σ v st
  st.roots.map fun (root, ver) =>
    { known := st.placesKnown ver, valid := (a.place root).any fun p => σ.refValid a.history p.root
      ofHeader := (st.targetsOf st.nodes.length ver).any (·.choice.isSome), present := (contentIn memo ver).isSome }

def rootsAlong (text : String) : Except String (List HeldRoot) := do
  let r ← followRun DeclaredPlaces.params text
  let found ← r.carries.mapM fun (k : FactsCarry) => do
    let some f := atPoint k.prev | return []
    let st ← r.stateOf f
    return heldRoots st (r.read k f) (r.value k f)
  return found.flatten

/-- The owner `r` refers into moves away before the loop that binds `r` again:
the header takes a reference whose use has ended. -/
def endedEntering := program purseDecl ["  let s = make_purse(first: 6_u64);", "  let k = 7_u64;", "  let r = &s.count;",
  "  let Purse(count: c, token: t) = move s;", "  let Token(number: n, mark: m) = move t;",
  "  for (i in 0_u64..2_u64) {", "    set r = &k;", "    let b = r^;", "  }", "  let e = k;"]

/-- Every root with known places holds a value, and some root is as each of
`seen` asks. -/
def expectPresent (what text : String) (seen : List (HeldRoot → Bool)) : IO Unit :=
  expectRun what (fun rs => rs.all (fun r => !r.known || r.present) && seen.all fun f => rs.any f) (rootsAlong text)

-- The owner that moved away has no value, so the clause could not leave out
-- what it asks of the places.
#eval expectPresent "endedEntering" endedEntering
  [fun r => r.known && !r.valid && !r.ofHeader, fun r => r.known && !r.valid && r.ofHeader,
   fun r => r.known && r.valid && r.ofHeader, fun r => !r.known && !r.present]
#eval expectPresent "movedLater" movedLater [fun r => r.known && !r.valid]
#eval expectPresent "rebound" rebound [fun r => r.known && r.valid && r.ofHeader]

end RunSlots.Values

/-! ## A ring whose elements begin past the first slot -/

namespace RunSlots.Ring

open Kernel RelProbe StateProbe HeaderFactsTesting

abbrev ring : StateSetting := Windows.setting .ring (Windows.readsOf .ring)

/-- What a header saved of the whole of `w`. -/
def target : RefTarget := { cond := [], root := "w", ver := "w0", path := [], capture := .saved { root := "w", steps := [], mode := some .contiguous } }
def slot (k : Nat) : Place := (pl "w").below [Layout.slots, k]
def within (q : Place) : Bool :=
  target.inSlot ring (fun _ => none) (some (pl "w")) none (some (T.arr u64)) q

-- Of a ring of capacity four that begins at slot 3, the offsets 0, 1
-- and 2 are the slots 3, 0 and 1.
#guard ([0, 1, 2].map fun z => ring.slot (T.arr u64) (Windows.window [5, 6, 7] 4 3) z) == [some 3, some 0, some 1]
#guard [3, 0, 1].all fun k => within (slot k)
#guard !within ((pl "w").below [Layout.head]) && !within (pl "w")

end RunSlots.Ring
