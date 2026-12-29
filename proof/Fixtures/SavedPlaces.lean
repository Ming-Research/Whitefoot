import Fixtures.RunSlots
import Fixtures.StateJudgments
import Whitefoot.HeaderStatements

/-!
# The places a loop's saved reference holds, at each arrival at the header

`SavedPlacesNamed` (`Whitefoot/HeaderStatements.lean`) says that each place of a
reference a loop's header saved, where its location is no complete path, is one
the location names in the header's version of the root (`HeaderPlaced`). Here it
is decided at every arrival at a header, on entering the loop and in a further
iteration, of runs of whole programs. What the arrival's state says is decided
beside it (`coversB`), since the statement speaks only of arrivals it covers.

The programs take a reference of a run, of a run of a run and of an element of
one, and below a field; rebind or end what it was taken of before the header;
exchange two; rebind at an offset a call returned, since no call returns a
reference [REF-3]; rebind in the inner of two loops; and take one of a payload,
also below a parameter whose variant the loop replaces.
-/

namespace SavedPlaces

open Kernel Fixture DeclaredPlaces StatementInstances ArrivalMoments SelectedReferences RunSlots

/-- One place of a saved reference at an arrival at its header. -/
structure Place_ where
  holder : String
  loc : HeaderLoc
  /-- Whether the arrival is over a back edge. -/
  further : Bool := false
  /-- Whether the reference is to a run. -/
  ofRun : Bool
  /-- Whether the root is what a reference parameter refers to. -/
  ofParameter : Bool
  covered : Bool := false
  placed : Bool
  deriving BEq, Repr

/-- What `HeaderPlaced` says of the place `q` of the reference `g` that the
holder `r` has, where the header's target `t` of the location `l` is selected. -/
def judge {σ : StateSetting} (S : State σ) (w : SValuation) (r : String) (l : HeaderLoc) (t : RefTarget) (g : Held)
    (q : Place) : Place_ :=
  let memo := evalAll σ w S
  { holder := r, loc := l
    ofRun := match g with
      | .range .. => true
      | _ => false
    ofParameter := t.projection.isSome || (S.formal? l.root).isSome
    placed := t.placed σ l (w.place t.root) (t.projection.bind (contentIn memo)) (S.tyOf t.ver)
      (contentValue memo t.ver)
      (match g with
        | .range .. => ((t.choice.bind S.tyOf).bind σ.referent).bind σ.element
        | _ => (t.choice.bind S.tyOf).bind σ.referent) q }

/-- The places `HeaderPlaced` speaks of at an arrival. -/
def placesAt {σ : StateSetting} (entering input : State σ) (h : HeaderInfo) (v : SValuation) (a : ArrivalAt σ) :
    List Place_ :=
  let w := h.atArrival entering input a v (h.indexValues input v)
  let S := headerSummaries entering h
  h.summaries.flatMap fun x => (x.2.filter fun l => !l.plain).flatMap fun l =>
    let t := h.target (headerBases entering h) x.1 l
    if t.selected w (evalAll σ w S) = true then
      match (a.place x.1).bind a.store.get? with
      | none => []
      | some g => (heldPlaces g).map (judge S w x.1 l t g)
    else []

/-- The places judged are all the statement speaks of. -/
theorem headerPlaced_of {σ : StateSetting} {entering input : State σ} {h : HeaderInfo} {v : SValuation}
    {a : ArrivalAt σ} (all : (placesAt entering input h v a).all (·.placed) = true) :
    HeaderPlaced σ entering input h v a := by
  intro r ls hr l hl plain
  show (h.target (headerBases entering h) r l).selected (h.atArrival entering input a v (h.indexValues input v))
    (evalAll σ (h.atArrival entering input a v (h.indexValues input v)) (headerSummaries entering h)) = true → _
  intro selected g hg q hq
  have found := List.all_eq_true.1 all (judge (headerSummaries entering h)
    (h.atArrival entering input a v (h.indexValues input v)) r l (h.target (headerBases entering h) r l) g q) (by
      simp only [placesAt]
      refine List.mem_flatMap.2 ⟨(r, ls), hr, List.mem_flatMap.2 ⟨l, List.mem_filter.2 ⟨hl, by rw [plain]; rfl⟩, ?_⟩⟩
      dsimp only
      rw [ite_eq_left selected, hg]
      exact List.mem_map.2 ⟨q, hq, rfl⟩)
  cases g <;> exact found

/-- The places judged at each arrival at a header along the run of a program's
`main`. A control changes the header (`alter`), as nothing else of the run. The
transfers must satisfy both `Reader.NoLengthReferences` and
`Reader.NoEntrySelections`. -/
def placesAlong (text : String) (alter : HeaderInfo → HeaderInfo := id) (prm : RowParams := DeclaredPlaces.params) :
    Except String (List Place_) := do
  let r ← followRun prm text
  let transfers := r.sym.transfers ObligationProblem.derives
  if !transfers.all fun (_, st, acts) => st.all (·.formsNoLength acts) then
    .error "a length of selected entries is referred to"
  if transfers.any fun (_, st, acts) => st.isSome && acts.any Act.selectsEntries then
    .error "entries are selected from a map"
  let found ← r.carries.zipIdx.mapM fun ((k, i) : FactsCarry × Nat) =>
      show Except String (List Place_) from do
    let some f := atPoint k.prev | return []
    let some (k', g) := (r.carries.drop (i + 1)).findSome? (fun (k' : FactsCarry) =>
      (atPoint k'.prev).bind fun g => if g.act == f.act then some (k', g) else none) | return []
    let found ← (r.sym.arrive f.point g.point).mapM fun (x : Arrive (tracedOf r.d)) =>
        show Except String (List Place_) from do
      let some (h, (e, eacts), (p, acts)) := x.passes | return []
      if h.summaries.isEmpty then return []
      let at_ := s!"{f.point.fn} {f.point.pos} to {g.point.pos}"
      if p != SPt.of f.point then .error s!"{at_}: the header follows {p.pos} {p.tag}"
      let derives : State (tracedOf r.d) → Obligation → Bool := ObligationProblem.derives
      let some est := stateAt r.sym derives e | .error s!"{at_}: no state on entering"
      let st ← r.stateOf f
      let some (b, w) := takeActsWith recorded (r.value k' g) st acts (r.read k f) (r.value k f)
        | .error s!"{at_}: an act is not taken"
      let input := st.applyAll acts
      let covered := coversB input b w
      return (placesAt (est.applyAll eacts) input (alter h) w b).map fun x => { x with further := p != e, covered }
    return found.flatten
  return found.flatten

/-! ## Programs -/

/-- A function `work` with these parameters and body, and `main`. -/
def working (decls params row : String) (body main : List String) : String :=
  program (decls ++ s!"fn work({params}) -> made: u64 {row} \{\n" ++ "".intercalate (lines body |>.map (· ++ "\n")) ++
    "  return 3_u64;\n}\n\n") (lines main)

def pairs := ["let c = Pair(left: 1_u64, right: 2_u64);", "let v = array_filled::<Pair, 4>(value: c);"]
def pairReads := ["let e = v[0_u64].left;", "let g = e;"]

def element := program "" (lines ([four, "let s = &v[0_u64..4_u64];", "let x = &s^[0_u64];"] ++
  twice "i" ["set x^ = 9_u64;", "set x = &s^[i];"] ++ reads))
def ofRunOfRun := program "" (lines ([four, "let s = &v[0_u64..4_u64];", "let r = &s^[1_u64..4_u64];", "let x = &r^[0_u64];"] ++
  twice "i" ["set x^ = 9_u64;", "let t = &r^[1_u64..3_u64];", "set x = &t^[i];"] ++ reads))
/-- A rebound run's length at a header need not equal its initial length. -/
def writeFirst (r : String) : List String :=
  [s!"if 0_u64 < {r}^.len \{", s!"  set {r}^[0_u64] = 9_u64;", "}"]

def runOfRun := program "" (lines ([four, "let s = &v[0_u64..4_u64];", "let r = &s^[1_u64..4_u64];"] ++
  twice "i" (writeFirst "r" ++ ["set r = &s^[0_u64..2_u64];"]) ++ reads))
def fieldOf := program pairDecl (lines (pairs ++ ["let s = &v[0_u64..4_u64];", "let x = &s^[0_u64].left;"] ++
  twice "i" ["set x^ = 9_u64;", "set x = &s^[i].left;"] ++ pairReads))
def fieldOfElement := program pairDecl (lines (pairs ++
  ["let s = &v[0_u64..4_u64];", "let y = &s^[0_u64];", "let x = &y^.right;"] ++
  twice "i" ["set x^ = 9_u64;", "let z = &s^[i];", "set x = &z^.right;"] ++ pairReads))

def sourceRebound := program "" (lines ([four, "let s = &v[0_u64..4_u64];", "let x = &s^[0_u64];"] ++
  twice "i" ["set x^ = 9_u64;", "set s = &v[1_u64..3_u64];", "set x = &s^[0_u64];"] ++ reads))
def reboundBefore := program "" (lines ([four, "let s = &v[0_u64..4_u64];", "let x = &s^[0_u64];", "set s = &v[1_u64..1_u64];"] ++
  twice "i" ["set x^ = 9_u64;", "set x = &v[i];"] ++ reads))
def sourceEnded := program "" (lines ([four, "let x = &v[3_u64];"] ++
  twice "i" ["set x^ = 9_u64;", "let s = &v[0_u64..3_u64];", "let t = &s^[1_u64..3_u64];", "set x = &t^[i];"] ++ reads))
def exchanged := program "" (lines ([four, "let x = &v[0_u64..2_u64];", "let y = &v[2_u64..4_u64];"] ++
  twice "i" (writeFirst "x" ++ ["let t = x;", "set x = y;", "set y = t;"]) ++ reads))
def exchangedElements := program "" (lines ([four, "let s = &v[0_u64..4_u64];", "let x = &s^[0_u64];", "let y = &s^[3_u64];"] ++
  twice "i" ["set x^ = 9_u64;", "let t = &x^;", "set x = &y^;", "set y = &t^;"] ++ reads))
def offsetReturned := program "fn offset(count: u64) -> made: u64 pure {\n  return 1_u64;\n}\n\n"
  (lines ([four, "let s = &v[0_u64..4_u64];", "let x = &s^[0_u64];"] ++
    twice "i" ["set x^ = 9_u64;", "let k = offset(count: i);", "if k < 4_u64 {", "  set x = &s^[k];", "}"] ++ reads))
def nested := program "" (lines ([four, "let s = &v[0_u64..4_u64];", "let x = &s^[0_u64];"] ++
  twice "i" (twice "j" ["set x^ = 9_u64;", "set x = &s^[j];"] ++ ["set x = &s^[2_u64];"]) ++ reads))

/-- An enum whose payloads hold arrays, and a record with one beside another array. -/
def crateDecl := pairDecl ++ "enum Side {\n  Bare();\n  Held(cells: Array<Pair, 3>);\n  Spare(rest: Array<Pair, 3>);\n}\n\n" ++
  "struct Crate {\n  first: Array<Pair, 3>;\n  side: Side;\n}\n\n" ++
  "fn fill(count: u64) -> made: Side pure {\n  if count == 0_u64 {\n    return Bare();\n  }\n" ++
  "  let c = Pair(left: count, right: 3_u64);\n  let v = array_filled::<Pair, 3>(value: c);\n  return Held(cells: v);\n}\n\n"
def crate (n : String) := ["let c = Pair(left: 1_u64, right: 2_u64);", "let v = array_filled::<Pair, 3>(value: c);",
  s!"let w = fill(count: {n});", "let b = Crate(first: v, side: w);"]
def inPayload (place : String) (some_ : List String) : List String :=
  [s!"match {place} \{", "  Bare() => {", "  }", "  Held(cells: p) => {"] ++ lines (lines some_) ++
    ["  }", "  Spare(rest: o) => {", "  }", "}"]
def crateReads := ["let e = b.first[0_u64].left;", "let g = e;"]

/-- The header's location is a prefix, whose other places are below a payload. -/
def underPrefix := program crateDecl (lines (crate "5_u64" ++ ["let q = &b;", "let s = &b.first[0_u64..3_u64];", "let x = &s^[0_u64];"] ++
  twice "i" (["set x^.left = 9_u64;"] ++ inPayload "q^.side" ["let t = &p^[0_u64..2_u64];", "set x = &t^[i];"]) ++ crateReads))
/-- A field below a reference with such a location, saved by a second loop. -/
def belowPrefix := program crateDecl (lines (crate "5_u64" ++ ["let q = &b;", "let s = &b.first[0_u64..3_u64];", "let x = &s^[0_u64];"] ++
  twice "i" (["set x^.left = 9_u64;"] ++ inPayload "q^.side" ["let t = &p^[0_u64..2_u64];", "set x = &t^[i];"]) ++ ["let y = &x^.right;"] ++
  twice "j" ["set y^ = 9_u64;", "set y = &x^.right;"] ++ crateReads))

/-- The loop is in the arm, so the header's location goes through the payload. -/
def payload := program crateDecl (lines (crate "5_u64" ++ ["let q = &b;"] ++ inPayload "q^.side"
  (["let t = &p^[0_u64..2_u64];", "let x = &t^[0_u64];"] ++ twice "i" ["set x^.left = 9_u64;", "set x = &t^[i];"]) ++ crateReads))

/-! Below parameters. -/

def ofArray := working "" "part: &Array<u64, 4>" "writes(part)" (["let s = &part^[0_u64..4_u64];", "let x = &s^[0_u64];"] ++
  twice "i" ["set x^ = 9_u64;", "set x = &s^[i];"]) ([four, "work(part: &v);"] ++ reads)
def rangeRow := "writes(part) contract {\n  requires 3_u64 <= part^.len;\n}"
def ofRange := working "" "part: &[u64]" rangeRow (["let s = &part^[0_u64..3_u64];", "let x = &s^[0_u64];"] ++
  twice "i" ["set x^ = 9_u64;", "set x = &s^[i];"]) ([four, "work(part: &v[1_u64..4_u64]);"] ++ reads)
def runOfRange := working "" "part: &[u64]" rangeRow (["let s = &part^[0_u64..3_u64];"] ++
  twice "i" (writeFirst "s" ++ ["set s = &part^[1_u64..2_u64];"])) ([four, "work(part: &v[1_u64..4_u64]);"] ++ reads)
/-- The loop writes a field of an element through the reference it saved. -/
def fieldWritten := working pairDecl "part: &Array<Pair, 4>" "writes(part)" (["let s = &part^[0_u64..4_u64];", "let x = &s^[0_u64];"] ++
  twice "i" ["set x^.left = 9_u64;", "set x = &s^[i];"]) (pairs ++ ["work(part: &v);"] ++ pairReads)
/-- The loop gives an enum below the parameter another variant, and saves a
reference into the new payload. -/
def variantChanged := working crateDecl "part: &Crate" "writes(part)" (["let s = &part^.first[0_u64..3_u64];", "let x = &s^[0_u64];"] ++
  twice "i" (["set part^.side = fill(count: 4_u64);"] ++
    inPayload "part^.side" ["let t = &p^[0_u64..2_u64];", "set x = &t^[i];"]))
  (crate "0_u64" ++ ["work(part: &b);"] ++ crateReads)

/-- Two parameters at one array. The new elements are in the store and the
old ones in the version of `r^`. Their slot numbers still agree. Only `x`
occurs in the row. The run's upper bound follows from the array type. -/
def sharedArray (via : Bool) :=
  let base := if via then "a" else "r"
  let take := s!"&{base}^[2_u64..4_u64]"
  working "" "x: &Array<u64, 4>, r: &Array<u64, 4>" "writes(x)"
    (["let fresh = array_filled::<u64, 4>(value: 8_u64);", "set x^ = fresh;"] ++
     (if via then ["let a = &r^;"] else []) ++ [s!"let s = {take};"] ++
     twice "i" [s!"set s = {take};"])
    ([four, "work(x: &v, r: &v);"] ++ reads)

/-- Each program with the number of places judged on entering a loop and in a
further iteration. -/
def programs : List (String × String × Nat × Nat) :=
  [("element", element, 1, 2), ("ofRunOfRun", ofRunOfRun, 1, 2), ("runOfRun", runOfRun, 3, 4), ("fieldOf", fieldOf, 1, 2),
   ("fieldOfElement", fieldOfElement, 1, 2), ("sourceRebound", sourceRebound, 5, 6), ("reboundBefore", reboundBefore, 1, 2),
   ("sourceEnded", sourceEnded, 1, 2), ("exchanged", exchanged, 4, 8), ("exchangedElements", exchangedElements, 2, 4),
   ("offsetReturned", offsetReturned, 1, 2), ("nested", nested, 3, 6), ("underPrefix", underPrefix, 1, 2),
   ("belowPrefix", belowPrefix, 2, 4), ("payload", payload, 1, 2), ("ofArray", ofArray, 1, 2), ("ofRange", ofRange, 1, 2),
   ("runOfRange", runOfRange, 3, 2), ("fieldWritten", fieldWritten, 1, 2), ("variantChanged", variantChanged, 1, 2),
   ("sharedArray", sharedArray false, 2, 4), ("sharedArrayVia", sharedArray true, 2, 4)]

/-- What is found of a program that is not as expected: each place is named and
each arrival covered, and as many places are judged. -/
def report (x : String × String × Nat × Nat) : List String :=
  let (what, text, entering, further) := x
  DeclaredPlaces.problems what text ++ unfinished what text ++ match placesAlong text with
  | .error e => [s!"{what}: {e}"]
  | .ok ps =>
    let counts := ((ps.filter (!·.further)).length, (ps.filter (·.further)).length)
    (if counts == (entering, further) then [] else
      [s!"{what}: {counts.1} places on entering and {counts.2} further, at {repr (ps.map (·.loc)).eraseDups}"]) ++
      (ps.filter fun p => !p.placed || !p.covered).map fun p => s!"{what}: {repr p}"

/-! ## Controls

A header whose locations, or whose changed places, are not what formation asks
is judged false. -/

/-- The header with each location changed. -/
def locations (f : HeaderLoc → HeaderLoc) (h : HeaderInfo) : HeaderInfo :=
  { h with summaries := h.summaries.map fun x => (x.1, x.2.map f) }

/-- Another field, and another variant, in the place of one named. -/
def renamed : ShapeStep → ShapeStep
  | .place (.field "left") => .place (.field "right")
  | .place (.payload "Held" _) => .place (.payload "Spare" "rest")
  | step => step

def controls : List (String × String × Bool × (HeaderInfo → HeaderInfo)) :=
  [("another field", fieldOf, false, locations fun l => { l with steps := l.steps.map renamed }),
   ("another variant", payload, false, locations fun l => { l with steps := l.steps.map renamed }),
   ("a step less", element, false, locations fun l => { l with steps := l.steps.dropLast }),
   ("a deeper place", ofRunOfRun, false, locations fun l => { l with steps := l.steps ++ [.place (.index "*"), .place (.index "*")] }),
   ("no prefix", ofRunOfRun, false, locations fun l => { l with cover := false }),
   ("the enum not listed", variantChanged, true, fun h => { h with writes := h.writes.filter fun w => w.2.path != [.field "side"] })]

/-- Only the missing write spares the entering place. Both further arrivals
must lose their place in every control, with the input still covered. -/
def missed (x : String × String × Bool × (HeaderInfo → HeaderInfo)) : List String :=
  let (label, source, enters, alter) := x
  match placesAlong source alter with
  | .error e => [s!"{label}: {e}"]
  | .ok ps =>
    let verdicts := ps.map fun p => (p.further, p.placed)
    if ps.all (·.covered) && verdicts == [(false, enters), (true, false), (true, false)] then []
    else [s!"{label}: {repr ps}"]

/-- Fails the build with what is not as expected. -/
def expect (found : List String) : IO Unit :=
  if found.isEmpty then pure () else throw (IO.userError ("\n".intercalate found))

/-- A successful execution alone does not establish that each subscript
and range has a proof of its bounds at the point of formation. -/
def refused (x : String × String × Nat × Nat) : List String :=
  match treeOf x.2.1 with
  | none => [s!"{x.1}: no tree"]
  | some tree =>
    let failures := StateJudgmentsProbe.refusalsOf (declaredParams tree none) (readSource tree) (symOf tree) srcDerives
    if failures == {} then [] else [s!"{x.1}: {repr failures}"]

end SavedPlaces
