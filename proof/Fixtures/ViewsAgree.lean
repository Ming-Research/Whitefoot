import Fixtures.Calls
import Fixtures.OwnershipCases
import Whitefoot.ViewsAgree

/-!
# Small programs in both views

Each program is written twice, as chapter 7's bodies and as chapter 9's
functions, by hand. `viewsAgree` holds of each, chapter 9 accepts each, and
the premises `Whitefoot/ViewsProof/` derives are computed true. A resolver
reads a chapter 9 path by the types chapter 7's body declares, so that a path
naming a place no type has resolves to nothing.
-/

namespace ViewsFixture

open Kernel OwnFixture
open Probe.Calls (Clause ent)

/-- What chapter 9 reads of the fixtures' types: the steps `cells` gives them,
a field written by its number. -/
instance fixtureTypes : TypeSys T where
  rangeReferent := cells.run
  intRange _ := none
  variants _ := none
  resultParts _ := none
  step t s :=
    -- A group is a run even when its element is itself a window.
    if t.startsWith "Range<" && t.endsWith ">" then
      match s with
      | .measure "len" => some "u64"
      | .index _ => some (String.ofList (t.toList.drop 6).dropLast)
      | .range .. => some t
      | _ => none
    else
    match s with
    | .field n => n.toNat?.bind fun i => (cells.fields t)[i]?
    | .payload v n => v.toNat?.bind fun k => n.toNat?.bind fun i => (cells.variants t)[k]?.bind (·[i]?)
    | .measure _ => some "u64"
    | .part .free | .part .filled =>
      if cells.window t then (cells.elem t).map fun e => "Range<" ++ e ++ ">" else none
    | .part .last | .part .next => if cells.window t then cells.elem t else none
    | .index _ => cells.elem t
    | .range _ _ | .page _ => some t
    | .below _ _ => none
  invariantReads _ _ _ := []

/-- The names positions take, value parameters, loop binders and the literals
at calls, each with the symbol it stands for. -/
def positionNames : List (String × Nat) :=
  [("i", 100), ("j", 101), ("k", 102), ("zero", 103), ("one", 104), ("n", 200)]

def positionSym (n : String) : Option Sym := (positionNames.lookup n).map .at

/-- A resolved step of a place of type `t`. -/
def stepIn (t : T) : RStep → Option (StepR T)
  | .field n => n.toNat?.map .field
  | .payload v n => v.toNat?.bind fun k => n.toNat?.map (.payload k)
  | .measure "len" => some (.measure Layout.len)
  | .measure "cap" => some (.measure Layout.cap)
  | .measure _ => none
  | .part w => some (.part t w)
  | .index i => (positionSym i).map (.index t)
  | .range lo hi => (positionSym lo).bind fun a => (positionSym hi).map (.range t a)
  | .page k => (positionSym k).map (.page t)
  | .below _ _ => none

/-- `stepIn`, an index into a run of segments selecting a segment [REF-4] and
the position `keys` of a map the entries the key set `keys` selects, at the
symbol 9 [PRE-1]. -/
def stepOf (tc : TypeCells T) (t : T) (s : RStep) : Option (StepR T) :=
  match s, tc.segmented t with
  | .index "keys", _ => if tc.keyed t then some (.keys 9) else none
  | .index i, true => (positionSym i).map (.segment t)
  | s, _ => stepIn t s

/-- The resolved steps of a place of type `t`, each of a type that has it. -/
def stepsIn (tc : TypeCells T) : T → List RStep → Option (List (StepR T))
  | _, [] => some []
  | t, s :: rest =>
    (stepOf tc t s).bind fun x => (stepTy tc t x).bind fun u => (stepsIn tc u rest).map (x :: ·)

/-- The type of a path's root, an open state's the one its statement's binding
declares [SHARE-2]. -/
def rootIn (tc : TypeCells T) (b : Body T) : SRoot → Option T
  | .state x => (b.decl? x).map (·.1)
  | root => b.placeTy tc ⟨root, []⟩

/-- The location a path of a body names. `crossed` lists the loop-header
summaries that stand for a reference to a measure (`Loc.cover`). -/
def resolveIn (tc : TypeCells T) (b : Body T) (crossed : List (Nat × String)) (p : CodePath) : Option (Loc T) :=
  (rootIn tc b p.root).bind fun t =>
    match p.steps.span (!·.isBelow) with
    | (anchor, .below h x :: suffix) =>
      (stepsIn tc t anchor).bind fun a => (b.decl? x).bind fun d => (stepsIn tc d.1 suffix).map fun s =>
        .cover ⟨p.root, a⟩ (h, x) s (crossed.contains (h, x))
    | (steps, _) => (stepsIn tc t steps).map fun s => .path ⟨p.root, s⟩

/-- A program in both views. Function `k` of chapter 7's is named `f` and its
number. `answers` gives what the state at a node of chapter 9's answers, and
`crossed` the summaries of each function that crossed a measure. -/
structure Both where
  low : Lowered
  prog : Prog T Clause
  nodes : List (List Nat)
  tc : TypeCells T := cells
  answers : Nat → Nat → Query T → Bool := fun k _ q => low.facts.contains (k, q)
  crossed : List (List (Nat × String)) := []

def fnName (k : Nat) : String := s!"f{k}"

def Both.map (x : Both) : ViewMap where
  name := fnName
  node k j := ((x.nodes[k]?).getD []).getD j 0

/-- The state of chapter 9's node: its answers, over the paths of the
function's body. -/
def Both.states (x : Both) (name : String) (i : Nat) : OverlapAt T :=
  match (List.range x.low.prog.length).find? (fnName · == name) with
  | some k =>
    { tc := x.tc,
      pr := fun q => match q with
        | .apart _ _ => false
        | q => x.answers k i q
      resolve := resolveIn x.tc ((x.low.prog[k]?).getD {}) ((x.crossed[k]?).getD []),
      opened :=
        let b := (x.low.prog[k]?).getD {}
        b.atomicBinders.filterMap fun y => (b.decl? y).map fun (t, _) => (y, t) }
  | none => { tc := x.tc, pr := fun _ => false, resolve := fun _ => none, opened := [] }

/-- The answers at a node of chapter 7's, chapter 9's own (`ViewsAgree`). -/
def Both.pr (x : Both) (k j : Nat) (q : Query T) : Bool :=
  match x.prog.fn? (fnName k) with
  | some f => ((x.states (fnName k) (x.map.node k j)).withRow f.boundary).pr q
  | none => false

/-- The clauses of `viewsAgree` by name, for the one that refuses a program. -/
def Both.clauses (x : Both) : List (String × Bool) :=
  [("functions", functionsAgree x.low.prog x.prog x.map), ("signatures", signaturesAgree x.low.prog x.prog x.map),
    ("bodies", bodiesAgree x.low.prog x.prog x.states x.map), ("rows", rowsAgree x.low.prog x.prog x.states x.map),
    ("nodes", nodesAgree x.low.prog x.prog x.map),
    ("accesses", accessesAgree x.tc x.pr x.low.prog x.prog x.states x.map),
    ("arguments", argumentsAgree x.tc x.pr x.low.prog x.prog x.states x.map),
    ("writes", writesFromRows x.low.prog),
    ("formations", formationsAgree x.tc x.pr x.low.prog x.prog x.states x.map)]

/-- The clauses that refuse a program. -/
def Both.refusedBy (x : Both) : List String := (x.clauses.filter (!·.2)).map (·.1)

def Both.agrees (x : Both) : Bool := viewsAgree x.tc x.pr x.low.prog x.prog x.states x.map

/-- Whether both chapters accept the program. -/
def Both.acceptedByBoth (x : Both) : Bool :=
  accepted x.tc x.pr x.low.prog && x.prog.all fun f => (fnCheck x.prog (x.states f.name) f).isNone

/-- The premises of `RealizesProgram` a call's and a row's judgments give. -/
def Both.derived (x : Both) : List (String × Bool) :=
  [("programArgsApart", programArgsApart x.tc x.pr x.low.prog), ("refArgsApart", refArgsApart x.tc x.pr x.low.prog),
    ("tailArgsFromParams", tailArgsFromParams x.tc x.pr x.low.prog), ("rowsCover", rowsCover x.tc x.pr x.low.prog),
    ("callsTyped", callsTyped x.tc x.low.prog),
    ("writtenStructural", writtenStructural x.tc x.pr x.low.prog),
    ("constantsUnwritten", constantsUnwritten x.tc x.pr x.low.prog), ("constArgsUnwritten", constArgsUnwritten x.prog)]

/-- What a positive case shows, empty where all of it holds. -/
def Both.failures (x : Both) : List String :=
  x.refusedBy ++ (if x.agrees then [] else ["viewsAgree"]) ++ (if x.acceptedByBoth then [] else ["accepted"]) ++
    (if coarseCallsOk x.prog x.states then [] else ["coarseCallsOk"]) ++ (x.derived.filter (!·.2)).map (·.1)

/-! ## Writing chapter 9's view -/

def refP (n : String) (t : T) : BoundaryParam T := { name := n, mode := .ref, type := t }
def valP (n : String) (t : T) : BoundaryParam T := { name := n, mode := .owned, type := t }

def bnd (params : List (BoundaryParam T)) (row : EffRow) (results : List T := []) (needs : List Clause := []) :
    Boundary T Clause :=
  { params, results, row, waits := false, requires := needs, ensures := [], supplied := false }

/-- A node of a body: its view, its successors and what it contributes. -/
abbrev View := NodeView T × List Nat × List PathAccess

/-- A body of nodes in order. A node with no successor returns. -/
def body (nodes : List View) : BodyView T :=
  { nodes := nodes.map (·.1), statements := List.range nodes.length, entry := 0, normalExit := nodes.length + 1,
    returnSink := nodes.length, vertices := nodes.length + 2,
    succ := fun i => match nodes[i]? with
      | some (_, [], _) => [nodes.length]
      | some (_, next, _) => next
      | none => [],
    contributes := fun i => ((nodes[i]?).map (·.2.2)).getD [] }

def fn (k : Nat) (boundary : Boundary T Clause) (nodes : List View) : Fn T Clause :=
  { name := fnName k, boundary, body := some (body nodes) }

/-- A path at a binding, and one at a reference parameter's target. -/
def own (x : String) (steps : List RStep := []) : CodePath := ⟨.binding x, steps⟩
def par (x : String) (steps : List RStep := []) : CodePath := ⟨.refParam x, steps⟩

def rd (p : CodePath) : PathAccess := ⟨false, p⟩
def wr (p : CodePath) : PathAccess := ⟨true, p⟩

/-- A literal argument, a copied and a moved one. -/
def litArg (v : String := "zero") : CallArg := .byValue false none [] v
def copyArg (p : CodePath) (v : String := "zero") : CallArg := .byValue false (some p) [] v
def moveArg (p : CodePath) : CallArg := .byValue true (some p) [] "zero"

def callTo (k : Nat) (args : List CallArg) (dests : Nat := 0) (selectors : List (Nat × CodePath) := []) : NodeView T :=
  .call { callee := fnName k, args, selectors } dests

/-- A marked transfer of a function to itself, with nothing left to release. -/
def tailTo (k : Nat) (args : List CallArg) : NodeView T :=
  .tail { callee := fnName k, args } ⟨true, true, [], [], []⟩

def step (next : Nat) (contributes : List PathAccess := []) : View := (.other, [next], contributes)
def done : View := (.ret [], [], [])
def gives (t : T) (contributes : List PathAccess := []) : View := (.ret [(.owned, t)], [], contributes)

/-! ## Programs the views agree on -/

/-- `f(v: &Array<u64>, w: &Array<u64>, i: u64, j: u64) reads(w[j]), writes(v[i])`,
whose body is `v[i] = w[j]`. -/
def elementBody : Body T :=
  { params := [("v", "Array<u64>", .ref), ("w", "Array<u64>", .ref), ("i", "u64", .own), ("j", "u64", .own)],
    row := [rowReads "w", rowWrites "v"], syms := [(.at 100, "i"), (.at 101, "j")],
    nodes := [
      nd [.assign (via "v" [.index "Array<u64>" (.at 100)]) (.leaf (bare (via "w" [.index "Array<u64>" (.at 101)])))]
        [1],
      nd [.scopeExit [["i", "j"]]] [2],
      nd [retUnit] []] }

def elementFn (k : Nat) : Fn T Clause :=
  fn k (bnd [refP "v" "Array<u64>", refP "w" "Array<u64>", valP "i" "u64", valP "j" "u64"]
      [ent .reads "w" [.index "j"], ent .writes "v" [.index "i"]])
    [step 1 [rd (par "w" [.index "j"]), wr (par "v" [.index "i"])], step 2, done]

/-- `f(&a, &b, 0, 1)` with two arrays. -/
def twoArrays : Both where
  low := { prog := [{
      locals := [("a", "Array<u64>", .own), ("b", "Array<u64>", .own)],
      nodes := [
        nd [.init "a" (.leaf (lit (full [u 1, u 2])))] [1],
        nd [.init "b" (.leaf (lit (full [u 3, u 4])))] [2],
        nd [.call 1 [.ref (B "a"), .ref (B "b"), .own (lit (u 0)), .own (lit (u 1))] [B "a"] [] false] [3],
        nd [.scopeExit [["a", "b"]]] [4],
        nd [retStatus 0] []] }, elementBody],
           facts := [(1, .ltLen (.at 100) (via "v")), (1, .ltLen (.at 101) (via "w"))] }
  prog := [
    fn 0 (bnd [] []) [step 1, step 2,
      (callTo 1 [.ref [own "a"], .ref [own "b"], litArg "zero", litArg "one"], [3], []), step 4, done],
    elementFn 1]
  nodes := [[0, 1, 2, 3, 4], [0, 1, 2]]

/-- `bump(&o)`, whose body is `set r^.0 = keep(move r^.0)`. -/
def updateParam : Both where
  low := updateThroughParam.low
  prog := [
    fn 0 (bnd [] []) [step 1, (callTo 1 [.ref [own "o"]], [2], []), step 3, done],
    fn 1 (bnd [refP "r" "Outer"] [ent .writes "r" [.field "0"]])
      [(callTo 2 [moveArg (par "r" [.field "0"])] 1, [1], [wr (par "r" [.field "0"])]), done],
    fn 2 (bnd [valP "old" "Inner"] [] ["Inner"]) [gives "Inner"]]
  nodes := [[0, 1, 2, 3], [0, 1], [0]]

/-- `set n = add(n, n)`. -/
def updateCopied : Both where
  low := updateCopy.low
  prog := [
    fn 0 (bnd [] []) [step 1, (callTo 1 [copyArg (own "n"), copyArg (own "n")] 1, [2], [wr (own "n")]), step 3,
      step 4, done],
    fn 1 (bnd [valP "a" "u64", valP "b" "u64"] [] ["u64"]) [gives "u64"]]
  nodes := [[0, 1, 2, 3, 4], [0]]

/-- A body that writes one reference parameter and transfers to itself with
the two exchanged; its call writes both whole. -/
def exchanged : Both where
  low := exchangeTransfer.low
  prog := [
    fn 0 (bnd [] []) [step 1, step 2,
      (callTo 1 [litArg, .ref [own "x"], .ref [own "y"]], [3], []), step 4, done],
    fn 1 (bnd [valP "more" "bool", refP "src" "Pair", refP "dst" "Pair"] [ent .writes "src" [], ent .writes "dst" []])
      [(.other, [1, 4], []), step 2 [rd (par "src" [.field "0"])], step 3 [wr (par "dst" [.field "0"])],
        (tailTo 1 [litArg, .ref [par "dst"], .ref [par "src"]], [], []), step 5, done]]
  nodes := [[0, 1, 2, 3, 4], [0, 1, 2, 3, 4, 5]]

def positives : List (String × Both) :=
  [("twoArrays", twoArrays), ("updateParam", updateParam), ("updateCopied", updateCopied), ("exchanged", exchanged)]

#eval expectNone "views that should agree" (positives.flatMap fun (n, x) => x.failures.map fun f => s!"{n}: {f}")

end ViewsFixture
