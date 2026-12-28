import Fixtures.CallForms
import Fixtures.ChapterSetting
import Fixtures.DeclaredPlaces
import Fixtures.MapMeasures
import Whitefoot.Safety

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

private def path : System.FilePath :=
  "../tests/conformance/cases/share2-pos-entries-length-reference-across-loop-rounds-one-object.wf"

/-! ## The types the source writes -/

private def mapT : Ty := Ty.prelude "ConcurrentHashMap" [Ty.u8]
private def keysT : Ty := Ty.prelude "KeySet"
private def viewT : Ty := Ty.prelude "Entries" [Ty.u8]
private def entryT : Ty := Ty.option Ty.u8
private def sharedT : Ty := Ty.prelude "Shared" [mapT]
private def exitT : Ty := .named (.host "std::process::ExitStatus") [] [] []
private def one (t : Ty) : MT := .ref (.one t)

/-- The types of the names and expressions of `walk`, and of the small programs
with its parameters, by their text. -/
private def walkTypes : List (String × MT) :=
  [("m", one mapT), ("&m^", one mapT), ("m^", .owned mapT), ("spare", .owned keysT), ("movespare", .owned keysT)] ++
  ["first", "second", "chosen"].flatMap (fun x => [(x, one keysT), ("&" ++ x ++ "^", one keysT), (x ++ "^", .owned keysT)]) ++
  ["before", "fresh", "&m^[first^]", "&m^[second^]", "&m^[chosen^]"].map (·, one viewT) ++
  ["length", "&before^.len", "&fresh^.len"].map (·, one Ty.u64) ++
  ["length^", "seen", "i", "#lower", "#upper", "0_u64", "1_u64", "2_u64", "5_u64"].map (·, .owned Ty.u64) ++
  ["entry", "&before^[0_u64]", "&fresh^[0_u64]"].map (·, one entryT) ++
  ["entry^", "held", "None<u8>()"].map (·, .owned entryT)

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

/-- A function's types: `walk`'s, whatever name it runs under, or `main`'s. -/
private def typesOf (f : SourceFn) : List (String × MT) := if f.params.contains "m" then walkTypes else mainTypes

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
  { prm with key := keyOf, measure := fun _ s => if textOf s == ".len" then some .entries else none }

private def rows : RowParams := selecting { Fixture.params with callee := CallForms.callee }

/-- The effect rows write each parameter's referent whole. -/
private def σ : StateSetting :=
  ({ ChapterSettingCases.input with rowPaths := fun _ _ => [{ path := [] }] } : ChapterInput).chapterSetting

private def plain (params : List String) : Contract := { params, result := "result", requires := [], ensures := [] }

private def declared : String → Option (DeclaredFn σ)
  | "map_new" => some ⟨["capacity"], plain ["capacity"], .owned mapT, {}⟩
  | "shared_new" => some ⟨["value"], plain ["value"], .owned sharedT, {}⟩
  | "key_set_new" => some ⟨["capacity"], plain ["capacity"], .owned keysT, {}⟩
  | "key_set_insert" => some ⟨["keys", "key"], plain ["keys", "key"], .owned Ty.u64, {}⟩
  | "std::process::exit_status" => some ⟨["code"], plain ["code"], .owned exitT, {}⟩
  | "walk" => some ⟨["m", "first", "second"], plain ["m", "first", "second"], .owned Ty.u64, {}⟩
  | "main" => some ⟨[], plain [], .owned exitT, {}⟩
  | _ => none

private def isRef : MT → Bool
  | .ref _ => true
  | _ => false

private def reading : SourceStateParams σ where
  entry f := (f.params.mapM fun x => (bindingTy f x).map fun t => (x, t, isRef t)).map fun params =>
    { fn := f.name, params, contract := plain f.params, ctx := {} }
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

/-- The caller holds one empty map and a set of two keys and one of one. `spare`
is a set the caller gives away. -/
private def start (f : SourceFn) : EntryStart :=
  { caller := [("table", .emptyMap 0), ("two", MapMeasures.twoKeys.owned), ("single", MapMeasures.oneKey.owned)],
    args := ([("m", Held.ref table), ("first", .ref (lent "two")), ("second", .ref (lent "single")),
      ("spare", .owned MapMeasures.oneKey.owned)]).filter fun x => f.params.contains x.1 }

private def runOf (src : Source) : List (Machine SourcePt) :=
  match src.fn? "main" with
  | some f => FirstCaseProbe.picked ({ source := src, params := rows } : SourceCode) {} 900
      (startWith ({ source := src, params := rows } : SourceCode) (start f))
  | none => []

private def root (x : String) (pos : SPos) : Root := .binding ([], 1) (binderName x pos)

/-- The point the root context is about to run. -/
private def at_ (m : Machine SourcePt) : Option SourcePt := ((m.strand? []).bind (·.frames.head?)).map (·.point)

private def ending (ms : List (Machine SourcePt)) : Option Held := ms.getLast?.bind (·.ended)

/-- The length of a selection of `n` entries of the map by the set at `keys`. -/
private def lengthOf (n : Nat) (keys : String) : Held := .ref (table.below [Layout.lengths, n]) [lent keys]

/-- A value as a message shows it: a number, or a reference's places and key sets. -/
private def shown : Option Held → String
  | none => "nothing"
  | some (.owned (.int _ _ n)) => toString n
  | some h => s!"{reprStr (h.targets.getD [])} by {reprStr h.selectors}"

/-! ## The case's `walk` -/

/-- `seen` and `length` where a round has read the old length and is to borrow
the new one, in the order of the rounds, and then at the return. -/
private def readings (ms : List (Machine SourcePt)) : List (String × String) :=
  [[4, 0, 2], [5]].flatMap fun pos => (ms.filter fun m => (at_ m).any fun p => p.pos == pos && p.phase == 0).map fun m =>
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

/-! ## The case's `main` -/

private def picks : List CallForms.Pick :=
  [("map_new", [Ty.u8], []), ("shared_new", [mapT], []), ("key_set_new", [], []), ("key_set_insert", [], []),
   ("key_set_insert", [], []), ("key_set_new", [], []), ("key_set_insert", [], [])]

/-- How the run of the whole program ends, or where and why it first stops. -/
private def mainRun (text : String) : List String :=
  match CallForms.link text picks [("main", binderName "store" [1])] (typed := selecting) with
  | none => ["the program does not link"]
  | some l =>
    match Kernel.run l.code (CallForms.answering [(([], 0), statusV 7)]) 4000 with
    | .ended h _ => [s!"ended with {reprStr (statusOf h)}"]
    | .outOfFuel _ => ["out of fuel"]
    | .stopped stops m => stops.map fun (s, why) =>
        let place := match ((m.strand? s).bind (·.frames.head?)).map (·.point) with
          | some (.source p) => s!"{p.fn} at {p.pos}"
          | _ => "inside a supplied function"
        match why with
        | .stuck text => s!"{place}: {text}"
        | other => s!"{place}: {reprStr other}"

/-- Whether the state has acts for the place of each write under a byte key, and
for the same place were its bracket an integer's. -/
private def keyedActs (src : Source) : List (Bool × Bool) := Id.run do
  let some f := src.fn? "main" | return []
  let rd : ActReads σ := { names := [("t", "t"), ("names", "names")], litTy := reading.litTy
                           exprTy := reading.exprTy f [], key := keyOf src }
  return (typedExprs f).filterMap fun (_, e) =>
    match e.kids with
    | [.node "atom" [p]] =>
      if (textOf p).startsWith "t^[" then
        some ((placeActs rd "x" 60 p).isSome, (atomActs rd "x" 60 (.node "atom" [p])).isSome)
      else none
    | _ => none

#eval show IO Unit from do
  let bytes := (← IO.FS.readBinFile path).toList.map (·.toNat)
  let .derived tree _ := judgeRecord .source bytes | throw (IO.userError "the case does not parse")
  let src := readSource tree
  let some walk := alone src "walk" | throw (IO.userError "no walk")
  let ms := runOf walk
  let F := spec walk
  let code : SourceCode := { source := walk, params := rows }
  OwnFixture.expectEq "the types of the case" (src.fns.map fun f => (f.name, untyped src f)) [("walk", []), ("main", [])]
  OwnFixture.expectEq "the two rounds and the end" (readings ms) expected
  OwnFixture.expectEq "the result" (shown (ending ms)) "2"
  OwnFixture.expectEq "the code of walk" (codeProblems rows walk F.sym F.derives) []
  OwnFixture.expectEq "the states along the run" (coverProblems code F ms) []
  OwnFixture.expectEq "another last length" ([lengthOf 2 "single", lengthOf 1 "two", lengthOf 2 "two"].map fun h =>
    (coverProblems code F (mistaken h ms)).isEmpty) [false, false, false]
  OwnFixture.expectEq "acts of a byte key" (keyedActs src) [(false, false), (false, false)]
  OwnFixture.expectEq "the run of main" (mainRun (← IO.FS.readFile path)) ["main at [3]: the name names is not in scope"]

/-! ## What ends a selection -/

private def program (body : List String) : String :=
  "fn main(m: &ConcurrentHashMap<u8>, first: &KeySet, second: &KeySet, spare: KeySet) -> result: u64 " ++
    "writes(m), writes(first), writes(second) {\n" ++ "\n".intercalate body ++ "\n}\n"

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
#eval OwnFixture.expectEq "writing a selected entry"
  (ends ["  let entry = &before^[0_u64];", "  set entry^ = None<u8>();"]) (some ((true, true), [], []))
#eval OwnFixture.expectEq "writing the selecting set" (ends ["  set first^ = move spare;"]) (some ((false, false), [], []))

/-! ## One entry, and a length, that a loop's header saves -/

private def loop (body : List String) : List String :=
  ["  let before = &m^[first^];", "  let length = &before^.len;", "  let entry = &before^[0_u64];",
   "  for @each (i in 0_u64..2_u64) {", "    let fresh = &m^[second^];"] ++ body ++ ["  }", "  return 0_u64;"]

/-- What fails of a loop's run and of its code. -/
private def loopProblems (body : List String) : Option (List String × List String) := do
  let src := readSource (← treeOf (program (loop body)))
  let ms := runOf src
  let F := spec src
  return ((if (ending ms).isSome then [] else ["the run does not end"]) ++
    coverProblems { source := src, params := rows } F ms, codeProblems rows src F.sym F.derives)

private def refused (body : List String) : Option Bool := do
  let src := readSource (← treeOf (program (loop body)))
  let F := spec src
  return !(codeProblems rows src F.sym F.derives).isEmpty

#eval OwnFixture.expectEq "an entry read and rebound" (loopProblems ["    let held = entry^;", "    set entry = &fresh^[0_u64];"])
  (some ([], []))
#eval OwnFixture.expectEq "an entry written through and rebound"
  (loopProblems ["    set entry^ = None<u8>();", "    set entry = &fresh^[0_u64];"]) (some ([], []))
#eval OwnFixture.expectEq "a length written through"
  (refused ["    set length^ = 5_u64;", "    set length = &fresh^.len;"]) (some true)
-- An entry is no `u64`, so the header's reference cannot become one to a length.
#eval OwnFixture.expectEq "an entry's reference bound to a length" (refused ["    set entry = &fresh^.len;"]) (some true)

end SelectionLoop
