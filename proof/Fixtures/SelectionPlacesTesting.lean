import Fixtures.CallForms
import Fixtures.ChapterSetting
import Fixtures.DeclaredPlaces
import Fixtures.MapMeasures
import Whitefoot.Safety

/-!
# Where the map and the key set of a selection lie, and which selection a name holds [OP-4, PRE-1, REF-1, REF-2]

`SelectionLoop.lean` selects from a map behind a parameter by a set behind a
parameter. Here the map and the set are also bindings of the function itself,
fields of one state, an element of a run of sets or of maps, the payload of an entry
that another key set selected, and what a joined or saved reference leads to. Selections are also joined by a branch, saved by nested headers
and borrowed in an argument, and a key's bytes come from a variable.

Each program runs from its source, and its symbolic code is compared with every
arrival. The answers are worked out by hand from the draft: a selection has the
entries of the keys its set holds where it is formed, in their order [PRE-1]; a
reference keeps the place it was formed with [REF-1] and ends when its map or its
selecting set is written, moved or released, and at no write beside them [REF-2].
The conformance cases named at each part give the same verdicts.
-/

namespace SelectionPlacesTesting

open Kernel Fixture DeclaredPlaces

/-! ## Types -/

private def mapT : Ty := Ty.prelude "ConcurrentHashMap" [Ty.u8]
private def keysT : Ty := Ty.prelude "KeySet"
private def viewT : Ty := Ty.prelude "Entries" [Ty.u8]
private def entryT : Ty := Ty.option Ty.u8
private def stateT : Ty := ChapterSettingCases.ownTy "State"
private def one (t : Ty) : MT := .ref (.one t)

/-- The variables that refer to one value of a type, and the places of the maps and
of the sets, as the programs write them. -/
private def refs : List (String × Ty) :=
  [("m", mapT), ("from", mapT), ("s", stateT)] ++ ["first", "second", "chosen"].map (·, keysT) ++
    ["es", "more", "before", "fresh", "picked", "again"].map (·, viewT) ++ ["length", "word"].map (·, Ty.u64) ++
    ["slot", "under"].map (·, entryT) ++ [("ks", keysT), ("table", mapT)]
private def maps : List String := ["m^", "from^", "maps", "s^.users", "s^.other", "table^", "tables^[i]", "tables^[j]", "mapped^", "run^[i]", "run^[0_u64]",
  "shelved[i]", "states^[i].users", "states^[j].other"]
private def sets : List String := ["first^", "second^", "chosen^", "spare", "s^.keys", "s^.rest", "sets^[i]", "sets^[j]", "ks^"]

private def types : List (String × MT) :=
  refs.flatMap (fun (x, t) => [(x, one t), ("&" ++ x ++ "^", one t), (x ++ "^", .owned t)]) ++
  maps.flatMap (fun x => [(x, .owned mapT), ("&" ++ x, one mapT)]) ++
  sets.flatMap (fun x => [(x, .owned keysT), ("&" ++ x, one keysT)]) ++
  maps.flatMap (fun m => sets.flatMap fun k =>
    [(s!"{m}[{k}]", .owned viewT), (s!"&{m}[{k}]", one viewT), (s!"size(es:&{m}[{k}])", .owned Ty.u64),
     (s!"fill(es:&{m}[{k}])", .owned Ty.u64)]) ++
  ["es", "more", "before", "fresh", "picked", "again"].flatMap (fun x =>
    [(x ++ "^.len", .owned Ty.u64), ("&" ++ x ++ "^.len", one Ty.u64), (x ++ "^[0_u64]", .owned entryT),
     ("&" ++ x ++ "^[0_u64]", one entryT), (s!"size(es:{x})", .owned Ty.u64), (s!"fill(es:{x})", .owned Ty.u64)]) ++
  ["seen", "third", "i", "j", "k", "n", "#lower", "#upper", "0_u64", "1_u64", "2_u64", "3_u64",
    "both(es:&m^[first^],more:&m^[second^])", "both(es:&m^[second^],more:&m^[first^])"].map (·, .owned Ty.u64) ++
  ["held", "None<u8>()", "m^[key]"].map (·, .owned entryT) ++
  ["gone", "movespare", "moveextra", "extra"].map (·, .owned keysT) ++ [("movemaps", .owned mapT)] ++
  [("flag", .owned Ty.bool), ("&m^[key]", one entryT), ("key", .ref (.run false Ty.u8)), ("sets", .ref (.run false keysT)),
   ("byte", one Ty.u8), ("byte^", .owned Ty.u8), ("mark", .owned Ty.bool), ("tables", .ref (.run false mapT)),
   ("groups", one (Ty.prelude "Entries" [keysT])), ("grid", one (Ty.prelude "Entries" [mapT])),
   ("groups^[0_u64]", .owned (Ty.option keysT)), ("None<KeySet>()", .owned (Ty.option keysT)),
   ("grid^[0_u64]", .owned (Ty.option mapT)), ("shelved", .owned (Ty.prelude "Array" [mapT] [.lit 2])), ("mapped", one mapT),
   ("tables^", .owned (.run false mapT)), ("states", .ref (.run false stateT)), ("grid^.len", .owned Ty.u64),
   ("&grid^.len", one Ty.u64)] ++
  ["nums", "bare"].flatMap (fun x => [(x, one (Ty.prelude "Entries" [Ty.u64])), (x ++ "^.len", .owned Ty.u64), ("&" ++ x ++ "^.len", one Ty.u64),
    (x ++ "^[0_u64]", .owned (Ty.option Ty.u64)), ("&" ++ x ++ "^[0_u64]", one (Ty.option Ty.u64)), (s!"0_u64<{x}^.len", .owned Ty.bool)]) ++
  [("r", one Ty.u64), ("r^", .owned Ty.u64), ("v", one Ty.u64), ("sum", .owned Ty.u64), ("sum+wrapr^", .owned Ty.u64)] ++
  ["run", "&tables^[0_u64..2_u64]", "&tables^[1_u64..2_u64]", "&shelved[0_u64..2_u64]"].map (·, .ref (.run false mapT))

private def textOf (t : Tree) : String := String.join (t.tokens.map (·.text))
private def typeOf (x : String) : Option MT := types.lookup x
private def bindingTy (b : String) : Option MT := typeOf (b.takeWhile (· != '@')).toString

/-! ## The readings -/

/-- A bracket that holds one of the sets' places selects by the set, one that holds
`key` by its bytes, and any other holds an integer. -/
private def keyOf (_ : Source) (s : Tree) : Option KeyOffset :=
  match s.kids with
  | [_, a, _] => if sets.contains (textOf a) then some .set else if textOf a == "key" then some .bytes else none
  | _ => none

private def rows : RowParams :=
  { Fixture.params with
    callee := CallForms.callee
    subscript := fun src s => if (keyOf src s).isSome then none else Fixture.params.subscript src s
    key := keyOf, measure := fun _ s => if textOf s == ".len" then some .entries else none
    step := fun src s => match textOf s with
      | ".users" => some 0
      | ".other" => some 1
      | ".keys" => some 2
      | ".rest" => some 3
      | _ => Fixture.params.step src s }

private def input : ChapterInput :=
  { ChapterSettingCases.input with
    inv := Inventory.of [("State", { fields := [{ name := "users", ty := mapT }, { name := "other", ty := mapT },
      { name := "keys", ty := keysT }, { name := "rest", ty := keysT }] })]
    rowPaths := fun _ _ => [{ path := [] }]
    rowWrites := fun f => if f == "fill" then [("es", { path := [] })] else [] }

private def σ : StateSetting := input.chapterSetting

private def plain (params : List String) : Contract := { params, result := "result", requires := [], ensures := [] }

private def declared : String → Option (DeclaredFn σ)
  | "size" | "fill" => some ⟨["es"], plain ["es"], .owned Ty.u64, { params := [("es", one viewT)] }⟩
  | "both" => some ⟨["es", "more"], plain ["es", "more"], .owned Ty.u64, { params := [("es", one viewT), ("more", one viewT)] }⟩
  | _ => none

private def isRef : MT → Bool
  | .ref _ => true
  | _ => false

private def rangeOf : MT → Option RangeMode
  | .ref (.run false _) => some .contiguous
  | t => if [Ty.u8, Ty.u64, keysT, mapT].any fun e => t.same (one (Ty.prelude "Entries" [e])) then some .run else none

private def reading : SourceStateParams σ where
  entry f := (f.params.mapM fun x => (bindingTy x).map fun t => (x, t, isRef t)).map fun params =>
    { fn := f.name, params, contract := plain f.params, ctx := {}
      ranges := params.filterMap fun (x, t, _) => (rangeOf t).map (x, ·) }
  declared := declared
  litTy
    | .int b s _ => some (.owned (.int b s))
    | .unit => some (.owned .unit)
    | _ => none
  exprTy _ _ e := typeOf (textOf e)
  refOf
    | .owned t => some (one t)
    | _ => none
  stateOf _ := none
  headerInvariants _ _ := []
  localInvariant _ _ := none
  separation _ _ := none
  rowReading st r args := (readOccurrence MT.ownedTy? st r args).map (.occurrence (Inventory.of []) [])

private def spec (src : Source) : FactsSpec σ :=
  { src, sym := Kernel.srcCode rows reading src, derives := ObligationProblem.derives, hist := ValidityDigest.ofTrace,
    referent := referentBinding }

/-! ## The programs and their start -/

private def helpers : String :=
  "fn size(es: &Entries<u8>) -> result: u64 reads(es.len) {\n  return es^.len;\n}\n\n" ++
  "fn fill(es: &Entries<u8>) -> result: u64 writes(es) {\n  return 1_u64;\n}\n\n" ++
  "fn both(es: &Entries<u8>, more: &Entries<u8>) -> result: u64 reads(es.len), reads(more.len) {\n" ++
  "  let seen = es^.len;\n  return more^.len;\n}\n\n"

private def signatures : List (String × String) :=
  [("m", "&ConcurrentHashMap<u8>"), ("first", "&KeySet"), ("second", "&KeySet"), ("spare", "KeySet"), ("extra", "KeySet"),
   ("maps", "ConcurrentHashMap<u8>"), ("s", "&State"), ("sets", "&[KeySet]"), ("i", "u64"), ("j", "u64"), ("flag", "Bool"),
   ("es", "&Entries<u8>"), ("more", "&Entries<u8>"), ("key", "&[u8]"),
   ("groups", "&Entries<KeySet>"), ("grid", "&Entries<ConcurrentHashMap<u8>>"), ("nums", "&Entries<u64>"), ("bare", "&Entries<u64>"), ("tables", "&[ConcurrentHashMap<u8>]"), ("mark", "Bool"),
   ("states", "&[State]"), ("shelved", "Array<ConcurrentHashMap<u8>, 2>")]

/-- A function `main` with the parameters `names` and this body. -/
private def program (names : List String) (body : List String) : String :=
  let params := names.map fun x => s!"{x}: {(signatures.lookup x).getD "u64"}"
  let writes := names.filterMap fun x =>
    if ((signatures.lookup x).getD "").startsWith "&" then some s!"writes({x})" else none
  helpers ++ s!"fn main({", ".intercalate params}) -> result: u64 {if writes.isEmpty then "pure" else ", ".intercalate writes} \{\n" ++
    "".intercalate (body.map ("  " ++ · ++ "\n")) ++ "}\n"

private def lent (x : String) : Place := .binding ([], 0) x
private def two : Prelude.KeySet := MapMeasures.twoKeys
private def single : Prelude.KeySet := MapMeasures.oneKey

/-- A map that holds `Some(value: w)` under the one key of `single`. -/
private def holding (w : Owned) : Owned :=
  ((Owned.emptyMap 0).setAt [Layout.slots, Sparse.index [97]] (some (.agg false 1 (.full w .nil)))).getD .unit

/-- The maps and sets of the caller, each a root of its own. `first` and the state's
`keys` hold two keys, as `sets^[1]` does, and every other set one. -/
private def start (f : SourceFn) (flag : Bool) : EntryStart :=
  { caller := [("table", .emptyMap 0), ("far", .emptyMap 0), ("near", .emptyMap 0), ("two", two.owned), ("single", single.owned),
      ("pair", two.owned), ("solo", single.owned),
      ("state", .agg false 0 (Parts.ofList [some (.emptyMap 0), some (.emptyMap 0), some two.owned, some single.owned])),
      ("shelf", ChapterSettingCases.storage 2 2 0 [some single.owned, some two.owned]),
      ("raw", ChapterSettingCases.storage 2 2 0 (ChapterSettingCases.full [97, 98])),
      ("bank", holding two.owned), ("atlas", holding (.emptyMap 0)), ("lone", single.owned),
      ("abacus", holding (.int 64 false 7)), ("blank", ({} : Prelude.KeySet).owned),
      ("rack", ChapterSettingCases.storage 2 2 0 [some (.emptyMap 0), some (.emptyMap 0)]),
      ("yard", ChapterSettingCases.storage 2 2 0 ([0, 1].map fun _ => some (.agg false 0 (Parts.ofList
        [some (.emptyMap 0), some (.emptyMap 0), some two.owned, some single.owned]))))],
    args := f.params.filterMap fun x => (match x with
      | "m" => some (Held.ref (lent "table"))
      | "first" => some (.ref (lent "two"))
      | "second" => some (.ref (lent "single"))
      | "spare" => some (.owned two.owned)
      | "extra" => some (.owned single.owned)
      | "maps" => some (.owned (.emptyMap 0))
      | "s" => some (.ref (lent "state"))
      | "sets" => some (.range (lent "shelf").run ([0, 1].map fun i => (lent "shelf").below [Layout.slots, i]) [])
      | "i" => some (.owned (.int 64 false 1))
      | "j" => some (.owned (.int 64 false 0))
      | "flag" => some (.owned (Owned.bool flag))
      | "mark" => some (.owned (Owned.bool !flag))
      | "groups" => some ((Sel.entries (lent "bank") single).capture [lent "solo"])
      | "grid" => some ((Sel.entries (lent "atlas") single).capture [lent "lone"])
      | "nums" => some ((Sel.entries (lent "abacus") single).capture [lent "solo"])
      | "bare" => some ((Sel.entries (lent "abacus") {}).capture [lent "blank"])
      | "shelved" => some (.owned (ChapterSettingCases.storage 2 2 0 [some (.emptyMap 0), some (.emptyMap 0)]))
      | "tables" => some (.range (lent "rack").run ([0, 1].map fun i => (lent "rack").below [Layout.slots, i]) [])
      | "states" => some (.range (lent "yard").run ([0, 1].map fun i => (lent "yard").below [Layout.slots, i]) [])
      | "es" => some ((Sel.entries (lent "far") two).capture [lent "pair"])
      | "more" => some ((Sel.entries (lent "near") single).capture [lent "solo"])
      | "key" => some (.range (lent "raw").run ([0, 1].map fun i => (lent "raw").below [Layout.slots, i]) [])
      | _ => none).map (x, ·) }

private def sourceOf (names : List String) (body : List String) : Option Source :=
  (treeOf (program names body)).map readSource

private def runOf (src : Source) (flag : Bool) : List (Machine SourcePt) :=
  match src.fn? "main" with
  | some f => FirstCaseProbe.picked ({ source := src, params := rows } : SourceCode) {} 900
      (startWith ({ source := src, params := rows } : SourceCode) (start f flag))
  | none => []

private def root (x : String) (pos : SPos) : Root := .binding ([], 1) (binderName x pos)
private def own (x : String) : Place := .binding ([], 1) x

private def shown : Option Held → String
  | some (.owned (.int _ _ n)) => toString n
  | some h => s!"{reprStr (h.targets.getD [])} by {reprStr h.selectors}"
  | none => "nothing"

/-- Why a run stops, or its result. -/
private def ending (src : Source) (ms : List (Machine SourcePt)) : String :=
  match ms.getLast? with
  | none => "no run"
  | some m => match m.ended with
    | some [h] => shown (some h)
    | some hs => s!"{hs.length} results"
    | none => match stopsOf ({ source := src, params := rows } : SourceCode) {} m with
      | [(_, .stuck why)] => why
      | _ => "the run does not end"

/-- The last machine whose root context is still in `main`. -/
private def last? (ms : List (Machine SourcePt)) : Option (Machine SourcePt) := (ms.filter fun m => m.ended.isNone).getLast?

/-- A program's result, what fails of the states along the run, and what its code lacks. -/
private def judged (names body : List String) (flag : Bool := false) : String × List String :=
  match sourceOf names body with
  | none => ("no program", [])
  | some src =>
    let ms := runOf src flag
    let F := spec src
    (ending src ms, coverProblems { source := src, params := rows } F ms ++ codeProblems rows src F.sym F.derives)

/-- Whether the reference that statement `at_` binds to `x` is valid where the function returns. -/
private def valid (names body : List String) (x : String) (at_ : Nat) (flag : Bool := false) : Option Bool := do
  let m ← last? (runOf (← sourceOf names body) flag)
  let _ ← m.store.root? (root x [at_])
  return (ValidityDigest.ofTrace m.trace).valid (root x [at_])

/-- What the code of a program lacks. -/
private def lacks (names body : List String) : List String :=
  match sourceOf names body with
  | none => ["no program"]
  | some src => codeProblems rows src (spec src).sym (spec src).derives

/-- Whether the code has no step at all from the statement at `pos`. -/
private def noStepFrom (names body : List String) (pos : SPos) : Bool :=
  (lacks names body).contains s!"main at {pos}, phase 0: the code does not go on"

/-! ## The places of the map and of the set

`eff5-neg-key-set-written-beside-the-entries-of-a-local-map.wf` and
`…-of-a-field-map.wf`, `fn10-neg-local-key-set-selection.wf`,
`fn10-pos-key-set-in-a-field-of-a-reference-parameter.wf` and
`share2-pos-entries-length-from-a-key-set-under-a-subscript-one-object.wf`. -/

/-- A borrow, the parameters it reads, and the map and the set it selects by. Every set holds two keys. -/
private def borrows : List (String × List String × Place × Place) :=
  let state := lent "state"
  [("maps[spare]", ["maps", "spare"], own "maps", own "spare"),
   ("maps[first^]", ["maps", "first"], own "maps", lent "two"),
   ("m^[spare]", ["m", "spare"], lent "table", own "spare"),
   ("s^.users[s^.keys]", ["s"], state.below [0], state.below [2]),
   ("s^.other[s^.keys]", ["s"], state.below [1], state.below [2]),
   ("m^[s^.keys]", ["m", "s"], lent "table", state.below [2]),
   ("m^[sets^[i]]", ["m", "sets", "i"], lent "table", (lent "shelf").below [Layout.slots, 1])]

private def measured (borrow : String) : List String :=
  [s!"let before = &{borrow};", "let length = &before^.len;", "let seen = length^;", "return seen;"]

#eval OwnFixture.expectEq "the lengths of the selections" (borrows.map fun b => judged b.2.1 (measured b.1))
  (List.replicate 7 ("2", []))

#eval OwnFixture.expectEq "the selections" (borrows.map fun (b, names, map, set) =>
    ((sourceOf names (measured b)).bind fun src => (last? (runOf src false)).bind fun m => m.store.root? (root "before" [0])) ==
      some ((Sel.entries map two).capture [set]))
  (List.replicate 7 true)

/-- The run where `before` holds another reference from its binding on. -/
private def altered (borrow : String) (names : List String) (h : Held) : Bool :=
  (sourceOf names (measured borrow)).any fun src =>
    let ms := (runOf src false).map fun m =>
      if (m.store.root? (root "before" [0])).isSome then { m with store := m.store.setRoot (root "before" [0]) (some h) } else m
    (coverProblems { source := src, params := rows } (spec src) ms).isEmpty

-- The states tell the selection from one in another order, of another map and by another set.
#eval OwnFixture.expectEq "other selections" (borrows.map fun (b, names, map, set) =>
    let turned : Prelude.KeySet := { two with keys := two.keys.reverse }
    [altered b names ((Sel.entries map two).capture [set]), altered b names ((Sel.entries map turned).capture [set]),
      altered b names ((Sel.entries (lent "far") two).capture [set]), altered b names ((Sel.entries map two).capture [lent "pair"]),
      altered b names ((Sel.entries map two).capture [])])
  (List.replicate 7 [true, false, false, false, false])

/-! ## What ends the reference

`ref2-pos-entries-after-the-field-beside-their-key-set-is-written.wf`,
`ref2-neg-entries-after-their-map-is-cleared.wf`, `eff5-neg-key-set-consumed-beside-its-entries.wf` and
`ref2-neg-entries-length-borrowed-again-after-its-key-set-is-written.wf`. -/

/-- A borrow, a statement after it, whether `before` and its alias are valid at the end. -/
private def changes : List (List String × String × String × Bool) :=
  [(["maps", "spare", "extra"], "maps[spare]", "set spare = move extra;", false),
   (["maps", "spare"], "maps[spare]", "let gone = move spare;", false),
   (["maps", "first", "spare"], "maps[first^]", "let gone = move spare;", true),
   (["m", "maps", "first"], "m^[first^]", "set m^ = move maps;", false),
   (["s", "spare"], "s^.users[s^.keys]", "set s^.keys = move spare;", false),
   (["s", "spare"], "s^.users[s^.keys]", "set s^.rest = move spare;", true),
   (["s", "maps"], "s^.users[s^.keys]", "set s^.users = move maps;", false),
   (["s", "maps"], "s^.users[s^.keys]", "set s^.other = move maps;", true)]

#eval OwnFixture.expectEq "what ends a selection and its alias"
  (changes.map fun (names, borrow, change, _) =>
    let body := [s!"let before = &{borrow};", "let again = before;", change, "return 0_u64;"]
    (valid names body "before" 0, valid names body "again" 1, judged names body))
  (changes.map fun c => (some c.2.2.2, some c.2.2.2, "0", []))

-- The position is evaluated once, where the reference is formed [REF-1].
#eval OwnFixture.expectEq "the position of the set changed"
  (let body := ["let before = &m^[sets^[i]];", "set i = 0_u64;", "let seen = before^.len;", "return seen;"]
   show Option Bool × String × List String from (valid ["m", "sets", "i"] body "before" 0, judged ["m", "sets", "i"] body))
  (some true, "2", [])

/-! ## Joined selections, maps and sets

`share2-pos-entries-reference-formed-in-a-branch-one-object.wf` and
`eff5-neg-key-set-of-one-joined-entries-reference-written.wf`. The flag takes the branch. -/

private def joins : List (List String × List String) :=
  [(["m", "first", "second", "flag"],
      ["let picked = &m^[first^];", "if flag {", "  set picked = &m^[second^];", "}", "let seen = picked^.len;", "return seen;"]),
   (["m", "first", "second", "flag"],
      ["let picked = &m^[first^];", "if flag {", "  set picked = &m^[second^];", "}", "let length = &picked^.len;", "return length^;"]),
   (["m", "first", "second", "flag"],
      ["let chosen = first;", "if flag {", "  set chosen = second;", "}", "let picked = &m^[chosen^];", "return picked^.len;"]),
   (["s", "first", "second", "flag"],
      ["let from = &s^.users;", "let chosen = first;", "if flag {", "  set from = &s^.other;", "  set chosen = second;", "}",
       "let picked = &from^[chosen^];", "return picked^.len;"]),
   (["m", "es", "second", "flag"],
      ["let picked = es;", "if flag {", "  set picked = &m^[second^];", "}", "let seen = picked^.len;", "return seen;"])]

#eval OwnFixture.expectEq "joined" (joins.map fun (names, body) => [false, true].map fun flag => judged names body flag)
  (List.replicate 5 [("2", []), ("1", [])])

/-- The set of the selection not taken is written, and that of the one taken. -/
private def joinedWrite (set : String) : List String :=
  ["let picked = &m^[first^];", "if flag {", "  set picked = &m^[second^];", "}", s!"set {set} = move spare;", "return 0_u64;"]

#eval OwnFixture.expectEq "a set of a joined selection written"
  (["first^", "second^"].flatMap fun set => [false, true].map fun flag =>
    let names := ["m", "first", "second", "spare", "flag"]
    (valid names (joinedWrite set) "picked" 0 flag, judged names (joinedWrite set) flag))
  ([false, true, true, false].map fun ok => (some ok, "0", []))

-- The map and the set are chosen apart from each other: `mark` is true where `flag` is not.
#eval OwnFixture.expectEq "a map and a set joined under two conditions"
  ([false, true].map fun flag => judged ["s", "first", "second", "flag", "mark"]
    ["let from = &s^.users;", "let chosen = first;", "if flag {", "  set from = &s^.other;", "}", "if mark {",
      "  set chosen = second;", "}", "let picked = &from^[chosen^];", "return picked^.len;"] flag)
  [("1", []), ("2", [])]

/-! ## Maps and sets inside entries and runs

`ref2-neg-entries-over-a-set-in-an-entry-after-the-outer-set-is-written.wf`,
`eff5-neg-key-set-inside-a-written-entry.wf` and
`ref2-neg-entries-of-a-map-in-a-range-after-their-key-set-is-written.wf`. What an entry holds is
reached with the key sets that selected the entry, and a selection keeps those of the map, then
those of the set, then the set [REF-2]. -/

private def within (scrutinee binder : String) (body : List String) : List String :=
  [s!"match {scrutinee} \{", s!"  Some(value: {binder}) => \{"] ++ body.map ("    " ++ ·) ++
    ["  }", "  None() => {", "    return 9_u64;", "  }", "}"]

/-- The set, and the map, that an entry holds. -/
private def innerSet : Place := ((lent "bank").entry [97]).below [0]
private def innerMap : Place := ((lent "atlas").entry [97]).below [0]

/-- The parameters, what encloses the borrow, the borrow, its map and its key sets. Every set that
selects holds two keys. -/
private def inner : List (List String × (List String → List String) × String × Place × List Place) :=
  let grouped := within "groups^[0_u64]" "ks"
  let gridded := within "grid^[0_u64]" "table"
  let rack := fun i => (lent "rack").below [Layout.slots, i]
  [(["m", "groups"], grouped, "m^[ks^]", lent "table", [lent "solo", innerSet]),
   (["grid", "first"], gridded, "table^[first^]", innerMap, [lent "lone", lent "two"]),
   (["grid", "groups"], gridded ∘ grouped, "table^[ks^]", innerMap, [lent "lone", lent "solo", innerSet]),
   (["tables", "first", "i"], id, "tables^[i][first^]", rack 1, [lent "two"]),
   (["tables", "sets", "i", "j"], id, "tables^[j][sets^[i]]", rack 0, [(lent "shelf").below [Layout.slots, 1]]),
   (["tables", "first", "i"], ("let mapped = &tables^[i];" :: ·), "mapped^[first^]", rack 1, [lent "two"]),
   (["tables", "first", "i"], ("let run = &tables^[0_u64..2_u64];" :: ·), "run^[i][first^]", rack 1, [lent "two"]),
   (["shelved", "first", "i"], id, "shelved[i][first^]", (own "shelved").below [Layout.slots, 1], [lent "two"]),
   (["shelved", "first", "i"], ("let run = &shelved[0_u64..2_u64];" :: ·), "run^[i][first^]",
     (own "shelved").below [Layout.slots, 1], [lent "two"])]

private def isBefore : Root → Bool
  | .binding _ x => (x.takeWhile (· != '@')).toString == "before"
  | _ => false

/-- What `before` holds where the function returns, and whether it is valid. -/
private def lastBefore (names body : List String) : Option (Held × Bool) := do
  let m ← last? (runOf (← sourceOf names body) false)
  let (r, h) ← m.store.roots.find? fun x => isBefore x.1
  return (h, (ValidityDigest.ofTrace m.trace).valid r)

/-- The length read by value, with no reference to it. -/
private def counted (borrow : String) : List String := [s!"let before = &{borrow};", "let seen = before^.len;", "return seen;"]

#eval OwnFixture.expectEq "selections by and of what entries and runs hold"
  (inner.map fun (names, wrap, borrow, map, keys) =>
    let body := wrap (counted borrow) ++ ["return 9_u64;"]
    (judged names body, lastBefore names body == some ((Sel.entries map two).capture keys, true)))
  (List.replicate 9 (("2", []), true))

-- The length of the same selections, read through a reference to it [MSR-1, REF-1].
#eval OwnFixture.expectEq "a borrowed length of what entries and runs hold"
  (inner.map fun (names, wrap, borrow, _) => (borrow, judged names (wrap (measured borrow) ++ ["return 9_u64;"])))
  (inner.map fun (_, _, borrow, _) => (borrow, "2", []))

private def round (first next : List String) : List String :=
  first ++ ["let seen = 0_u64;", "for @each (k in 0_u64..2_u64) {", "  set seen = length^;"] ++ next.map ("  " ++ ·) ++
    ["}", "return seen;"]
private def taken (borrow : String) : List String := [s!"let before = &{borrow};", "let length = &before^.len;"]
private def again (borrow : String) : List String := [s!"let fresh = &{borrow};", "set length = &fresh^.len;"]

/-- Lengths a header saves, of maps that lie below the elements of a parameter: by two positions,
in an entry, and by two fields of an element. The first round reads the first length, the second the other. -/
private def savedInner : List (List String × List String × String) :=
  [(["tables", "first", "second", "i", "j"], round (taken "tables^[i][first^]") (again "tables^[j][second^]"), "1"),
   (["tables", "first", "second", "i", "j"], round (taken "tables^[i][second^]") (again "tables^[j][first^]"), "2"),
   (["grid", "first", "second"],
      within "grid^[0_u64]" "table" (round (taken "table^[first^]") (again "table^[second^]")) ++ ["return 9_u64;"], "1"),
   (["states", "first", "second", "i", "j"],
      round (taken "states^[i].users[first^]") (again "states^[j].other[second^]"), "1")]

-- [REF-1] The parameter's own count arrives only on a conditional back edge.
-- The inner selection has two keys and the outer one has one.
#eval OwnFixture.expectEq "a nested length before the parameter count"
  ([false, true].map fun flag =>
    judged ["grid", "first", "flag"]
      (within "grid^[0_u64]" "table"
        (round (taken "table^[first^]") ["if flag {", "  set length = &grid^.len;", "}"]) ++ ["return 9_u64;"]) flag)
  [("2", []), ("1", [])]

#eval OwnFixture.expectEq "saved lengths of what entries and runs hold"
  (savedInner.map fun (names, body, _) => judged names body) (savedInner.map fun (_, _, n) => (n, []))

-- A saved name that may be the length of a parameter itself or one of a map below its entries: the
-- parameter's version does not hold its own length, so the header gives that length a location of its own.
#eval OwnFixture.expectEq "a parameter's own length saved beside one below it"
  ([[], within "grid^[0_u64]" "table" (again "table^[first^]")].map fun next =>
    judged ["grid", "first"] (round ["let length = &grid^.len;"] next)) [("1", []), ("2", [])]

/-- A name that holds the number of a parameter's entries on entering a loop, and the payload of an entry
on going round where there is one, as in `read_two` (#1872). `use` follows the loop. -/
private def readTwo (x : String) (use : List String) : List String :=
  [s!"let r = &{x}^.len;", "let sum = 0_u64;", "for @each (k in 0_u64..2_u64) {", "  set sum = sum +wrap r^;",
    s!"  if 0_u64 < {x}^.len \{", s!"    match &{x}^[0_u64] \{", "      Some(value: v) => {", "        set r = v;", "      }",
    "      None() => {", "      }", "    }", "  }", "}"] ++ use ++ ["return sum;"]

-- One entry that holds 7, and no entry: the number is read on both incoming edges of the second.
#eval OwnFixture.expectEq "a parameter's length and a payload in one name"
  (["nums", "bare"].map fun x => judged [x] (readTwo x [])) [("8", []), ("0", [])]

/-- The first unformed act must be the write, with the parameter's own
number among the targets that rule it out. -/
private def refusesNumber (st : State σ) : List (Act σ) → Bool
  | [] => false
  | a :: rest =>
    if a.formedIn st then refusesNumber (st.perform a) rest else
    match a with
    | .through ref [] _ _ => (st.targetsOf st.nodes.length ref).any fun t => t.numbered && !t.writable
    | _ => false

private def refusedWrite (x : String) : Bool := Id.run do
  let some src := sourceOf [x] (readTwo x ["set r^ = 3_u64;"]) | return false
  let F := spec src
  let states := Kernel.statesOf F.sym F.derives
  return F.sym.table.any fun (q, edge) => match edge with
    | .step p acts => p == { fn := "main", pos := [3] } && q == { fn := "main", pos := [4] } &&
        !SymCode.formedAt F.sym F.derives (fun pt => states.lookup pt) q &&
        (states.lookup p).any fun st => refusesNumber st acts
    | _ => false

#eval OwnFixture.expectEq "a write through a name that may be the number of entries"
  (["nums", "bare"].map refusedWrite) [true, true]
#eval OwnFixture.expectEq "a write through a saved payload"
  (judged ["nums"] (within "&nums^[0_u64]" "v" ["let r = v;", "for @each (k in 0_u64..2_u64) {", "  set r = v;", "}",
    "set r^ = 3_u64;", "return r^;"] ++ ["return 9_u64;"])) ("3", [])

/-- Observe the two reads through the same saved binding. A result of
two alone would miss an incorrect place on the first round. -/
private def mixedReads : Option (List (Place × String)) := do
  let body := round ["let length = &grid^.len;"]
    (within "grid^[0_u64]" "table" (again "table^[first^]"))
  let src ← sourceOf ["grid", "first"] body
  let ms := runOf src false
  guard (ending src ms == "2")
  let m ← last? ms
  let places := m.trace.toList.filterMap fun e => do
    let .access a := e.kind | none
    guard (a.kind == .read && a.place.root == (lent "atlas").root &&
      a.place.path.dropLast.getLast? == some Layout.lengths)
    return a.place
  let values := ms.filterMap fun state => do
    let frame ← (← state.strand? []).frames.head?
    guard (frame.point.pos == [2, 0, 1] && frame.point.phase == 0)
    return shown (state.store.root? (root "seen" [1]))
  guard (places.length == values.length)
  return places.zip values

private def gridCount := (lent "atlas").below [Layout.lengths, 1]
private def nestedCount := innerMap.below [Layout.lengths, 2]

#guard mixedReads == some [(gridCount, "1"), (nestedCount, "2")]
#guard mixedReads != some [(nestedCount, "1"), (gridCount, "2")]

/-- Lengths of maps below the elements of a parameter, taken of a part of the run that starts past its
first element, of a selection that a header or a branch joined, beside one of another parameter, and
read after a write of an element. Each has its results where the flag is false and true. -/
private def ways : List (List String × List String × List String) :=
  let one := ["let picked = &tables^[i][first^];"]
  let other := "  set picked = &tables^[j][second^];"
  let both := ["tables", "first", "second", "i", "j", "flag"]
  [(["tables", "first", "flag"],
      ["let run = &tables^[1_u64..2_u64];", "let before = &run^[0_u64][first^];", "let length = &before^.len;", "return length^;"], ["2", "2"]),
   (both, one ++ ["let seen = 0_u64;", "for @each (k in 0_u64..2_u64) {", "  let length = &picked^.len;", "  set seen = length^;",
      other, "}", "return seen;"], ["1", "1"]),
   (both, one ++ ["if flag {", other, "}", "let length = &picked^.len;", "return length^;"], ["2", "1"]),
   ("m" :: both, taken "tables^[i][first^]" ++ ["if flag {", "  let fresh = &m^[second^];", "  set length = &fresh^.len;", "}",
      "return length^;"], ["2", "1"]),
   ("maps" :: both, taken "tables^[i][first^]" ++ ["set tables^[j] = move maps;", "return length^;"], ["2", "2"]),
   ("maps" :: both, taken "tables^[i][first^]" ++ ["set tables^[i] = move maps;", "return 0_u64;"], ["0", "0"])]

#eval OwnFixture.expectEq "lengths below elements reached in other ways"
  (ways.map fun (names, body, _) => [false, true].map fun flag => judged names body flag)
  (ways.map fun (_, _, ends) => ends.map (·, []))

-- The entry the parameter's own length counts, and a map below it, joined by the arm: refused, or covered.
#eval OwnFixture.expectEq "a parameter's own length joined with one below it"
  (let names := ["grid", "first"]
   let body := ["let length = &grid^.len;"] ++ within "grid^[0_u64]" "table" (again "table^[first^]" ++ ["return length^;"]) ++
     ["return length^;"]
   let fall := ["let length = &grid^.len;", "match grid^[0_u64] {", "  Some(value: table) => {"] ++
     (again "table^[first^]").map ("    " ++ ·) ++ ["  }", "  None() => {", "  }", "}", "return length^;"]
   [body, fall].map fun b => ((judged names b).1, !(lacks names b).isEmpty || (judged names b).2.isEmpty))
  [("2", true), ("2", true)]

/-- The programs above with another number in `length` from its binding on: the state tells it. -/
private def otherLength (borrow : String) (names : List String) (wrap : List String → List String) : Bool :=
  (sourceOf names (wrap (measured borrow) ++ ["return 9_u64;"])).any fun src =>
    let ms := (runOf src false).map fun m =>
      match m.store.roots.find? fun x => match x.1 with
        | .binding _ x => (x.takeWhile (· != '@')).toString == "length"
        | _ => false with
      | some (r, .ref p ks) => { m with store := m.store.setRoot r (some (.ref ⟨p.root, p.path.dropLast ++ [1]⟩ ks)) }
      | _ => m
    (coverProblems { source := src, params := rows } (spec src) ms).isEmpty

#eval OwnFixture.expectEq "another length of what entries and runs hold"
  (inner.map fun (names, wrap, borrow, _) => otherLength borrow names wrap) (List.replicate 9 false)

-- A length is written by no program, wherever its map lies [PRE-1, MSR-1].
#eval OwnFixture.expectEq "a write through a length of what entries and runs hold"
  (inner.map fun (names, wrap, borrow, _) =>
    (lacks names (wrap [s!"let before = &{borrow};", "let length = &before^.len;", "set length^ = 0_u64;", "return 0_u64;"] ++
      ["return 9_u64;"])).isEmpty)
  (List.replicate 9 false)

/-- The run of the first three with other key sets in `before`: one of the entry left out, and none. -/
private def mistaken (i drop : Nat) : Option Bool := do
  let (names, wrap, borrow, map, keys) ← inner[i]?
  let src ← sourceOf names (wrap (counted borrow) ++ ["return 9_u64;"])
  let ms := (runOf src false).map fun m =>
    match m.store.roots.find? fun x => isBefore x.1 with
    | some (r, _) => { m with store := m.store.setRoot r (some ((Sel.entries map two).capture (keys.drop drop))) }
    | none => m
  return (coverProblems { source := src, params := rows } (spec src) ms).isEmpty

#eval OwnFixture.expectEq "the key sets of an entry left out" ([0, 1, 2].map fun i => [0, 1].map (mistaken i))
  (List.replicate 3 [some true, some false])

/-- Writes of the set in the entry, of the entry itself, and of a set beside it. -/
private def innerWrites : List (String × Bool) :=
  [("set ks^ = move spare;", false), ("set groups^[0_u64] = None<KeySet>();", false), ("set first^ = move spare;", true)]

#eval OwnFixture.expectEq "what ends a selection by a set in an entry"
  (innerWrites.map fun (write, _) =>
    let names := ["m", "groups", "first", "spare"]
    let body := within "groups^[0_u64]" "ks" ["let before = &m^[ks^];", write, "return 0_u64;"] ++ ["return 9_u64;"]
    ((lastBefore names body).map (·.2), judged names body))
  (innerWrites.map fun w => (some w.2, "0", []))

/-! ## Saved by nested headers

`share2-pos-entries-reference-kept-across-loop-rounds-one-object.wf`. -/

private def nested (inner after : List String) : List String :=
  ["let picked = &m^[first^];", "let seen = 0_u64;", "for @outer (i in 0_u64..2_u64) {", "  for @inner (j in 0_u64..2_u64) {"] ++
    inner.map ("    " ++ ·) ++ ["    set picked = &m^[second^];", "  }", "}"] ++ after ++ ["return seen;"]

private def loops : List (List String × List String × String) :=
  [(["m", "first", "second"], nested ["set seen = picked^.len;"] [], "1"),
   (["m", "first", "second"], nested [] ["set seen = picked^.len;"], "1"),
   -- The first round has the map `users` and two keys, the second the other map and one.
   (["s", "first", "second"],
      ["let from = &s^.users;", "let chosen = first;", "let seen = 0_u64;",
       "for @each (i in 0_u64..2_u64) {", "  let fresh = &from^[chosen^];", "  set seen = fresh^.len;",
       "  set from = &s^.other;", "  set chosen = second;", "}", "return seen;"], "1"),
   (["s", "first", "second"],
      ["let from = &s^.users;", "let picked = &from^[first^];", "let seen = 0_u64;", "for @each (i in 0_u64..2_u64) {",
       "  set seen = picked^.len;", "  set picked = &from^[second^];", "  set from = &s^.other;", "}", "return seen;"], "1")]

#eval OwnFixture.expectEq "saved by headers" (loops.map fun (names, body, _) => judged names body)
  (loops.map fun (_, _, n) => (n, []))

/-! ## One entry of a selection of a map, however the selection is held

Check both arms of a join and every visit to a loop header. The reference
can be a copy, an incoming parameter or a selection formed here. -/

/-- The statements that use the entry of `x`, each followed by a match on it. -/
private def uses (x : String) : List (List String) :=
  [[s!"let held = {x}^[0_u64];"], [s!"set {x}^[0_u64] = None<u8>();"], [s!"let slot = &{x}^[0_u64];"], [s!"let third = fill(es: {x});"],
   [s!"match {x}^[0_u64] \{", "  Some(value: byte) => {", "    return 1_u64;", "  }", "  None() => {", "  }", "}"]]

/-- How a name comes to hold a selection of a map: the parameters, the statements, the name. -/
private def holders : List (List String × List String × String) :=
  [(["m", "first"], ["let before = &m^[first^];", "let again = before;"], "again"),
   (["maps", "spare"], ["let before = &maps[spare];"], "before"),
   (["s"], ["let before = &s^.users[s^.keys];"], "before"),
   (["m", "first", "second", "flag"], ["let picked = &m^[first^];", "if flag {", "  set picked = &m^[second^];", "}"], "picked"),
   (["m", "es", "first", "flag"], ["let picked = es;", "if flag {", "  set picked = &m^[first^];", "}"], "picked"),
   (["m", "es", "first"], ["let picked = es;", "for @each (k in 0_u64..2_u64) {", "  set picked = &m^[first^];", "}"], "picked"),
   (["m", "es", "first"], ["let picked = &m^[first^];", "for @each (k in 0_u64..2_u64) {", "  set picked = es;", "}"], "picked"),
   (["m", "first", "second"], ["let picked = &m^[first^];", "for @outer (k in 0_u64..2_u64) {", "  for @inner (n in 0_u64..2_u64) {",
      "    set picked = &m^[second^];", "  }", "}"], "picked")]

#eval OwnFixture.expectEq "entries of a map's selection"
  (holders.map fun (names, made, x) => (lacks names (made ++ [s!"let seen = {x}^.len;", "return 0_u64;"]),
    (uses x).map fun use => (if names.contains "flag" then [false, true] else [false]).all fun flag =>
      judged names (made ++ use ++ ["return 0_u64;"]) flag == ("0", [])))
  (List.replicate 8 ([], List.replicate 5 true))

private def parameters : List (List String × List String × String) :=
  [(["es"], [], "es"), (["es"], ["let again = es;"], "again"),
   (["es", "more", "flag"], ["let picked = es;", "if flag {", "  set picked = more;", "}"], "picked"),
   (["es", "more"], ["let picked = es;", "for @each (k in 0_u64..2_u64) {", "  set picked = more;", "}"], "picked")]

#eval OwnFixture.expectEq "entries of parameters used"
  (parameters.map fun (names, made, x) => (uses x).map fun use =>
    [false, true].map fun flag => judged names (made ++ use ++ ["return 0_u64;"]) flag)
  (List.replicate 4 (List.replicate 5 (List.replicate 2 ("0", []))))

/-! ## Borrowed in an argument

`eff5-pos-one-selection-of-entries-passed-twice.wf` and
`share2-pos-entries-chosen-in-a-loop-over-a-local-set-through-self-call-one-object.wf`, whose
`main` passes `&t^[keys]`. Each argument has its own map, set and count. -/

#eval OwnFixture.expectEq "borrowed in an argument"
  ([(["m", "first"], "size(es: &m^[first^])"), (["maps", "spare"], "size(es: &maps[spare])"),
    (["m", "first", "second"], "both(es: &m^[first^], more: &m^[second^])"),
    (["m", "first", "second"], "both(es: &m^[second^], more: &m^[first^])")].map fun (names, call) =>
      judged names [s!"let seen = {call};", "return seen;"])
  [("2", []), ("2", []), ("1", []), ("2", [])]
#eval OwnFixture.expectEq "borrowed in an argument and written"
  (judged ["m", "first"] ["let seen = fill(es: &m^[first^]);", "return seen;"]) ("1", [])

/-! ## A key's bytes in a variable, and a key set outside a borrow

`share2-pos-entries-length-after-a-write-through-one-key.wf` and `op4-neg-a-map-read-by-a-key-set.wf`. -/

private def keyed (use : String) : List String := ["let before = &m^[first^];", use, "return 0_u64;"]

/-- The run's end, whether the selection is valid there, and whether the code has no step from the statement. -/
private def underKey (use : String) : String × Option Bool × Bool :=
  let names := ["m", "first", "key"]
  ((match sourceOf names (keyed use) with
    | some src => ending src (runOf src false)
    | none => "no program"), valid names (keyed use) "before" 0, noStepFrom names (keyed use) [1])

#eval OwnFixture.expectEq "an entry under a key a variable holds"
  (["set m^[key] = None<u8>();", "let held = m^[key];", "let under = &m^[key];"].map underKey)
  (List.replicate 3 ("0", some true, true))

#eval OwnFixture.expectEq "the reference to the entry under the key"
  (((sourceOf ["m", "first", "key"] (keyed "let under = &m^[key];")).bind fun src =>
    (last? (runOf src false)).bind fun m => m.store.root? (root "under" [1])) == some (.ref ((lent "table").entry [97, 98]))) true

#eval OwnFixture.expectEq "a map read by a key set" (underKey "let held = m^[first^];")
  ("entries selected outside a borrow", some true, true)

end SelectionPlacesTesting

namespace SelectionPlacesTesting

/-- Inspect the target made by the source act before the next statement.
The selected entries retain the projection of the map's root. -/
private def projectedSelection (write : Bool) : Option (Bool × Bool) := do
  let names := ["tables", "first", "i"]
  let body := ["let before = &tables^[i][first^];", "let length = &before^.len;"] ++
    (if write then ["set length^ = 0_u64;"] else []) ++ ["return length^;"]
  let src ← sourceOf names body
  let f := spec src
  let hasProjection ← (f.sym.transfers f.derives).findSome? fun (_, st, acts) => do
    let start ← st
    let pre := acts.takeWhile fun a => match a with | .entries .. => false | _ => true
    let rest := acts.drop pre.length
    let (act@(.entries x _ _ _ _ _)) :: _ := rest | none
    let after := (start.applyAll pre).perform act
    let [tg] := after.targetsOf after.nodes.length x | none
    return tg.projection.isSome && tg.projection == after.projectionOf tg.root
  return (hasProjection, (lacks names body).isEmpty)

#eval OwnFixture.expectEq "selection under a run parameter and a write to its readonly count"
  ([false, true].map projectedSelection) [some (true, true), some (true, false)]

end SelectionPlacesTesting
