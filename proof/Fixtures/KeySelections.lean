import Fixtures.RowPrograms
import Whitefoot.RowAnswersPrefix
import Whitefoot.ConstructionReading
import Fixtures.RowActsInstances
import Fixtures.MapMeasures
import Fixtures.DeclaredPlaces
import Whitefoot.OpJudgments
import Whitefoot.StateReadingProof
import Whitefoot.TypingStatements
import Whitefoot.RowAnswersPrefix

/-!
# Selecting a map's entries from the source [OP-4, PRE-1]

The program is the conformance case itself, read from its file. Its first borrow
selects entries by a `KeySet` place, and its two writes each select the entry under
a byte string. Each is evaluated alone, over a store that holds its operands.
-/

namespace KeySelections

open Kernel Fixture

private def path : System.FilePath :=
  "../tests/conformance/cases/share2-pos-entries-length-reference-across-loop-rounds-one-object.wf"

private def act : ActId := ([], 0)
private def at_ (x : String) := Place.binding act x
private def names : Owned := OwnFixture.storage 2 2 0 [some (.int 8 false 97), some (.int 8 false 98)]

/-- `m` and `t` refer to one map, and `first` to a set of its own. -/
private def store (set : Prelude.KeySet) : Store :=
  [("table", Held.owned (.emptyMap 0)), ("keys", .owned set.owned), ("names", .owned names),
    ("m", .ref (at_ "table")), ("t", .ref (at_ "table")), ("first", .ref (at_ "keys"))].foldl
    (fun s x => s.setRoot (at_ x.1).root (some x.2)) ({ acts := [act] } : Store)

private def outcome (s : Store) (row : Row Unit) (want : Held) : String :=
  match execRow {} row s [] with
  | .stuck why => why
  | .ok t _ _ => if t.root? (at_ "result").root == some want then "selected" else "another selection"

private def keep (h : Held) : Row Unit := .write (at_ "result") h (.finish (.goto ()))

/-- The reader's answer at the case's map subscripts: by a set where the bracket
holds a place, else by a key's bytes. -/
private def params : RowParams :=
  { Fixture.params with
    key := fun _ s =>
      match s.kids with
      | [_, .node "atom" [.node "place" _], _] => some .set
      | [_, .node "atom" [.node "borrow_expr" _], _] => some .bytes
      | _ => none }

/-- `let before = &m^[first^];`, with the keys in the set's order. -/
private def selection (src : Source) (set : Prelude.KeySet) : String := Id.run do
  let some f := src.fn? "walk" | return "no function"
  let some (_, e) := (typedExprs f).find? fun x => x.1 == [1] && (borrowedOutright x.2).isSome | return "no borrow"
  let [atom] := e.kids | return "no atom"
  let table := at_ "table"
  return outcome (store set) (withAtom params src act (scopeAt f [1]) 60 atom keep)
    (.range table.keyedBase (set.keys.map table.entry) [at_ "keys"])

/-- The targets `t^[&names[..]]` of the two writes in `main`. -/
private def written (src : Source) : List String := Id.run do
  let some f := src.fn? "main" | return ["no function"]
  let targets := (typedExprs f).filter fun x => (x.2.tokens.map (·.text)).take 3 == ["t", "^", "["]
  return (targets.zip [[97], [98]]).map fun (x, key) =>
    match x.2.kids with
    | [.node "atom" [p]] =>
      outcome (store {}) (withPlace params src act [("t", "t"), ("names", "names")] 60 p fun q => keep q.borrowed)
        (.ref ((at_ "table").entry key))
    | _ => "no place"

#eval show IO Unit from do
  let bytes := (← IO.FS.readBinFile path).toList.map (·.toNat)
  let .derived tree _ := judgeRecord .source bytes | throw (IO.userError "the case does not parse")
  let src := readSource tree
  let sets := [{}, MapMeasures.oneKey, MapMeasures.twoKeys]
  OwnFixture.expectEq "entries under a key set, then under a byte string"
    (sets.map (selection src), written src) (List.replicate 3 "selected", List.replicate 2 "selected")

/-! ## The typing walk at a byte key

A missing byte kind still fails the walk even when the range itself is typed. -/

private def types : SourceTypes OwnFixture.T :=
  { literal := fun _ => none, truth := "bool", row := fun _ _ _ => none, construction := fun _ => none,
    runs := fun _ _ => none }

/-- For each of the two writes in `main`, whether the walk of its target's `t^` finds
no fault, and whether that of the whole target finds none, where `t` gives a reference
and the key's one byte a read of no kind. -/
private def followed (src : Source) : List (Bool × Bool) := Id.run do
  let some f := src.fn? "main" | return []
  let sound (p : Tree) : Bool :=
    let x := { types with literal := fun _ => some OwnFixture.cells.word }
    (Walk.place x OwnFixture.cells params src [("t", "t"), ("names", "names")] .start 60 p).sound [some .ref, none]
  return (typedExprs f).filterMap fun x =>
    match x.2.kids, (x.2.tokens.map (·.text)).take 3 with
    | [.node "atom" [p]], ["t", "^", "["] => some (sound (.node "place" p.kids.dropLast), sound p)
    | _, _ => none

#eval show IO Unit from do
  let bytes := (← IO.FS.readBinFile path).toList.map (·.toNat)
  let .derived tree _ := judgeRecord .source bytes | throw (IO.userError "the case does not parse")
  OwnFixture.expectEq "the walks of a map and of its entry under a key's bytes"
    (followed (readSource tree)) (List.replicate 2 (true, false))

/-- A read that the tape gives no kind may give any
value, and a row that takes it for a key's byte then stops for a reason of typing. So
over such a tape `TypedRowsEnd` would be false of a walk that went past the bytes. -/
theorem key_byte_unfollowed {T P : Type} [DecidableEq T] (tc : TypeCells T) (tape : Tape T) (p : Place)
    (ps : List Place) (k : Prelude.MapKey → Row P) :
    ¬ Kernel.Goes tc (none :: tape) (Row.readKeyBytes (p :: ps) k) := by
  intro goes
  simp only [Row.readKeyBytes] at goes
  cases goes with
  | read _ _ _ _ next =>
    have stop : Kernel.Goes tc tape (.outside "a key element must be owned" : Row P) := next (.ref p []) trivial
    cases stop with
    | outside _ _ owner => exact owner (by decide +kernel)

/-! ## The reads of a saved byte key [OP-4] -/

private def savedKeyTape (n : Nat) : Tape OwnFixture.T :=
  let b : Body OwnFixture.T := { params := [("key", "bytes", .ref)], syms := [(0, "key")] }
  let c := ctxAt OwnFixture.cells (fun _ _ => false) b 0
  tapeOf c (fun _ => some false) (keyAccesses ⟨fun _ => n, false⟩ b {} 0)

#eval OwnFixture.expectEq "every byte of a saved key has a kind"
  ([0, 1, 2].map fun n => ((savedKeyTape n).drop 1).map Option.isSome)
  [[], [true], [true, true]]

#eval OwnFixture.expectEq "the saved key's binding is read once even for an empty key"
  ([0, 1, 2].map fun n => decide (savedKeyTape n =
    some (.run false) :: List.replicate n (some .keyByte))) [true, true, true]

example : ¬ Kind.admitsAt OwnFixture.cells ((savedKeyTape 1)[1]?.join)
    (.owned (.int 64 false 97)) := by
  change ¬ (false = true)
  decide

/-- The tape of an empty key admits a holder of one byte too. The continuation
then needs one read past the end of that tape. -/
theorem saved_width (map holder base p : Place) :
    ¬ Goes OwnFixture.cells (savedKeyTape 0)
      (.read holder fun h => Row.mapEntry (.ref map []) h keep) := by
  change ¬ Goes OwnFixture.cells [some (.run false)] _
  intro follows
  cases follows with
  | read _ _ _ _ next =>
    have admitted : (Kind.run false).admits OwnFixture.cells (.range base.run [p] []) :=
      ⟨rfl, by
        change fitsTy OwnFixture.cells OwnFixture.cells.word (.int 64 false 1) = true
        decide +kernel⟩
    have missing := next (.range base.run [p] []) admitted
    simp only [Row.mapEntry, Row.readKeyBytes] at missing
    cases missing

/-- A direct slice can change width without any read of a range binding.
Here only the upper endpoint is read, and both 0 and 1 have its type. -/
theorem direct_width (map base p upper : Place) :
    ¬ Goes OwnFixture.cells [some (.value OwnFixture.cells.word)]
      (.read upper fun hi =>
        withRun none (.range base.run [p] []) (.owned (.int 64 false 0)) hi fun h =>
          Row.mapEntry (.ref map []) h keep) := by
  intro follows
  cases follows with
  | read _ _ _ _ next =>
    have admitted : (Kind.value OwnFixture.cells.word).admits OwnFixture.cells (.owned (.int 64 false 1)) := by
      change fitsTy OwnFixture.cells OwnFixture.cells.word (.int 64 false 1) = true
      decide +kernel
    have missing := next (.owned (.int 64 false 1)) admitted
    simp [withRun, Row.mapEntry, Row.readKeyBytes] at missing
    cases missing

/-- An empty key leaves no boundary in a machine row. A following byte
read could equally well have been part of the key. -/
theorem adjacent_keys {P : Type} (p : Place) (k : Prelude.MapKey → Row P) :
    Row.readKeyBytes [] (fun _ => Row.readKeyBytes [p] k) =
      Row.readKeyBytes [p] (fun bs => Row.readKeyBytes [] (fun _ => k bs)) := rfl

/-- Identical operand trees still have separate captures. Swapping the
two widths in `adjacent_keys` fails already at the first formation. -/
example (pt : SourcePt) (a : Tree) (b : RunBase) (p : Place) :
    let captures := [(Sym.at 0, pt.pos, pt.phase, a), (Sym.at 1, pt.pos, pt.phase, a)]
    let ranges := fun i : Sym => some (Held.range b (if i = .at 0 then [] else [p]) [])
    let widths := fun i : Sym => if i = .at 0 then 0 else 1
    let first : KeyFormation := ⟨pt, 0, a, b, [], []⟩
    let second : KeyFormation := ⟨pt, 1, a, b, [p], []⟩
    first.aligned captures ranges widths ∧ second.aligned captures ranges widths ∧
      ¬ first.aligned captures ranges sourceWidths ∧
      ¬ first.aligned captures ranges (fun i => if i = .at 0 then 1 else 0) ∧
      ¬ second.aligned captures (fun _ => some (.range b [] [])) widths := by
  refine ⟨⟨.at 0, rfl, rfl, rfl⟩, ⟨.at 1, rfl, rfl, rfl⟩, ?_, ?_, ?_⟩
  · rintro ⟨_, _, _, h⟩
    cases h
  · rintro ⟨i, eq, _, h⟩
    change some (Sym.at 0, pt.pos, pt.phase, a) = some (i, pt.pos, pt.phase, a) at eq
    cases eq
    cases h
  · rintro ⟨_, _, h, _⟩
    cases h

/-- A stopped read need not have reached the second byte. The place,
order and number of the accesses it did reach are fixed. -/
example (pt : SourcePt) (a : Tree) (p q : Place) (apart : p ≠ q) :
    let block : KeyFormation := ⟨pt, 0, a, p.run, [p, q], []⟩
    let read := fun z => ({ kind := .read, place := z } : Access)
    block.prefixReads {} [read p] ∧
      ¬ block.prefixReads {} [read q] ∧
      ¬ block.prefixReads {} [read p, read q, read p] := by
  refine ⟨rfl, ?_, ?_⟩
  · intro eq
    change [({ kind := .read, place := q } : Access)] = [{ kind := .read, place := p }] at eq
    exact apart (congrArg Access.place (List.cons.inj eq).1).symm
  · intro eq
    exact (by decide : ¬ 3 ≤ 2) (KeyFormation.prefix_bound eq)

/-- The flat sequence alone cannot distinguish these schedules. Replaying
the two operands rejects the swapped widths before the following read. -/
example (pt : SourcePt) (a : Tree) (p : Place) :
    let sites : List KeySite :=
      [⟨a, 0, fun _ => .finish (.goto (.range p.run []))⟩,
       ⟨a, 1, fun _ => .finish (.goto (.range p.run [p]))⟩]
    let tape : Tape OwnFixture.T := [some .keyByte, some .keyByte, some .ref]
    let flat : Tape OwnFixture.T := [some .keyByte, some .ref]
    expandBlocks tape [0, 1] = some flat ∧ expandBlocks tape [1, 0] = some flat ∧
      expandBlocks tape [1] = none ∧ expandBlocks tape [0, 1, 0] = none ∧
      ¬ KeyExpansion pt act sites [] tape flat [1, 0] := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro exp
  have width := exp.reached 0 ⟨pt, 0, a, p.run, [], []⟩ List.mem_cons_self
  cases width

/-- The two separate judgments for reads and row ends do not by themselves
check that an empty key was assigned zero reads. -/
theorem empty_with_surplus (r : StrandReach) (s : Store) :
    let row : Row Unit := Row.readKeyBytes [] fun _ => .finish (.goto ())
    let tape : Tape OwnFixture.T := [some .keyByte]
    Goes OwnFixture.cells tape row ∧ RowAnswers OwnFixture.cells r row tape s :=
  ⟨.finish _ _, True.intro⟩

/-! ## Where the map and the set lie

Each program is one borrow. `s` is a struct of a map and a set, `held` a reference
to another map that already carries a key set, `kept` a reference to a set that
carries another, and `twin` holds the keys of the set in `s`. The expected order
of the key sets is the map's, those the set is reached with, and the set itself. -/

private def pairStore (set : Prelude.KeySet) : Store :=
  [("s", Held.owned (.agg false 0 (Parts.ofList [some (.emptyMap 0), some set.owned]))), ("table", .owned (.emptyMap 0)),
    ("twin", .owned set.owned), ("a", .owned ({} : Prelude.KeySet).owned), ("b", .owned ({} : Prelude.KeySet).owned),
    ("bad", .owned (.int 64 false 3)), ("p", .ref (at_ "s")), ("held", .ref (at_ "table") [at_ "a"]),
    ("kept", .ref ((at_ "s").below [1]) [at_ "b"]), ("again", .ref ((at_ "s").below [1])),
    ("far", .ref (at_ "nowhere"))].foldl
    (fun s x => s.setRoot (at_ x.1).root (some x.2)) ({ acts := [act] } : Store)

/-- The fields of `s`, whose type the fixture's reading does not have. -/
private def paired : RowParams :=
  { params with
    step := fun _ s => match s.tokens.map (·.text) with
      | [".", "users"] => some 0
      | [".", "chosen"] => some 1
      | _ => none }

private def names_ : List (String × String) :=
  ["s", "table", "twin", "a", "b", "bad", "p", "held", "kept", "again", "far"].map fun x => (x, x)

/-- The expression on the right of a one-line binding. -/
private def expressionOf (text : String) : Option (Source × Tree) := do
  let src := readSource (← DeclaredPlaces.treeOf s!"fn main() -> result: u64 pure \{\n  let x = {text};\n  return 0_u64;\n}\n")
  let f ← src.fn? "main"
  let rhs ← (← stmtAt f.body [0]).stmt.kids.find? (·.prod == "ordinary_let_rhs")
  let expr ← rhs.kids.find? (·.prod == "expr")
  return (src, expr)

private def atomOf (text : String) : Option (Source × Tree) := do
  let (src, expr) ← expressionOf text
  let [atom] := expr.kids | none
  return (src, atom)

/-- A key takes one block on the source tape. Check success and the exact
suffix, since a walk that stops early can also be sound. -/
private def walksKey (text : String) (input : Tape OwnFixture.T) : Bool := Id.run do
  let some (src, atom) := atomOf text | return false
  let [p] := atom.kids | return false
  let prm := { params with key := fun _ _ => some .bytes }
  let x := { types with literal := fun _ => some OwnFixture.cells.word }
  let scope := ["t", "names", "key", "hi"].map fun n => (n, n)
  let suffix : Tape OwnFixture.T := [some (.value "bool")]
  match Walk.run (Walk.place x OwnFixture.cells prm src scope .start 60 p) (some .ref :: input ++ suffix) with
  | .ok (_, rest) => decide (rest = suffix)
  | .error _ => false

#eval OwnFixture.expectEq "one byte-key block per occurrence, even for an empty slice"
  [walksKey "t^[key]" (savedKeyTape 1),
   walksKey "t^[&names[0_u64..0_u64]]" [some .keyByte],
   walksKey "t^[&names[0_u64..2_u64]]" [some .keyByte],
   walksKey "t^[&names[0_u64..hi]]" [some (.value OwnFixture.cells.word), some .keyByte],
   walksKey "t^[key]" (savedKeyTape 0),
   walksKey "t^[key]" (savedKeyTape 2),
   walksKey "t^[key]" [some (.run true), some .keyByte],
   walksKey "t^[&names[0_u64..1_u64]]" (savedKeyTape 1),
   walksKey "t^[&names[0_u64..1_u64]]" [none]]
  [true, true, true, true, false, false, false, false, false]

/-- Use the atom recorded by the real walk. Both the saved range and the
direct upper endpoint can change width without changing the walk. -/
private def replayKey (text : String) (input : Tape OwnFixture.T) (answers : List Held) :
    Option (Nat × Nat × Nat) := do
  let (src, atom) ← atomOf text
  let [p] := atom.kids | none
  let prm := { params with key := fun _ _ => some .bytes }
  let x := { types with literal := fun _ => some OwnFixture.cells.word }
  let scope := ["t", "names", "key", "hi"].map fun n => (n, n)
  let walk := Walk.place x OwnFixture.cells prm src scope .start 60 p
  let sites := Walk.sites walk (some .ref :: input)
  let [(n, block)] := KeySite.formations { fn := "main", pos := [0] } act
    (.ref (at_ "table") :: answers) sites [] | none
  return (n, block.ordinal, block.places.length)

#eval OwnFixture.expectEq "source occurrences use the range supplied at this prefix"
  (let direct := replayKey "t^[&names[0_u64..hi]]" [some (.value OwnFixture.cells.word), some .keyByte]
   let saved := replayKey "t^[key]" (savedKeyTape 1)
   [direct [], direct [.owned (.int 64 false 0)], direct [.owned (.int 64 false 2)],
    saved [], saved [.range (at_ "names").run []], saved [.range (at_ "names").run [at_ "a", at_ "b"]],
    replayKey "t^[&names[0_u64..0_u64]]" [some .keyByte] []])
  [none, some (2, 0, 0), some (2, 0, 2), none, some (2, 0, 0), some (2, 0, 2), some (1, 0, 0)]

/-- A successful read of the run is not yet a successful subscript.
The direct empty key takes no more inputs, so the count of answers alone
cannot tell whether the first subscript reached its continuation. -/
private def afterIndex (ps : List Place) : Option (Bool × Nat × Nat) := do
  let (src, atom) ← atomOf "maps^[0_u64][&names[0_u64..0_u64]]"
  let [p] := atom.kids | none
  let scope := [("maps", "maps"), ("names", "names")]
  let x := { types with literal := fun _ => some OwnFixture.cells.word }
  let tape : Tape OwnFixture.T := [some (.run false), some .keyByte]
  let walk := Walk.place x OwnFixture.cells params src scope .start 60 p
  let .ok (_, []) := Walk.run walk tape | none
  let sites := Walk.sites walk tape
  let s := (store {}).setRoot (at_ "maps").root (some (.range (at_ "table").run ps))
  let row : Row Unit := withPlace params src act scope 60 p fun _ => .finish (.goto ())
  let reached ← match execRow {} row s [] with
    | .ok .. => some true
    | .stuck "a subscript past the elements of a range reference" => some false
    | _ => none
  let answers := (Row.keyInputs {} row s).map Prod.snd
  let blocks := KeySite.formations { fn := "main", pos := [0] } act answers sites []
  return (reached, answers.length, blocks.length)

#eval OwnFixture.expectEq "a stopped index does not reach the next empty key"
  [afterIndex [], afterIndex [at_ "table"]]
  [some (false, 1, 0), some (true, 1, 1)]

/-- Both selections are empty. The inner one occurs inside the
outer operand and must wait for the outer base to be available. -/
private def nestedAfterIndex (ps : List Place) : Option (Bool × Nat × List (Nat × Nat)) := do
  let (src, atom) ← atomOf "maps^[0_u64][&inner[&names[0_u64..0_u64]].Some.value[0_u64..0_u64]]"
  let [p] := atom.kids | none
  let scope := ["maps", "names", "inner"].map fun x => (x, x)
  let prm := { params with step := fun _ _ => some 0 }
  let x := { types with literal := fun _ => some OwnFixture.cells.word }
  let tape : Tape OwnFixture.T := [some (.run false), some .keyByte, some .keyByte]
  let walk := Walk.place x OwnFixture.cells prm src scope .start 60 p
  let .ok (_, []) := Walk.run walk tape | none
  let s := (store {}).setRoot (at_ "maps").root (some (.range (at_ "table").run ps))
  let row : Row Unit := withPlace prm src act scope 60 p fun _ => .finish (.goto ())
  let reached ← match execRow {} row s [] with
    | .ok .. => some true
    | .stuck "a subscript past the elements of a range reference" => some false
    | _ => none
  let answers := (Row.keyInputs {} row s).map Prod.snd
  let blocks := KeySite.formations { fn := "main", pos := [0] } act answers (Walk.sites walk tape) []
  return (reached, answers.length, blocks.map fun (_, b) => (b.ordinal, b.places.length))

#eval OwnFixture.expectEq "an outer index gates empty keys inside its operand"
  [nestedAfterIndex [], nestedAfterIndex [at_ "table"]]
  [some (false, 1, []), some (true, 1, [(0, 0), (1, 0)])]

/-- The first borrow can also stop before a different argument. The
second argument needs no inputs to reach its empty key. -/
private def afterArgument (ps : List Place) : Option (Bool × Nat × Nat) := do
  let (src, .node "call" kids) ← atomOf "use_both(left: &maps^[0_u64], right: &table[&names[0_u64..0_u64]])"
    | none
  let [(_, left), (_, right)] := callArgs kids | none
  let scope := ["maps", "table", "names"].map fun x => (x, x)
  let x := { types with literal := fun _ => some OwnFixture.cells.word }
  let tape : Tape OwnFixture.T := [some (.run false), some .keyByte]
  let walk := Walk.atoms x OwnFixture.cells params src scope .start 60 [left, right]
  let .ok (_, []) := Walk.run walk tape | none
  let s := (store {}).setRoot (at_ "maps").root (some (.range (at_ "table").run ps))
  let row : Row Unit := withAtoms params src act scope 60 [left, right] fun _ => .finish (.goto ())
  let reached ← match execRow {} row s [] with
    | .ok .. => some true
    | .stuck "a subscript past the elements of a range reference" => some false
    | _ => none
  let answers := (Row.keyInputs {} row s).map Prod.snd
  let blocks := KeySite.formations { fn := "main", pos := [0] } act answers (Walk.sites walk tape) []
  return (reached, answers.length, blocks.length)

#eval OwnFixture.expectEq "a stopped borrow does not reach an empty key in the next argument"
  [afterArgument [], afterArgument [at_ "other"]]
  [some (false, 1, 0), some (true, 1, 1)]

/-- Isolate the evaluation order of an assignment, up to reaching
its target. Neither the division nor the empty key needs a read. -/
private def afterDivision (divisor : Nat) : Option (Bool × Nat × Nat) := do
  let (src, e) ← expressionOf s!"1_u64 / {divisor}_u64"
  let (_, atom) ← atomOf "table[&names[0_u64..0_u64]]"
  let [p] := atom.kids | none
  let scope := [("table", "table"), ("names", "names")]
  let x := { types with
    literal := fun _ => some OwnFixture.cells.word
    row := fun op _ _ => if op == "/" then some OwnFixture.cells.word else none }
  let tape : Tape OwnFixture.T := [some .keyByte]
  let walk := Walk.evalThen x OwnFixture.cells params src scope "main" 60 e fun before _ =>
    Walk.place x OwnFixture.cells params src scope before 60 p
  let .ok (_, []) := Walk.run walk tape | none
  let row : Row Unit := withExpr params src act scope 60 e fun _ =>
    withPlace params src act scope 60 p fun _ => .finish (.goto ())
  let reached ← match execRow {} row (store {}) [] with
    | .ok .. => some true
    | .stuck why => if why == domainFailureText "/" then some false else none
  let answers := (Row.keyInputs {} row (store {})).map Prod.snd
  let blocks := KeySite.formations { fn := "main", pos := [0] } act answers (Walk.sites walk tape) []
  return (reached, answers.length, blocks.length)

#eval OwnFixture.expectEq "a failed division does not form an empty key in its continuation"
  [afterDivision 0, afterDivision 1] [some (false, 0, 0), some (true, 0, 1)]

/-- Observe the selected entry in the continuation itself. An index stop
prevents replay from reaching the empty key. -/
private def indexedKey (maps : List Place) (upper : Option Nat) :
    Option (Option Place × Nat × List Nat) := do
  let text := if upper.isSome then "maps^[0_u64][&names[0_u64..hi]]"
              else "maps^[0_u64][&names[0_u64..0_u64]]"
  let (src, atom) ← atomOf text
  let [place] := atom.kids | none
  let scope := ["maps", "names", "hi"].map fun n => (n, n)
  let word := OwnFixture.cells.word
  let x := { types with literal := fun _ => some word }
  let walk := Walk.place x OwnFixture.cells params src scope .start 60 place
  let tape : Tape OwnFixture.T := [some (.run false)] ++ upper.toList.map (fun _ => some (.value word)) ++ [some .keyByte]
  let .ok (_, []) := Walk.run walk tape | none
  let s := (store {}).setRoot (at_ "maps").root (some (.range (at_ "table").run maps))
  let s := s.setRoot (at_ "hi").root (some (.owned (.int 64 false (upper.getD 0))))
  let row : Row Place := withPlace params src act scope 60 place fun p => .finish (.goto p.place)
  let selected ← match execRow {} row s [] with
    | .ok _ _ (.goto p) => some (some p)
    | .stuck "a subscript past the elements of a range reference" => some none
    | _ => none
  let inputs := Row.keyInputs {} row s
  let replay := KeySite.formations { fn := "main", pos := [0] } act
    (inputs.map Prod.snd) (Walk.sites walk tape) []
  return (selected, inputs.length, replay.map fun pair => pair.2.places.length)

#guard
  (let one := indexedKey [at_ "table"]
   [indexedKey [] none, one none, one (some 0), one (some 2)]) ==
  [some (none, 1, []), some (some ((at_ "table").entry []), 1, [0]),
   some (some ((at_ "table").entry []), 2, [0]), some (some ((at_ "table").entry [97, 98]), 4, [2])]

/-- The blocks of a place whose walk goes to the end of its tape: the offset,
the ordinal and the width of each key the answers reach. -/
private def reachedKeys (text : String) (tape : Tape OwnFixture.T) (answers : List Held) :
    Option (List (Nat × Nat × Nat)) := do
  let (src, atom) ← atomOf text
  let [p] := atom.kids | none
  let prm := { params with step := fun _ _ => some 0 }
  let x := { types with literal := fun _ => some OwnFixture.cells.word }
  let scope := ["t", "u", "names", "low", "rows"].map fun n => (n, n)
  let walk := Walk.place x OwnFixture.cells prm src scope .start 60 p
  let .ok (_, []) := Walk.run walk tape | none
  return (KeySite.formations { fn := "main", pos := [0] } act answers (Walk.sites walk tape) []).map
    fun (n, b) => (n, b.ordinal, b.places.length)

/- A key can stand in the second endpoint of another key's run, and in the index
by which that run's base is reached through a range reference. The outer key is
then formed from every answer before it: the first endpoint or the range
reference, the inner key's byte and the word the inner entry holds. -/
#eval OwnFixture.expectEq "a key inside another key's second endpoint and inside its base's index"
  (let word : Option (Kind OwnFixture.T) := some (.value OwnFixture.cells.word)
   let table := Held.ref (at_ "table")
   let byte := Held.owned (.int 8 false 97)
   let endpoint := reachedKeys "t^[&names[low..u^[&names[0_u64..1_u64]].Some.value]]"
     [some .ref, word, some .ref, some .keyByte, word, some .keyByte]
   let index := reachedKeys "t^[&rows^[u^[&names[0_u64..1_u64]].Some.value][0_u64..1_u64]]"
     [some .ref, some (.run false), some .ref, some .keyByte, word, some .keyByte]
   let rows := Held.range (at_ "names").run [at_ "a", at_ "b"]
   [endpoint [table, .owned (.int 64 false 0), table, byte, .owned (.int 64 false 2)],
    endpoint [table, .owned (.int 64 false 1), table, byte, .owned (.int 64 false 2)],
    endpoint [table, .owned (.int 64 false 0), table, byte],
    index [table, rows, table, byte, .owned (.int 64 false 1)],
    index [table, rows, table, byte, .owned (.int 64 false 2)]])
  [some [(3, 0, 1), (5, 1, 2)], some [(3, 0, 1), (5, 1, 1)], some [(3, 0, 1)],
   some [(3, 0, 1), (5, 1, 1)], some [(3, 0, 1)]]

private def ran (set : Prelude.KeySet) (text : String) : Option (Row Unit × RowResult Unit) := do
  let (src, atom) ← atomOf text
  let row := withAtom paired src act names_ 60 atom keep
  return (row, execRow {} row (pairStore set) [])

/-- What fails of a borrow that is to select the entries of the map at `map` in the
order of the set's keys, with these key sets in this order, reading the set at
`by_` once and last. -/
private def selects (text : String) (map by_ : Place) (keys : List Place) : List String :=
  [{}, MapMeasures.oneKey, MapMeasures.twoKeys].filterMap fun set =>
    match ran set text with
    | none => some "no program"
    | some (_, .stuck why) => some why
    | some (_, .ok t evs _) =>
      let accesses := RowEvent.accesses evs
      let sets := (accesses.filter (·.kind == .read)).map (·.place)
      if t.root? (at_ "result").root != some (.range map.keyedBase (set.keys.map map.entry) keys) then some "another selection"
      else if sets.getLast? != some by_ || (sets.filter (· == by_)).length != 1 then some "another reading of the set"
      else none

private def stops (text : String) : String :=
  match ran MapMeasures.oneKey text with
  | some (_, .stuck why) => why
  | some _ => "no stop"
  | none => "no program"

private def users := (at_ "s").below [0]
private def chosen := (at_ "s").below [1]

#eval OwnFixture.expectEq "selections by the places of the map and the set"
  [selects "&s.users[s.chosen]" users chosen [chosen], selects "&p^.users[p^.chosen]" users chosen [chosen],
   selects "&held^[s.chosen]" (at_ "table") chosen [at_ "a", chosen],
   selects "&s.users[kept^]" users chosen [at_ "b", chosen], selects "&s.users[again^]" users chosen [chosen],
   selects "&held^[kept^]" (at_ "table") chosen [at_ "a", at_ "b", chosen],
   selects "&held^[twin]" (at_ "table") (at_ "twin") [at_ "a", at_ "twin"]] (List.replicate 7 [])

-- The check tells a missing part, another order and an equal set apart, also of no entries.
#eval OwnFixture.expectEq "selections with other key sets"
  ([[at_ "b", chosen], [at_ "a", chosen], [at_ "a", at_ "b"], [at_ "b", at_ "a", chosen], [at_ "a", at_ "b", at_ "twin"]].map
    fun keys => selects "&held^[kept^]" (at_ "table") chosen keys)
  (List.replicate 5 (List.replicate 3 "another selection"))

/-! ## What stops a selection

The map's place is evaluated before the set's, so where neither can be, the map's
stops the row. -/

#eval OwnFixture.expectEq "stops"
  (["&table^[s.none]", "&s.none[table^]", "&s.users[s.none]", "&s.users[far^]", "&s.users[bad]", "s.users[s.chosen]",
    "&s.users[s.chosen][0_u64]"].map stops)
  ["a referent step of a value that is no reference", "a field place waits for part L4",
   "a field place waits for part L4", "a read of a place that does not exist, holds no value or does not admit it",
   "the selecting key set is malformed", "entries selected outside a borrow", "entries selected outside a borrow"]

/-! ## The types at a bracket [OP-4] -/

private def judged (base offset : Ty) (use : SubscriptUse) : Verdict :=
  judgeOp4 (Inventory.of []) (fun _ => .derived)
    { base, offset, use, offsetTerm := .name "i", baseTerm := .name "m" }

private def map := Ty.prelude "ConcurrentHashMap" [Ty.u8]
private def array := Ty.prelude "Array" [Ty.u8] [.lit 2]

#guard (judged map keySetTy .borrowPlace).accepts && (judged map byteRunTy .other).accepts && (judged array Ty.u64 .other).accepts
-- A key set outside the end of a borrow, an integer of a map, and a key set or a byte key of an array.
#guard [judged map keySetTy .other, judged map Ty.u64 .other, judged map Ty.u64 .borrowPlace, judged array keySetTy .borrowPlace,
    judged array byteRunTy .other].all fun v =>
  match v with
  | .reject "OP-4" _ "offset" _ _ => true
  | _ => false

end KeySelections

namespace Probe.KeyPrefixes
open Kernel hiding Cell
open Probe.TypedRows

-- A synthetic dispatch with a nonempty key after a potentially failing index.
private def items : List CTree := lit% CTree.ofTreeList (judgedItems (linesBytes [
      "fn main() -> result: u64 pure {",
      "  let maps = 1_u8;",
      "  let names = 2_u8;",
      "  match maps^[0_u64][&names[0_u64..1_u64]] {",
      "    else => { }",
      "  }",
      "  return 0_u64;",
      "}"]))
def code : SiteCode :=
  ⟨{ source := readSource (.node "program" (CTree.toTreeList items))
     params := { prm with
       subscript := Fixture.params.subscript
       key := fun _ s => match s.kids with
         | [_, .node "atom" [.node "borrow_expr" _], _] => some .bytes
         | _ => none } }, []⟩
def a : ActId := ([],0)
def pt : SourcePt := {fn := "main",pos := [2]}
private def mapP := Place.binding a "map"
def srcTape : Tape Cell := [some (.run false), some .keyByte, some (.value .byte)]
private def walk := operandWalk types cells code pt
private def sites := Walk.sites walk srcTape
private def ret (v : Option Place × Held) : Row SourcePt := .finish (.tail pt [("v",v.2)] [])
private def row := sourceOperand code pt a ret
private def store (maps : List Place) (v : Owned) : Store :=
  let s : Store := {acts := [a]}
  let s := s.setRoot (Place.binding a (binderName "maps" [0])).root (some (.range mapP.run maps))
  let s := s.setRoot (Place.binding a (binderName "names" [1])).root (some (.owned (OwnFixture.storage 1 1 0 [some v])))
  s.setRoot mapP.root (some (.owned (.emptyMap 0)))
private def good := Owned.int 8 false 97
private def bad := Owned.int 64 false 97
private def inputs (s : Store) := row.keyInputs {} s
private def widths (s : Store) :=
  (KeySite.formations pt a ((inputs s).map Prod.snd) sites []).map (·.2.places.length)

#guard match Walk.run walk srcTape with
  | .ok (.value .byte, []) => true
  | _ => false
#guard match execRow {} row (store [] bad) [] with
  | .stuck why => why == "a subscript past the elements of a range reference"
  | _ => false
#guard widths (store [] bad) == []
#guard (inputs (store [] bad)).length == 1
#guard match execRow {} row (store [mapP] bad) [] with
  | .stuck why => why == "a key element must be a byte" && stuckOwner why == some .typing
  | _ => false
#guard widths (store [mapP] bad) == [1]
#guard (inputs (store [mapP] bad)).length == 2
#guard (inputs (store [mapP] good)).length >= 2


/-- Replay just the atom as a control, past the one answer the index has
already supplied, so this replay can select a byte even when the index failed. -/
private def isolated : List KeySite :=
  sites.map fun site => { site with
    evaluate := fun act => .read mapP fun _ => withAtom code.base.params code.base.source act
      [("names", binderName "names" [1])] 60 site.operand fun h => .finish (.goto h) }

-- The site that replays only the atom is not a prefix of the journal for
-- this place. They disagree on the answer after which the index stops.
example : ¬ (isolated <+: sites) := by
  intro pre
  let forms := fun site : KeySite => (KeySite.replay (site.evaluate a) [.range mapP.run []]).isSome
  have h := pre.map forms
  have old : isolated.map forms = [true] := by kernel_rfl
  have actual : sites.map forms = [false] := by kernel_rfl
  rw [old, actual] at h
  have bad := h.subset (List.mem_singleton_self _)
  simp at bad

private def oldWidths :=
  (KeySite.formations pt a ((inputs (store [] bad)).map Prod.snd) isolated []).map (·.2.places.length)

private def flat : Tape Cell := [some (.run false), some (.value .byte)]
example : expandBlocks srcTape [0] = some flat := rfl
theorem stoppedWidth : ¬ KeyExpansion pt a isolated (inputs (store [] bad)) srcTape flat [0] := by
  intro h
  have one : oldWidths = [1] := by kernel_rfl
  have mem : 1 ∈ oldWidths := by rw [one]; simp
  obtain ⟨⟨n,b⟩,inList,length⟩ := List.mem_map.mp mem
  have e := h.reached n b inList
  change b.places.length = 1 at length
  rw [length] at e
  cases ix : b.ordinal <;> simp [ix] at e

-- The first bad byte fails the answer premise.
example : ¬ RowAnswers cells {} row srcTape (store [mapP] bad) := by
  intro h
  have g := RowProgress.acceptsRow h
  have vals : ((inputs (store [mapP] bad)).map Prod.snd) =
      [.range mapP.run [mapP], .owned bad] := by kernel_rfl
  change RowProgress.Accepts cells srcTape ((inputs (store [mapP] bad)).map Prod.snd) at g
  rw [vals] at g
  cases g.2.1

-- Production row inputs have no key classification yet.
example (b : ReadProgram.Built) (o : ReadProgram.Outer) (sel : ReadProgram.Selected) (s : Tree) :
    (ReadProgram.rowInputs b o sel).key b.source s = none := rfl

-- The forced (but never read) extra byte does not make the premises impossible.
theorem isolatedOK :
    KeyExpansion pt a isolated (inputs (store [] bad)) srcTape srcTape [1] ∧
    RowAnswers cells {} row srcTape (store [] bad) := by
  refine ⟨⟨rfl,?_⟩,?_⟩
  · let found := KeySite.formations pt a ((inputs (store [] bad)).map Prod.snd) isolated []
    let summary := fun x : Nat × KeyFormation => (x.2.ordinal,x.2.places.length)
    have one : found.map summary = [(0,1)] := by kernel_rfl
    intro n b h
    have mem : summary (n,b) ∈ found.map summary := List.mem_map_of_mem h
    rw [one,List.mem_singleton] at mem
    change (b.ordinal,b.places.length) = (0,1) at mem
    rw [(Prod.mk.inj mem).1,(Prod.mk.inj mem).2]
    rfl
  · intro h _ got
    have e : some (Held.range mapP.run []) = some h := got
    cases e
    exact ⟨⟨rfl,rfl⟩,trivial⟩

/-- Neither choice of width for an unreached occurrence constrains the
actual prefix. Once the index succeeds, the selected byte is compulsory. -/
theorem stoppedPrefix :
    KeyExpansion pt a sites (inputs (store [] bad)) srcTape flat [0] ∧
    RowAnswers cells {} row flat (store [] bad) := by
  refine ⟨⟨rfl, ?_⟩, ?_⟩
  · have empty : widths (store [] bad) = [] := by kernel_rfl
    intro n b h
    have mem : b.places.length ∈ widths (store [] bad) :=
      List.mem_map.mpr ⟨(n, b), h, rfl⟩
    rw [empty] at mem
    cases mem
  · intro h _ got
    have e : some (Held.range mapP.run []) = some h := got
    cases e
    exact ⟨⟨rfl,rfl⟩,trivial⟩

theorem stoppedOK :
    KeyExpansion pt a sites (inputs (store [] bad)) srcTape srcTape [1] ∧
    RowAnswers cells {} row srcTape (store [] bad) := by
  refine ⟨⟨rfl, ?_⟩, isolatedOK.2⟩
  have empty : widths (store [] bad) = [] := by kernel_rfl
  intro n b h
  have mem : b.places.length ∈ widths (store [] bad) :=
    List.mem_map.mpr ⟨(n, b), h, rfl⟩
  rw [empty] at mem
  cases mem

end Probe.KeyPrefixes
