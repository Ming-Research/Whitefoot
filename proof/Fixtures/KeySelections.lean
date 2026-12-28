import Fixtures.RowActsInstances
import Fixtures.MapMeasures
import Whitefoot.StateReadingProof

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

end KeySelections
