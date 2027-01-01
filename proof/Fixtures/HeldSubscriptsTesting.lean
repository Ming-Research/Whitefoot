import Fixtures.DeclaredPlaces
import Fixtures.Calls
import Whitefoot.ArgumentOffsets

/-!
# A run of a run beside a part that the statement moves (#2161)

A statement that moves a part of a binding is two rows [WIN-3]: the first evaluates the
operands that read the binding, and the second goes on from the held values. Here each
subscript and endpoint is a field of the binding whose part moves. A value operand is
evaluated in the first row whole. The arguments of a started call are of this kind, as each
parameter of its callee is a value parameter [WAIT-3], so what acceptance asks of the acts
before a start (`State.temporariesKept`) refuses none of these programs.

An ordinary call that borrows an element or a run of a run is one of them too, though the
move of a held subscript comes between the run and the act that divides it
(`Act.divides`): the run is of another binding (`State.nextFormed`). With the run's own
binding moved there instead, the act that divides it is refused. The run can also be of
what a parameter refers to, or of a run a variable holds.
-/

namespace HeldSubscriptsTesting

open Kernel Fixture DeclaredPlaces

def decls : String := "nocopy struct Token {\n  number: u64;\n  mark: u64;\n}\n\n" ++
  "nocopy struct Slot {\n  lo: u64;\n  hi: u64;\n  k: u64;\n  top: u64;\n  token: Token;\n}\n\n" ++
  "fn look(at: &u64, token: Token) -> made: u64 reads(at) {\n  return at^ +wrap token.number;\n}\n\n" ++
  "fn peek(run: &[u64], token: Token) -> made: u64 reads(run) {\n  return run^.len +wrap token.number;\n}\n\n" ++
  "fn take(x: u64, token: Token) -> made: u64 pure waits {\n  return x +wrap token.number;\n}\n\n"

/-- The call after a `v` of threes and a `Slot` whose fields are the subscripts, and its result. -/
def text (call : String) : String :=
  (program decls ["  let v = array_filled::<u64, 3>(value: 3_u64);", "  let t = Token(number: 6_u64, mark: 4_u64);",
    "  let s = Slot(lo: 0_u64, hi: 3_u64, k: 1_u64, top: 2_u64, token: move t);", s!"  let x = {call};",
    "  let y = x;"]).replace "ExitStatus pure {" "ExitStatus pure waits {"

/-- The same call of the elements of a run that a variable holds. -/
def heldText (call : String) : String :=
  (text call).replace "  let x = " "  let r = &v[0_u64..3_u64];\n  let x = "

/-- The call in a function whose parameter `v` is a reference to the array, or to a run of it. -/
def parameterText (run : Bool) (call : String) : String :=
  let (type, given) := if run then ("&[u64]", "&v[0_u64..3_u64]") else ("&Array<u64, 3>", "&v")
  let bound := if run then " contract {\n  requires v^.len == 3_u64;\n}" else ""
  program (decls ++ "fn pick(v: " ++ type ++ ") -> made: u64 reads(v)" ++ bound ++ " {\n" ++
    "  let t = Token(number: 6_u64, mark: 4_u64);\n" ++
    "  let s = Slot(lo: 0_u64, hi: 3_u64, k: 1_u64, top: 2_u64, token: move t);\n" ++
    "  let x = " ++ call ++ ";\n  return x;\n}\n\n")
    ["  let v = array_filled::<u64, 3>(value: 3_u64);", "  let y = pick(v: " ++ given ++ ");"]

/-- Whether each edge's acts are formed, whether each uses no reference it could have ended,
whether the same holds before each start, how many starts there are, how many calls are not
formed, and where the code does not go on. -/
def judged (source : String) : Option (Bool × Bool × Bool × Nat × Nat × Nat) :=
  (treeOf source).map fun tree =>
    let c := symOf tree
    let states := Kernel.statesOf c srcDerives
    let edges := c.table.flatMap (·.2.edges)
    (edges.all fun (p, acts) => (states.lookup p).all (·.actsFormed acts),
      c.order.all (SymCode.temporariesKept c fun q => states.lookup q),
      c.starts.all fun (p, acts, _) => (states.lookup p).all (·.temporariesKept [] acts),
      c.starts.length, (unformedCalls c states).length, (incompleteFlow DeclaredPlaces.params (readSource tree) c states).length)

/-- Give the two inner offsets the same in-bounds value. The second
row alone cannot distinguish the two sources of the offset. -/
def beside (offset : String) : String :=
  (text s!"look(at: &v[s.lo..s.hi][{offset}], token: move s.token)").replace "number: 6_u64" "number: 1_u64"

private def captured (offset : String) : Option (List String × List String) := do
  let tree ← treeOf (beside offset)
  let src := readSource tree
  let f ← src.fn? "main"
  let [m] := heldMoves DeclaredPlaces.params src f [3] afterPartMove | none
  let tokens := fun (t : Tree) => t.tokens.map (·.text)
  return (tokens m.stmt, (m.held.map fun p => " ".intercalate (tokens p.2)))

#guard match captured "s.k", captured "s.token.number" with
  | some (a, left), some (b, right) =>
    a == b && left == ["s . lo", "s . hi", "s . k", "move s . token"] &&
      right == ["s . lo", "s . hi", "s . token . number", "move s . token"]
  | _, _ => false

section
open Probe.Calls

/-- Hold the same arguments in all three calls. The legacy projection checks
the zipped names, which can conceal an omitted label. Offset attribution must
remain available independently of that check. -/
def labelledLook (labels : Bool) (name : String) : String :=
  let args := if labels then name ++ ": &v[s.k], token: move s.token" else "&v[s.k], move s.token"
  text ("look(" ++ args ++ ")")

private def restoredLabels (labels : Bool) (name : String) : Option (List (Option String) × Bool × Bool) := do
  let tree ← treeOf (labelledLook labels name)
  let src := readSource tree
  let f ← src.fn? "main"
  let [m] := heldMoves DeclaredPlaces.params src f [3] afterPartMove | none
  let [e] := rowExprs m.stmt | none
  let w ← writtenCallAt DeclaredPlaces.params src f [3] afterPartMove e
  let [.node "call" ck] := w.kids | none
  let p := loc "s" [.field "k"]
  let paths : OffsetTargets := fun k i a =>
    if k == 0 && i == 0 && a.tokens.map (·.text) == ["s", ".", "k"] then some [p] else none
  let got := sourceReads paths DeclaredPlaces.params src f [3] afterPartMove e "look"
  return ((callArgs ck).map Prod.fst, (suppliedOperands DeclaredPlaces.params src "look" w).isSome,
    got == some [(0, p)])

#eval show IO Unit from do
  for (labels, name) in [(true, "at"), (true, "to"), (false, "")] do
    let got := restoredLabels labels name
    let want := if labels then [some name, some "token"] else [none, none]
    unless got == some (want, name != "to", true) do
      throw (IO.userError s!"look {name}, labels / legacy projection / source reads: {reprStr got}")

/-- The path of an atom that names fields of a local record or elements of an array, each
element by the text of its offset. Reject any other kind of step instead of dropping it. -/
private def localFields (atom : Tree) : Option CodePath := do
  let some p := atom.kids.getLast? | none
  let .node "pbase" [.leaf root] :: steps := p.kids | none
  let fields ← steps.mapM fun step => do
    match ← wildStep step with
    | .field field => some (RStep.field field)
    | .index _ => some (.index (" ".intercalate (step.tokens.map (·.text))))
    | _ => none
  return loc root.text fields

/-- Restore this occurrence before resolving the paths. The selected
target is held fixed so that only the original reads can distinguish
the calls. Failure to recover the call is distinct from acceptance. -/
private def compared (offset : String) (change : List (Nat × CodePath) → List (Nat × CodePath) := id) :
    Option (List (Nat × CodePath) × Bool × Option Eff5Fail) := do
  let tree ← treeOf (beside offset)
  let src := readSource tree
  let f ← src.fn? "main"
  let [m] := heldMoves DeclaredPlaces.params src f [3] afterPartMove | none
  let [e] := rowExprs m.stmt | none
  let written ← writtenCallAt DeclaredPlaces.params src f [3] afterPartMove e
  let args ← suppliedOperands DeclaredPlaces.params src "look" written
  let [_, moved] := args | none
  guard (movedPart? moved == some "s")
  let consumed ← localFields moved
  guard (consumed == loc "s" [.field "token"])
  let path := fun (_ _ : Nat) (a : Tree) => (localFields a).map fun p => [p]
  let recover := fun phase => sourceReads path DeclaredPlaces.params src f [3] phase e "look"
  let reads ← recover afterPartMove
  guard ((recover 0).isNone && (recover 21).isNone)
  let site : CallSite :=
    { callee := "look", args := [.ref [loc "v" [.range "lo" "hi", .index "k"]],
        .byValue true (some consumed) [] "token"], borrowOffsets := change reads }
  let boundary := bnd [refP "at", valP "token" .record] [ent .reads "at" []]
  return (reads, site.readsSource path DeclaredPlaces.params src f [3] afterPartMove e, eff5Check (overlapAt []) boundary site)

#guard
  let ends := [(0, loc "s" [.field "lo"]), (0, loc "s" [.field "hi"])]
  let inner := loc "s" [.field "token", .field "number"]
  compared "s.k" == some (ends ++ [(0, loc "s" [.field "k"])], true, none) &&
    compared "s.token.number" == some (ends ++ [(0, inner)],
      true, some ⟨{ write := false, path := inner }, { write := true, path := loc "s" [.field "token"] }⟩)

/-- What a list says of the call: whether it is the source's, and whether EFF-5 refuses. -/
private def listed (offset : String) (change : List (Nat × CodePath) → List (Nat × CodePath)) : Option (Bool × Bool) :=
  (compared offset change).map fun (_, same, fail) => (same, fail.isSome)

-- EFF-5 alone accepts a list that omits the read or gives it to the moved argument. Neither is the source's list.
#guard listed "s.token.number" id == some (true, true)
#guard listed "s.token.number" (·.dropLast) == some (false, false)
#guard listed "s.token.number" (·.map fun x => (1, x.2)) == some (false, false)
#guard listed "s.token.number" (·.reverse) == some (false, true)

-- An offset that subscripts another place reads that place's own offset first.
#guard (compared "v[s.token.number]").map (·.1.drop 2) ==
  some [(0, loc "s" [.field "token", .field "number"]), (0, loc "v" [.index "[ s . token . number ]"])]
#guard (compared "v[s.token.number]").bind (·.2.2.map (·.first.path)) == some (loc "s" [.field "token", .field "number"])

end

def cases : List (String × (Bool × Bool × Bool × Nat × Nat × Nat)) := [
  ("take(x: v[s.lo..s.hi][s.k], token: move s.token)", (true, true, true, 0, 0, 0)),
  ("spawn take(x: v[s.lo..s.hi][s.k], token: move s.token)", (true, true, true, 1, 0, 0)),
  ("take(x: v[s.lo..s.hi][s.k..s.top].len, token: move s.token)", (true, true, true, 0, 0, 0)),
  ("spawn take(x: v[s.lo..s.hi][s.k..s.top].len, token: move s.token)", (true, true, true, 1, 0, 0)),
  ("look(at: &v[s.k], token: move s.token)", (true, true, true, 0, 0, 0)),
  ("look(at: &v[s.lo..s.hi][1_u64], token: move s.token)", (true, true, true, 0, 0, 0)),
  ("look(at: &v[0_u64..3_u64][s.k], token: move s.token)", (true, true, true, 0, 0, 0)),
  ("look(at: &v[s.lo..s.hi][s.k], token: move s.token)", (true, true, true, 0, 0, 0)),
  ("peek(run: &v[s.lo..s.hi], token: move s.token)", (true, true, true, 0, 0, 0)),
  ("peek(run: &v[s.lo..s.hi][1_u64..2_u64], token: move s.token)", (true, true, true, 0, 0, 0)),
  ("peek(run: &v[s.lo..s.hi][s.k..s.top], token: move s.token)", (true, true, true, 0, 0, 0)),
  -- An empty run, and an empty run of it. Neither has an element to compare with a move.
  ("peek(run: &v[s.lo..s.lo][s.lo..s.lo], token: move s.token)", (true, true, true, 0, 0, 0))]

#eval show IO Unit from do
  let wrong := cases.filter fun (call, want) => judged (text call) != some want
  unless wrong.isEmpty do
    throw (IO.userError ("\n".intercalate (wrong.map fun (call, want) => s!"{call}: found {repr (judged (text call))}, not {repr want}")))

/-- An element and a run of a run of what `v` refers to, and of what the variable `r` holds. -/
def elsewhere : List String :=
  [heldText "look(at: &r^[s.lo..s.hi][s.k], token: move s.token)",
    heldText "peek(run: &r^[s.lo..s.hi][s.k..s.top], token: move s.token)",
    heldText "peek(run: &r^[s.lo..s.lo][s.lo..s.lo], token: move s.token)",
    parameterText false "look(at: &v^[s.lo..s.hi][s.k], token: move s.token)",
    parameterText false "peek(run: &v^[s.lo..s.hi][s.k..s.top], token: move s.token)",
    parameterText true "look(at: &v^[s.lo..s.hi][s.k], token: move s.token)",
    parameterText true "peek(run: &v^[s.lo..s.hi][s.k..s.top], token: move s.token)"]

#eval show IO Unit from do
  for source in elsewhere do
    unless judged source == some (true, true, true, 0, 0, 0) do
      throw (IO.userError s!"{source}\nfound {repr (judged source)}")

/-- Copy each position that this call uses before the statement that consumes the
record. A repeated endpoint uses the same local at both occurrences. -/
def savePositions (source : String) : String := Id.run do
  let [before, call] := source.splitOn "  let x = " | return ""
  let mut bindings := ""
  let mut saved := call
  for (field, localName) in [("lo", "lo"), ("hi", "hi"), ("k", "k"), ("top", "top"), ("token.number", "number")] do
    let place := "s." ++ field
    if saved.contains place then
      bindings := bindings ++ s!"  let {localName} = {place};\n"
      saved := saved.replace place localName
  return before ++ bindings ++ "  let x = " ++ saved

def positionPrograms : List (String × Nat) :=
  cases.map (fun (call, _, _, _, starts, _, _) => (text call, starts)) ++
    ([beside "s.k", beside "s.token.number"] ++ elsewhere).map (·, 0)

#eval show IO Unit from do
  for (source, starts) in positionPrograms do
    let saved := savePositions source
    unless saved != source && judged saved == some (true, true, true, starts, 0, 0) do
      throw (IO.userError s!"saved positions: {saved}\nfound {repr (judged saved)}")
  for source in [beside "s.k", beside "s.token.number"] do
    unless judged source == some (true, true, true, 0, 0, 0) do
      throw (IO.userError s!"equal offsets: {source}\nfound {repr (judged source)}")

/-! ## The binding moved between a run and its part [REF-2] -/

/-- What an edge that moves a binding before it divides a run says: whether each use there is
of a reference that has not ended, the same with the binding of the run's storage in place of
each binding moved after it, and that again without the acts that divide a run. The last tells a
refusal of the division from one of the move. Then whether the run outlives the consumption of
the binding the edge moves, and that of the root its storage is in (`State.beside`). -/
def movedBetween (source : String) : Option (Bool × Bool × Bool × Bool × Bool) := do
  let tree ← treeOf source
  let c := symOf tree
  let states := Kernel.statesOf c srcDerives
  let (p, acts) ← (c.table.flatMap (·.2.edges)).find? fun (_, acts) =>
    ((acts.dropWhile (·.forms?.isNone)).dropWhile (·.consumes?.isNone)).any fun act => !act.divides.isEmpty
  let st ← states.lookup p
  -- The held endpoints are consumed before the run is formed, and the held offsets after it.
  let forming := acts.takeWhile (·.forms?.isNone)
  let rest := acts.drop forming.length
  let before := forming ++ rest.takeWhile (·.consumes?.isNone)
  let here := st.applyAll before
  let run ← (before.filterMap Act.forms?).getLast?
  let own ← rest.findSome? Act.consumes?
  let root := (← (here.targetsOf here.nodes.length run).head?).root
  let moved := forming ++ rest.map fun act => match act with
    | .write _ [] .consumed ver => .write root [] .consumed ver
    | act => act
  return (st.temporariesKept [] acts, st.temporariesKept [] moved,
    st.temporariesKept [] (moved.filter (·.divides.isEmpty)), here.beside own run, here.beside root run)

#eval show IO Unit from do
  for source in [text "look(at: &v[0_u64..3_u64][s.k], token: move s.token)",
      text "peek(run: &v[s.lo..s.hi][s.k..s.top], token: move s.token)",
      text "peek(run: &v[s.lo..s.lo][s.lo..s.lo], token: move s.token)",
      heldText "look(at: &r^[s.lo..s.hi][s.k], token: move s.token)",
      heldText "peek(run: &r^[s.lo..s.lo][s.lo..s.lo], token: move s.token)"] do
    unless movedBetween source == some (true, false, true, true, false) do
      throw (IO.userError s!"{source}\nfound {repr (movedBetween source)}")

-- No act consumes what a parameter refers to (`State.edgeAct`), so there the move alone is
-- refused too, and the last two parts tell the two roots apart.
#eval show IO Unit from do
  for source in [parameterText false "look(at: &v^[s.lo..s.hi][s.k], token: move s.token)",
      parameterText false "peek(run: &v^[s.lo..s.lo][s.lo..s.lo], token: move s.token)",
      parameterText true "look(at: &v^[s.lo..s.hi][s.k], token: move s.token)"] do
    unless movedBetween source == some (true, false, false, true, false) do
      throw (IO.userError s!"{source}\nfound {repr (movedBetween source)}")

end HeldSubscriptsTesting
