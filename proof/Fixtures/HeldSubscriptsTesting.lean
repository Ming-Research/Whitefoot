import Fixtures.DeclaredPlaces
import Fixtures.Calls
import Whitefoot.StateReading

/-!
# A run of a run beside a part that the statement moves (#2161)

A statement that moves a part of a binding is two rows [WIN-3]: the first evaluates the
operands that read the binding, and the second goes on from the held values. Here each
subscript and endpoint is a field of the binding whose part moves. A value operand is
evaluated in the first row whole. The arguments of a started call are of this kind, as each
parameter of its callee is a value parameter [WAIT-3], so what acceptance asks of the acts
before a start (`State.temporariesKept`) refuses none of these programs.

An ordinary call that borrows an element or a run of a run is refused: the move comes
between the run and the act that divides it (`Act.divides`). Nothing here says that the
draft refuses such a call.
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

/-- Whether each edge's acts are formed, whether each uses no reference it could have ended,
whether the same holds before each start, how many starts there are, how many calls are not
formed, and where the code does not go on. -/
def judged (call : String) : Option (Bool × Bool × Bool × Nat × Nat × Nat) :=
  (treeOf (text call)).map fun tree =>
    let c := symOf tree
    let states := Kernel.statesOf c srcDerives
    let edges := c.table.flatMap (·.2.edges)
    (edges.all fun (p, acts) => (states.lookup p).all (·.actsFormed acts),
      c.order.all (SymCode.temporariesKept c fun q => states.lookup q),
      c.starts.all fun (p, acts, _) => (states.lookup p).all (·.temporariesKept [] acts),
      c.starts.length, (unformedCalls c states).length, (incompleteFlow DeclaredPlaces.params (readSource tree) c states).length)

/-- Give the two inner offsets the same in-bounds value. The second
row alone cannot distinguish the two sources of the offset. -/
private def beside (offset : String) : String :=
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

/-- The saved atoms in this pair name fields of a local record.
Reject any other kind of step instead of dropping it. -/
private def localFields (atom : Tree) : Option CodePath := do
  let some p := atom.kids.getLast? | none
  let .node "pbase" [.leaf root] :: steps := p.kids | none
  let fields ← steps.mapM fun step => do
    let some (.field field) := wildStep step | none
    return RStep.field field
  return loc root.text fields

/-- Restore this occurrence before resolving the paths. The selected
target is held fixed so that only the original reads can distinguish
the calls. Failure to recover the call is distinct from acceptance. -/
private def compared (offset : String) : Option (List (Nat × CodePath) × Option Eff5Fail) := do
  let tree ← treeOf (beside offset)
  let src := readSource tree
  let f ← src.fn? "main"
  let original ← stmtAt f.body [3]
  let [m] := heldMoves DeclaredPlaces.params src f [3] afterPartMove | none
  let restored := m.written m.stmt
  guard (restored.same original.stmt)
  let [e] := rowExprs restored | none
  let (g, args) ← callOf DeclaredPlaces.params src e
  guard (g.name == "look" && args.map Prod.fst == g.params)
  let [("at", _), ("token", moved)] := args | none
  guard (movedPart? moved == some "s")
  let consumed ← localFields moved
  guard (consumed == loc "s" [.field "token"])
  let reads ← (borrowOccurrences (args.map Prod.snd)).mapM fun (i, a) => do
    return (i, ← localFields a)
  let site : CallSite :=
    { callee := g.name, args := [.ref [loc "v" [.range "lo" "hi", .index "k"]],
        .byValue true (some consumed) [] "token"], borrowOffsets := reads }
  let boundary := bnd [refP "at", valP "token" .record] [ent .reads "at" []]
  return (reads, eff5Check (overlapAt []) boundary site)

#guard
  let ends := [(0, loc "s" [.field "lo"]), (0, loc "s" [.field "hi"])]
  let inner := loc "s" [.field "token", .field "number"]
  compared "s.k" == some (ends ++ [(0, loc "s" [.field "k"])], none) &&
    compared "s.token.number" == some (ends ++ [(0, inner)],
      some ⟨{ write := false, path := inner }, { write := true, path := loc "s" [.field "token"] }⟩)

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
  ("peek(run: &v[s.lo..s.hi][s.k..s.top], token: move s.token)", (true, true, true, 0, 0, 0))]

#eval show IO Unit from do
  let wrong := cases.filter fun (call, want) => judged call != some want
  unless wrong.isEmpty do
    throw (IO.userError ("\n".intercalate (wrong.map fun (call, want) => s!"{call}: found {repr (judged call)}, not {repr want}")))

end HeldSubscriptsTesting
