import Fixtures.DerivedSites
import Whitefoot.CallProof.WriteCalls

/-! # Operands consumed below the statement which contains them [PAR-1] -/

namespace WriteOperands
open Kernel Kernel.CallProof

/-- Every evaluated expression of a statement, with its depth. -/
def evaluatedBelow (c : MemberCtx) (p : SPos) : Nat → Tree → List (Nat × Tree)
  | 0, t => [(0, t)]
  | _ + 1, .leaf t => [(0, .leaf t)]
  | n + 1, .node prod kids =>
    (0, .node prod kids) ::
      ((evaluatedChildren c p prod kids).filter fun k => !isNested prod k).flatMap fun k =>
        (evaluatedBelow c p n k).map fun x => (x.1 + 1, x.2)

theorem evaluatedBelow_sound {c : MemberCtx} {p : SPos} :
    ∀ (n : Nat) (t : Tree) (x : Nat × Tree), x ∈ evaluatedBelow c p n t → Evaluated c p x.2 x.1 t
  | 0, t, x, h => by
    rw [evaluatedBelow] at h
    obtain rfl := List.mem_singleton.mp h
    exact .here
  | _ + 1, .leaf t, x, h => by
    rw [evaluatedBelow] at h
    obtain rfl := List.mem_singleton.mp h
    exact .here
  | n + 1, .node prod kids, x, h => by
    rw [evaluatedBelow] at h
    rcases List.mem_cons.mp h with rfl | later
    · exact .here
    · obtain ⟨k, mem, below⟩ := List.mem_flatMap.mp later
      obtain ⟨z, found, rfl⟩ := List.mem_map.mp below
      obtain ⟨child, same⟩ := List.mem_filter.mp mem
      exact .child child (by simpa using same) (evaluatedBelow_sound n k z found)

/-- A whole binding moved anywhere below the statement has its own
nondefining write, whatever the enclosing call contributes. -/
example {c : MemberCtx} {p : SPos} {before after : List SPos} {stmt t : Tree} {m : Tok}
    {n depth h : Nat} {q : Option ResolvedPlace}
    (positions : c.member.positions c.f = before ++ p :: after) (lookup : c.stmt? p = some stmt)
    (found : (depth, Tree.node "atom" [.leaf m, t]) ∈ evaluatedBelow c p n stmt)
    (bound : depth < (stmt.tokens.length + 1) * 128)
    (kind : ownKinds .function (.node "atom" [.leaf m, t]) = some [.write])
    (whole : t.kids.length = 1) (operand : (c.placesAt p t true)[h]? = some q) :
    ∃ i u, c.view.accesses[(before.flatMap c.statementAccesses).length + i]? = some u ∧
      u.place = (regionAccess c p .write q).place ∧ u.own = (regionAccess c p .write q).own ∧
      u.defines = false ∧ u.use.writes = true :=
  (WriteSyntax.nested (evaluatedBelow_sound _ _ _ found) bound (.moved kind whole operand)).in_view
    positions lookup

private def source : Source :=
  DerivedSites.programOf ["nocopy struct Token {", "  number: u64;", "}", "",
    "fn pass(old: Token) -> made: Token pure {", "  return move old;", "}", "",
    "fn main() -> result: u64 pure {", "  let a = Token(number: 1_u64);",
    "  let b = Token(number: 2_u64);", "  let d = pass(old: move a);",
    "  set b = pass(old: move b);", "  return 0_u64;", "}"]

/-- The bindings moved below a statement, each with its depth and whether
the view has its nondefining external write at that position. -/
private def movesAt (pos : SPos) : Option (List (String × Bool × Bool)) := do
  let f ← source.fn? "main"
  let c := MemberCtx.of DerivedSites.params source f [] (.statement pos pos)
  let stmt ← c.stmt? pos
  return (evaluatedBelow c pos 40 stmt).filterMap fun (depth, leaf) => do
    let .node "atom" [.leaf _, t] := leaf | none
    guard (ownKinds .function leaf == some [.write] && t.kids.length == 1)
    let [some q] := c.placesAt pos t true | none
    let .binding name := q.place.root | none
    return (name, 2 < depth && depth < (stmt.tokens.length + 1) * 128,
      c.view.accesses.any fun u => u.use.writes && !u.own && !u.defines &&
        u.place.any fun r => r.place == q.place && r.here == pos)

-- The operand is found through the call and the initializer or the source
-- of the assignment. The other binding is not taken for it.
#eval show IO Unit from do
  for (pos, name) in [([2], binderName "a" [0]), ([3], binderName "b" [1])] do
    let found := movesAt pos
    unless found == some [(name, true, true)] do
      throw <| IO.userError s!"unexpected moves at {pos}: {reprStr found}"

private def heads : Source :=
  DerivedSites.programOf ["nocopy struct Token {", "  number: u64;", "}", "",
    "enum Fate {", "  Kept(token: Token);", "  Gone();", "}", "",
    "fn low(old: Token) -> made: Bool pure {", "  return True();", "}", "",
    "fn keep(old: Token) -> made: Fate pure {", "  return Kept(token: move old);", "}", "",
    "fn main() -> result: u64 pure {", "  let a = Token(number: 1_u64);",
    "  let b = Token(number: 2_u64);", "  let d = Token(number: 3_u64);",
    "  let e = Token(number: 4_u64);", "  let n = 3_u64;",
    "  if low(old: move a) {", "    let inside = move e;", "  }",
    "  match keep(old: move b) {", "    Kept(token: held) => {", "      let inside = move e;", "    }",
    "    Gone() => {", "    }", "  }",
    "  let x = if low(old: move d) {", "    give 1_u64;", "  } else {", "    give 2_u64;", "  }",
    "  let y = match keep(old: move e) {", "    Kept(token: held) => {", "      give 1_u64;", "    }",
    "    Gone() => {", "      give 2_u64;", "    }", "  }",
    "  for (i in 0_u64..move n) {", "    let inside = move a;", "  }", "  return 0_u64;", "}"]

/-- What the head of a statement moves and calls, with whether the view has
each move. -/
private def headAt (pos : SPos) : Option (List (String × Bool) × List String) := do
  let f ← heads.fn? "main"
  let c := MemberCtx.of DerivedSites.params heads f [] (.statement pos pos)
  let stmt ← c.stmt? pos
  let below := evaluatedBelow c pos 40 stmt
  let moved := below.filterMap fun (depth, leaf) => do
    let .node "atom" [.leaf _, t] := leaf | none
    guard (ownKinds .function leaf == some [.write] && t.kids.length == 1)
    let [some q] := c.placesAt pos t true | none
    let .binding name := q.place.root | none
    return (name, decide (depth < (stmt.tokens.length + 1) * 128) &&
      c.view.accesses.any fun u => u.use.writes && !u.own && !u.defines &&
        u.place.any fun r => r.place == q.place && r.here == pos)
  let called := below.filterMap fun (_, leaf) => do
    let .node "call" _ := leaf | none
    let .function fn := resolveCall c.prm c.src leaf | none
    return fn
  return (moved, called)

-- Each head's call and operand are read. The moves of the nested
-- statements, `e` and `a`, are not the head's.
#eval show IO Unit from do
  for (pos, name, fn) in [([5], binderName "a" [0], ["low"]), ([6], binderName "b" [1], ["keep"]),
      ([7], binderName "d" [2], ["low"]), ([8], binderName "e" [3], ["keep"]), ([9], binderName "n" [4], [])] do
    let found := headAt pos
    unless found == some ([(name, true)], fn) do
      throw <| IO.userError s!"unexpected head at {pos}: {reprStr found}"

private def lists : Source :=
  DerivedSites.programOf ["struct Pair {", "  left: u64;", "  right: u64;", "}", "",
    "fn two() -> (a: u64, b: u64) pure {", "  return 1_u64, 2_u64;", "}", "",
    "fn main() -> result: u64 pure {", "  let (l, r) = two();", "  let p = Pair(left: 1_u64, right: 2_u64);",
    "  let Pair(left: g, right: h) = p;", "  let w = propagate two();", "  return 0_u64;", "}"]

/-- Whether a binder list or a propagation has its unresolved write below
the statement, and the view has that entry. -/
private def unplacedAt (pos : SPos) : Option (Bool × Bool) := do
  let f ← lists.fn? "main"
  let c := MemberCtx.of DerivedSites.params lists f [] (.statement pos pos)
  let stmt ← c.stmt? pos
  let listed := (evaluatedBelow c pos 40 stmt).any fun
    | (_, .node prod kids) => passesThrough prod && (formOf (.node prod kids)).isSome &&
        (ownKinds .function (.node prod kids)).any (·.contains .write)
    | _ => false
  return (listed, c.view.accesses.any fun u => u.use.writes && u.place.isNone && !u.own && !u.defines)

#eval show IO Unit from do
  for (pos, want) in [([0], true), ([1], false), ([2], true), ([3], true)] do
    let found := unplacedAt pos
    unless found == some (want, want) do
      throw <| IO.userError s!"unexpected binders at {pos}: {reprStr found}"

end WriteOperands
