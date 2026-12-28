import Fixtures.OwnershipCases

/-!
# Chapter 7 views of the calls in PassedReferences

As in OwnershipCases, initializers that construct a value are transcribed
as the value they give. Each view keeps the bindings and events relevant
to the call, including rebindings, consumption, updates and atomic scope.
-/

namespace PassedOwnership

open Kernel OwnFixture

def types : TypeCells T := { cells with
  fields := fun t => match t with
    | "Token" => ["u64", "u64"]
    | "Purse" => ["u64", "Token"]
    | _ => cells.fields t }

private abbrev Decl := String × T × BindMode

private def nodes (steps : List (List (Ev T))) : List (Node T) :=
  steps.zipIdx.map fun (es, i) => nd es (if i + 1 < steps.length then [i + 1] else [])

private def caller (locals : List Decl) (steps : List (List (Ev T))) (callee : Body T)
    (facts : List (Query T) := []) : Lowered :=
  { prog := [{ locals, nodes := nodes (steps ++ [[.scopeExit [locals.map Prod.fst]], [retStatus 0]]) }, callee],
    facts := facts.map (0, ·) }

private def init (x : String) (v : Owned) : List (Ev T) := [.init x (.leaf (lit v))]
private def num (x : String) : Decl := (x, "u64", .own)
private def ref (x : String) (t := "u64") : Decl := (x, t, .ref)
private def readSlot : List (Ev T) := [.init "n" (.leaf (bare (via "slot")))]
private def see : Body T :=
  { params := [ref "slot"], locals := [num "n"], results := ["u64"], row := [rowReads "slot"],
    nodes := nodes [readSlot, [.scopeExit [["slot"]]], [.ret [.leaf (bare (B "n"))] none]] }

private def call (p : RPlace T) (dest := "a") : List (Ev T) := [.call 1 [.ref p] [] [dest] false]
private def left := at_ "s" [.field 0]

def pair (held below assigned : Bool) : Lowered :=
  let extra := if held || below then [ref "r" (if below then "Pair" else "u64")] else []
  let bind := if held || below then [[Ev.formRef "r" (if below then B "s" else left)]] else []
  let p := if below then via "r" [.field 1] else if held then via "r" else left
  let write := if assigned then [[Ev.assign left (.leaf (bare (B "a"))), .scopeExit []]] else []
  caller ([("s", "Pair", .own), num "a"] ++ extra)
    ([init "s" (strct [u 1, u 2])] ++ bind ++ [call p] ++ write) see

def rebound : Lowered :=
  caller [num "x", num "y", ref "r", num "d", num "a"]
    [init "x" (u 1), init "y" (u 2), [.formRef "r" (B "x")], [.init "d" (.leaf (bare (via "r")))],
      [.formRef "r" (B "y")], call (B "x")] see

private def purse (n : Nat) := strct [u 8, strct [u n, u 4]]
private def unpack : List (List (Ev T)) :=
  [[.destructure (mv (B "purse")) [("c", 0), ("t", 1)] []],
   [.destructure (mv (B "t")) [("n", 0), ("m", 1)] []]]
private def parts : List Decl := [num "c", ("t", "Token", .own), num "n", num "m"]

def run (lo hi : Sym) (slice move : Bool) : Lowered :=
  let base := if slice then via "r" else B "v"
  let ty := if slice then "Range<u64>" else "Array<u64>"
  let subject := if slice then at_ "v" [.range "Array<u64>" 0 3] else base
  let setup := if slice then [[Ev.formRange "r" (B "v") 0 3]] else []
  let locals : List Decl := [("v", "Array<u64>", .own), num "a"] ++
    (if slice then [ref "r" "Range<u64>"] else []) ++ (if move then [("s", "Purse", .own)] else [])
  let args := [Arg.ref ({ base with steps := base.steps ++ [.range ty lo hi] })] ++
    (if move then [.own (mv (B "s"))] else [])
  let callee : Body T := if move then
    { params := [ref "run" "Range<u64>", ("purse", "Purse", .own)], locals := parts, results := ["u64"],
      nodes := nodes (unpack ++ [[.scopeExit [["run", "purse", "t", "n", "m"]]], [.ret [.leaf (bare (B "c"))] none]]) }
    else
      { params := [ref "run" "Range<u64>"], results := ["u64"],
        nodes := nodes [[.scopeExit [["run"]]], [.ret [.leaf (lit (u 4))] none]] }
  caller locals ([init "v" (full (List.replicate 4 (u 1)))] ++ setup ++
    (if move then [init "s" (purse 6)] else []) ++ [[.call 1 args [] ["a"] false]]) callee
    ([.le lo hi, .leLen hi subject] ++ (if slice then [.le 0 3, .leLen 3 (B "v")] else []))

def beside (part : Bool) : Lowered :=
  let from_ := if part then at_ "o" [.field 1] else B "o"
  let param : Decl := if part then ("token", "Token", .own) else ("purse", "Purse", .own)
  let locals := if part then [num "n", num "m"] else parts
  let take := if part then [[Ev.destructure (mv (B "token")) [("n", 0), ("m", 1)] []]] else unpack
  caller [("s", "Purse", .own), ("o", "Purse", .own), num "a"]
    [init "s" (purse 6), init "o" (purse 7), [.call 1 [.ref left, .own (mv from_)] [] ["a"] false]]
    { params := [ref "slot", param], locals := locals ++ [num "k"], row := [rowReads "slot"], results := ["u64"],
      nodes := nodes (take ++ [[.init "k" (.leaf (bare (via "slot")))],
        [.scopeExit [["slot", param.1] ++ locals.map Prod.fst]], [.ret [.leaf (bare (B "k"))] none]]) }

def writeBeside (moved : String) : Lowered :=
  caller [("s", "Purse", .own), ("o", "Purse", .own), num "a"]
    [init "s" (purse 6), init "o" (purse 7), [.call 1 [.ref left, .own (mv (B moved))] [left] ["a"] false]]
    { params := [ref "slot", ("purse", "Purse", .own)], locals := parts, row := [rowWrites "slot"], results := ["u64"],
      nodes := nodes ([[.assign (via "slot") (.leaf (lit (u 9))), .scopeExit []]] ++ unpack ++
        [[.scopeExit [["slot", "purse", "t", "n", "m"]]], [.ret [.leaf (bare (B "c"))] none]]) }

def update (other : RPlace T) : Lowered :=
  caller [("s", "Purse", .own), num "k", num "e"]
    [init "s" (purse 6), init "k" (u 5), [.update (at_ "s" [.field 1]) 1 [.ref other] []],
      [.init "e" (.leaf (bare left))]]
    { params := [("old", "Token", .own), ref "slot"], locals := [num "n"], results := ["Token"],
      row := [rowReads "slot"],
      nodes := nodes [readSlot, [.scopeExit [["n", "slot"]]], [.ret [.leaf (mv (B "old"))] none]] }

def refill : Lowered :=
  caller [("s", "Purse", .own), num "k", num "e"]
    [init "s" (purse 6), init "k" (u 5), [.call 1 [.ref (B "k"), .own (mv (B "s"))] [] ["s"] false],
      [.init "e" (.leaf (bare left))]]
    { params := [ref "slot", ("purse", "Purse", .own)], locals := [num "n"], results := ["Purse"],
      row := [rowReads "slot"],
      nodes := nodes [readSlot, [.scopeExit [["n", "slot"]]], [.ret [.leaf (mv (B "purse"))] none]] }

def opened : Lowered :=
  { prog := [{
    locals := [num "a", ref "p", ("cell", "Shared", .own), ref "value", num "b"],
    nodes := nodes [init "a" (u 1), [.formRef "p" (B "a")], [.share "cell" (.leaf (lit (u 3))) "u64"],
      [.atomicBegin "value" (B "cell") []], call (via "value") "b",
      [.assign (via "value") (.leaf (bare (B "b"))), .scopeExit []], [.atomicEnd "value"],
      [.scopeExit [["value", "b"]]], [.scopeExit [["cell", "p", "a"]]], [retStatus 0]] }, see] }

end PassedOwnership
