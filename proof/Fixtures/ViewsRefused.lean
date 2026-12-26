import Fixtures.ViewsCases
import Whitefoot.Judgments

/-!
# Views that do not agree, and programs outside what is proved

Each altered pair of views is refused by the clauses of `viewsAgree` that
speak of the alteration, and by no other. Each program of the second part agrees in both
views and passes chapter 9, and is outside the limit (`coarseCallsOk`,
`RowAloneSeparates`), which #2018 removes for rows with positions and for
requirements, and #2047 for a parameter the callee's row does not name.
-/

namespace ViewsFixture

open Kernel OwnFixture
open Probe.Calls (Clause ent)

/-! ## Altered views -/

/-- A view with function `k` of chapter 9's changed. -/
def Both.withFn (x : Both) (k : Nat) (f : Fn T Clause) : Both := { x with prog := x.prog.set k f }

/-- The two arrays' program with a callee of another row or body. -/
def withElement (row : EffRow) (contributes : List PathAccess) : Both :=
  twoArrays.withFn 1 (fn 1 (bnd [refP "v" "Array<u64>", refP "w" "Array<u64>", valP "i" "u64", valP "j" "u64"] row)
    [step 1 contributes, step 2, done])

/-- The two arrays' program with a call of other arguments or successors. -/
def withCall (args : List CallArg) (next : List Nat := [3]) : Both :=
  twoArrays.withFn 0 (fn 0 (bnd [] []) [step 1, step 2, (callTo 1 args, next, []), step 4, done])

def altered : List (String × Both × List String) :=
  [("a call at another node", { twoArrays with nodes := [[0, 1, 3, 3, 4], [0, 1, 2]] }, ["nodes", "arguments"]),
    ("a row entry dropped",
      withElement [ent .writes "v" [.index "i"]] [rd (par "w" [.index "j"]), wr (par "v" [.index "i"])],
      ["rows", "arguments"]),
    ("a contribution left out",
      withElement [ent .reads "w" [.index "j"], ent .writes "v" [.index "i"]] [wr (par "v" [.index "i"])],
      ["accesses"]),
    ("arguments exchanged", withCall [.ref [own "b"], .ref [own "a"], litArg "zero", litArg "one"], ["arguments"]),
    ("a successor past the last vertex",
      withCall [.ref [own "a"], .ref [own "b"], litArg "zero", litArg "one"] [99], ["bodies"]),
    ("a written path left out",
      { twoArrays with low := { twoArrays.low with prog := twoArrays.low.prog.modify 0 fun b =>
        { b with nodes := b.nodes.modify 2 fun n =>
          { n with evs := [.call 1 [.ref (B "a"), .ref (B "b"), .own (lit (u 0)), .own (lit (u 1))] [] [] false] } } } },
      ["writes"])]

#eval expectNone "clauses that refuse an altered view" (altered.flatMap fun (n, x, clauses) =>
  if x.refusedBy == clauses && !x.agrees then [] else [s!"{n}: {x.refusedBy}"])

/-- The states' answers without the function's row. `ViewsAgree` asks for the
answers with it: only the row says that two parameters are apart. -/
def bareAnswers (k j : Nat) (q : Query T) : Bool := (exchanged.states (fnName k) (exchanged.map.node k j)).pr q

def twoParams : Query T := .apart ⟨.refParam "src", []⟩ ⟨.refParam "dst", []⟩

#guard exchanged.pr 1 1 twoParams && !bareAnswers 1 1 twoParams

/-! ## A constant written -/

/-- `first(&C)` where the callee writes `r^.0`. -/
def constantWritten : Prog T Clause :=
  [fn 0 (bnd [] []) [(callTo 1 [.ref [⟨.constant "C", []⟩]], [1], []), step 2, done],
    fn 1 (bnd [refP "r" "Pair"] [ent .writes "r" [.field "0"]]) [step 1 [wr (par "r" [.field "0"])], done]]

/-- CONST-2's judgment of a program that declares no const item and writes the
ones a program's calls write. -/
def constVerdict (prog : Prog T Clause) : Verdict :=
  judgeConst2 (Inventory.of []) { items := [], writes := constWritesOf prog }

#guard constWritesOf constantWritten == ["C"] && !constArgsUnwritten constantWritten
#guard !(constVerdict constantWritten).accepts && (constVerdict constantRead.prog).accepts

/-! ## Outside the limit -/

/-- Whether each call passes the first of the two coarser judgments, and the
second. -/
def Both.coarse (x : Both) : Bool × Bool :=
  (callsAll x.prog x.states cutCallOk, callsAll x.prog x.states fun callee o _ site => wholeCallOk callee o site)

/-- Whether the views agree, both chapters accept and the two calls' premises
hold. -/
def Both.standing (x : Both) : Bool × Bool × Bool × Bool :=
  (x.agrees, x.acceptedByBoth, refArgsApart x.tc x.pr x.low.prog, programArgsApart x.tc x.pr x.low.prog)

/-- `f(&a, &a, 0, 1)`: one element written and another read. -/
def oneArray : Both where
  low := { prog := [{
      locals := [("a", "Array<u64>", .own)],
      nodes := [
        nd [.init "a" (.leaf (lit (full [u 1, u 2])))] [1],
        nd [.call 1 [.ref (B "a"), .ref (B "a"), .own (lit (u 0)), .own (lit (u 1))] [B "a"] [] false] [2],
        nd [.scopeExit [["a"]]] [3],
        nd [retStatus 0] []] }, elementBody],
           facts := (0, .ne (.at 103) (.at 104)) :: twoArrays.low.facts }
  prog := [
    fn 0 (bnd [] []) [step 1, (callTo 1 [.ref [own "a"], .ref [own "a"], litArg "zero", litArg "one"], [2], []),
      step 3, done],
    elementFn 1]
  nodes := [[0, 1, 2, 3], [0, 1, 2]]

/-- `g(&a, &b, 0, 1)`, which has `f`'s row and passes its own parameters on to
`f`. -/
def forwarded : Both where
  low := { prog := [{
      locals := [("a", "Array<u64>", .own), ("b", "Array<u64>", .own)],
      nodes := [
        nd [.init "a" (.leaf (lit (full [u 1, u 2])))] [1],
        nd [.init "b" (.leaf (lit (full [u 3, u 4])))] [2],
        nd [.call 2 [.ref (B "a"), .ref (B "b"), .own (lit (u 0)), .own (lit (u 1))] [B "a"] [] false] [3],
        nd [.scopeExit [["a", "b"]]] [4],
        nd [retStatus 0] []] }, elementBody,
      { elementBody with nodes := [
          nd [.call 1 [.ref (via "v"), .ref (via "w"), .own (bare (B "i")), .own (bare (B "j"))] [via "v"] [] false]
            [1],
          nd [.scopeExit [["i", "j"]]] [2],
          nd [retUnit] []] }],
           facts := twoArrays.low.facts }
  prog := [
    fn 0 (bnd [] []) [step 1, step 2,
      (callTo 2 [.ref [own "a"], .ref [own "b"], litArg "zero", litArg "one"], [3], []), step 4, done],
    elementFn 1,
    fn 2 (elementFn 2).boundary
      [(callTo 1 [.ref [par "v"], .ref [par "w"], copyArg (own "i") "i", copyArg (own "j") "j"], [1], []), step 2,
        done]]
  nodes := [[0, 1, 2, 3, 4], [0, 1, 2], [0, 1, 2]]

/-- `peek(r: &x.0, owner: move x)` with an empty row. -/
def besideOwner : Both where
  low := refThenMove
  prog := [
    fn 0 (bnd [] []) [step 1, (callTo 1 [.ref [own "x" [.field "0"]], moveArg (own "x")], [2], []), done],
    fn 1 (bnd [refP "r" "u64", valP "owner" "Box<u64>"] []) [step 1, done]]
  nodes := [[0, 1, 2], [0, 1]]

/-- `g(&x, &y)`, whose row is `writes(v)` and which requires a fact of `w^.0`,
passes both on to a callee of the same row and requirement. Only the
requirement says that `w^.0` is apart from `v^`. -/
def required : Both where
  low := { prog := [{
      locals := [("x", "Pair", .own), ("y", "Pair", .own)],
      nodes := [
        nd [.init "x" (.agg false 0 [lit (u 1), lit (u 2)])] [1],
        nd [.init "y" (.agg false 0 [lit (u 3), lit (u 4)])] [2],
        nd [.call 1 [.ref (B "x"), .ref (B "y")] [B "x"] [] false] [3],
        nd [.scopeExit [["x", "y"]]] [4],
        nd [retStatus 0] []] },
      { params := [("v", "Pair", .ref), ("w", "Pair", .ref)], row := [rowWrites "v"],
        nodes := [nd [.call 2 [.ref (via "v"), .ref (via "w")] [via "v"] [] false] [1], nd [retUnit] []] },
      { params := [("v", "Pair", .ref), ("w", "Pair", .ref)], row := [rowWrites "v"],
        nodes := [nd [.assign (via "v" [.field 0]) (.leaf (lit (u 5)))] [1], nd [retUnit] []] }] }
  prog :=
    let boundary := bnd [refP "v" "Pair", refP "w" "Pair"] [ent .writes "v" []]
      (needs := [⟨[⟨"w", [.plain (.field "0")]⟩]⟩])
    [fn 0 (bnd [] []) [step 1, step 2, (callTo 1 [.ref [own "x"], .ref [own "y"]], [3], []), step 4, done],
      fn 1 boundary [(callTo 2 [.ref [par "v"], .ref [par "w"]], [1], []), done],
      fn 2 boundary [step 1 [wr (par "v" [.field "0"])], done]]
  nodes := [[0, 1, 2, 3, 4], [0, 1], [0, 1]]

#eval expectEq "one array twice" oneArray.standing (true, true, false, true)
#eval expectEq "one array twice, coarser judgments" oneArray.coarse (false, true)
#eval expectEq "two parameters passed on" forwarded.standing (true, true, false, true)
#eval expectEq "two parameters passed on, coarser judgments" forwarded.coarse (false, true)
#eval expectEq "a reference beside its owner" besideOwner.standing (true, true, true, false)
#eval expectEq "a reference beside its owner, coarser judgments" besideOwner.coarse (true, false)
#eval expectEq "a requirement alone" required.agrees true
#eval expectEq "a requirement alone, accepted" required.acceptedByBoth true

/-- `g`'s answers and boundary, at the node that passes `v` and `w` on. -/
def requiredApart (whole : Bool) : Bool :=
  match required.prog[1]? with
  | some g => coversApart (if whole then comparedCovers g.boundary else g.boundary.rowCovers) g.boundary
      (required.states g.name 0)
      ⟨.refParam "v", []⟩ ⟨.refParam "w", [.field 0]⟩
  | none => false

-- `v^` and `w^.0` are what `RowAloneSeparates` speaks of: `g`'s requirement
-- and row hold them apart, and its row alone does not.
#guard requiredApart true && !requiredApart false

theorem required_outside (apart : requiredApart true = true) (alone : requiredApart false = false) :
    ¬ RowAloneSeparates required.prog required.states := by
  intro h
  unfold requiredApart at apart alone
  split at apart
  · rename_i g at'
    rw [at'] at alone
    have same := h g (List.mem_of_getElem? at') 0 _ _ apart
    exact Bool.noConfusion (same.symm.trans alone)
  · cases apart

end ViewsFixture
