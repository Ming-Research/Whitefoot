import Fixtures.ArgumentRuns

/-!
# A sibling's removal beside an argument [PAR-1, EFF-5]

`h(w)` runs two members: `f(&w[3])` and a removal of the last element of `w`.
PAR-1 lists the accesses of a call by the callee's row, and a contract adds
none to it. So where `f` reads its argument in its contract alone, or not at
all, the judgment permits the two members to overlap, and the removal may take
the element away while `f` runs. The statements on arguments speak there of
the parameters the row names (`ParamKept`), and every premise holds. Where
`f`'s row reads the argument, the judgment refuses the overlap, and an
execution that takes it all the same loses the path: of the premises the
evaluation reads, the permission alone fails there (`Case.brokenBy`). Two
controls permit it falsely, one by a view that leaves the removal out and one
by judges that separate the two places on no ground, and each fails the one
premise that speaks of it.
-/

namespace SiblingArguments

open Kernel ArgumentRuns
open Probe (Pt v)
open Probe.Calls (Clause ent)
open OwnFixture (T cells u natOf expectEq expectNone)
open ViewsFixture (refP bnd fnName own par rd wr callTo)

/-- `requires x^ …`: a contract clause that reads the parameter. -/
def reads (x : String) : Clause := ⟨[{ param := x, steps := [] }]⟩

/-- `h(w)`, whose callee `f` reads its argument in the places of `row` and
`needs`; the second member contributes `written`. Where `f` has `needs`, `h`
requires a fact of `w` too, so that it names what `f`'s contract reads [EFF-5]. -/
private def besidePath (step : RStep) (ty : T) (argument : Place → Held) (row : EffRow)
    (needs : List Clause) (written : EffRow) (inner : Place → Row Pt) : Case where
  prog := [main [node [1], (callTo 1 [.ref [own "a"]], [2], [])],
    { name := fnName 1,
      boundary := bnd [refP "w" "Slots<u64>"] ((if row.isEmpty then [] else [ent .reads "w" []]) ++ written) []
        (if needs.isEmpty then [] else [reads "w"]),
      body := bodyOf [node [1, 2, 3], (callTo 2 [.ref [par "w" [step]]], [3], []),
        node [3] (written.map fun e => wr (par "w" e.steps)), finished] },
    { name := fnName 2, boundary := bnd [refP "x" ty] row [] needs,
      body := bodyOf [finished (row.map fun e => rd (par "x" e.steps))] }]
  code := [[initial (window 4 8), fun a => call 1 [("w", .ref (v a "a"))] (0, 2), exit],
    [into "w" fun w => .finish (.overlap [((1, 1), bound [("w", .ref w)]), ((1, 2), bound [("w", .ref w)])] [] (1, 3)),
      into "w" fun w => call 2 [("x", argument w)] (1, 4), into "w" inner, leave, leave],
    [leave]]
  roots := [[(.binding "a", "Slots<u64>")], [(.refParam "w", "Slots<u64>")], [(.refParam "x", ty)]]
  facts := [0, 1].map fun k => ((1, k), .ltLen (.at 100) ⟨.refParam "w", []⟩)
  inRun := [(1, 1), (1, 2)]
  ends := [(1, 4)]
  launches := [((1, 0), [1, 2])]

def beside (row : EffRow) (needs : List Clause) (written : EffRow) (inner : Place → Row Pt) : Case :=
  besidePath (.index "i") "u64" (fun w => .ref (slot w 3)) row needs written inner

def removal (row : EffRow) (needs : List Clause) : Case :=
  beside row needs takeRow fun w => takeFrom w (goTo (1, 4))

/-! ## What PAR-1 says of the two members -/

/-- Whether the judgment permits each run of a case. -/
def permitted (x : Case) : Bool := x.launches.all fun l => (x.reading.views l.1).permits x.judges

/-- Every way an execution of a case fails a premise, once. -/
def refusedWays (x : Case) : List (List String) := (x.runs.map x.refused).eraseDups.filter (!·.isEmpty)

/-- Whether an execution of a case ends an answer that the state at a running
frame's node gives. -/
def endsAnswer (x : Case) : Bool := x.runs.any fun h => (machines h).any fun m => !x.answersHold m

def readByRow : Case := removal [ent .reads "x" []] []
def readByContract : Case := removal [] [reads "x"]
def unread : Case := removal [] []
def append (row : EffRow) (needs : List Clause) : Case := beside row needs appendRow fun w => appendTo w (goTo (1, 4))

/-- The element the call passes and the one the removal takes. -/
def lastBeside : CodePath × CodePath := (par "w" [.index "i"], partPath (par "w") .last)

/- An append is permitted beside each, and every premise holds. -/
#eval expectNone "an append beside an argument"
  ([append [ent .reads "x" []] [], append [] [reads "x"], append [] []].flatMap fun x =>
    x.failures ++ x.brokenBy.flatten ++ if permitted x then [] else ["not permitted"])

/- An overlap that PAR-1 refuses loses the path where the removal comes while
`f` runs, and passes one that does not stand where it comes first. -/
#eval expectEq "a removal beside an argument the row reads"
  (permitted readByRow, refusedWays readByRow, readByRow.brokenBy)
  (false, [["PermittedChoice"], ["PermittedChoice", "PassedPathsStandAt"]], [["PermittedChoice"]])

/- A view that leaves out what the removal writes permits the overlap, and so
do judges that take the element to be apart from the last one. -/
#eval expectEq "a view that lists less than a member accesses"
  (permitted { readByRow with unlisted := [2] }, { readByRow with unlisted := [2] }.brokenBy)
  (true, [["MembersListedAt"]])
#eval expectEq "judges that separate an element from the last"
  (permitted { readByRow with believed := [lastBeside] }, { readByRow with believed := [lastBeside] }.brokenBy)
  (true, [["SeparatesAt"]])

/- Permitted, the removal ends the bound the call was accepted under before the
call runs, and no premise asks for that bound. -/
#eval expectEq "a removal beside an argument only a contract reads"
  (permitted readByContract, readByContract.failures, readByContract.brokenBy, endsAnswer readByContract)
  (true, [], [], true)
#eval expectEq "a removal beside an argument nothing reads"
  (permitted unread, unread.failures, unread.brokenBy, endsAnswer unread) (true, [], [], true)

/- The range w[4..4] names no slot. Its captured length selects no
machine place, yet the substituted row still compares with w.last.
Omitting just the call's contribution loses the bound while f runs. -/
private def emptyEnd : Case :=
  let x := besidePath (.range "j" "j") "Range<u64>" (fun w => .range (w.run.advance 4) [])
    [ent .reads "x" [.measure "len"]] [] takeRow (fun w => takeFrom w (goTo (1, 4)))
  { x with facts := [0, 1].flatMap fun k =>
      [((1, k), .leLen (.at 101) ⟨.refParam "w", []⟩), ((1, k), .le (.at 101) (.at 101))] }

private def emptySelection : Option (Bool × Bool) := do
  let [u] := ((emptyEnd.reading.views (1, 0)).member 0).accesses | none
  let q ← u.place
  guard (q.2 == lenPath (par "w" [.range "j" "j"]))
  let l ← emptyEnd.reading.loc (1, 0) q
  let st := activation (.range ((v ([], 0) "a").run.advance 4) [])
  let sel ← rootSel st ([], 1) (.refParam "x")
  return (sel.reach.isEmpty, (l.duringCall.select cells values st ([], 1) (fun _ => none)).isNone)

#eval expectEq "a declared read without a physical selection beside take"
  (emptySelection, permitted emptyEnd, emptyEnd.brokenBy)
  (some (true, true), false, [["PermittedChoice"]])
#eval expectEq "omitting the pending call's read permits loss of the empty range"
  (permitted { emptyEnd with unlisted := [1] }, { emptyEnd with unlisted := [1] }.brokenBy)
  (true, [["MembersListedAt"]])

/-! ## A second argument the row writes -/

/-- `f(x: &w[3], n: c) writes(n)`, `x` read by its contract alone. -/
def countFn (k : Nat) : Fn T Clause :=
  { name := fnName k, boundary := bnd [refP "x" "u64", refP "n" "u64"] [ent .writes "n" []] [] [reads "x"],
    body := bodyOf [finished [wr (par "n")]] }

/-- It sets `n` and returns. -/
def countCode : List (ActId → Row Pt) := [into "n" fun n => .write n (.owned (u 1)) (.finish (.ret []))]

/-- A row over the places the reference bindings `w` and `c` hold. -/
def both (k : Place → Place → Row Pt) (a : ActId) : Row Pt :=
  .read (v a "w") fun w => .read (v a "c") fun c =>
    match w, c with
    | .ref w _, .ref c _ => k w c
    | _, _ => .outside "not references to one place"

/-- `h(w, c)`, whose contract reads `w`, runs `f(&w[3], c)` beside the removal. -/
def counts : Case where
  prog := [main [node [1], (callTo 1 [.ref [own "a"], .ref [own "c"]], [2], [])],
    { name := fnName 1,
      boundary := bnd [refP "w" "Slots<u64>", refP "c" "u64"] (takeRow ++ [ent .writes "c" []]) [] [reads "w"],
      body := bodyOf [node [1, 2, 3], (callTo 2 [.ref [par "w" [.index "i"]], .ref [par "c"]], [3], []),
        node [3] (takes (par "w")), finished] }, countFn 2]
  code := [[fun a => .write (v a "c") (.owned (u 0)) (initial (window 4 8) a),
      fun a => call 1 [("w", .ref (v a "a")), ("c", .ref (v a "c"))] (0, 2), exit],
    [both fun w c => .finish (.overlap [((1, 1), bound [("w", .ref w), ("c", .ref c)]),
        ((1, 2), bound [("w", .ref w), ("c", .ref c)])] [] (1, 3)),
      both fun w c => call 2 [("x", .ref (slot w 3)), ("n", .ref c)] (1, 4), into "w" fun w => takeFrom w (goTo (1, 4)),
      leave, leave], countCode]
  roots := [[(.binding "a", "Slots<u64>"), (.binding "c", "u64")],
    [(.refParam "w", "Slots<u64>"), (.refParam "c", "u64")], [(.refParam "x", "u64"), (.refParam "n", "u64")]]
  facts := [0, 1].map fun k => ((1, k), .ltLen (.at 100) ⟨.refParam "w", []⟩)
  inRun := [(1, 1), (1, 2)]
  ends := [(1, 4)]
  launches := [((1, 0), [1, 2])]

/-- The same call with nothing beside it: `f(&a[3], &c)` from the entry. -/
def countsAlone : Case where
  prog := [main [node [1], (callTo 1 [.ref [own "a" [.index "i"]], .ref [own "c"]], [2], [])], countFn 1]
  code := [[fun a => .write (v a "c") (.owned (u 0)) (initial (window 4 8) a),
      fun a => call 1 [("x", .ref (slot (v a "a") 3)), ("n", .ref (v a "c"))] (0, 2), exit], countCode]
  roots := [[(.binding "a", "Slots<u64>"), (.binding "c", "u64")], [(.refParam "x", "u64"), (.refParam "n", "u64")]]
  facts := [((0, 1), .ltLen (.at 100) ⟨.binding "a", []⟩)]

/-- Whether an execution takes away what an argument's path selects while its
activation is in use, whether or not the parameter's argument is kept. -/
def losesPath (x : Case) : Bool := x.runs.any fun h =>
  (machines h).zipIdx.any fun (m, p) => (beginnings h).any fun b =>
    decide (b.index ≤ p) && inUse (beginnings h) p m b.act && !x.pathsKept b m true

/-- `RowApartHoldsAt` of the covers of each running frame: two at different
parameters, one a write, select apart. -/
def rowApartHolds (x : Case) (m : Machine Pt) : Bool :=
  (running m).all fun (_, fr) => (x.nodeAt fr.point).all fun (fn, i, f, _) =>
    let o := x.states fn i
    let selects := fun (c : CodePath) => (o.resolve c).bind fun l => l.select o.tc values m.store fr.act fun _ => none
    (comparedCovers f.boundary).all fun (v, p) => (comparedCovers f.boundary).all fun (w, q) =>
      p.root == q.root || !(v || w) || match selects p, selects q with
        | some a, some b => a.places.all fun a => b.places.all fun b => !a.overlaps b
        | _, _ => false

/-- That call with `c` passed for both parameters, one of which `f` writes. -/
def countsOne : Case :=
  { countsAlone with
    prog := [main [node [1], (callTo 1 [.ref [own "c"], .ref [own "c"]], [2], [])], countFn 1]
    code := [[fun a => .write (v a "c") (.owned (u 0)) (initial (window 4 8) a),
      fun a => call 1 [("x", .ref (v a "c")), ("n", .ref (v a "c"))] (0, 2), exit], countCode] }

#eval expectEq "a removal beside a contract-only argument with a written one"
  (permitted counts, counts.failures, counts.brokenBy, losesPath counts) (true, [], [], true)
#eval expectEq "that call with no overlap"
  (countsAlone.failures, losesPath countsAlone,
    countsAlone.runs.all fun h => (machines h).all (rowApartHolds countsAlone)) ([], false, true)
#eval expectEq "one place passed for a parameter that is read and one that is written"
  (countsOne.runs.all fun h => (machines h).all (rowApartHolds countsOne)) false

/-! ## The callee's row and the caller's [EFF-2] -/

/-- `f(x)` passes its parameter on to `g(x) reads(x)`. -/
def passer (row : EffRow) : List (Fn T Clause) :=
  [main [],
    { name := fnName 1, boundary := bnd [refP "x" "u64"] row [] [reads "x"],
      body := bodyOf [(callTo 2 [.ref [par "x"]], [1], []), finished] },
    { name := fnName 2, boundary := bnd [refP "x" "u64"] [ent .reads "x" []],
      body := bodyOf [finished [rd (par "x")]] }]

/-- Whether the row of `f` states what its body exhibits. -/
def stated (row : EffRow) : Bool :=
  let prog := passer row
  (prog[1]?).any fun f => f.body.any fun b => (eff2Check prog f.boundary b).isNone

/- A contract that reads `x` does not state what `g`'s row reads through it, so
the row of `f` has to (`CallProof.caller_names`). -/
#eval expectEq "a contract-only parameter passed to a callee whose row reads it"
  (stated [], stated [ent .reads "x" []]) (false, true)

/-- A member `g(w) reads(w)` passes `&w[i]`, `i` its own local, on to a callee
whose row reads it, beside the removal. -/
def through : Case where
  prog := [main [node [1], (callTo 1 [.ref [own "a"]], [2], [])],
    { name := fnName 1, boundary := bnd [refP "w" "Slots<u64>"] (ent .reads "w" [] :: takeRow),
      body := bodyOf [node [1, 2, 3], (callTo 2 [.ref [par "w"]], [3], []), node [3] (takes (par "w")), finished] },
    { name := fnName 2, boundary := bnd [refP "w" "Slots<u64>"] [ent .reads "w" []],
      body := bodyOf [(callTo 3 [.ref [par "w" [.index "i"]]], [1], []), finished] },
    { name := fnName 3, boundary := bnd [refP "x" "u64"] [ent .reads "x" []],
      body := bodyOf [finished [rd (par "x")]] }]
  code := [[initial (window 4 8), fun a => call 1 [("w", .ref (v a "a"))] (0, 2), exit],
    [into "w" fun w => .finish (.overlap [((1, 1), bound [("w", .ref w)]), ((1, 2), bound [("w", .ref w)])] [] (1, 3)),
      into "w" fun w => call 2 [("w", .ref w)] (1, 4), into "w" fun w => takeFrom w (goTo (1, 4)), leave, leave],
    [into "w" fun w => call 3 [("x", .ref (slot w 3))] (2, 1), leave], [leave]]
  roots := [[(.binding "a", "Slots<u64>")], [(.refParam "w", "Slots<u64>")], [(.refParam "w", "Slots<u64>")],
    [(.refParam "x", "u64")]]
  facts := [((2, 0), .ltLen (.at 100) ⟨.refParam "w", []⟩)]
  inRun := [(1, 1), (1, 2)]
  ends := [(1, 4)]
  launches := [((1, 0), [1, 2])]

/- `g`'s row reads the whole of `w`, since its row cannot name `i`, so EFF-2
accepts `g` and PAR-1 refuses the overlap. -/
#eval expectEq "a member that passes an element on beside a removal"
  (through.prog.all fun f => f.body.all fun b => (eff2Check through.prog f.boundary b).isNone, permitted through,
    refusedWays through, through.brokenBy)
  (true, false, [["PermittedChoice"], ["PermittedChoice", "PassedPathsStandAt"]], [["PermittedChoice"]])

/-! ## A window of the starter's own -/

/-- `h()` overlaps `f(&b[3])` with a second member's step on `b`, its own
local. -/
def ofLocal (written : EffRow) (inner : Place → Row Pt) : Case where
  prog := [main [node [1], (callTo 1 [], [2], [])],
    { name := fnName 1, boundary := bnd [] [],
      body := bodyOf [node [1], node [2, 3, 4], (callTo 2 [.ref [own "b" [.index "i"]]], [4], []),
        node [4] (written.map fun e => wr (own "b" e.steps)), finished] },
    { name := fnName 2, boundary := bnd [refP "x" "u64"] [ent .reads "x" []],
      body := bodyOf [finished [rd (par "x")]] }]
  code := [[initial (window 4 8), fun _ => call 1 [] (0, 2), exit],
    [fun a => .write (v a "b") (.owned (window 4 8)) (goTo (1, 1)),
      fun a => .finish (.overlap [((1, 2), bound [("w", .ref (v a "b"))]), ((1, 3), bound [("w", .ref (v a "b"))])] []
        (1, 4)),
      into "w" fun w => call 2 [("x", .ref (slot w 3))] (1, 5), into "w" inner, leave, leave],
    [leave]]
  roots := [[(.binding "a", "Slots<u64>")], [(.binding "b", "Slots<u64>")], [(.refParam "x", "u64")]]
  facts := [1, 2].map fun k => ((1, k), .ltLen (.at 100) ⟨.binding "b", []⟩)
  inRun := [(1, 2), (1, 3)]
  ends := [(1, 5)]
  launches := [((1, 1), [2, 3])]

/-- The premises that every execution of a case fails. -/
def alwaysRefused (x : Case) : List String :=
  let all := x.runs.map x.refused
  (all.flatten.eraseDups).filter fun p => all.all (·.contains p)

/- A member's node resolves `b` in the member's own activation, where the
starter's local has no storage, so no execution meets the premises, though the
append is permitted. -/
#eval expectEq "an append beside an element of the starter's own window"
  (permitted (ofLocal appendRow fun w => appendTo w (goTo (1, 5))),
    refusedWays (ofLocal appendRow fun w => appendTo w (goTo (1, 5))),
    alwaysRefused (ofLocal appendRow fun w => appendTo w (goTo (1, 5))))
  (true, [["RealizesCalls", "PassedPathsStandAt"]], ["RealizesCalls", "PassedPathsStandAt"])

end SiblingArguments
