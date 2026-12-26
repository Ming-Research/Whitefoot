import Fixtures.OwnershipCounterexamples

/-!
# The open state's shape at every machine of a run (#1708)

`openStateShapedOnEntry` (`OwnProofs/OpenStateShaped.lean`) rests on a fact of
every machine of a run: the state of an open atomic statement has the type its
binding declares, but at the places the frames called from inside the statement
write on their return (`OpenStates.OpenFit`). `boundaryFindings` reads the
running frame alone. The checker here reads every frame of every strand, the
waiting ones included, and the programs change the state from below the frame
that opened it: a callee writes it, a callee of that callee writes a part of it,
a callee writes it and transfers to itself, and an in-place update, made by the
opening frame or by a callee, leaves a part of it vacant until its call returns.
-/

namespace OwnFixture.OpenStatesFit

open Kernel OwnCounter

/-- The frames of a stack that are inside a statement, each once for every
binding of the statement, with the type the binding declares, the state it names and the places the frames above it write
on their return. `above` holds those places of the frames already passed. -/
def openStates (L : Lowered) (s : Store) :
    List Place → List (Frame Pt) → List (Frame Pt × T × Place × List Place)
  | _, [] => []
  | above, g :: older =>
    let here : List (Frame Pt × T × Place × List Place) := (L.prog[g.point.1]?).toList.flatMap fun b =>
      (b.openBinders g.point.2).filterMap fun x => do
        let (t, .ref) ← b.decl? x | none
        let q ← boundState s g.act x
        return (g, t, q, above)
    here ++ openStates L s (above ++ g.dests) older

/-- The points of the frames inside a statement whose state does not have its
declared type, but, where `exempt`, at the places the frames above write on
their return. -/
def misfits (L : Lowered) (exempt : Bool) (m : Machine Pt) : List Pt :=
  m.strands.flatMap fun st => (openStates L m.store [] st.frames).filterMap fun (g, t, q, above) =>
    if holdsFitExcept cells m.store t q (if exempt then above else []) then none else some g.point

/-- The machines of a run from its start, in order. -/
def machines (L : Lowered) : List (Machine Pt) :=
  let rec go : Nat → Machine Pt → List (Machine Pt)
    | 0, m => [m]
    | n + 1, m => m :: ((pick L {} m).map (go n)).getD []
  go 200 (Machine.start L)

/-- Whether a frame below at least `depth` others is inside a statement. -/
def openBelow (L : Lowered) (depth : Nat) (m : Machine Pt) : Bool :=
  m.strands.any fun st => (st.frames.drop depth).any fun g =>
    ((L.prog[g.point.1]?).bind (·.openBinder g.point.2)).isSome

/-- Whether some frame has an open statement below it and a place in that
statement's state to write on its return. -/
def awaited (L : Lowered) (m : Machine Pt) : Bool :=
  m.strands.any fun st => (openStates L m.store [] st.frames).any fun (_, _, q, above) => above.any q.covers

/-- The program meets the premises and runs to status 0 with no finding of the
frame and statement checks, so a finding of `misfits` would be one of an
accepted, realized program. -/
def clean (L : Lowered) : Bool :=
  let r := checkRun L
  premisesHold L && r.exit == some 0 && r.findings.isEmpty

/-! ## The programs -/

/-- `main` shares an `Outer`, opens it as `v`, runs `inside`, a node of the
statement, and hands the state back. -/
def opened (inside : Ev T) (callees : List (Body T)) : Lowered :=
  { prog := { locals := [("h", "Shared<Outer>", .own), ("v", "Outer", .ref)]
              nodes := [
                nd [.share "h" (.leaf (lit (strct [strct [u 1], u 2]))) "Outer"] [1],
                nd [.atomicBegin "v" (B "h") {}] [2],
                nd [inside] [3],
                nd [.atomicEnd "v"] [4],
                nd [.scopeExit [["v"]]] [5],
                nd [.scopeExit [["h"]]] [6],
                nd [retStatus 0] []] } :: callees }

/-- `f(&v)` writes the word of the state and passes the other field on to
`g`, which writes it whole. -/
def nestedWrites : Lowered := opened (.call 1 [.ref (via "v")] [via "v"] none false) [
  { params := [("p", "Outer", .ref)], row := [rowWrites "p"]
    nodes := [
      nd [.assign (via "p" [.field 1]) (.leaf (lit (u 5))), .scopeExit []] [1],
      nd [.call 2 [.ref (via "p" [.field 0])] [via "p" [.field 0]] none false] [2],
      nd [retUnit] []] },
  { params := [("q", "Inner", .ref)], row := [rowWrites "q"]
    nodes := [
      nd [.assign (via "q") (.leaf (lit (strct [u 7]))), .scopeExit []] [1],
      nd [retUnit] []] }]

/-- `f(true, &v)` writes the word of the state and transfers to itself with
`false`, where it writes the other field. -/
def selfTransfer : Lowered :=
  opened (.call 1 [.own (lit (bool true)), .ref (via "v")] [via "v"] none false) [
    { params := [("more", "bool", .own), ("p", "Outer", .ref)], row := [rowWrites "p"]
      nodes := [
        nd [.branch (B "more")] [1, 4],
        nd [.assign (via "p" [.field 1]) (.leaf (lit (u 5))), .scopeExit []] [2],
        nd [.call 1 [.own (lit (bool false)), .ref (via "p")] [via "p"] none true,
          .scopeExit [["more", "p"]]] [3],
        nd [.transfer 1 2] [],
        nd [.assign (via "p" [.field 0]) (.leaf (lit (strct [u 8]))), .scopeExit []] [5],
        nd [.scopeExit [["more", "p"]]] [6],
        nd [retUnit] []] }]

/-- An identity function of an `Inner`. -/
def keep : Body T :=
  { params := [("old", "Inner", .own)], result := some "Inner"
    nodes := [nd [.ret (some (.leaf (mv (B "old")))) none] []] }

/-- `set v^.0 = keep(move v^.0)` in the opening frame. -/
def updateHere : Lowered := opened (.update (via "v" [.field 0]) 1 [] []) [keep]

/-- `f(&v)`, whose body is `set p^.0 = keep(move p^.0)`. -/
def updateBelow : Lowered := opened (.call 1 [.ref (via "v")] [via "v" [.field 0]] none false) [
  { params := [("p", "Outer", .ref)], row := [rowWrites "p" [.field 0]]
    nodes := [
      nd [.update (via "p" [.field 0]) 2 [] []] [1],
      nd [retUnit] []] },
  keep]

def programs : List Lowered := [nestedWrites, selfTransfer, updateHere, updateBelow]

#eval expectEq "accepted, realized and clean" (programs.map clean) [true, true, true, true]

/-! ## The state fits at every machine -/

#eval expectEq "states that do not fit" (programs.map fun L => (machines L).flatMap (misfits L true))
  [[], [], [], []]

-- The runs meet what the check is for: an open statement one frame down in
-- each, and two frames down where a callee calls.
#eval expectEq "an open statement below" ([1, 2].map fun depth =>
    programs.map fun L => (machines L).any (openBelow L depth))
  [[true, true, true, true], [true, false, false, true]]

-- The callees change the state: what it holds when the statement ends.
#eval expectEq "the state at the end" ([nestedWrites, selfTransfer].map fun L =>
    (machines L).findSome? fun m => do
      let (_, f) ← rootFrame m
      guard (f.point == (0, 3))
      let (_, _, q, _) ← (openStates L m.store [] [f]).head?
      let some (.owned v) := m.store.get? q | none
      return v == (if L.prog.length == 3 then strct [strct [u 7], u 5] else strct [strct [u 8], u 5]))
  [some true, some true]

/-! ## The check reports what it should -/

/-- The machine with the state of every object replaced by `v`. -/
def withState (v : Owned) (m : Machine Pt) : Machine Pt :=
  { m with store := m.strands.foldl (fun s st =>
      st.holding.foldl (fun s o => s.setRoot (.state o) (some (.owned v))) s) m.store }

-- A state whose word is no word is reported at each machine where a statement is
-- open below a running callee.
#eval expectEq "a state of another shape" (programs.map fun L =>
    let ms := (machines L).filter (openBelow L 1)
    !ms.isEmpty && ms.all fun m => !(misfits L true (withState (strct [strct [u 1], strct []]) m)).isEmpty)
  [true, true, true, true]

-- Without the places the frames above write on their return, the check reports
-- the two updates, at the machines where the update's callee runs and nowhere
-- else; the programs with no such place it reports nowhere.
#eval expectEq "no place left out" (programs.map fun L =>
    let (inside, outside) := (machines L).partition (awaited L)
    (inside.any fun m => !(misfits L false m).isEmpty, outside.flatMap (misfits L false)))
  [(false, []), (false, []), (true, []), (true, [])]

end OwnFixture.OpenStatesFit
