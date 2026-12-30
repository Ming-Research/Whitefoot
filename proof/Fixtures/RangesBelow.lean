import Fixtures.ArgumentRuns

/-!
# Ranges whose window lost elements since the call [EFF-5, REF-4, WIN-2]

The first cases use a call `f(&a, &a, 1, 4)` on a window `a` of four elements, where
`f(x, w, one, j)` reads `x[one..j]` and takes an element of the window through
`x` before it goes on. The upper end is then past the length, so the path no
longer meets its bound and `RowApartOn` says nothing of it, while the two
elements that are left are still what `f` reads. The checks evaluate
`RowRangesApartOn` at each machine at which `f` runs, for each pair of covers
of its row, and each premise of the call (`Case.failures`). The covers here
have positions, which `Case.coversPlain` lists and `values` keeps.

The rows of these cases name a part of the window at `w` and not its length,
so EFF-1 refuses `f`. With the length named, EFF-5 refuses the call, whose `x`
writes that length.
-/

namespace RangesBelow

open Kernel
open Probe (Pt v)
open Probe.Calls (Clause ent)
open OwnFixture (T cells u natOf expectEq)
open ViewsFixture (refP valP bnd fnName own par rd wr litArg callTo)
open ArgumentRuns

def range : List RStep := [.range "one" "j"]

/-- `f(&a, &a.., 1, 4)`: `f` reads `x[1..4]`, takes an element through `x` as
`taken` shows and `take` does, and has the entries `other` at `w`, whose
argument is `a` below `at_`, of type `ty`. -/
def beside (a : Shown) (taken other : EffRow) (take : Place → Row Pt → Row Pt) (at_ : List RStep := [])
    (ty : T := a.ty) : Case where
  prog :=
    let row := ent .reads "x" range :: (other.filter (·.cat == .reads) ++ taken ++ other.filter (·.cat == .writes))
    [main [node [1], (callTo 1 [.ref [own "a"], .ref [own "a" at_], litArg "one", litArg "j"], [2], [])],
    { name := fnName 1,
      boundary := bnd [refP "x" a.ty, refP "w" ty, valP "one" "u64", valP "j" "u64"]
        row,
      body := bodyOf [node [1] (row.map fun e =>
          if e.cat == .reads then rd (par e.root e.steps) else wr (par e.root e.steps)),
        finished] }]
  code := [[initial a.held,
      fun act => call 1 [("x", .ref (v act "a")),
        ("w", .ref (if at_.isEmpty then v act "a" else slot (v act "a") a.third)),
        ("one", .owned (u 1)), ("j", .owned (u 4))] (0, 2), exit],
    [into "x" fun w => take w (goTo (1, 1)), leave]]
  roots := [[(.binding "a", a.ty)], [(.refParam "x", a.ty), (.refParam "w", ty)]]
  facts := [((0, 1), .leLen (.at 101) ⟨.binding "a", []⟩), ((0, 1), .le (.at 104) (.at 101)),
    ((0, 1), .ltLen (.at 100) ⟨.binding "a", []⟩), ((0, 1), .ltLen (.at 104) ⟨.binding "a", []⟩)]

/-- The rows of a removal at the end and at the front, through `x`. -/
def takesLast : EffRow := [ent .writes "x" [.part .last], ent .writes "x" [.measure "len"]]
def takesFirst : EffRow := [ent .writes "x" [.part .filled], ent .writes "x" [.measure "len"]]

/-- Take the first element of the ring at `w`, then go on in one step. -/
def takeFront (w : Place) (next : Row Pt) : Row Pt :=
  .read (lenOfWindow w) fun h => .read (w.below [Layout.cap]) fun cap => .read (w.below [Layout.head]) fun head =>
    .consume (slot w (natOf head)) fun _ => .write (lenOfWindow w) (.owned (u (natOf h - 1)))
      (.write (w.below [Layout.head]) (.owned (u ((natOf head + 1) % natOf cap))) next)

/-! ## The premise at a machine -/

/-- `RPlace.Stands`. -/
def stands (st : Store) (act : ActId) (p : RPlace T) : Option Sel :=
  if p.heldAt cells values st act then concretize cells values st act p else none

/-- `RPlace.StandsBelow`. -/
def standsBelow (st : Store) (act : ActId) (p : RPlace T) : Option Sel :=
  match p.steps.getLast? with
  | some (.range t lo hi) => (stands st act ⟨p.root, p.steps.dropLast⟩).bind fun z =>
      z.rangeBelow cells st t (values lo) (values hi)
  | _ => none

/-- `Sel.Apart`. -/
def apart (x y : Sel) : Bool :=
  x.reach.all (fun w => y.reach.all (fun z => !w.overlaps z) && y.base?.all fun (b : RunBase) => !w.covers b) &&
    y.reach.all fun w => x.base?.all fun (b : RunBase) => !w.covers b

/-- What the answers of `f`'s row say of its range at the machines `f` runs
at, where `select` gives what the range holds: whether the range meets its
bound, and whether what it holds is apart from what each other path selects
and clears each part of that path, also as a call reaches the path. -/
def held (x : Case) (select : Store → ActId → RPlace T → Option Sel) : List (Bool × Bool) :=
  (x.runs.flatMap fun h => (machines h).flatMap fun m => (running m).flatMap fun (_, fr) =>
    match x.nodeAt fr.point with
    | some (fn, i, f, _) =>
      let o := x.states fn i
      let covers := (comparedCovers f.boundary).filterMap fun (_, c) =>
        match o.resolve c with
        | some (.path p) => some p
        | _ => none
      covers.flatMap fun p => covers.filterMap fun q =>
        match select m.store fr.act p with
        | some s =>
          if (standsBelow m.store fr.act p).isSome && (rowApart f.boundary o p q || rowApart f.boundary o q p) then
            some ((stands m.store fr.act p).isSome,
              [q, q.duringCall].all fun q =>
                ((stands m.store fr.act q).or (standsBelow m.store fr.act q)).all (apart s) &&
                  (List.range (q.steps.length + 1)).all fun k => (stands m.store fr.act (q.take k)).all fun z =>
                    !s.holds z.storage)
          else none
        | none => none
    | none => []).eraseDups

/-- The range without the present length: every offset up to its upper end. -/
def whole (st : Store) (act : ActId) (p : RPlace T) : Option Sel := concretize cells values st act p

def cases : List (String × Case) :=
  [("the last element taken beside `w.next`", beside slots4 takesLast [ent .writes "w" [.part .next]] takeFrom),
    ("the last element taken beside `w.free`", beside slots4 takesLast [ent .writes "w" [.part .free]] takeFrom),
    ("the first element taken beside `w.next`", beside ring4 takesFirst [ent .writes "w" [.part .next]] takeFront)]

/- The elements left are apart from what `w` selects, both while the range
meets its bound and after. -/
#eval expectEq "premises the calls do not meet" (cases.map fun x => (x.1, x.2.failures))
  (cases.map fun x => (x.1, ["Accepted", "CoverPositionsKeptAt"]))
#eval expectEq "the elements a range still has" (cases.map fun x => (x.1, held x.2 standsBelow))
  (cases.map fun x => (x.1, [(true, true), (false, true)]))
/- The slot past the length is what `w` selects now, so with the offsets up to the
range's upper end the statement would be false of these programs. That is why it
cuts the range at the present length. -/
#eval expectEq "the offsets up to the upper end" (cases.map fun x => (x.1, held x.2 whole))
  (cases.map fun x => (x.1, [(true, true), (false, false)]))

/-! ## A range whose elements are the other parameter's

`w[one]` is the first element of `x[one..j]`, before the removal and after it. -/

def shared : List (String × Case) :=
  [("the last element taken beside `w[one]`", beside slots4 takesLast [ent .writes "w" [.index "one"]] takeFrom),
    ("the first element taken beside `w[one]`", beside ring4 takesFirst [ent .writes "w" [.index "one"]] takeFront)]

/- `RowRangesApartOn` is false of both, also where the range no longer meets its
bound and `RowApartOn` says nothing of it. -/
#eval expectEq "a range that holds an element of `w`" (shared.map fun x => (x.1, held x.2 standsBelow))
  (shared.map fun x => (x.1, [(true, false), (false, false)]))

/-! ## Calls that are refused -/

/-- Whether the caller, which holds the call, and `f` pass chapter 9. -/
def verdicts (x : Case) : List Bool := x.prog.map fun f => (fnCheck x.prog (x.states f.name) f).isNone

def callAccepted (x : Case) : Bool := (verdicts x).head?.getD false

/- The call of each case is accepted and `f` is not. A row that also names the
length of the window at `w` is one of an accepted `f`, and its call is not. -/
#eval expectEq "the caller and `f`" (cases.map fun x => verdicts x.2) (cases.map fun _ => [true, false])
#eval expectEq "the caller and `f`, with `w.len` in the row"
  (([(slots4, takesLast, .next), (slots4, takesLast, .free), (ring4, takesFirst, .next)] :
      List (Shown × EffRow × WinPart)).map fun (a, taken, k) =>
    verdicts (beside a taken [ent .reads "w" [.measure "len"], ent .writes "w" [.part k]] takeFrom))
  [[false, true], [false, true], [false, true]]

/- A removal through `x` is refused beside an element that `w` names, by its
own argument or by a position of the row, so no element that moves within the
range is one the other parameter names. -/
#eval expectEq "a removal beside an element"
  ([beside ring4 takesFirst [ent .writes "w" []] takeFront [.index "i"] "u64",
    beside ring4 takesFirst [ent .writes "w" [.index "one"]] takeFront,
    beside slots4 takesLast [ent .writes "w" []] takeFrom [.index "i"] "u64",
    beside slots4 takesLast [ent .writes "w" [.index "one"]] takeFrom].map callAccepted) [false, false, false, false]
/- Beside the range alone, a write of `w.last` or `w.filled` is refused, and one
of `w.next` is not. -/
#eval expectEq "a window part written beside the range"
  (([.last, .filled, .free, .next] : List WinPart).map fun k =>
    callAccepted (beside slots4 [] [ent .writes "w" [.part k]] takeFrom)) [false, false, true, true]

/-! Two independent windows. The callee reads the run, removes the last
element through x and replaces w. Both bounds are value arguments. -/
def independentArgs : List CallArg := [.ref [own "a"], .ref [own "b"], litArg "one", litArg "j"]

def independent : Case where
  prog :=
    let row := ent .reads "x" range :: takesLast ++ [ent .writes "w" []]
    [main [node [1], (callTo 1 independentArgs, [2], [])],
     { name := fnName 1
       boundary := bnd [refP "x" slots4.ty, refP "w" slots4.ty, valP "one" "u64", valP "j" "u64"] row
       body := bodyOf [node [1] [rd (par "x" range), wr (par "x" [.part .last]), wr (par "x" [.measure "len"])],
         finished [wr (par "w" [])]] }]
  code := [[fun a => .write (v a "a") (.owned slots4.held) (.write (v a "b") (.owned (window 3 8)) (goTo (0, 1))),
      fun a => call 1 [("x", .ref (v a "a")), ("w", .ref (v a "b")),
        ("one", .owned (u 1)), ("j", .owned (u 4))] (0, 2), exit],
    [into "x" fun w => .read (slot w 1) fun _ => takeFrom w (goTo (1, 1)),
     into "w" fun w => .write w (.owned slots4.held) (.finish (.ret []))]]
  roots := [[(.binding "a", slots4.ty), (.binding "b", slots4.ty)],
    [(.refParam "x", slots4.ty), (.refParam "w", slots4.ty)]]

#eval expectEq "independent windows pass both functions" (verdicts independent) [true, true]
#eval expectEq "the range stops standing after removal" (held independent standsBelow) [(true, true), (false, true)]

/-- The only call passes bare roots. Check every resolved suffix at
the caller and callee, including both endpoints after substitution. -/
def independentPositions : Option (List (List (List Nat))) := do
  let f ← independent.prog[1]?
  f.boundary.row.mapM fun e => do
    let ts ← readSteps slots4.ty e.steps
    let us ← readSteps slots4.ty (e.steps.map (substStep f.boundary independentArgs))
    let here := ts.map fun a => a.syms.map values
    guard (here == us.map fun a => a.syms.map values)
    return here

#eval expectEq "the caller and callee agree on the range endpoints"
  independentPositions (some [[[1, 4]], [[]], [[]], []])

/-- At the second node, both windows have length three. Also compare
deliberately interfering selections in that store. -/
def afterRemoval (st : Store) (act : ActId) : Option (List Bool) := do
  let run (name : String) (lo : Sym) : RPlace T := ⟨.refParam name, [.range slots4.ty lo (.at 101)]⟩
  let x ← standsBelow st act (run "x" (.at 104))
  let y ← standsBelow st act (run "w" (.at 104))
  let empty ← standsBelow st act (run "x" (.at 100))
  let base ← stands st act ⟨.refParam "x", []⟩
  let bad : RPlace T := ⟨.refParam "w", [.index slots4.ty (.at 101)]⟩
  let front ← stands st act (bad.take 0)
  let a := v ([], 0) "a"
  return [x.places == [slot a 1, slot a 2], y.places.length == 2,
    (stands st act (run "w" (.at 104))).isNone, apart x y, apart x x,
    empty.places.isEmpty, empty.base? == some (a.run.advance (values (.at 100))), apart empty y, apart empty base,
    (stands st act bad).isNone, x.holds front.storage, x.holds (slot a 1)]

#eval expectEq "surviving slots, two short ranges, empty base and a standing prefix"
  (independent.runs.flatMap fun h => (machines h).flatMap fun m => (running m).filterMap fun (_, fr) =>
    if fr.point != (1, 1) then none else afterRemoval m.store fr.act)
  [[true, true, true, true, false, true, true, true, false, true, false, true]]

end RangesBelow
