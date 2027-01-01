import Fixtures.RowCuts
import Whitefoot.WrittenPaths

/-!
# The places a call's control writes under a function's declared row (#2097)

A callee's return and a host write after the row that made the call ends, at
places the control of that row names: the destination of each result, and what
the host writes through the arguments [FN-1, OP-12, HOST-3]. `CallRowComposes`
puts each of them that the caller was passed (`Control.callWrites`) under a
place an entry of the caller's row names at the call. Here they are counted on runs, as
`Fixtures/RowCuts.lean` counts the accesses of a step.

The control of the host's case is written out here instead of lowered, and only
chapter 9 judges that case. That a position read after it moved names another
place is `CallConditions.MovedPosition`.

The two conditions the proof takes of the written paths, `writtenPathsResolve`
and `Loc.targetStored`, hold of these programs, and each refuses a view or a
machine altered in the one thing it asks.
-/

namespace WrittenBack

open Kernel OwnFixture ViewsFixture Probe.Calls

/-- The counts of the places the control of `f1`'s step at node `j` writes. -/
def written (x : Both) (j : Nat := 0) (row : Option EffRow := none) : Option RowCuts.Tally := do
  let m := RowCuts.machineAt x j
  let (st, f) ← rootFrame m
  guard (f.point == (1, j))
  let .ok _ _ ctl := execRow st.reach (x.low.rowAt f.point f.act) m.store [] | none
  RowCuts.countIn x m f j true (ctl.callWrites.map fun q => (m.store, q)) row

/-! ## An element of a ring, updated by a function of the program -/

def slot (i : String) (k : Nat) : RPlace T × CodePath :=
  (via "r" [.index "Ring<u64>" (.at k)], par "r" [.index i])

/-- Copying the old element also reads the binding that selects it [EFF-5]. -/
private def copyAtI (element : CodePath) : CallArg :=
  .byValue false (some element) [own "i"] "zero"

/-- `keep(old: u64) -> u64`. -/
def keep : Body T :=
  { params := [("old", "u64", .own)], results := ["u64"],
    nodes := [nd [.ret [.leaf (bare (B "old"))] none] []] }

def keepFn : Fn T Clause := fn 2 (bnd [valP "old" "u64"] [] ["u64"]) [gives "u64"]

/-- `f1(r: &Ring<u64>, i: u64, j: u64)`, whose body is `set r^[i] = keep(r^[i])`,
called with a ring of `3`, `4` and `5` in slots 1 to 3 of 4, `1` and `0`. -/
def updated : Both where
  low := { prog := [{
      locals := [("w", "Ring<u64>", .own)],
      nodes := [
        nd [.init "w" (.leaf (lit (storage 3 4 1 [none, some (u 3), some (u 4), some (u 5)])))] [1],
        nd [.call 1 [.ref (B "w"), .own (lit (u 1)), .own (lit (u 0))] [B "w"] [] false] [2],
        nd [.scopeExit [["w"]]] [3],
        nd [retStatus 0] []] },
      { params := [("r", "Ring<u64>", .ref), ("i", "u64", .own), ("j", "u64", .own)], row := [rowWrites "r"],
        syms := [(.at 100, "i"), (.at 101, "j")],
        nodes := [
          nd [.update (slot "i" 100).1 2 [] []] [1],
          nd [.scopeExit [["i", "j"]]] [2],
          nd [retUnit] []] },
      keep],
           facts := [(1, .ltLen (.at 100) (via "r")), (1, .ltLen (.at 101) (via "r"))] }
  prog := [
    fn 0 (bnd [] []) [step 1, (callTo 1 [.ref [own "w"], litArg "one", litArg "zero"], [2], []), step 3, done],
    fn 1 (bnd [refP "r" "Ring<u64>", valP "i" "u64", valP "j" "u64"] [ent .writes "r" [.index "i"]])
      [(callTo 2 [copyAtI (slot "i" 100).2] 1, [1], [wr (slot "i" 100).2]), step 2, done],
    keepFn]
  nodes := [[0, 1, 2, 3], [0, 1, 2], [0]]

#eval expectEq "an update of a ring's element: the run"
  (updated.failures, (checkRun updated.low).findings.take 3) ([], [])
#eval expectEq "an update of a ring's element under `writes(r[i])`" (written updated) (some ⟨1, 1, 1, 1⟩)
#eval expectEq "an update of a ring's element under `reads(r[i])` and under an empty row"
  ([[ent .reads "r" [.index "i"]], []].map fun row => written updated 0 (some row))
  [some ⟨1, 1, 0, 0⟩, some ⟨1, 1, 0, 0⟩]

/-! ## The same element, updated by a host function that writes another -/

/-- `f1`, whose body is `set r^[i] = fill(&r^[j])`, `fill` a host function that
writes its argument. `r^[j]` is slot 1 of `main`'s ring. The lowering passes the
old value too, to a body that only gives the call's operands their names, and
the patch replaces the call by the host's. -/
def hostUpdated : Both :=
  let place := (Place.binding ([], 0) "w").below [Layout.slots, 1]
  let toHost : Control Pt → Control Pt := fun
    | .call _ _ [dest] next => .host (fnName 2) [] false dest [place] next
    | ctl => ctl
  let operands : Body T :=
    { keep with params := [("old", "u64", .own), ("out", "u64", .ref)], row := [rowWrites "out"] }
  let body := fun f1 : Body T =>
    { f1 with nodes := nd [.update (slot "i" 100).1 2 [.ref (slot "j" 101).1] []] [1] :: f1.nodes.drop 1 }
  { updated with
    low := { updated.low with
      prog := (updated.low.prog.take 1 ++ ((updated.low.prog.drop 1).take 1).map body) ++ [operands]
      patch := [((1, 0), patchRow (fun _ h => h) toHost)] }
    -- the two literals `main` passes are distinct
    answers := fun k _ q => k == 0 && q == .ne (.at 104) (.at 103) || updated.low.facts.contains (k, q)
    prog := updated.prog.take 1 ++ [
      fn 1 (bnd [refP "r" "Ring<u64>", valP "i" "u64", valP "j" "u64"]
          [ent .writes "r" [.index "i"], ent .writes "r" [.index "j"]])
        [(callTo 2 [.ref [(slot "j" 101).2]] 1, [1], [wr (slot "i" 100).2]), step 2, done],
      { name := fnName 2, boundary := bnd [refP "out" "u64"] [ent .writes "out" []] ["u64"], body := none,
        host := true }] }

#eval expectEq "an update by a host function: chapter 9"
  (hostUpdated.prog.filterMap fun f => (fnCheck hostUpdated.prog (hostUpdated.states f.name) f).map ReadCover.ruleOf) []
/- The result's place and the one the host writes through its argument. -/
#eval expectEq "an update by a host function under `writes(r[i]), writes(r[j])`"
  (written hostUpdated) (some ⟨2, 2, 2, 2⟩)
#eval expectEq "an update by a host function under a row without one of the writes, and with `reads` for it"
  ([[ent .writes "r" [.index "i"]], [ent .writes "r" [.index "j"]],
    [ent .writes "r" [.index "i"], ent .reads "r" [.index "j"]]].map fun row => written hostUpdated 0 (some row))
  [some ⟨2, 2, 1, 1⟩, some ⟨2, 2, 1, 1⟩, some ⟨2, 2, 1, 1⟩]

/-! ## An element through a reference a loop moves -/

/-- `f1(t: &RingPair, i: u64) writes(t)`: `cur` starts at `t^.0`, and the loop
updates `cur^[i]` and then moves `cur` to `t^.1`. -/
def cursorUpdated : Both where
  low := { prog := [{
      locals := [("w", "RingPair", .own)],
      nodes := [
        nd [.init "w" (.leaf (lit (strct [storage 2 2 0 [some (u 1), some (u 2)],
          storage 2 2 1 [some (u 3), some (u 4)]])))] [1],
        nd [.call 1 [.ref (B "w"), .own (lit (u 0))] [B "w"] [] false] [2],
        nd [.scopeExit [["w"]]] [3],
        nd [retStatus 0] []] },
      { params := [("t", "RingPair", .ref), ("i", "u64", .own)], row := [rowWrites "t"], syms := [(.at 100, "i")],
        locals := [("more", "bool", .own), ("cur", "Ring<u64>", .ref)],
        nodes := [
          nd [.init "more" (.leaf (lit (bool true)))] [1],
          nd [.formRef "cur" (via "t" [.field 0])] [2],
          nd [.branch (B "more")] [3, 6],
          nd [.update (via "cur" [.index "Ring<u64>" (.at 100)]) 2 [] []] [4],
          nd [.formRef "cur" (via "t" [.field 1])] [5],
          nd [.assign (B "more") (.leaf (lit (bool false))), .scopeExit []] [] (some 2),
          nd [.scopeExit [["more", "cur", "i"]]] [7],
          nd [retUnit] []] },
      keep],
           facts := [(1, .ltLen (.at 100) (via "cur"))] }
  prog :=
    let element := par "t" [.below 2 "cur", .index "i"]
    [ fn 0 (bnd [] []) [step 1, (callTo 1 [.ref [own "w"], litArg], [2], []), step 3, done],
      fn 1 (bnd [refP "t" "RingPair", valP "i" "u64"] [ent .writes "t" []]) [
        step 1, step 2, (.other, [3, 6], []), (callTo 2 [copyAtI element] 1, [4], [wr element]), step 5, step 2,
        step 7, done],
      keepFn ]
  nodes := [[0, 1, 2, 3], [0, 1, 2, 3, 4, 5, 6, 7], [0]]

#eval expectEq "an update through a reference a loop moves: the run"
  (cursorUpdated.failures, (checkRun cursorUpdated.low).findings.take 3) ([], [])
#eval expectEq "an update through a reference a loop moves, under `writes(t)`"
  (written cursorUpdated 3) (some ⟨1, 1, 1, 1⟩)
#eval expectEq "an update through a reference a loop moves, under `reads(t)`"
  (written cursorUpdated 3 (some [ent .reads "t" []])) (some ⟨1, 1, 0, 0⟩)

/-! ## The conditions on the written paths -/

#eval expectEq "the paths each program's controls write"
  ((positives ++ [("updated", updated), ("hostUpdated", hostUpdated), ("cursorUpdated", cursorUpdated)]).filterMap
    fun (n, x) => if writtenPathsResolve x.prog x.states then none else some n) []

/-- The states of `x` with each point's answers altered. -/
def altered (x : Both) (change : OverlapAt T → OverlapAt T) : String → Nat → OverlapAt T :=
  fun name i => change (x.states name i)

/-- `x`'s functions, each node of `f1` contributing `a` alone. -/
def contributing (x : Both) (a : PathAccess) : Prog T Clause :=
  x.prog.map fun f =>
    if f.name == fnName 1 then { f with body := f.body.map fun b => { b with contributes := fun _ => [a] } } else f

/- A path whose own cut resolves to nothing, for a target and for what a host
writes. -/
#eval expectEq "a written path whose root has no resolution"
  ([updated, hostUpdated].map fun x =>
    writtenPathsResolve x.prog (altered x fun o => { o with resolve := fun a => if a.steps.isEmpty then none else o.resolve a }))
  [false, false]

/-- `ReadCover.stateWritten`, its callee a host function. -/
def stateByHost : Prog T Clause :=
  (ReadCover.stateWritten []).prog.map fun f => if f.name == fnName 1 then { f with body := none, host := true } else f

/- A state is written through the binding of the statement that opens it. -/
#eval expectEq "a state a host writes, opened by a statement of the function and by none"
  ([fun o => o, fun o : OverlapAt T => { o with opened := [] }].map fun change =>
    writtenPathsResolve stateByHost (altered (ReadCover.stateWritten []) change)) [true, false]

/- A measure, named by the path and crossed by the reference a loop's summary
stands for. -/
#eval expectEq "a written path that names a measure"
  (writtenPathsResolve (contributing updated (wr (par "r" [.measure "len"]))) updated.states) false
#eval expectEq "a written path through a summary that crossed a measure"
  (let x := { cursorUpdated with crossed := [[], [(2, "cur")]] }; writtenPathsResolve x.prog x.states) false
#guard !(Loc.cover ⟨.refParam "t", []⟩ (2, "cur") [.deref] {} : Loc T).storageOnly
#guard !(Loc.path ⟨.refParam "t", [.content]⟩ : Loc T).storageOnly
#guard !(Loc.cover ⟨.refParam "t", []⟩ (2, "cur") [] { content := true } : Loc T).storageOnly

/-- Whether the summary that `cursorUpdated` writes through has its target in
storage under `t` at the update, the target the one the machine holds or
`other`. -/
def targetUnder (other : Option Sel := none) : Option Bool := do
  let x := cursorUpdated
  let m := RowCuts.machineAt x 3
  let (_, f) ← rootFrame m
  guard (f.point == (1, 3))
  let o := x.states (fnName 1) (x.map.node 1 3)
  let l ← o.resolve (par "t" [.below 2 "cur", .index "i"])
  let held := fun t : Nat × String => (m.store.root? (.binding f.act t.2)).bind Held.sel?
  guard (held (2, "cur")).isSome
  return l.storageOnly &&
    l.targetStored o.tc (valOf (stepVals x.low m [] x.tc) f.act) m.store f.act fun t => other.or (held t)

#eval expectEq "a summary's target: the one the run holds, and a place outside the summary's prefix"
  (targetUnder, targetUnder (some (.one (Place.binding ([], 0) "z")))) (some true, some false)

end WrittenBack
