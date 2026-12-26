import Fixtures.RowCuts

/-!
# The places a call's control writes under a function's declared row (#2097)

A callee's return and a host write after the row that made the call ends, at
places the control of that row names: the destination of each result, and what
the host writes through the arguments [FN-1, OP-12, HOST-3]. `CallRowComposes`
puts each of them that the caller was passed under a place an entry of the
caller's row names at the call. Here they are counted on runs, as
`Fixtures/RowCuts.lean` counts the accesses of a step.

The lowering has no host call, so the control of that case is given here, and
only chapter 9 judges it. That a position read after it moved names another
place is `CallConditions.MovedPosition`.
-/

namespace WrittenBack

open Kernel OwnFixture ViewsFixture Probe.Calls

/-- The places of a call's control `CallRowComposes` speaks of. -/
def spoken : Control Pt → List Place
  | .call _ _ dests _ => dests
  | _ => []

/-- The counts of the places the control of `f1`'s step at node `j` writes. -/
def written (x : Both) (j : Nat := 0) (row : Option EffRow := none) : Option RowCuts.Tally := do
  let m := RowCuts.machineAt x j
  let (st, f) ← rootFrame m
  guard (f.point == (1, j))
  let .ok _ _ ctl := execRow st.reach (x.low.rowAt f.point f.act) m.store [] | none
  RowCuts.countIn x m f j true ((spoken ctl).map fun q => (m.store, q)) row

/-! ## An element of a ring, updated by a function of the program -/

def slot (i : String) (k : Nat) : RPlace T × CodePath :=
  (via "r" [.index "Ring<u64>" (.at k)], par "r" [.index i])

/-- `keep(old: u64) -> u64`. -/
def keep : Body T :=
  { params := [("old", "u64", .own)], result := some "u64",
    nodes := [nd [.ret (some (.leaf (bare (B "old")))) none] []] }

def keepFn : Fn T Clause := fn 2 (bnd [valP "old" "u64"] [] ["u64"]) [gives "u64"]

/-- `f1(r: &Ring<u64>, i: u64, j: u64)`, whose body is `set r^[i] = keep(r^[i])`,
called with a ring of `3`, `4` and `5` in slots 1 to 3 of 4, `1` and `0`. -/
def updated : Both where
  low := { prog := [{
      locals := [("w", "Ring<u64>", .own)],
      nodes := [
        nd [.init "w" (.leaf (lit (storage 3 4 1 [none, some (u 3), some (u 4), some (u 5)])))] [1],
        nd [.call 1 [.ref (B "w"), .own (lit (u 1)), .own (lit (u 0))] [B "w"] none false] [2],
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
      [(callTo 2 [copyArg (slot "i" 100).2] 1, [1], [wr (slot "i" 100).2]), step 2, done],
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
writes its argument. `r^[j]` is slot 1 of `main`'s ring. -/
def hostUpdated : Both :=
  let place := (Place.binding ([], 0) "w").below [Layout.slots, 1]
  let toHost : Control Pt → Control Pt := fun
    | .call _ _ [dest] next => .host (fnName 2) [] false dest [place] next
    | ctl => ctl
  { updated with
    low := { updated.low with patch := [((1, 0), patchRow (fun _ h => h) toHost)] }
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
        nd [.call 1 [.ref (B "w"), .own (lit (u 0))] [B "w"] none false] [2],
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
        step 1, step 2, (.other, [3, 6], []), (callTo 2 [copyArg element] 1, [4], [wr element]), step 5, step 2,
        step 7, done],
      keepFn ]
  nodes := [[0, 1, 2, 3], [0, 1, 2, 3, 4, 5, 6, 7], [0]]

#eval expectEq "an update through a reference a loop moves: the run"
  (cursorUpdated.failures, (checkRun cursorUpdated.low).findings.take 3) ([], [])
#eval expectEq "an update through a reference a loop moves, under `writes(t)`"
  (written cursorUpdated 3) (some ⟨1, 1, 1, 1⟩)
#eval expectEq "an update through a reference a loop moves, under `reads(t)`"
  (written cursorUpdated 3 (some [ent .reads "t" []])) (some ⟨1, 1, 0, 0⟩)

end WrittenBack
