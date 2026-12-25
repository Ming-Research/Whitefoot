import Fixtures.OwnershipStopsTesting

/-!
# Handles and updates the ownership form has to state (#1918)

A read-only handle taken of a writable one [SHARE-1], and an in-place update
of a target whose type has copy and is not primitive [OP-12]. Each lawful
program meets every premise of `OwnershipStepsProgress` along its run and ends;
each control misses the premise named.
-/

namespace StatedForms

open Kernel OwnFixture OwnStuck OwnStopsTesting

/-- What stops a program, and the premises it misses. -/
def judged (L : Lowered) : Option String × List String :=
  ((OwnStops.stop L).map (·.1), missed L)

/-- `shared_read(shared: &h)`: a further handle of the object `h`, a handle of
type `source`, names, bound to `r` of type `taken`. -/
def takesHandle (source taken state : T) (first : Owned) : Lowered :=
  { prog := [
      { result := some "Status",
        locals := [("h", source, .own), ("r", taken, .own)],
        nodes := [
          nd [.share "h" (.leaf (lit first)) state] [1],
          nd [.handle "r" (B "h")] [2],
          nd [.scopeExit [["h", "r"]]] [3],
          nd [retStatus 0] []] }] }

#eval expectEq "the same handle type" (judged (takesHandle "Shared" "Shared" "u64" (u 1))) (none, [])
#eval expectEq "a read-only handle of a writable one" (judged (takesHandle "Shared" "SharedRead" "u64" (u 1))) (none, [])
#eval expectEq "a read-only handle of a read-only one" (judged (takesHandle "SharedRead" "SharedRead" "u64" (u 1))) (none, [])
#eval expectEq "refused: a writable handle of a read-only one, a handle of another state"
  ([takesHandle "SharedRead" "Shared" "u64" (u 1), takesHandle "Shared<u8>" "SharedRead" "u8" (.int 8 false 1),
    takesHandle "Shared" "Shared<u8>" "u64" (u 1)].map fun L => (missed L).contains "callsTyped")
  [true, true, true]

/-- `set x = same(x);`, the target of type `t` holding `v`. -/
def updatesWhole (t : T) (v : Owned) : Lowered :=
  { prog := [
      { result := some "Status",
        locals := [("x", t, .own)],
        nodes := [
          nd [.init "x" (.leaf (lit v))] [1],
          nd [.update (B "x") 1 [] []] [2],
          nd [.scopeExit [["x"]]] [3],
          nd [retStatus 0] []] },
      { params := [("old", t, .own)], result := some t,
        nodes := [nd [.ret (some (.leaf (bare (B "old")))) none] []] }] }

def someByte : Owned := .agg false 1 (.full (.int 8 false 5) .nil)

#eval expectEq "an update of a u64" (judged (updatesWhole "u64" (u 1))) (none, [])
#eval expectEq "an update of a struct with copy" (judged (updatesWhole "Pair" (strct [u 1, u 2]))) (none, [])
#eval expectEq "an update of a Bool" (judged (updatesWhole "bool" (bool true))) (none, [])
#eval expectEq "an update of an enum with copy" (judged (updatesWhole "Option<u8>" someByte)) (none, [])
#eval expectEq "an update of a map's entry with copy" (judged (updatesEntry someByte "u8")) (none, [])

/-- `set x = make();` whose target of type `Pair` holds the value `v`, and
`make` returns another. -/
def replacesPair (v : Owned) : Lowered :=
  { prog := (updatesWhole "Pair" v).prog.take 1 ++ [
      { params := [("old", "Pair", .own)], result := some "Pair",
        nodes := [nd [.scopeExit [["old"]]] [1],
          nd [.ret (some (.leaf (lit (strct [u 3, u 4])))) none] []] }] }

/-- A `Pair` that owns a heap object, which no value of a type with copy
does. Its shape is the type's. -/
def heapPair : Owned := .agg true 0 (.full (u 1) (.full (u 2) .nil))

#eval expectEq "an update that replaces a struct with copy" (judged (replacesPair (strct [u 1, u 2]))) (none, [])
#eval expectEq "refused: the same over a value that owns an object" (missed (replacesPair heapPair)) ["realizes"]

/-- A function that returns a copy of its binding `out`, which holds `v`. -/
def returnsCopy (v : Owned) : Lowered :=
  { prog := [
      { result := some "Status",
        locals := [("x", "Pair", .own)],
        nodes := [
          nd [.call 1 [] [] (some "x") false] [1],
          nd [.scopeExit [["x"]]] [2],
          nd [retStatus 0] []] },
      { locals := [("out", "Pair", .own)], result := some "Pair",
        nodes := [nd [.init "out" (.leaf (lit v))] [1],
          nd [.ret (some (.leaf (bare (B "out")))) none] []] }] }

#eval expectEq "a returned copy" (judged (returnsCopy (strct [u 1, u 2]))) (none, [])
#eval expectEq "refused: a returned copy of a value that owns an object" (missed (returnsCopy heapPair))
  ["ReturnedCopiesOwnNothing"]

/-- A call that binds its result again to a live binding of type `t`. -/
def callsOver (t : T) (v : Owned) : Lowered :=
  { prog := [
      { result := some "Status",
        locals := [("x", t, .own)],
        nodes := [
          nd [.init "x" (.leaf (lit v))] [1],
          nd [.call 1 [] [] (some "x") false] [2],
          nd [.scopeExit [["x"]]] [3],
          nd [retStatus 0] []] },
      { result := some t, nodes := [nd [.ret (some (.leaf (lit v))) none] []] }] }

#eval expectEq "a call's result over a live u64" (judged (callsOver "u64" (u 1))) (none, [])
#eval expectEq "refused: a call's result over a live box" ((missed (callsOver "Box<u64>" (boxed (u 1)))).contains "programFormed") true

/-- A function that returns its parameter `old` through the binding `out`, as
a return holds its value while the parameters' scope ends. The type has copy,
so the value is read back out and `out` is live at the return [OWN-16]. -/
def returnsHeld (t : T) (v : Owned) : Lowered :=
  { prog := (updatesWhole t v).prog.take 1 ++ [
      { params := [("old", t, .own)], locals := [("out", t, .own)], result := some t,
        nodes := [nd [.init "out" (.leaf (bare (B "old"))), .scopeExit [["old"]]] [1],
          nd [.ret (some (.leaf (bare (B "out")))) none] []] }] }

#eval expectEq "a returned u64 held while its scope ends" (judged (returnsHeld "u64" (u 1))) (none, [])
#eval expectEq "a returned struct with copy held while its scope ends" (judged (returnsHeld "Pair" (strct [u 1, u 2]))) (none, [])

/-- `g(y: &Pair)` updates `y^` through `h(y^, &y^.a)`, and `h` passes its
reference on to `k`, which reads it; `main` waits with a reference into the
pair formed before the call. -/
def deepInside (pass : Bool) : Lowered :=
  { prog := [{
      locals := [("w", "Pair", .own), ("r", "u64", .ref)], result := some "Status",
      nodes := [
        nd [.init "w" (.leaf (lit (strct [u 1, u 2])))] [1],
        nd [.formRef "r" (at_ "w" [.field 1])] [2],
        nd [.call 1 [.ref (B "w")] [B "w"] none false] [3],
        nd [.scopeExit [["w", "r"]]] [4],
        nd [retStatus 0] []] },
    { params := [("y", "Pair", .ref)], row := [rowWrites "y"], result := some "unit",
      nodes := [
        nd [.update (via "y") 2 [.ref (via "y" [.field 0])] []] [1],
        nd [.read (via "y" [.field 0])] [2],
        nd [retUnit] []] },
    { params := [("old", "Pair", .own), ("q", "u64", .ref)], result := some "Pair", row := [rowReads "q"],
      nodes := [
        nd (if pass then [.call 3 [.ref (via "q")] [] none false] else [.read (via "q")]) [1],
        nd [.scopeExit [["old", "q"]]] [2],
        nd [.ret (some (.leaf (lit (strct [u 3, u 4])))) none] []] },
    { params := [("z", "u64", .ref)], row := [rowReads "z"], result := some "unit",
      nodes := [nd [.read (via "z")] [1], nd [retUnit] []] }] }

#eval expectEq "a reference into the updated struct, read by the callee and passed on"
  ([false, true].map fun pass => judged (deepInside pass)) [(none, []), (none, [])]

end StatedForms
