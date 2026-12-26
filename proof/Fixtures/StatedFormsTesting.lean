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
does: its fields are the type's, and its node is an allocation the type has
none of [STOR-3], so the value is not typed either. -/
def heapPair : Owned := .agg true 0 (.full (u 1) (.full (u 2) .nil))

#eval expectEq "an update that replaces a struct with copy" (judged (replacesPair (strct [u 1, u 2]))) (none, [])
#eval expectEq "refused: the same over a value that owns an object" (missed (replacesPair heapPair))
  ["callsTyped", "realizes"]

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
  ["callsTyped", "realizes", "ReturnedCopiesOwnNothing"]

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

/-! ## Copied targets inside other values, and calls beside them [OP-12, EFF-5] -/

/-- `set x.<steps> = make(x.<steps>);` on a part, of type `part`, of a value
`v` of a type `t` with copy; `make` returns `now`. -/
def updatesPart (t part : T) (v : Owned) (steps : List (StepR T)) (now : Owned) : Lowered :=
  { prog := [
      { result := some "Status",
        locals := [("x", t, .own)],
        nodes := [
          nd [.init "x" (.leaf (lit v))] [1],
          nd [.update (at_ "x" steps) 1 [] []] [2],
          nd [.read (at_ "x" steps)] [3],
          nd [.scopeExit [["x"]]] [4],
          nd [retStatus 0] []] },
      { params := [("old", part, .own)], result := some part,
        nodes := [nd [.scopeExit [["old"]]] [1], nd [.ret (some (.leaf (lit now))) none] []] }] }

/-- What the binding `x` of the first activation holds at some machine of the run. -/
def everHolds (L : Lowered) (x : String) (v : Owned) : Bool :=
  (machines L 80 (Machine.start L)).any fun m => m.store.get? (Place.binding ([], 0) x) == some (Held.owned v)

/-- Two arrays with copy, `[a, b]` and `[3]`. -/
def arrays (a b : Nat) : Owned := strct [full [u a, u b], full [u 3]]
def updatesField : Lowered := updatesPart "ArrayPair" "Array<u64>" (arrays 1 2) [.field 0] (full [u 7, u 8])

#eval expectEq "an update of an array inside a struct" (judged updatesField) (none, [])
#eval expectEq "the struct holds the result beside its other field"
  ([arrays 1 2, arrays 7 8, arrays 7 2].map (everHolds updatesField "x")) [true, true, false]

/-- `g(y: &Pair)` updates `y^` through `h(y^, &y^.a)`, whose row writes its
second parameter. The first argument reads `y^`, which the write overlaps, so
the call is refused [EFF-5 clause 2]. -/
def writesInside : Lowered :=
  { prog := [{
      locals := [("w", "Pair", .own)], result := some "Status",
      nodes := [
        nd [.init "w" (.leaf (lit (strct [u 1, u 2])))] [1],
        nd [.call 1 [.ref (B "w")] [B "w"] none false] [2],
        nd [.scopeExit [["w"]]] [3],
        nd [retStatus 0] []] },
    { params := [("y", "Pair", .ref)], row := [rowWrites "y"], result := some "unit",
      nodes := [nd [.update (via "y") 2 [.ref (via "y" [.field 0])] []] [1], nd [retUnit] []] },
    { params := [("old", "Pair", .own), ("q", "u64", .ref)], result := some "Pair", row := [rowWrites "q"],
      nodes := [
        nd [.assign (via "q") (.leaf (lit (u 9)))] [1],
        nd [.scopeExit [["old", "q"]]] [2],
        nd [.ret (some (.leaf (lit (strct [u 3, u 4])))) none] []] }] }

#eval expectEq "refused: a callee that writes inside the copied target" (missed writesInside).isEmpty false

/-- `set x = f(x);` twice, where `f(old: Pair)` holds `kept`, a copy of `old`,
updates it by `g` and returns it: a copied value is live at the return while
the caller waits with a copied target. -/
def updatesInUpdate : Lowered :=
  { prog := [
      { result := some "Status",
        locals := [("x", "Pair", .own)],
        nodes := [
          nd [.init "x" (.leaf (lit (strct [u 1, u 2])))] [1],
          nd [.update (B "x") 1 [] []] [2],
          nd [.update (B "x") 1 [] []] [3],
          nd [.scopeExit [["x"]]] [4],
          nd [retStatus 0] []] },
      { params := [("old", "Pair", .own)], locals := [("kept", "Pair", .own)], result := some "Pair",
        nodes := [
          nd [.init "kept" (.leaf (bare (B "old")))] [1],
          nd [.update (B "kept") 2 [] []] [2],
          nd [.scopeExit [["old"]]] [3],
          nd [.ret (some (.leaf (bare (B "kept")))) none] []] },
      { params := [("old", "Pair", .own)], result := some "Pair",
        nodes := [nd [.scopeExit [["old"]]] [1], nd [.ret (some (.leaf (lit (strct [u 3, u 4])))) none] []] }] }

#eval expectEq "an update by a function that updates its own copy" (judged updatesInUpdate) (none, [])

/-- `shared_read_share` of a read-only handle taken of a writable one: the
object has three handles of two types, each released. -/
def sharesRead (third : T) : Lowered :=
  { prog := [
      { result := some "Status",
        locals := [("h", "Shared", .own), ("r", "SharedRead", .own), ("q", third, .own)],
        nodes := [
          nd [.share "h" (.leaf (lit (u 1))) "u64"] [1],
          nd [.handle "r" (B "h")] [2],
          nd [.handle "q" (B "r")] [3],
          nd [.scopeExit [["h", "r", "q"]]] [4],
          nd [retStatus 0] []] }] }

#eval expectEq "a read-only handle of a read-only one of a writable one" (judged (sharesRead "SharedRead")) (none, [])
#eval expectEq "refused: write authority won back through a read-only handle" ((missed (sharesRead "Shared")).contains "callsTyped") true

end StatedForms
