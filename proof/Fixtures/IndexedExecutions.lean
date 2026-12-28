import Fixtures.AccumulatedPlaces

/-! # Launch, join and results of boxed indexed updates -/

namespace IndexedExecutions

open Kernel DerivedSites AccumulatedPlaces

def boxed (bits : Nat) (values : List Int) : Held :=
  .owned (rebox (.fullArray (values.map (.int bits false ·))))

/-- The helper sets the low two bits, including where both were clear.
The temporary adds twice to the second element and once to the first. -/
def corpus (helper : Bool) : IO (List String) := do
  let id := if helper then "pos-indexed-helper-call" else "neg-indexed-temporary-root-write"
  let source ← IO.FS.readFile s!"../tests/conformance/cases/par2-{id}.wf"
  let [body, _] := source.splitOn (if helper then "fn composed()" else "fn main()")
    | throw <| IO.userError s!"{id}: cannot isolate reduce"
  let src := mainWith (body.splitOn "\n") ["  let value = reduce();"]
  let bits := if helper then 8 else 64
  let root := binderName (if helper then "filters" else "cells") [0]
  let expected := if helper then boxed 8 [19, 19, 16, 16] else boxed 64 [9, 13, 5, 5]
  let check : MemberProbe.LoopCheck := {
    fn := "reduce", pos := [1], count := 4
    cells := fun act cs => match cs with
      | [c] => c.cell == Place.binding act root &&
        (c.elements.any fun e => e.steps == [some 0, some Layout.slots, none] && e.takes 0 && e.takes 1) &&
        match c.family with
        | .op v op =>
          v == .int bits false 0 && op (.int bits false 3) (.int bits false 5) == .int bits false (if helper then 7 else 8)
        | _ => false
      | _ => false
    atExit := fun act st => st.get? (Place.binding act root) == some expected }
  return MemberProbe.wrong {
    name := id, source := src, loopCheck := some check,
    sites := some (loopCode src "reduce" [1]).sites,
    watch := [("value", [0], .owned (.int bits false (if helper then 19 else 9)))] }

/-- Empty iteration range, no slots, and a length copied before the
loop. At the upper bound the guard prevents a contribution. -/
def guardedBox (count size : Nat) (expected : List Int) : List String :=
  let src := mainOf ([s!"  let h = box_array_filled::<u64>(count: {size}_u64, value: 5_u64);",
    "  let n = h.inner.len;"] ++ times count ["    if i < n {",
    "      set h.inner[0_u64] = h.inner[0_u64] +wrap 1_u64;", "    }"])
  let a : Accepted := {
    name := s!"{count} iterations and {size} slots", source := src, first := [2],
    -- With no slots the guard is statically false for every iteration.
    cells := if size == 0 then [] else [(below "h" 0 ".0[0]", "+wrap u64")]
    watch := ("h", [0], boxed 64 expected) }
  let check : MemberProbe.LoopCheck := {
    fn := a.fn, pos := a.first, count
    cells := fun act cs => a.listed act cs && cs.all fun c => c.elements.any fun e => e.takes 0 && !e.takes 1 }
  MemberProbe.wrong {
    name := a.name, source := src, watch := [a.watch], loopCheck := some check,
    sites := some (loopCode src a.fn a.first).sites }

/-- The parameter can be positive, so the launch must supply a family.
On this call no element exists and the join must skip the untouched slot. -/
def emptyAtCall : List String :=
  let src := mainWith (["fn collect(n: u64) -> result: unit pure {",
    "  let h = box_array_filled::<u64>(count: n, value: 5_u64);"] ++
    times 2 ["    if i < h.inner.len {",
      "      set h.inner[0_u64] = h.inner[0_u64] +wrap 1_u64;", "    }"] ++
    ["  return unit;", "}"]) ["  collect(n: 0_u64);"]
  let a : Accepted := {
    name := "empty at the call", source := src, fn := "collect", first := [1]
    cells := [(below "h" 0 ".0[0]", "+wrap u64")] }
  let check : MemberProbe.LoopCheck := {
    fn := a.fn, pos := a.first, count := 2
    cells := fun act cs => match cs with
      | [c] => c.cell == Place.binding act (binderName "h" [0]) &&
        c.elements.any (fun e => e.steps == [some 0, some Layout.slots, some 0] && e.takes 0 && !e.takes 1)
      | _ => false
    atExit := fun act st => st.get? (Place.binding act (binderName "h" [0])) == some (boxed 64 []) }
  a.problem.toList ++ MemberProbe.wrong {
    name := a.name, source := src, watch := [], loopCheck := some check
    sites := some (loopCode src a.fn a.first).sites }

#eval show IO Unit from do
  let errors := (← corpus false) ++ (← corpus true) ++ guardedBox 0 2 [5, 5] ++
    guardedBox 2 0 [] ++ guardedBox 3 2 [7, 5] ++ emptyAtCall
  unless errors.isEmpty do throw <| IO.userError ("\n".intercalate errors)

end IndexedExecutions
