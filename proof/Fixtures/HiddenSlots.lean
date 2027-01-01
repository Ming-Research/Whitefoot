import Fixtures.RowActsInstances

/-!
# What the hidden slots of a statement hold

`Reader.SlotsHold` says that each slot a row leaves for a later row of its
statement holds the content of its name (`hiddenSlots`). Each program here is
run, and at each machine whose point has such a slot the check compares the
two under the valuation of the arrival. The state there covers the arrival
whatever the slot holds, since the slot is no root of it, so only
`slotsAgree` refuses another value.
-/

namespace HiddenSlots

open Kernel Fixture DeclaredPlaces

/-- What a machine's point has in hidden slots: the slots with their names and
the part of the value each holds, those that hold something, whether the state
covers the arrival, and whether each slot holds the content of its name. -/
structure Found where
  pos : SPos
  phase : Nat
  slots : List (String × String × Option (Nat × Nat))
  full : List String
  covered : Bool
  agree : Bool
  deriving BEq, Repr

/-- The machines of a run whose point has hidden slots, with the content of
each slot as `change` gives it, and the number of results a slot comes with as
`count` gives it. The slots and the state are those of the point `as` gives for
the machine's. -/
def found (prm : RowParams) (text : String) (change : Held → Held) (count : Nat → Nat := id)
    (as : SourcePt → SourcePt := id) : List Found :=
  (treeOf text).toList.flatMap fun tree =>
    let c := symOf tree none prm
    let code : SourceCode := { source := readSource tree, params := prm }
    let F : FactsSpec (sourceStateSettingOf (typeDeclsOf tree)) :=
      { src := readSource tree, sym := c, derives := srcDerives, hist := fun _ => (), referent := referentBinding }
    (RowActsInstances.Destructuring.carried code F).filterMap fun k => do
      let f ← StatementInstances.atPoint k.prev
      let point := as f.point
      let slots := (hiddenSlots prm (declaredParams tree none) (readSource tree) c (Code.rowAt code point f.act) point f.act).map
        fun (slot, x, part) => (slot, x, part.map fun (i, n) => (i, count n))
      guard (!slots.isEmpty)
      let st ← stateAt c srcDerives (SPt.of point)
      let a := arrivalRead (sourceStateSettingOf (typeDeclsOf tree)) F.hist F.referent (some k.records) [] f k.prev
      let v := witnessValuation F.src a f.act f.point ((k.wits.lookup f.act).getD { last := f.point })
      let place := fun (slot : String) => Place.binding f.act slot
      let store := slots.foldl (fun s (slot, _) =>
        match s.get? (place slot) with
        | some h => s.setRoot (place slot).root (some (change h))
        | none => s) a.store
      let a' := { a with store }
      return {
        pos := point.pos, phase := point.phase, slots
        full := (slots.map (·.1)).filter fun slot => (store.get? (place slot)).isSome
        covered := StatementInstances.coversB st a' v
        agree := slotsAgree (sourceStateSettingOf (typeDeclsOf tree)) st v a' f.act slots }

/-- An assignment of a call's result, whose callee promises nothing of it. -/
def assigned : String := program "fn same(count: u64) -> made: u64 pure {\n  return count;\n}\n\n"
  ["  let x = 1_u64;", "  set x = same(count: 7_u64);"]

def assignedAt (agree : Bool) : Found :=
  { pos := [1], phase := 1, slots := [(hiddenName "result" [1], "[1].0 result", none)]
    full := [hiddenName "result" [1]], covered := true, agree }

-- The call's return leaves its result in the slot, and the name has it.
#guard found DeclaredPlaces.params assigned id == [assignedAt true]
-- Another value in the slot is refused, and by this alone.
#guard found DeclaredPlaces.params assigned (fun _ => .owned (.int 64 false 8)) == [assignedAt false]

/-- A return that releases a binding before it ends the activation. Its value
is one it reads, since the check gives no content to the result of an
operation that the return calls. -/
def released : String := program (purseDecl ++ "fn count_purse(first: u64) -> made: u64 pure {\n" ++
  "  let s = make_purse(first: first);\n  return s.count;\n}\n\n") ["  let x = count_purse(first: 6_u64);"]

def releasedAt (agree : Bool) : Found :=
  { pos := [1], phase := 4, slots := [(hiddenName "ret0" [1], "[1].0 value", none)]
    full := [hiddenName "ret0" [1]], covered := true, agree }

#guard found (releasing ["s"]) released id == [releasedAt true]
#guard found (releasing ["s"]) released (fun _ => .owned (.int 64 false 9)) == [releasedAt false]

/-- A return of two values that releases a binding first. Each value has a slot
of its own, which holds its part of the one value the end names. -/
def listed : String := program (purseDecl ++ "fn read_purse(first: u64) -> (a: u64, b: u64) pure {\n" ++
  "  let s = make_purse(first: first);\n  return s.count, first;\n}\n\n")
  ["  let (x, y) = read_purse(first: 6_u64);"]

def listedAt (agree : Bool) (n : Nat := 2) : Found :=
  { pos := [1], phase := 4
    slots := [(hiddenName "ret0" [1], "[1].0 values", some (0, n)),
      (hiddenName "ret1" [1], "[1].0 values", some (1, n))]
    full := [hiddenName "ret0" [1], hiddenName "ret1" [1]], covered := true, agree }

#guard found (releasing ["s"]) listed id == [listedAt true]
-- The first value in both slots is refused.
#guard found (releasing ["s"]) listed (fun _ => .owned (.int 64 false 8)) == [listedAt false]
-- So is a list of the two values where the return has three results.
#guard found (releasing ["s"]) listed id (fun _ => 3) == [listedAt false 3]

/-! ## The delayed write suffix in isolation (#2124)

The row machine can write a reference before a join. Whether a source
program can run that row depends on additional checks. In particular
namesFormed alone does not choose the mode of a result binding. -/

private def resultBody (mode : BindMode) : Body Nat :=
  { locals := [(hiddenName "ret0" [1], 0, mode), (hiddenName "ret1" [1], 0, .own)] }

#guard namesFormed [resultBody .own]
#guard namesFormed [resultBody .ref]
#guard (resultBody .own).decl? (hiddenName "ret0" [1]) == some (0, .own)
#guard (resultBody .ref).decl? (hiddenName "ret0" [1]) == some (0, .ref)

private def delayedWrites (reference : Bool) : Bool :=
  let a : ActId := ([], 0)
  let x := Place.binding a "x"
  let first := Place.binding a (hiddenName "ret0" [1])
  let second := Place.binding a (hiddenName "ret1" [1])
  let st : Store := { acts := [a], roots := [(x.root, .owned (.int 64 false 6))] }
  let v : Held := if reference then .ref x else .owned (.int 64 false 6)
  let w : Held := .owned (.int 64 false 9)
  let row : Row Nat := writeAll [(first, v), (second, w)] (.finish (.join 9))
  match execRow {} row st [] with
  | .ok u events (.join 9) =>
    u.get? first == some v && u.get? second == some w &&
    (ownedAll [v, w]).isNone == reference &&
    (events.any fun
      | .refBind root [target] _ => root == first.root && target == x
      | _ => false) == reference
  | _ => false

#guard delayedWrites false
#guard delayedWrites true

/-- The second call starts at phase 22. The result from the first
call must still agree with its original name when both values return. -/
def secondCall : String := program ("fn same(count: u64) -> made: u64 pure {\n  return count;\n}\n\n" ++
  "fn pair(n: u64) -> (a: u64, b: u64) pure {\n  return same(count: n), same(count: 7_u64);\n}\n\n")
  ["  let (x, y) = pair(n: 6_u64);"]

def listStages (agree : Bool) : List Found :=
  [{ pos := [0], phase := 22, slots := [("#list0", "[0].0 result", none)]
     full := ["#list0"], covered := true, agree },
   { pos := [0], phase := 17, slots := [("#list0", "[0].0 result", none), ("#list1", "[0].22 result", none)]
     full := ["#list0", "#list1"], covered := true, agree }]

#guard found DeclaredPlaces.params secondCall id == listStages true
-- Change just the old value, leaving the second call's result alone.
#guard found DeclaredPlaces.params secondCall (fun h =>
  if sameHeld (some h) (some (.owned (.int 64 false 6))) then .owned (.int 64 false 9) else h) == listStages false

end HiddenSlots
