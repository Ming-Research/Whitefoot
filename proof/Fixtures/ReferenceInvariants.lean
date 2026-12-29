import Fixtures.DeclaredPlaces

/-!
# A loop's invariant that reads through a reference (O6597)

`let a = 1_u64; let x = &a;`, then a counted loop with the invariant
`x^ <= 4_u64`, which the header owes at the entering and at each next-header
input [STATE-5]. Its read through `x` has to be defined there as well as its
value bounded. The programs are read from their source, and nothing binds `x`
again.
-/

namespace DeclaredPlaces.ReferenceInvariants

open Kernel Fixture

/-- The program where the variable enters the loop at `a` and the body is
`body`. -/
private def looping (a : Nat) (body : String) : String :=
  program "" [s!"  let a = {a}_u64;", "  let x = &a;", "  for (", "    i in 0_u64..2_u64,",
    "    invariant low: x^ <= 4_u64", "  ) {", "    " ++ body, "  }"]

/-- Whether every loop header of the program owes an invariant and accepts it. -/
private def accepted (a : Nat) (body : String) : Option Bool :=
  (treeOf (looping a body)).map fun tree =>
    let c := symOf tree
    let headers := c.table.filterMap fun (q, i) => match i with
      | .header e acts h => some (q, e, acts, h)
      | _ => none
    !headers.isEmpty && headers.all fun (q, e, acts, h) =>
      (stateAt c srcDerives e).any fun st =>
        !h.invariants.isEmpty && (headerRejection srcDerives h (st.applyAll acts)
          ((SymCode.nextInputs c q).filterMap fun (p, acts) => (stateAt c srcDerives p).map (·.applyAll acts))).isNone

#guard accepted 1 "let t = 1_u64;" == some true
#guard accepted 1 "set x^ = 3_u64;" == some true
-- Broken where the loop is entered, and by a write in the body.
#guard accepted 5 "let t = 1_u64;" == some false
#guard accepted 1 "set x^ = 5_u64;" == some false

/-! ## What a next input keeps (#2029)

Where nothing in the loop binds `x` again, the header takes its version from
the entering state alone, so its formation asks that each next input has it
too (`HeaderInfo.keptBy`), with each node of that state
(`HeaderInfo.keptByNexts`). -/

/-- What the loop's header answers of each of its next inputs, changed by
`change`, where the entering state is changed by `enter`. -/
private def kept (body : String) (change : ∀ {σ : StateSetting}, State σ → State σ)
    (enter : ∀ {σ : StateSetting}, State σ → State σ := fun st => st) : Option (List Bool) :=
  (treeOf (looping 1 body)).map fun tree =>
    let c := symOf tree
    c.table.flatMap fun (q, i) => match i with
      | .header e acts h => (SymCode.nextInputs c q).map fun (p, back) =>
        (stateAt c srcDerives e).any fun entering => (stateAt c srcDerives p).any fun st =>
          let input := change (st.applyAll back)
          h.keptBy (enter (entering.applyAll acts)) input && h.keptByNexts (enter (entering.applyAll acts)) [input]
      | _ => []

/-- The state without the node of `x`'s version. -/
private def withoutNode {σ : StateSetting} (st : State σ) : State σ :=
  let ver := (st.names.lookup "x").bind st.rootVer
  { st with nodes := st.nodes.filter fun n => some n.name != ver }

/-- The state with the kind, or the type, of `x`'s version taken from another
node that has a different one. -/
private def otherNode {σ : StateSetting} (kind : Bool) (st : State σ) : State σ :=
  let ver := (st.names.lookup "x").bind st.rootVer
  match st.nodes.find? fun n => some n.name == ver with
  | none => st
  | some n =>
    match st.nodes.find? fun m => if kind then !decide (m.kind = n.kind) else !σ.sameTy m.ty n.ty with
    | none => st
    | some m =>
      let changed := if kind then { n with kind := m.kind } else { n with ty := m.ty }
      { st with nodes := st.nodes.map fun k => if some k.name == ver then changed else k }

/-- The state with another version for `x`. -/
private def otherVersion {σ : StateSetting} (st : State σ) : State σ :=
  { st with roots := st.roots.map fun (r, ver) => if some r == st.names.lookup "x" then (r, "another") else (r, ver) }

/-- The state without a version for `a`, which `x` points at. -/
private def withoutTarget {σ : StateSetting} (st : State σ) : State σ :=
  { st with roots := st.roots.filter fun (r, _) => some r != st.names.lookup "a" }

#guard kept "let t = 1_u64;" (fun st => st) == some [true]
#guard kept "let t = 1_u64;" withoutNode == some [false]
#guard kept "let t = 1_u64;" (otherNode true) == some [false]
#guard kept "let t = 1_u64;" (otherNode false) == some [false]
#guard kept "let t = 1_u64;" otherVersion == some [false]
-- A root the reference points at that the loop is entered without is one of the
-- body, which has left scope at the next input.
#guard kept "let t = 1_u64;" (fun st => st) (enter := withoutTarget) == some [false]
#guard kept "let t = 1_u64;" withoutTarget (enter := withoutTarget) == some [true]

/-- The state where `a`'s version writes a value to a whole older version. -/
private def wholeWrite {σ : StateSetting} (st : State σ) : State σ :=
  let ver := (st.names.lookup "a").bind st.rootVer
  { st with nodes := st.nodes.map fun n =>
      if some n.name == ver then { n with kind := .ver (.write n.name [] (.value n.name)) } else n }

-- A root is at no such version where the loop is entered, whatever it is at the
-- next input.
#guard kept "let t = 1_u64;" wholeWrite (enter := wholeWrite) == some [false]
-- A reference the body binds again has a summary at the header, whatever its
-- version is at the next input.
#guard kept "set x = &a;" (fun st => st) == some [true]
#guard kept "set x = &a;" otherVersion == some [true]

/-- What the loop's header answers of the names its invariant reads, where the
entering state is changed by `enter` (`HeaderInfo.binderOwn`). -/
private def own (enter : ∀ {σ : StateSetting}, HeaderInfo → State σ → State σ) : Option (List Bool) :=
  (treeOf (looping 1 "let t = 1_u64;")).map fun tree =>
    let c := symOf tree
    c.table.flatMap fun (_, i) => match i with
      | .header e acts h => [(stateAt c srcDerives e).any fun entering =>
          h.binderOwn (enter h (entering.applyAll acts)) (h.stated.flatMap Stated.names).eraseDups]
      | _ => []

#guard own (fun _ st => st) == some [true]
-- A name of the entering state that named the counter's root would read the
-- counter's version in the iterations, and none where the loop is entered.
#guard own (fun h st =>
  { st with names := ("x", (h.counted.map (·.root)).getD "") :: st.names }) == some [false]
-- A counter that began at a reference would be read through.
#guard own (fun h st =>
  { st with names := ((h.counted.map (·.lower)).getD "", (st.names.lookup "x").getD "") :: st.names }) == some [false]

end DeclaredPlaces.ReferenceInvariants
