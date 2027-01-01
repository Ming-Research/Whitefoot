import Fixtures.CalleeNames
import Fixtures.SafetyControls
import Fixtures.SuppliedCallConditions
import Whitefoot.DescribeProof.Returns.ProgramWindows
import Whitefoot.DescribeProof.Returns.WindowOutputs
import Whitefoot.DescribeStatements.SuppliedTables
import Whitefoot.Prelude.Linked

/-!
# The premise on library calls holds of programs that call the library (#2274)

`SitePremises.suppliedTables` asks four things of a program that no proof gives
yet: the caller and the callee read one declaration (`contexts`), a close takes
its handle by value (`modes`), the row at a library point is one `supply` built
(`rows`), and a returned row of the window table was evaluated (`evaluated`).
Here each is met by small programs that make such calls, and each has a program
or a change it refuses.

`linkedReader` reads the program with the definitions its calls name.
`Reader.code` links no definition yet (`whyUnlinked`, #2452). So `contexts` and
`modes` are the premise's own statements of that reader, while `rows` and
`evaluated` read the row and the run from the linked code, at the points and
with the operands of the reader.
-/

namespace SuppliedTables

open Kernel Kernel.Prelude Fixture CallForms CallFormsTesting SuppliedCallStates SuppliedCallConditions
open Kernel.DescribeProof.Returns (SuppliedContexts CloseModes completeWindows signatureRefs)

/-! ## The reader of a linked program -/

/-- The declaration of an instance as the program reader gives it, from the
specialization that the program's call selects. -/
def declaration (p : SuppliedCallStates.Prog) (name : String) :
    Option (EntrySig p.setting × p.setting.Ty × List p.setting.Ty) := do
  let s ← p.spec? name
  let sig ← ReadProgram.suppliedSignature p.setting some { id := name, name := s.fn.name, types := [] } s
  let d ← s.declared p.setting some
  let written ← ReadProgram.writtenTypes (Inventory.of p.own)
    (s.fn.boundary.params.map fun q => (q.name, q.type)) s.fn.boundary.row
  return (sig, d.resultTy, written.map MT.owned)

def linkedReader (p : SuppliedCallStates.Prog) (l : Linked) : Reader :=
  { SafetyControls.readerOver p.setting (p.stateParams l) p.derives ValidityDigest.ofTrace
      { source := l.src, params := l.prm } with
    declaration := fun _ => declaration p
    layout := fun _ => CalleeNames.layoutOf l }

/-- The library targets of the calls in the source. -/
def suppliedTargets (l : Linked) : List CallTarget :=
  l.src.fns.flatMap fun f => (Tree.tokensList f.body).filterMap fun t =>
    (l.prm.target f.name t.start).filter fun c => match c.kind with
      | .supplied _ => true
      | .host .. => false

/-! ## One declaration for the caller and the callee -/

theorem contexts {p : SuppliedCallStates.Prog} (own : p.declaredAs = []) (l : Linked) :
    SuppliedContexts (linkedReader p l) SafetyControls.program := by
  intro caller offset t entry sig ty written d _ _ decl state
  change declaration p t.name = some (sig, ty, written) at decl
  change p.declared l.src t.name = some d at state
  obtain ⟨s, found, decl⟩ := Option.bind_eq_some_iff.mp decl
  obtain ⟨signed, read, decl⟩ := Option.bind_eq_some_iff.mp decl
  obtain ⟨_, _, decl⟩ := Option.bind_eq_some_iff.mp decl
  obtain ⟨_, _, decl⟩ := Option.bind_eq_some_iff.mp decl
  cases Option.some.inj decl
  have state : s.declared p.setting some = some d := by
    simpa [SuppliedCallStates.Prog.declared, own, found] using state
  obtain ⟨e, same, context, _⟩ := ReadProgram.suppliedSignature_parts read
  have same : s.declared p.setting some = some e := same
  cases Option.some.inj (same.symm.trans state)
  exact context

/-- Both readings of the declaration of each library function called: how many
there are, and whether their parameters have the same names and types. -/
def readings (p : SuppliedCallStates.Prog) : Option (Nat × Bool) := do
  let l ← p.linked
  let pairs ← (suppliedTargets l).mapM fun t => do
    let (sig, _, _) ← declaration p t.name
    let d ← p.declared l.src t.name
    return (sig.ctx.params, d.ctx.params)
  return (pairs.length, pairs.all fun (a, b) =>
    a.length == b.length && (a.zip b).all fun (x, y) => x.1 == y.1 && p.setting.sameTy x.2 y.2)

#guard readings (placing 1) == some (2, true)

-- A caller that reads the other instance's declaration does not agree.
#guard (forms.find? (·.what == "one function at two types")).any fun p =>
  (readings p).any (·.2) &&
  (readings { p with declaredAs := [("release#2", "release#3"), ("release#3", "release#2")] }).any (!·.2)

/-! ## The parts a program is linked from -/

theorem linked_parts {p : SuppliedCallStates.Prog} {l : Linked} (linked : p.linked = some l) :
    ∃ inv inputs start apps source prm tc calls,
      LinkedCode.ofInstances inv inputs start apps source = some l.code ∧
      l.prm = linkedParams prm tc apps (l.code.definitions.map (·.fn)) calls := by
  unfold SuppliedCallStates.Prog.linked link at linked
  obtain ⟨_, _, linked⟩ := Option.bind_eq_some_iff.mp linked
  obtain ⟨_, _, linked⟩ := Option.bind_eq_some_iff.mp linked
  obtain ⟨_, _, linked⟩ := Option.bind_eq_some_iff.mp linked
  obtain ⟨_, _, linked⟩ := Option.bind_eq_some_iff.mp linked
  obtain ⟨_, made, linked⟩ := Option.bind_eq_some_iff.mp linked
  cases Option.some.inj linked
  exact ⟨_, _, _, _, _, _, _, _, made, rfl⟩

private theorem specialization_name {name : String} {types : List Ty} {consts : List CArg} {inv : Inventory}
    {s : Specialization} (built : specializationOf name types consts inv = some s) : s.fn.name = name := by
  obtain ⟨f, found, built⟩ := Option.bind_eq_some_iff.mp built
  have named : f.name = name := by simpa using List.find?_some found
  unfold Function.instantiate Function.instantiateIn at built
  obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
  split at built <;> try contradiction
  obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
  cases Option.some.inj built
  exact named

/-! ## A close takes its handle by value -/

/-- Each linked close has parameters by value alone. -/
def closesByValue (ds : List (Definition (CallPoint SourcePt))) : Bool :=
  ds.all fun d => d.selected.all fun s =>
    decide (s.fn.name = "shared_close" → ∀ q ∈ d.fn.boundary.params, q.mode = .owned)

theorem modes {p : SuppliedCallStates.Prog} {l : Linked} (linked : p.linked = some l)
    (closes : closesByValue l.code.definitions = true) :
    CloseModes (linkedReader p l) SafetyControls.program := by
  intro caller offset t entry target kind close q hq
  change l.prm.target caller offset = some t at target
  obtain ⟨_, _, _, apps, _, _, _, calls, made, prm⟩ := linked_parts linked
  rw [prm] at target
  dsimp only [linkedParams] at target
  have indexed : ∀ {tc i}, targetAtIndex tc apps (l.code.definitions.map (·.fn)) i = some t →
      q.2 = .owned := by
    intro tc i found
    obtain ⟨app, fn, hi, hfn, _, same⟩ := targetAtIndex_origin found
    rw [same] at close hq
    rw [List.getElem?_map] at hfn
    obtain ⟨d, at_, rfl⟩ := Option.map_eq_some_iff.mp hfn
    obtain ⟨app', selected, _, happ, chose, _, eq⟩ := linkedDefinition made at_
    cases Option.some.inj (hi.symm.trans happ)
    have name : app.name = "shared_close" := by
      simpa [suppliedTarget, boundaryTarget] using close
    have picked : d.selected = some selected := by rw [eq]
    have owned := List.all_eq_true.mp closes d (List.mem_of_getElem? at_)
    rw [picked] at owned
    have owned := of_decide_eq_true owned ((specialization_name chose).trans name)
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    have same : (passedAs r != .owned) = false := (passedAs_owned r).trans (by simp [owned r hr])
    show passedAs r = .owned
    simpa using same
  split at target
  · exact indexed target
  · cases Option.some.inj target
    simp [hostTarget, boundaryTarget] at close
  · cases Option.some.inj target
    simp [hostTarget, boundaryTarget] at close
  · obtain ⟨old, _, target⟩ := Option.bind_eq_some_iff.mp target
    cases h : old.kind with
    | host fn writes ends =>
      simp only [inheritedTarget, h] at target
      cases Option.some.inj target
      rw [h] at kind
      cases kind
    | supplied pt =>
      simp only [inheritedTarget, h] at target
      split at target
      · obtain ⟨new, found, checked⟩ := Option.bind_eq_some_iff.mp target
        obtain ⟨_, _, same⟩ := Option.bind_eq_some_iff.mp checked
        cases Option.some.inj same
        exact indexed found
      · cases target

private def closingProgram : Option (Linked × List CallTarget) := do
  let p ← forms.find? (·.what == "a started close")
  let l ← p.linked
  return (l, (suppliedTargets l).filter (·.closes))

/-- A definition with a parameter taken by reference. -/
private def byReference (d : Definition (CallPoint SourcePt)) : Definition (CallPoint SourcePt) :=
  { d with fn := { d.fn with boundary := { d.fn.boundary with
      params := d.fn.boundary.params.map fun q => { q with mode := .ref } } } }

#guard closingProgram.any fun (l, closing) =>
  closing.map (·.name) == ["shared_close#1"] && closesByValue l.code.definitions &&
    !closesByValue (l.code.definitions.map byReference)

/-! ## The row at a library point -/

theorem linkedAt_pointOf (i : Nat) :
    linkedAt (pointOf (.enter i)) = .enter i ∧ linkedAt (pointOf (.resume i)) = .resume i := by
  constructor <;> simp [LinkedPoints.linkedAt, LinkedPoints.pointOf, suppliedPoint?, suppliedPt]

/-- What `RowsFromSupply` says, with the row read from the linked code. -/
theorem rows {p : SuppliedCallStates.Prog} {l : Linked} (linked : p.linked = some l) :
    ∀ pt name, ((linkedReader p l).layout SafetyControls.program).supplied pt = some name →
      ∃ tc inputs fn types consts entry next d row,
        supply tc inputs fn types consts entry next = some (d : Definition (CallPoint SourcePt)) ∧
        (row = d.first ∨ d.after = some row) ∧
        (∀ a, Code.rowAt l.code (linkedAt pt) a = row a) ∧
        (d.after.isSome = true →
          ((linkedReader p l).layout SafetyControls.program).supplied (pointOf next) = some name) := by
  obtain ⟨_, _, _, _, _, _, _, _, made, _⟩ := linked_parts linked
  let marks : CallPoint SourcePt → Option String := fun q => match q with
    | .source _ => none
    | .enter i => l.code.definitions[i]?.map (·.fn.name)
    | .resume i => l.code.definitions[i]?.bind fun d => d.after.map fun _ => d.fn.name
  have read : ∀ q, ((linkedReader p l).layout SafetyControls.program).supplied q = marks (linkedAt q) := by
    intro q
    change (l.code.realization (CalleeNames.sourceLayout l.src) fun _ _ _ => 0).supplied (linkedAt q) = _
    cases linkedAt q <;> rfl
  intro pt name marked
  rw [read] at marked
  generalize linkedAt pt = q at marked ⊢
  cases q with
  | source => cases marked
  | enter i =>
    obtain ⟨d, at_, named⟩ := Option.map_eq_some_iff.mp marked
    obtain ⟨_, _, d', _, _, built, rfl⟩ := linkedDefinition made at_
    refine ⟨_, _, _, _, _, _, _, d', d'.first, built, .inl rfl,
      fun a => (linkedRows at_ a).1, fun more => ?_⟩
    obtain ⟨row, after⟩ := Option.isSome_iff_exists.mp more
    rw [read, (linkedAt_pointOf i).2]
    change (l.code.definitions[i]?.bind fun d => d.after.map fun _ => d.fn.name) = some name
    rw [at_, Option.bind_some, after, Option.map_some, named]
  | resume i =>
    obtain ⟨d, at_, more⟩ := Option.bind_eq_some_iff.mp marked
    obtain ⟨row, after, named⟩ := Option.map_eq_some_iff.mp more
    obtain ⟨_, _, d', _, _, built, rfl⟩ := linkedDefinition made at_
    refine ⟨_, _, _, _, _, _, _, d', row, built, .inr after,
      fun a => (linkedRows at_ a).2 row after, fun _ => ?_⟩
    rw [read, (linkedAt_pointOf i).2]
    change (l.code.definitions[i]?.bind fun d => d.after.map fun _ => d.fn.name) = some name
    rw [at_, Option.bind_some, after, Option.map_some, named]

#print axioms rows

/-- The points among the first phases and the second ones that the layout marks. -/
private def marked (p : SuppliedCallStates.Prog) : Option (List (Nat × Nat × String)) := do
  let l ← p.linked
  let layout := CalleeNames.layoutOf l
  return (List.range 3).flatMap fun i => [0, 1].filterMap fun phase =>
    (layout.supplied { suppliedPt i with phase }).map fun name => (i, phase, name)

-- The object operations go on after their first row and the window rows do not.
-- Past the last definition nothing is marked.
#guard marked (placing 1) == some [(0, 0, "slots_new#0"), (1, 0, "place_back#1")]
#guard (forms.find? (·.what == "a started close")).any fun p =>
  marked p == some [(0, 0, "shared_new#0"), (0, 1, "shared_new#0"),
    (1, 0, "shared_close#1"), (1, 1, "shared_close#1")]

/-! ## The evaluation of a returned row -/

/-- The operands as `TableRowsEvaluated` reads them at the entry. -/
private def operands (p : SuppliedCallStates.Prog) (l : Linked) (sig : EntrySig p.setting) (m : Machine SourcePt)
    (s : StrandId) (f : Frame SourcePt) : List (RootEntry p.setting.toRelSetting) :=
  (linkedReader p l).enteredWith SafetyControls.program sig m s f

/-- The one execution of `place_back` that a run enters and returns from. The
operation's evaluation gives a result and its window at the operands of that
entry. It does not where the evaluator gives nothing or no window, or where the
operands are read in the store before the program's first step. -/
private def appended : Option (List Bool) := do
  let p := placing 1
  let l ← p.linked
  let ms := p.run l
  let name := "place_back#1"
  let (sig, _, _) ← declaration p name
  let [((m, s, f), _)] := definitionRuns l ms 1 | none
  let first ← ms.head?
  guard ((CalleeNames.layoutOf l).supplied f.point == some name)
  guard (p.setting.rowOp name == some "place_back" && windowRows.any (·.op.spelling == "place_back"))
  guard (signatureRefs (σ := p.setting) sig.params 0 == [("window", 0)] && p.setting.rowRefs name == [("window", 0)])
  let check := fun (eval : String → List (p.setting.Ty × Owned) → Option (List Owned × Owned)) (store : Store) =>
    completeWindows { p.setting with rowStored := eval } "place_back" store (operands p l sig m s f)
  return [check p.setting.rowStored m.store, check (fun _ _ => none) m.store,
    check (fun op os => (p.setting.rowStored op os).map fun out => ([], out.2)) m.store,
    check p.setting.rowStored first.store]

#guard appended == some [true, false, false, false]

/-! ## A growth and a taken element on the linked machine -/

private def u64 : Ty := .int 64 false
private def boxedSlots : Ty := Ty.prelude "Slots" [u64]

/-- The growth of `tests/programs/memory_statistics.wf`: one element, 73, in a
window whose capacity goes from 3 to 9. -/
private def growing : SuppliedCallStates.Prog :=
  { what := "a grown window"
    text := FirstCaseCorners.textOf (mainOf ["  let cell = box_slots_new::<u64>(capacity: 3_u64);",
      "  place_back(window: &cell.inner, value: 73_u64);", "  grow(cell: &cell, capacity: 9_u64);", exits "0_u8"])
    picks := [("box_slots_new", [u64], []), ("place_back", [boxedSlots, u64], []), ("grow", [u64], [])]
    env := ends 0 0 }

/-- The boxed window with the element 73 and this capacity. -/
private def holding (capacity : Nat) : Owned :=
  rebox (Kernel.DescribeProof.Returns.windowNode 1 capacity 0
    (Parts.ofList ((List.range capacity).map fun i => if i == 0 then some (u64V 73) else none)))

/-- The window before and after the growth, whether the row was followed and
evaluated, and the same two where the store keeps the old window and where the
evaluator gives nothing. -/
private def grown : Option (Bool × List (Bool × Bool)) := do
  let p := growing
  let l ← p.linked
  let name := "grow#2"
  let (sig, ty, _) ← declaration p name
  let [((m, s, f), (_, store, rs))] := definitionRuns l (p.run l) 2 | none
  let params := operands p l sig m s f
  let [place] := windowPlaces params | none
  guard (p.setting.rowOp name == some "grow")
  let check := fun (eval : String → List (p.setting.Ty × Owned) → Option (List Owned × Owned)) (after : Store) =>
    let σ := { p.setting with rowStored := eval }
    (rowExecuted σ name params
      { name := sig.contract.result, root := .binding f.act sig.contract.result,
        held := .owned (packResults rs), ty } m.store after, completeWindows σ "grow" m.store params)
  return (ownedAt m.store place == some (holding 3) && ownedAt store place == some (holding 9),
    [check p.setting.rowStored store, check p.setting.rowStored m.store, check (fun _ _ => none) store])

#guard grown == some (true, [(true, true), (false, true), (true, false)])

/-- A call with a result destination, beside a binding it does not name. -/
private def taking : SuppliedCallStates.Prog :=
  { what := "an element taken out of a window"
    text := FirstCaseCorners.textOf (mainOf ["  let w = slots_new::<u8, 1>();", "  place_back(window: &w, value: 7_u8);",
      "  let y = 5_u8;", "  let z = take_back(window: &w);", exits "z"])
    picks := [("slots_new", [.int 8 false], [.lit 1]), ("place_back", [slots1, .int 8 false], []),
      ("take_back", [slots1, .int 8 false], [])]
    env := ends 0 7 }

/-- What the caller's store is after a call, compared at the last row of the
definition and before the result is delivered. Outside the window the store is
the one the call was made from, with its empty destination emptied, and the
window is that one with the two declared parts written. Neither holds when a
written part is left out or is written elsewhere, nor when the destination
already has the result. -/
private def restored : Option (List Bool) := do
  let p := taking
  let l ← p.linked
  let ms := p.run l
  let (before, dests) ← ms.findSome? fun m => (readyOf m).findSome? fun (s, f) =>
    match rowOf l m s f with
    | some (.ok store _ (.call entry _ dests _)) => if pointOf entry == suppliedPt 2 then some (store, dests) else none
    | _ => none
  let [((m, s, f), (_, after, rs))] := definitionRuns l ms 2 | none
  let (sig, _, _) ← declaration p "take_back#2"
  let [window] := windowPlaces (operands p l sig m s f) | none
  let vacated := dests.filter fun d => (before.get? d).isNone
  let [dest] := vacated | none
  let other ← before.roots.findSome? fun (r, _) =>
    if before.get? ⟨r, []⟩ == some (.owned (codeV 5)) then some (Place.mk r []) else none
  let length := window.below [Layout.len]
  let slot := window.below (Layout.slotPath 0)
  let start := before.emptied vacated
  let same := fun (expected found : Store) =>
    (dest :: before.roots.map fun (r, _) => Place.mk r []).all fun q => expected.get? q == found.get? q
  let write := fun (q : Place) (v : Option Held) (t : Store) => t.put q v
  let none_ : Option Held := none
  let zero : Option Held := some (.owned (u64V 0))
  let edited ← (write length zero start).bind (write slot none_)
  let omitted ← write slot none_ start
  let misdirected ← (write length zero start).bind (write other none_)
  let delivered ← after.put dest (rs.head?.map .owned)
  return [same edited after, same omitted after, same misdirected after, same edited delivered]

#guard restored == some [true, false, false, false]

/-! ## The two statements of the reader, of whole programs -/

/-- `contexts` and `modes` together. A program supplies its linking and the
check of its closes. -/
theorem premises {p : SuppliedCallStates.Prog} {l : Linked} (own : p.declaredAs = []) (linked : p.linked = some l)
    (closes : closesByValue l.code.definitions = true) :
    SuppliedContexts (linkedReader p l) SafetyControls.program ∧
      CloseModes (linkedReader p l) SafetyControls.program :=
  ⟨contexts own l, modes linked closes⟩

/-- `premises` of a program, where its two checks pass. -/
private def shown (p : SuppliedCallStates.Prog) : Option (Σ' l, PLift
    (SuppliedContexts (linkedReader p l) SafetyControls.program ∧
      CloseModes (linkedReader p l) SafetyControls.program)) :=
  match linked : p.linked with
  | none => none
  | some l =>
    if closes : closesByValue l.code.definitions = true then
      match own : p.declaredAs with
      | [] => some ⟨l, ⟨premises own linked closes⟩⟩
      | _ :: _ => none
    else none

#guard (shown (placing 1)).isSome
#guard (forms.find? (·.what == "a started close")).any fun p => (shown p).isSome

end SuppliedTables
