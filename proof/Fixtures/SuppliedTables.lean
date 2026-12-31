import Fixtures.CalleeNames
import Fixtures.SafetyControls
import Fixtures.SuppliedCallConditions
import Whitefoot.DescribeProof.Returns.ProgramWindows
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
`Reader.code` links no definition yet (`whyUnlinked`, #2301). So `contexts` and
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
  intro caller offset t entry target _ close q hq
  change l.prm.target caller offset = some t at target
  obtain ⟨_, _, _, apps, _, _, _, calls, made, prm⟩ := linked_parts linked
  rw [prm] at target
  dsimp only [linkedParams] at target
  split at target
  · split at target
    · next i _ _ app fn hi hfn =>
      cases Option.some.inj target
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
      exact owned r hr
    · cases target
  · cases Option.some.inj target
    simp [hostTarget, boundaryTarget] at close
  · cases Option.some.inj target
    simp [hostTarget, boundaryTarget] at close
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
  constructor <;> simp [LinkedPoints.linkedAt, LinkedPoints.pointOf, suppliedPt]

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
    change (l.code.realization _ _).supplied (linkedAt q) = _
    cases linkedAt q <;> rfl
  intro pt name marked
  rw [read] at marked
  generalize linkedAt pt = q at marked ⊢
  cases q with
  | source => cases marked
  | enter i =>
    obtain ⟨d, at_, named⟩ := Option.map_eq_some_iff.mp marked
    obtain ⟨_, _, d', _, _, built, rfl⟩ := linkedDefinition made at_
    refine ⟨_, _, _, _, _, _, _, d', d'.first, built, .inl rfl, fun a => ?_, fun more => ?_⟩
    · change (match l.code.definitions[i]? with
        | some d => d.first a
        | none => .outside "unknown prelude entry") = _
      rw [at_]
    · obtain ⟨row, after⟩ := Option.isSome_iff_exists.mp more
      rw [read, (linkedAt_pointOf i).2]
      change (l.code.definitions[i]?.bind fun d => d.after.map fun _ => d.fn.name) = some name
      rw [at_, Option.bind_some, after, Option.map_some, named]
  | resume i =>
    obtain ⟨d, at_, more⟩ := Option.bind_eq_some_iff.mp marked
    obtain ⟨row, after, named⟩ := Option.map_eq_some_iff.mp more
    obtain ⟨_, _, d', _, _, built, rfl⟩ := linkedDefinition made at_
    refine ⟨_, _, _, _, _, _, _, d', row, built, .inr after, fun a => ?_, fun _ => ?_⟩
    · change (match l.code.definitions[i]?.bind (·.after) with
        | some row => row a
        | none => .outside "unknown prelude continuation") = _
      rw [at_, Option.bind_some, after]
    · rw [read, (linkedAt_pointOf i).2]
      change (l.code.definitions[i]?.bind fun d => d.after.map fun _ => d.fn.name) = some name
      rw [at_, Option.bind_some, after, Option.map_some, named]

#print axioms rows

/-- The points among the first phases and the second ones that the layout marks. -/
private def marked (p : SuppliedCallStates.Prog) : Option (List (Nat × Nat × String)) := do
  let l ← p.linked
  let layout := CalleeNames.layoutOf l
  return (List.range 3).flatMap fun i => [0, 1].filterMap fun phase =>
    (layout.supplied { suppliedPt i with phase }).map fun name => (i, phase, name)

-- Only the close goes on after its first row, and past the last definition
-- nothing is marked.
#guard marked (placing 1) == some [(0, 0, "slots_new#0"), (1, 0, "place_back#1")]
#guard (forms.find? (·.what == "a started close")).any fun p =>
  marked p == some [(0, 0, "shared_new#0"), (1, 0, "shared_close#1"), (1, 1, "shared_close#1")]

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
