module

public import Whitefoot.OwnProofs.RowNext
public import Whitefoot.OwnProofs.WalkOrder
public import Whitefoot.Prelude.Linked

/-!
# Creation by a linked decision cell definition

The release walk belongs to the row even if no transition is scheduled.
Only a taken step contributes an object to the execution's history.
-/

@[expose] public section


namespace Kernel.SuppliedCreation
open Prelude

abbrev content := Ty.prelude "DecisionState" []
abbrev initial := Owned.agg false 0 .nil

variable {P : Type} {c : LinkedCode P} {env : Env} {tc : TypeCells Ty}
  {m n : Machine (CallPoint P)} {s : StrandId} {st : Strand (CallPoint P)} {f : Frame (CallPoint P)}

/-- Linkage after specialization and the linker's renaming of the instance. -/
def Entry (c : LinkedCode P) (tc : TypeCells Ty) (p : CallPoint P) : Prop :=
  ∃ (i : Nat) (inputs : Inputs) (selected : Specialization) (d : Definition (CallPoint P)) (name : String),
    p = .enter i ∧ selected.fn.name = "decision_cell_new" ∧
    supplyNamed tc inputs selected.fn (.enter i : CallPoint P) (.resume i) = some d ∧
    c.definitions[i]? = some { d with fn := { d.fn with name }, selected := some selected }

/-- Recover the private creation row from the selected signature and
the actual instance table, even when several instances share a name stem. -/
theorem linked {inv : Inventory} {inputs : Inputs} {start : P} {apps : List Application}
    {source : List (Definition (CallPoint P)) → P → ActId → Row (CallPoint P)}
    {i : Nat} {d : Definition (CallPoint P)} {app : Application} {selected : Specialization}
    (built : LinkedCode.ofInstances inv inputs start apps source = some c)
    (found : c.definitions[i]? = some d) (index : apps[i]? = some app)
    (spec : specializationOf app.name app.types app.consts inv = some selected)
    (op : selected.fn.name = "decision_cell_new") (empty : selected.fn.boundary.params = []) :
    Entry c { L3.actualCells inv L3.segmentsLengths with entryOrder := inputs.maps.releases } (.enter i) := by
  obtain ⟨a, b, orig, ha, hb, supply, rename⟩ := linkedDefinition built found
  cases Option.some.inj (ha.symm.trans index)
  cases Option.some.inj (hb.symm.trans spec)
  refine ⟨i, inputs, selected, orig, app.id, rfl, op, ?_, found.trans (congrArg some rename)⟩
  unfold Prelude.supply at supply
  split at supply
  · have noWindow : windowRows.find? (fun r => r.op.spelling == "decision_cell_new") = none := by rfl
    simp only [empty, op, noWindow] at supply
    obtain ⟨result, _, supply⟩ := Option.bind_eq_some_iff.mp supply
    exact supply
  · cases supply

theorem entryRow (link : Entry c tc f.point) (reach : StrandReach) (store : Store) :
    ∃ i, f.point = .enter i ∧
      execRow reach (Code.rowAt c f.point f.act) store [] =
        .ok store [] (.create .word (releaseWalk tc content) initial (resultPlace f.act) (.resume i)) := by
  obtain ⟨i, inputs, fn, d, name, pt, op, supply, linked⟩ := link
  refine ⟨i, pt, ?_⟩
  rw [pt]
  change execRow reach (match c.definitions[i]? with
    | some x => x.first f.act
    | none => .outside "unknown prelude entry") store [] = _
  rw [linked]
  simp only [supplyNamed, op] at supply
  cases supply
  rfl

/-- Row evidence for the walk judgment. There is no step premise. -/
theorem row {store : Store} {events : List RowEvent} {kind : ObjKind} {walk : Owned → List ObjId}
    {value : Owned} {dest : Place} {next : CallPoint P} (link : Entry c tc f.point)
    (ran : execRow st.reach (Code.rowAt c f.point f.act) m.store [] =
      .ok store events (.create kind walk value dest next)) :
    store = m.store ∧ events = [] ∧ kind = .word ∧ walk = releaseWalk tc content ∧
    value = initial ∧ dest = resultPlace f.act ∧ ∃ i, f.point = .enter i ∧ next = .resume i := by
  obtain ⟨i, entry, result⟩ := entryRow link st.reach m.store
  rw [result] at ran
  cases ran
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, i, entry, rfl⟩

/-- A successful creation and the actual suffix from its successor. -/
def Created (c : LinkedCode P) (env : Env) (tc : TypeCells Ty) (atMachine : Machine (CallPoint P))
    (o : ObjId) : Prop :=
  ∃ before after s st f, RunningFrame c env before s st f ∧ Entry c tc f.point ∧
    o = (f.origin, (before.counts f.origin).creations) ∧ stepBy c env before s = some after ∧
    Reaches c env after atMachine

theorem Created.later {src : StepSource} {o : ObjId} (created : Created c env tc m o)
    (step : stepAt c env m src = some n) : Created c env tc n o := by
  obtain ⟨a, b, y, x, g, run, entry, key, made, suffix⟩ := created
  exact ⟨a, b, y, x, g, run, entry, key, made, suffix.tail step⟩

theorem taken (link : Entry c tc f.point) (run : RunningFrame c env m s st f)
    (step : stepBy c env m s = some n) :
    let o := (f.origin, (m.counts f.origin).creations)
    Created c env tc n o ∧ (n.counts f.origin).creations = o.2 + 1 ∧
    n.walks = m.walks ++ [(o, releaseWalk tc content)] ∧
    (m.store.setRoot (.word o) (some (.owned initial))).put (st.reached (resultPlace f.act))
      (some (.owned (.handle o))) = some n.store := by
  refine ⟨⟨m, n, s, st, f, run, link, rfl, step, .refl _⟩, ?_⟩
  obtain ⟨_, live, found, pending, mode, callers, frames⟩ := run
  obtain ⟨i, _, ran⟩ := entryRow link st.reach m.store
  obtain ⟨out, effects, ss⟩ := stepBy_next step
  unfold stepBy at step
  simp only [ss] at step
  split at step
  · cases step
    obtain ⟨_, ⟨x, hx, going⟩, fuel⟩ := stepStrand_next_shape ss
    rw [Option.some.inj (hx.symm.trans found)] at going
    rw [stepStrand_row live found going fuel pending mode] at ss
    unfold rowStep at ss
    have same : ({ st with steps := st.steps + 1 } : Strand (CallPoint P)).reach = st.reach := rfl
    rw [same] at ss
    simp only [frames, ran, applyControl] at ss
    split at ss
    · rename_i mc made
      cases ss
      have put := create_ok_store made
      have walks := WalkOrder.create_walks made
      simp only [RowEvent.accesses, List.filterMap_nil, List.map_nil, Machine.noteClaims, List.foldl_nil,
        Machine.emit_store, WalkOrder.emit_walks, Machine.counts, Machine.emit_origins] at put walks
      refine ⟨?_, walks, put⟩
      simp [commit, Machine.counts, Machine.setStrand, Machine.setCounts, Machine.noteClaims,
        RowEvent.accesses, Machine.emit_origins]
    · cases ss
  · cases step

end Kernel.SuppliedCreation
