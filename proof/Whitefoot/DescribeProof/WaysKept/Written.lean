import Whitefoot.StateProof.CallWrites
import Whitefoot.StateProof.Follows

/-!
# Where the places of a substituted row lie (#2136)

The caller's row resolution uses the canonical name of a reference.
The return frame uses the parameter name. Both have the same capture,
so each place the caller takes from the callee's store is at or below a
target of a reference argument, including a single element of a range.
-/

namespace Kernel.WaysKept

open StateProof StateProof.CallReads StateProof.Extend

variable {σ : StateSetting} {st : State σ} {info : CallInfo σ} {v : SValuation}
  {params : List (RootEntry σ.toRelSetting)}

/-- The caller substitutes a reference from the argument list for the
parameter of each write. -/
theorem actual_ref {canon : String → String} {w u : String × RowRegion}
    (eq : info.actualWrite canon w = some u) :
    ∃ r, (w.1, r) ∈ info.refs ∧ u.1 = canon r := by
  unfold CallInfo.actualWrite at eq
  obtain ⟨r, found, eq⟩ := Option.bind_eq_some_iff.mp eq
  dsimp only at eq
  obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp eq
  obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp eq
  refine ⟨r, mem_of_lookup _ found, ?_⟩
  split at eq
  all_goals
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at eq
    grind

theorem argument_named (formed : CallReads.Formed info st) (args : ReturnArgs σ st info v params)
    {x r : String} (mem : (x, r) ∈ info.refs) :
    ∃ e ∈ params, e.name = x ∧ contentIn (evalAll σ v st) (st.canon r) = some e.held ∧
      st.tyOf (st.canon r) = some e.ty := by
  have names : params.map (·.name) = info.contract.params := by
    rw [← formed.params, ← args.1, List.map_map]
    rfl
  have key : x ∈ info.values.map (·.1) ++ info.refs.map (·.1) :=
    List.mem_append_right _ (List.mem_map.mpr ⟨_, mem, rfl⟩)
  have listed : x ∈ params.map (·.name) := by
    refine nodup_full _ _ (List.nodup_cons.mp args.2.1).2 ?_ ?_ _ key
    · intro y hy
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
      obtain ⟨_, pass, _⟩ := passed_of formed args he
      rw [← List.map_append]
      exact List.mem_map.mpr ⟨_, mem_of_lookup _ pass.arg, rfl⟩
    · rw [names, formed.count]
      exact Nat.le_refl _
  obtain ⟨e, he, name⟩ := List.mem_map.mp listed
  obtain ⟨u, pass, same⟩ := passed_of formed args he
  have sent : (e.name, r) ∈ info.refs := by rw [name]; exact mem
  rw [(same r sent).1]
  exact ⟨e, he, name, pass.held, pass.type⟩

/-- A row resolved through a capture selects places in its targets.
A range contributes its elements, never the range base alone. -/
theorem row_under {idx : String → Option Int} {ty : σ.Ty} {row : RowRegion} {value : Option Owned}
    {h : Held} {ps : List Place} (found : row.places σ idx ty h value = some ps) {p : Place} (mem : p ∈ ps) :
    ∃ q ∈ heldPlaces h, q.covers p = true := by
  unfold RowRegion.places at found
  dsimp only at found
  obtain ⟨_, _, parts⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_, _, physical⟩ := Extend.mapM_mem _ parts p mem
  exact FollowsProof.physical_held physical

private theorem whole_places {idx : String → Option Int} {ty : σ.Ty} {value : Option Owned}
    {h : Held} {ps : List Place} (found : RowRegion.places σ { path := [] } idx ty h value = some ps)
    {p : Place} (mem : p ∈ ps) : p ∈ heldPlaces h := by
  unfold RowRegion.places at found
  dsimp only at found
  obtain ⟨_, _, parts⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨part, listed, physical⟩ := Extend.mapM_mem _ parts p mem
  have obs := (List.mem_filter.mp listed).1
  cases h with
  | owned w =>
    obtain ⟨_, no, _⟩ := FollowsProof.physical_held physical
    cases no
  | ref q keys =>
    change part ∈ observePath σ idx [] [] ty value false at obs
    unfold observePath at obs
    simp only [Bool.false_eq_true, ↓reduceIte] at obs
    obtain rfl := List.mem_singleton.mp obs
    simpa [physicalObservation, heldPlaces, eq_comm] using physical
  | range base es keys =>
    change part ∈ observePath σ idx [] [] ty value true at obs
    unfold observePath at obs
    simp only [↓reduceIte] at obs
    split at obs
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp obs
      change (es[i]?.map fun q => (⟨q.root, q.path ++ []⟩ : Place)) = some p at physical
      obtain ⟨q, atIndex, eq⟩ := Option.map_eq_some_iff.mp physical
      have same : q = p := by simpa using eq
      rw [← same]
      exact List.mem_of_getElem? atIndex
    · obtain rfl := List.mem_singleton.mp obs
      cases physical

private theorem actual_whole {canon : String → String} {x : String} {u : String × RowRegion}
    (eq : info.actualWrite canon (x, { path := [] }) = some u) : u.2 = { path := [] } := by
  unfold CallInfo.actualWrite at eq
  obtain ⟨r, _, eq⟩ := Option.bind_eq_some_iff.mp eq
  have same : ((canon r, { path := [] }) : String × RowRegion) = u := Option.some.inj eq
  exact congrArg Prod.snd same.symm

/-- An actual write through this argument. A declared row that
selects no places supplies no such witness. -/
def WritesPlace (σ : StateSetting) (st : State σ) (info : CallInfo σ) (v : SValuation)
    (s : Store) (arg : Held) (t : σ.Ty) (d : Place) : Prop :=
  ∃ ref row, (ref, row) ∈ callWrites σ info st.canon ∧ contentIn (evalAll σ v st) ref = some arg ∧
    st.tyOf ref = some t ∧ ∃ tg ∈ (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)),
      ∃ qs, rowPlaces σ st v s ref tg row = some qs ∧ d ∈ qs

/-- Match a substituted write with its parameter and its selected row. -/
theorem written_region (wf : WF st) (formed : info.formedIn st = true)
    (args : ReturnArgs σ st info v params) {s : Store} {name : String} {p : Place}
    (mem : (name, p) ∈ callPlaces σ st info v s) :
    ∃ e ∈ params, ∃ row, (e.name, row) ∈ σ.rowWrites info.callee ∧
      WritesPlace σ st info v s e.held e.ty p ∧
      (∃ q ∈ heldPlaces e.held, q.covers p = true) ∧ (row = { path := [] } → p ∈ heldPlaces e.held) := by
  obtain ⟨u, hu, t, selected, _, listed⟩ := StateProof.CallWrites.mem_callPlaces.mp mem
  have member := hu
  obtain ⟨⟨x, row⟩, write, actual⟩ := List.mem_filterMap.mp hu
  obtain ⟨r, ref, canonical⟩ := actual_ref actual
  have checked := callFormed_of formed
  obtain ⟨e, he, name', here, type⟩ := argument_named checked.formed args ref
  obtain ⟨ref', row', eq, _, has⟩ := checked.writes _ write
  obtain rfl := Option.some.inj (actual.symm.trans eq)
  refine ⟨e, he, row, by rw [name']; exact write, ?_⟩
  change p ∈ (rowPlaces σ st v s ref' t row').getD [] at listed
  cases places : rowPlaces σ st v s ref' t row' with
  | none => simp [places] at listed
  | some ps =>
    simp only [places, Option.getD_some] at listed
    obtain ⟨h, _, _, _, _, held, _, _, _, _, found, _⟩ := StateProof.CallWrites.rowPlaces_spec places
    change contentIn (evalAll σ v st) (st.canon ref') = some h at held
    change ref' = st.canon r at canonical
    refine ⟨⟨ref', row', member, ?_, ?_, t, selected, ps, places, listed⟩, ?_⟩
    · rw [canonical]
      exact here
    · rw [canonical]
      exact type
    rw [wf.canon has, canonical, here] at held
    cases held
    refine ⟨row_under found listed, ?_⟩
    intro whole
    subst row
    have same : row' = { path := [] } := actual_whole eq
    subst row'
    exact whole_places found listed

/-- The reference parameter whose target covers the written place. -/
theorem written_argument (wf : WF st) (formed : info.formedIn st = true)
    (args : ReturnArgs σ st info v params) {s : Store} {name : String} {p : Place}
    (mem : (name, p) ∈ callPlaces σ st info v s) :
    ∃ e ∈ params, ∃ row, (e.name, row) ∈ σ.rowWrites info.callee ∧
      ∃ q ∈ heldPlaces e.held, q.covers p = true := by
  obtain ⟨e, he, row, written, _, under, _⟩ := written_region wf formed args mem
  exact ⟨e, he, row, written, under⟩

/-- Whole parameters contribute their exact targets, even when the
argument is a projected range. -/
theorem written_whole (wf : WF st) (formed : info.formedIn st = true)
    (args : ReturnArgs σ st info v params)
    (whole : ∀ x ∈ σ.rowWrites info.callee, x.2 = { path := [] })
    {s : Store} {name : String} {p : Place} (mem : (name, p) ∈ callPlaces σ st info v s) :
    ∃ e ∈ params, e.name ∈ (σ.rowWrites info.callee).map (·.1) ∧ p ∈ heldPlaces e.held := by
  obtain ⟨e, he, row, written, _, _, exactPlace⟩ := written_region wf formed args mem
  exact ⟨e, he, List.mem_map.mpr ⟨_, written, rfl⟩, exactPlace (whole _ written)⟩

end Kernel.WaysKept
