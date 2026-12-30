import Whitefoot.DescribeProof.ReportInterval
import Whitefoot.Prelude.ReaderWindows

/-! # Installed arguments at a window row that returns directly -/

namespace Kernel.Prelude

/-- The control follows from the selected definition even on stores
other than the one at installation. Clear and consuming operations
have separate release paths. -/
theorem LinkedSites.window_returning {c : LinkedSites} {inv : Inventory} {inputs : Inputs}
    {apps : List Application} {i : Nat} {app : Application} {sel : Specialization} {row : WindowRow}
    (linked : sourceDefinitions inv inputs apps = some c.definitions)
    (index : apps[i]? = some app)
    (chosen : specializationOf app.name app.types app.consts inv = some sel)
    (lookup : windowRows.find? (·.op.spelling == sel.fn.name) = some row)
    (kept : row.consumes = false) (direct : (row.op == .clear) = false)
    {s : StrandId} {st : Strand SourcePt} {f : Frame SourcePt} {below : List (Frame SourcePt)}
    (entry : f.point = suppliedPt i) (empty : st.pending = []) (mode : st.mode = .run)
    (stack : st.frames = f :: below) (inner : s ≠ [] ∨ below ≠ []) :
    FrameSlot.Returning c s st f below := by
  refine ⟨empty, mode, stack, inner, ?_⟩
  intro store out ev ctl ran
  rw [entry] at ran
  obtain ⟨_, _, _, _, _, _, _, result, _, _, _, _, _, exit⟩ :=
    window_entry (c := c) linked index chosen lookup kept ran
  refine ⟨[result.result], ?_⟩
  simpa only [WindowExit, direct, Bool.false_eq_true, ↓reduceIte] using exit

end Kernel.Prelude

namespace Kernel.Reader
open Prelude StrandLocal

private theorem apart_parameters (act : ActId) {names : List String} (once : names.Nodup) :
    placesApart (names.map (Place.binding act)) = true := by
  induction names with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨absent, tail⟩ := List.nodup_cons.mp once
    rw [List.map_cons, placesApart, Bool.and_eq_true, List.all_eq_true]
    refine ⟨?_, ih tail⟩
    intro p mem
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp mem
    have ne : x ≠ y := fun eq => absent (eq.symm ▸ hy)
    simp [Place.overlaps, Place.covers, Place.binding, ne, Ne.symm ne]

/-- Follow the frame installed by call or start to its ready row.
The interval can be empty. Isolation is used only for edges of other
sources, and only on the current parameter bindings. -/
theorem window_interval {c : LinkedSites} {env : Env} {tc : TypeCells Ty}
    {app : Application} {sel : Specialization} {i : Nat} {target : CallTarget}
    {sent hs : List Held} {before u out : Store} {es events : List RowEvent} {ctl : Control SourcePt}
    {start m last : Machine SourcePt} {prior later : List (Machine SourcePt)}
    {s y : StrandId} {st endSt : Strand SourcePt} {f g : Frame SourcePt}
    {below rest : List (Frame SourcePt)} {home : StrandId → StrandId}
    (selected : target = suppliedTarget tc app i { sel.fn with name := app.id })
    (count : sent.length = target.params.length)
    (bound : m.store = bindArgs before f.act (TargetInstallation.bindings target sent))
    (distinct : ((TargetInstallation.bindings target sent).map Prod.fst).Nodup)
    (initial : FrameStep.Inv m) (found : m.strand? s = some st)
    (returns : FrameSlot.Returning c s st f below)
    (history : ExecutionFrom c env start (last :: later))
    (same : FrameSlot.Same (m :: prior) (last :: later) s y st endSt f g)
    (own : home f.act.1 = s)
    (localArgs : ∀ p ∈ sel.fn.boundary.params,
      st.reached (Place.binding f.act p.name) = Place.binding f.act p.name)
    (isolation : ∀ a b earlier src,
      (m :: prior) <:+ (a :: earlier) → (b :: a :: earlier) <:+ (last :: later) →
      stepAt c env a src = some b → a.strand? s = some st → src ≠ .strand s → src ≠ .host s →
      SameOn (Readable home s st.holding) a.store b.store)
    (returned : DescribeProof.RanRow c last y endSt g rest out events ctl)
    (taken : ArgumentSteps tc g.act endSt.reach last.store sel.fn.boundary.params hs es u) :
    g = f ∧ endSt = st ∧ hs = sent := by
  have path := same.through
  rw [returns.stack, List.tail_cons] at path
  have final := returns.stays initial found history path
  have look := returned.found
  rw [same.strand] at look
  have eq : endSt = st := Option.some.inj (look.symm.trans final)
  have frames := returned.frames
  rw [eq, returns.stack] at frames
  have frame : g = f := (List.cons.inj frames).1.symm
  rw [eq, frame] at taken
  refine ⟨frame, eq, window_arguments selected count bound distinct ?_ ?_ taken⟩
  · intro p mem
    change last.store.get? (st.reached (Place.binding f.act p.name)) = _
    rw [localArgs p mem]
    apply path.receiver history
    intro a b earlier src left right step _ _
    obtain ⟨here, other, away⟩ := returns.intervening initial found history path left right step
    exact (isolation a b earlier src left right step here other away).root (.binding f.act p.name) own
  · have names : target.params.map Prod.fst = sel.fn.boundary.params.map (·.name) := by
      rw [selected]
      simp only [suppliedTarget, boundaryTarget, List.map_map, Function.comp_def]
    have len : (target.params.map Prod.fst).length ≤ sent.length := by
      simp only [List.length_map, count, Nat.le_refl]
    unfold TargetInstallation.bindings boundArgs at distinct
    rw [List.map_append, List.map_fst_zip len, names] at distinct
    have apart := apart_parameters f.act (List.nodup_append.mp distinct).1
    rw [List.map_map] at apart
    have unchanged : (sel.fn.boundary.params.map fun p =>
        (Place.binding f.act p.name).redirectBy st.reach.redirect) =
        sel.fn.boundary.params.map (fun p => Place.binding f.act p.name) :=
      List.map_inj_left.mpr localArgs
    rw [unchanged]
    exact apart

end Kernel.Reader
