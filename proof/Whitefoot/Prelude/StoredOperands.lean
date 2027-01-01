module

public import Whitefoot.ChapterSettingProof.WindowSelection
public import Whitefoot.Prelude.LinkedWindows
public import Whitefoot.StateProof.Entry
public import Whitefoot.Safety

/-! # The entry operands of an executed window operation -/

@[expose] public section


namespace Kernel.ChapterInput

variable {I : ChapterInput} {sig : EntrySig I.chapterSetting} {a : ArrivalAt I.chapterSetting}

private theorem frame_order (met : EntryMeets I.chapterSetting sig a) :
    ((entryFrame I.chapterSetting sig a).roots.map fun p => (p.name, Prelude.actualType p.ty)) =
      sig.params.map fun p => (p.1, Prelude.actualType p.2.1) := by
  let root := fun ((x, ty, _) : String × MT × Bool) =>
    match a.place x with
    | some p => (a.store.get? p).map fun h =>
        ({ name := x, root := p.root, held := h, ty } : RootEntry I.relSetting)
    | none => none
  suffices ∀ ps : List (String × MT × Bool), (∀ p ∈ ps, p ∈ sig.params) →
      ((ps.filterMap root).map fun p => (p.name, Prelude.actualType p.ty)) =
        ps.map fun p => (p.1, Prelude.actualType p.2.1) from this _ (fun _ mem => mem)
  intro ps
  induction ps with
  | nil => exact fun _ => rfl
  | cons p ps ih =>
    obtain ⟨x, ty, ref⟩ := p
    intro mem
    obtain ⟨q, h, place, held, _⟩ := met.1 x ty ref (mem _ (List.mem_cons_self ..))
    have tail := ih (fun y hy => mem y (List.mem_cons_of_mem _ hy))
    rw [List.filterMap_cons]
    simp only [root, place, held, Option.map_some, List.map_cons] at tail ⊢
    rw [tail]

private theorem declared_order {ps : List (BoundaryParam Ty)} {qs : List (String × MT)}
    (read : ps.mapM (fun p => some (p.name, if p.mode == .owned then MT.owned p.type
      else .ref (RefKind.ofReferent p.type))) = some qs) :
    (qs.map fun p => (p.1, Prelude.actualType p.2)) = ps.map fun p => (p.name, p.type) := by
  induction ps generalizing qs with
  | nil =>
    cases Option.some.inj read
    rfl
  | cons p ps ih =>
    rw [List.mapM_cons] at read
    obtain ⟨_, head, read⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨_, tail, read⟩ := Option.bind_eq_some_iff.mp read
    cases Option.some.inj read
    rw [← Option.some.inj head, List.map_cons, List.map_cons, ih tail]
    split
    · rfl
    · cases p.type <;> rfl

/-- Each declaration parameter contributes exactly one entry root,
including parameters whose name differs from the caller's formal. -/
theorem entry_operand_order {sel : Prelude.Specialization} {d : DeclaredFn I.chapterSetting}
    {name : String} (decl : sel.declared I.chapterSetting some = some d)
    (met : EntryMeets I.chapterSetting (d.sig name) a) :
    ((entryFrame I.chapterSetting (d.sig name) a).roots.map fun p =>
      (p.name, Prelude.actualType p.ty)) = sel.fn.boundary.params.map fun p => (p.name, p.type) := by
  rw [frame_order met]
  unfold Prelude.Specialization.declared at decl
  obtain ⟨ps, read, decl⟩ := Option.bind_eq_some_iff.mp decl
  split at decl
  · obtain ⟨_, _, decl⟩ := Option.bind_eq_some_iff.mp decl
    rw [← Option.some.inj decl]
    simp only [DeclaredFn.sig, Prelude.declaredAt, List.map_map, Function.comp_def]
    exact declared_order (ps := sel.fn.boundary.params) (qs := ps) read
  · cases decl

private theorem entry_held (met : EntryMeets I.chapterSetting sig a)
    {e : RootEntry I.relSetting} (mem : e ∈ (entryFrame I.chapterSetting sig a).roots) :
    typedHeld I.chapterSetting e.held e.ty = true ∧
    ∀ p ks, e.held = .ref p ks → ∃ ty v, I.chapterSetting.referent e.ty = some ty ∧
      ownedAt a.entry p = some v ∧ typedHeld I.chapterSetting (.owned v) ty = true := by
  obtain ⟨⟨x, ty, ref⟩, param, _, place, located, got, _, type⟩ :=
    StateProof.entryFrame_name mem
  obtain ⟨q, h, at_, held, typed, value, capture⟩ := met.1 x ty ref param
  obtain rfl := Option.some.inj (located.symm.trans at_)
  obtain rfl := Option.some.inj (got.symm.trans held)
  rw [type]
  refine ⟨typed, ?_⟩
  intro p ks eq
  cases ref with
  | false =>
    obtain ⟨_, own⟩ := value rfl
    rw [eq] at own
    cases own
  | true =>
    obtain ⟨_, _, rty, _, referent, cap⟩ := capture rfl
    rw [eq] at cap
    simp only [captureTyped, Bool.and_eq_true, Option.any_eq_true] at cap
    obtain ⟨⟨_, same⟩, v, found, fit⟩ := cap
    rw [beq_iff_eq.mp same] at found
    exact ⟨rty, v, referent, found, fit⟩

private theorem operand_type (met : EntryMeets I.chapterSetting sig a)
    {e : RootEntry I.relSetting} (mem : e ∈ (entryFrame I.chapterSetting sig a).roots)
    {o : MT × Owned} (read : storeOperand I.chapterSetting a.entry e = some o) :
    I.typed o.2 o.1 = true ∧ o.1.ownedTy? = some (Prelude.actualType e.ty) := by
  obtain ⟨typed, target⟩ := entry_held met mem
  cases held : e.held with
  | range => simp [storeOperand, held] at read
  | owned w =>
    rw [held] at typed
    simp only [typedHeld, Bool.and_eq_true] at typed
    have fit : I.typed w e.ty = true := typed.2
    have eq : (e.ty, w) = o := by
      simp [storeOperand, held] at read
      exact Option.some.inj read
    subst o
    refine ⟨fit, ?_⟩
    change MT.ownedTy? e.ty = _
    generalize e.ty = t at fit ⊢
    cases t <;> first | rfl | cases fit
  | ref p ks =>
    obtain ⟨ty, v, referent, got, fit⟩ := target p ks held
    have eq : (ty, v) = o := by
      simp [storeOperand, held, referent, got] at read
      exact Option.some.inj read
    subst o
    simp only [typedHeld, Bool.and_eq_true] at fit
    refine ⟨fit.2, ?_⟩
    change MT.ownedTy? ty = _
    generalize e.ty = t at referent ⊢
    cases t with
    | ref k => cases k <;> cases referent <;> rfl
    | owned | unread => cases referent

/-- No assumption on the result of the row, or on the clause reads of
the caller. A successful storeOperand list keeps parameter order. -/
theorem entry_operand_types (met : EntryMeets I.chapterSetting sig a) {os : List (MT × Owned)}
    (read : (entryFrame I.chapterSetting sig a).roots.mapM (storeOperand I.chapterSetting a.entry) = some os) :
    os.all (fun x => I.typed x.2 x.1) = true ∧
      os.mapM (fun x => MT.ownedTy? x.1) =
        some ((entryFrame I.chapterSetting sig a).roots.map fun p => Prelude.actualType p.ty) := by
  suffices ∀ ps : List (RootEntry I.chapterSetting.toRelSetting), (∀ p ∈ ps, p ∈ (entryFrame I.chapterSetting sig a).roots) →
      ∀ ys : List (MT × Owned), ps.mapM (storeOperand I.chapterSetting a.entry) = some ys →
        ys.all (fun x => I.typed x.2 x.1) = true ∧
        ys.mapM (fun x => MT.ownedTy? x.1) = some (ps.map fun p => Prelude.actualType p.ty) from
    this _ (fun _ mem => mem) os read
  intro ps
  induction ps with
  | nil =>
    intro _ ys eq
    cases Option.some.inj eq
    exact ⟨rfl, rfl⟩
  | cons p ps ih =>
    intro mem ys eq
    have parts := List.mapM_cons.symm.trans eq
    obtain ⟨(o : MT × Owned), head, parts⟩ := Option.bind_eq_some_iff.mp parts
    obtain ⟨(rest : List (MT × Owned)), tail, parts⟩ := Option.bind_eq_some_iff.mp parts
    have built : o :: rest = ys := Option.some.inj parts
    subst built
    obtain ⟨fit, ty⟩ := operand_type met (mem p (List.mem_cons_self ..)) head
    obtain ⟨fits, types⟩ := ih (fun x hx => mem x (List.mem_cons_of_mem _ hx)) rest tail
    constructor
    · simp only [List.all_cons, fit, fits, Bool.and_self]
    · rw [List.mapM_cons, types, ty]
      rfl

/-- A move can remove a binding before a later read. Separation of
the redirected bindings preserves the remaining arguments. A target
outside the consumed bindings keeps its entry value throughout. -/
theorem argument_reads {tc : TypeCells Ty} {act : ActId} {r : StrandReach} {s u : Store}
    {ps : List (BoundaryParam Ty)} {hs : List Held} {es : List RowEvent}
    (taken : Prelude.ArgumentSteps tc act r s ps hs es u)
    (apart : placesApart (ps.map fun p => (Place.binding act p.name).redirectBy r.redirect) = true) :
    (ps.map fun p => s.get? ((Place.binding act p.name).redirectBy r.redirect)) = hs.map some ∧
    ∀ z : Place, (∀ p ∈ ps, (p.mode == .owned && !tc.copy p.type) = true →
      ((Place.binding act p.name).redirectBy r.redirect).overlaps z = false) → u.get? z = s.get? z := by
  induction taken with
  | nil => exact ⟨rfl, fun _ _ => rfl⟩
  | @cons s t u ps hs es h p q kind at_ got step rest ih =>
    subst q
    rw [List.map_cons, placesApart, Bool.and_eq_true, List.all_eq_true] at apart
    obtain ⟨reads, stable⟩ := ih apart.2
    have kept : ∀ z : Place, ((p.mode == .owned && !tc.copy p.type) = true →
        ((Place.binding act p.name).redirectBy r.redirect).overlaps z = false) → t.get? z = s.get? z := by
      intro z outside
      split at step
      · rename_i move
        exact StateProof.get?_put_apart step.2 (outside move)
      · rw [step.2]
    constructor
    · rw [List.map_cons, List.map_cons, got, ← reads]
      congr 1
      apply List.map_inj_left.mpr
      intro x mem
      exact (kept _ fun _ => (Bool.not_eq_true' _).mp
        (apart.1 _ (List.mem_map_of_mem mem))).symm
    · intro z outside
      exact (stable z (fun x mem => outside x (List.mem_cons_of_mem _ mem))).trans
        (kept z (outside p (List.mem_cons_self ..)))

/-- What is left to prove of each operation (#2379), at the operands `params`
of one call: the values its row takes from the slots that the descriptor words
select, and its result, are those of the table's evaluator. The evaluator reads
the whole windows from the store at the call's entry. The row reads the
operands' places in the store `u`, at which its arguments have been taken. -/
def EditEvaluated (I : ChapterInput) (row : WindowRow) (tys : List Ty) (reach : StrandReach) (entry : Store)
    (params : List (RootEntry I.chapterSetting.toRelSetting)) : Prop :=
  ∀ u os words edit vs writes result v fs gs,
    (∀ e ∈ params, ∀ p ks, e.held = .ref p ks → entry.get? p = u.get? (p.redirectBy reach.redirect)) →
    params.mapM (storeOperand I.chapterSetting entry) = some os →
    Prelude.WordReads reach u (Prelude.descriptorPlaces row.op (params.map (·.held))) words fs →
    Prelude.windowEdit row tys (params.map (·.held)) words = some edit →
    Prelude.SlotReads reach u edit.inputs vs gs v → edit.finish vs = some (writes, result) →
    ∃ out, row.eval Layouts.machine tys (os.map Prod.snd) = some out ∧ out.result = result ∧
      out.windows.length = (windowPlaces (σ := I.chapterSetting) params).length

/-- The evaluation of this very entry row supplies the state result.
The caller still owes correspondence with the installed arguments,
preservation up to the operand reads, and what the operation itself owes
(`EditEvaluated`). None of these mentions the post-store or another
execution of the operation. -/
theorem linked_window_stored {c : Prelude.LinkedSites} {inputs : Inputs}
    {apps : List Prelude.Application} {i : Nat} {app : Prelude.Application}
    {sel : Prelude.Specialization} {row : WindowRow}
    (linked : Prelude.sourceDefinitions I.inv inputs apps = some c.definitions)
    (index : apps[i]? = some app)
    (chosen : Prelude.specializationOf app.name app.types app.consts I.inv = some sel)
    (lookup : windowRows.find? (·.op.spelling == sel.fn.name) = some row)
    (kept : row.consumes = false)
    {act : ActId} {reach : StrandReach} {s t : Store} {events : List RowEvent} {ctl : Control SourcePt}
    (ran : execRow reach (Code.rowAt c (Prelude.suppliedPt i) act) s [] = .ok t events ctl)
    (met : EntryMeets I.chapterSetting sig a)
    {d : DeclaredFn I.chapterSetting} {name : String}
    (decl : sel.declared I.chapterSetting some = some d) (signature : sig = d.sig name)
    (legal : ∀ ty ∈ sel.fn.boundary.params.map (·.type), ∀ w, w = ty ∨ boxContent ty = some w →
      ∀ pg e, winElem w ≠ some (.run pg e))
    (apart : placesApart (sel.fn.boundary.params.map fun p =>
      (Place.binding act p.name).redirectBy reach.redirect) = true)
    (bindings : ∀ e ∈ (entryFrame I.chapterSetting sig a).roots,
      s.get? ((Place.binding act e.name).redirectBy reach.redirect) = some e.held)
    (targets : ∀ e ∈ (entryFrame I.chapterSetting sig a).roots, ∀ p ks, e.held = .ref p ks →
      a.entry.get? p = s.get? (p.redirectBy reach.redirect) ∧
      ∀ b ∈ sel.fn.boundary.params, (b.mode == .owned &&
        !(Prelude.executionCells I.inv inputs).copy b.type) = true →
        ((Place.binding act b.name).redirectBy reach.redirect).overlaps (p.redirectBy reach.redirect) = false)
    (agrees : EditEvaluated I row (sel.fn.boundary.params.map (·.type)) reach a.entry
      (entryFrame I.chapterSetting sig a).roots) :
    ∃ os out, (entryFrame I.chapterSetting sig a).roots.mapM (storeOperand I.chapterSetting a.entry) = some os ∧
      row.eval Layouts.machine (sel.fn.boundary.params.map (·.type)) (os.map Prod.snd) = some out ∧
      storeGives I.chapterSetting sel.fn.name a.entry (entryFrame I.chapterSetting sig a).roots =
        some (out.windows, out.result) ∧
      out.windows.length = (windowPlaces (σ := I.chapterSetting) (entryFrame I.chapterSetting sig a).roots).length ∧
      ∃ u es, Prelude.ArgumentSteps (Prelude.executionCells I.inv inputs) act reach s sel.fn.boundary.params
          ((entryFrame I.chapterSetting sig a).roots.map (·.held)) es u ∧
        ∃ words edit vs writes v fs gs,
          Prelude.WindowRun (Prelude.executionCells I.inv inputs) row (sel.fn.boundary.params.map (·.type)) act
            ((entryFrame I.chapterSetting sig a).roots.map (·.held)) (Prelude.resumePt i) reach u ([] ++ es)
            t events ctl words edit vs writes out.result v fs gs := by
  obtain ⟨admits, hs, es, u, steps, words, edit, vs, writes, result, v, fs, gs, run⟩ :=
    Prelude.LinkedSites.window_entry linked index chosen lookup kept ran
  subst sig
  obtain ⟨initial, stable⟩ := argument_reads steps apart
  have order := entry_operand_order decl met
  have args : (entryFrame I.chapterSetting (d.sig name) a).roots.map (·.held) = hs := by
    apply (List.map_inj_right (f := some) (fun _ _ => Option.some.inj)).mp
    have names := congrArg (List.map fun (p : String × Ty) => s.get?
      ((Place.binding act p.1).redirectBy reach.redirect)) order
    simp only [List.map_map, Function.comp_def] at names ⊢
    rw [← initial, ← names]
    exact List.map_inj_left.mpr fun e mem => (bindings e mem).symm
  subst args
  have refs : ∀ e ∈ (entryFrame I.chapterSetting (d.sig name) a).roots, ∀ p ks, e.held = .ref p ks →
      a.entry.get? p = u.get? (p.redirectBy reach.redirect) := by
    intro e mem p ks eq
    obtain ⟨before, sep⟩ := targets e mem p ks eq
    exact before.trans (stable _ sep).symm
  have operand : ∀ e ∈ (entryFrame I.chapterSetting (d.sig name) a).roots,
      ∃ o, storeOperand I.chapterSetting a.entry e = some o := by
    intro e mem
    have taken := List.all_eq_true.mp (Prelude.windowEdit_operands run.edited) e.held (List.mem_map_of_mem mem)
    cases held : e.held with
    | owned w => exact ⟨(e.ty, w), by simp [storeOperand, held]⟩
    | ref p ks =>
      obtain ⟨ty, w, referent, got, _⟩ := (entry_held met mem).2 p ks held
      exact ⟨(ty, w), by simp [storeOperand, held, referent, got]⟩
    | range =>
      rw [held] at taken
      cases taken
  obtain ⟨os, read⟩ := Prelude.operands_stored operand
  obtain ⟨out, evaluated, same, count⟩ := agrees u os words edit vs writes result v fs gs refs read
    run.reads run.edited run.slots run.finished
  subst same
  obtain ⟨fits, types⟩ := entry_operand_types met read
  have ordered := congrArg (List.map Prod.snd) order
  simp only [List.map_map, Function.comp_def] at ordered
  rw [ordered] at types
  have elements := selectable_of_eval (I := I) (List.mem_of_find?_eq_some lookup) admits evaluated legal
  have stored := stored_eval lookup fits types admits elements
  refine ⟨os, out, read, evaluated, ?_, count, u, es, steps, words, edit, vs, writes, v, fs, gs, run⟩
  unfold storeGives
  rw [read, Option.bind_some]
  exact stored.trans (congrArg (Option.map fun out => (out.windows, out.result)) evaluated)

/-- The consuming entry leaves no retained window. Its release runs
between the two rows. The return implication applies to any store after
that work, without supplying a return step or bounding its delay. -/
theorem linked_free_stored {c : Prelude.LinkedSites} {inputs : Inputs} {apps : List Prelude.Application}
    {i : Nat} {app : Prelude.Application} {sel : Prelude.Specialization}
    (linked : Prelude.sourceDefinitions I.inv inputs apps = some c.definitions)
    (index : apps[i]? = some app)
    (chosen : Prelude.specializationOf app.name app.types app.consts I.inv = some sel)
    (free : sel.fn.name = "free_empty")
    {act : ActId} {reach : StrandReach} {s t : Store} {es : List RowEvent} {ctl : Control SourcePt}
    (ran : execRow reach (Code.rowAt c (Prelude.suppliedPt i) act) s [] = .ok t es ctl)
    {d : DeclaredFn I.chapterSetting}
    (decl : sel.declared I.chapterSetting some = some d)
    (met : EntryMeets I.chapterSetting (d.sig app.id) a)
    (bindings : ∀ e ∈ (entryFrame I.chapterSetting (d.sig app.id) a).roots,
      s.get? ((Place.binding act e.name).redirectBy reach.redirect) = some e.held) :
    storeGives I.chapterSetting "free_empty" a.entry
      (entryFrame I.chapterSetting (d.sig app.id) a).roots = some ([], .unit) ∧
    windowPlaces (σ := I.chapterSetting) (entryFrame I.chapterSetting (d.sig app.id) a).roots = [] ∧
    (∃ p : BoundaryParam Ty, sel.fn.boundary.params = [p] ∧ t = s ∧ ctl = .scopeExit [p.name]
      [(Place.binding act p.name, releaseWalk (Prelude.executionCells I.inv inputs) p.type)] (Prelude.resumePt i)) ∧
    ∀ r u v events ret, execRow r (Code.rowAt c (Prelude.resumePt i) act) u [] = .ok v events ret →
      ret = .ret [.unit] ∧ v = u ∧ events = [] := by
  obtain ⟨p, w, ps, admits, got, eval, unchanged, exit, resume⟩ :=
    Prelude.LinkedSites.free_entry linked index chosen free ran
  have order := entry_operand_order decl met
  rw [ps, List.map_cons, List.map_nil] at order
  obtain ⟨e, one, pair⟩ := List.map_eq_singleton_iff.mp order
  have held := bindings e (by rw [one]; exact List.mem_cons_self ..)
  rw [(Prod.mk.inj pair).1] at held
  have owned := Option.some.inj (held.symm.trans got)
  have read : (entryFrame I.chapterSetting (d.sig app.id) a).roots.mapM
      (storeOperand I.chapterSetting a.entry) = some [(e.ty, w)] := by
    rw [one, List.mapM_cons]
    simp only [storeOperand, owned] <;> rfl
  obtain ⟨fits, types⟩ := entry_operand_types met read
  rw [one, List.map_cons, List.map_nil, (Prod.mk.inj pair).2] at types
  have lookup : windowRows.find? (·.op.spelling == "free_empty") = some winFreeEmpty := rfl
  have stored := stored_eval (I := I) lookup fits types admits (by rfl)
  change I.rowStored "free_empty" [(e.ty, w)] =
    (winFreeEmpty.eval Layouts.machine [p.type] [w]).map (fun out => (out.windows, out.result)) at stored
  rw [eval] at stored
  refine ⟨?_, ?_, ⟨p, ps, unchanged, exit⟩, ?_⟩
  · unfold storeGives
    rw [read, Option.bind_some]
    exact stored
  · simp [one, windowPlaces, owned]
  · intro r u v events ret returned
    exact Prelude.LinkedSites.unit_resume linked resume returned

end Kernel.ChapterInput
