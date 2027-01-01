module

public import Whitefoot.OwnProofs.TailSteps
public import Whitefoot.OwnProofs.ReferenceTracking
public import Whitefoot.OwnProofs.CallCover
public import Whitefoot.OwnProofs.OwnedMoves
public import Whitefoot.OwnProofs.ReferenceNames
public import Whitefoot.OwnProofs.SharesBound
public import Whitefoot.DescribeProof.PassedBase
public import Whitefoot.DescribeProof.PassedEntry
public import Whitefoot.DescribeProof.ClauseReads.PassedAtEnd

/-!
# A passed reference in the store the row leaves (part L8)

The entry node and the parameter declaration are read at the caller.
Agreement of the mode with the actual value is used only for the capture.
A binding the row consumed holds no reference (`moved_owned`), and the one the
base of a passed range lies in still holds a value.
-/

@[expose] public section


namespace Kernel.DescribeProof.EntryRows

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed} {w : Witness R} {permits : HostPermits}

/-- The actual selection at the last event has the recorded kind of
the parameter, a map's selected entries told from an ordinary run.
An update's old value precedes the listed arguments. -/
theorem selected_kind {C P Ty : Type} [Code C P] [DecidableEq Ty] (d : RowDone C P Ty)
    {runs : Nat → String → Option Bool} {initial : List (String × Held)}
    (named : programPlacesNamed d.R.tc d.R.pr d.R.prog = true)
    (formed : referencesFormed d.R.prog runs initial = true)
    (after : ReferenceKinds.HeldSo d.b (runs d.fn) d.store d.f.act)
    {fa : Nat} {cb : Body Ty}
    {e : Ev Ty} {ws : List (RPlace Ty)} (last : d.node.evs.getLast? = some e)
    (callee : e.callee = some (fa, ws)) (body : d.R.prog[fa]? = some cb)
    {i : Nat} {p : RPlace Ty} {x : String} {t : Ty} {v : Held}
    (arg : (CallAccess.callActuals e)[i]? = some (.ref p))
    (hk : cb.params[i + callOffset e]? = some (x, t, BindMode.ref))
    (selected : SelectedArgument d.context (d.R.val d.m d.f) d.store d.f.act
      (stateBeforeLast d.context d.input d.node.evs) p v)
    (target : v.targets.isSome = true) : v.base.map RunBase.keyed = runs fa x := by
  have shape : ∃ sel, v.sel? = some sel ∧ v.base.map RunBase.keyed = sel.run? := by
    cases v with
    | owned => cases target
    | ref q ks => exact ⟨.one q, rfl, rfl⟩
    | range b es ks => exact ⟨.elems b es, rfl, rfl⟩
  obtain ⟨sel, selects, base⟩ := shape
  rw [base]
  refine ReferenceKinds.argument_kind d.toRowWhole named formed after body (ws := ws) (off := callOffset e)
    (StructuralRow.split_last last) ?_ arg hk (selected.formed.trans selects)
  rcases Ev.callee_some callee with ⟨xs, dest, rfl⟩ | ⟨q, xs, rfl⟩
  · exact .inl ⟨rfl, dest, false, rfl⟩
  · exact .inr ⟨rfl, q, rfl⟩

private theorem passed_kind {C P Ty : Type} [Code C P] [DecidableEq Ty] (d : RowDone C P Ty)
    {runs : Nat → String → Option Bool} {initial : List (String × Held)}
    (named : programPlacesNamed d.R.tc d.R.pr d.R.prog = true)
    (formed : referencesFormed d.R.prog runs initial = true)
    (after : ReferenceKinds.HeldSo d.b (runs d.fn) d.store d.f.act)
    {entry resume : P} {args : List (String × Held)} {dests : List Place}
    (ctl : d.ctl = .call entry args dests resume) {fa : Nat} {cb : Body Ty}
    {e : Ev Ty} {ws : List (RPlace Ty)} (last : d.node.evs.getLast? = some e)
    (callee : e.callee = some (fa, ws)) (body : d.R.prog[fa]? = some cb)
    {x : String} {t : Ty} {v : Held} (param : (x, t, BindMode.ref) ∈ cb.params)
    (passed : (x, v) ∈ args) (target : v.targets.isSome = true) :
    v.base.map RunBase.keyed = runs fa x := by
  obtain ⟨⟨_, bind⟩, checked⟩ := d.checkedCall ctl last callee body
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 param
  obtain ⟨v', member, i, p, pos, arg, _, selected, _⟩ := checked.atParam bind hk
  have eq : v' = v := Option.some.inj ((bind.lookup member).symm.trans (bind.lookup passed))
  subst v' k
  exact selected_kind d named formed after last callee body arg hk selected target

/-- A transfer's call precedes its scope exits. Use the checked argument
at that event to identify the kind of the selection [FN-10]. -/
private theorem transferred_kind {C P Ty : Type} [Code C P] [DecidableEq Ty] (d : RowDone C P Ty)
    {runs : Nat → String → Option Bool} {initial : List (String × Held)}
    (named : programPlacesNamed d.R.tc d.R.pr d.R.prog = true)
    (formed : referencesFormed d.R.prog runs initial = true)
    (after : ReferenceKinds.HeldSo d.b (runs d.fn) d.store d.f.act)
    {entry : P} {args : List (String × Held)} {rel : List (Place × (Owned → List ObjId))}
    (ctl : d.ctl = .tail entry args rel) {x : String} {t : Ty} {v : Held}
    (param : (x, t, BindMode.ref) ∈ d.b.params)
    (passed : (x, v) ∈ args) (target : v.targets.isSome = true) :
    v.base.map RunBase.keyed = runs d.fn x := by
  obtain ⟨_, _, ws, dest, _, events, _, ⟨_, bind⟩, checked, _⟩ := d.checkedTail ctl
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 param
  obtain ⟨v', member, i, p, pos, arg, _, selected, _⟩ := checked.atParam bind hk
  have eq : v' = v := Option.some.inj ((bind.lookup member).symm.trans (bind.lookup passed))
  subst v' k
  have shape : ∃ sel, v.sel? = some sel ∧ v.base.map RunBase.keyed = sel.run? := by
    cases v with
    | owned => cases target
    | ref q ks => exact ⟨.one q, rfl, rfl⟩
    | range b es ks => exact ⟨.elems b es, rfl, rfl⟩
  obtain ⟨sel, selects, base⟩ := shape
  rw [base]
  exact ReferenceKinds.argument_kind d.toRowWhole named formed after d.body (ws := ws) (off := 0)
    events (.inl ⟨rfl, dest, true, rfl⟩) arg hk (selected.formed.trans selects)

/-- With no element type neither a written range nor a selected range
is possible, even if the list of selected elements is empty. With one,
the table gives both the mode and whether the elements are entries. -/
private theorem passed_mode (h : StaticPremises w permits src env start received)
    {rty : (R.setting src).Ty} {t : R.BodyTy} {v : Held} {mode : Option RangeMode} {recorded : Option Bool}
    (own : R.ownType src rty = some t)
    (kind : (v.base.isNone || ((R.cells src).rangeElem? t).isSome) = true)
    (written : mode.isSome = true → ((R.setting src).element rty).isSome = true)
    (table : parameterRunMatches ((R.setting src).element rty).isSome ((R.setting src).entryElement rty).isSome
      mode recorded = true)
    (selected : v.base.map RunBase.keyed = recorded) :
    v.base.isSome = mode.isSome ∧ ∀ b, v.base = some b → ((R.setting src).entryElement rty).isSome = b.keyed := by
  cases has : ((R.setting src).element rty).isSome with
  | true =>
    simp only [parameterRunMatches, has, Bool.not_true, Bool.false_or, beq_iff_eq] at table
    rw [table] at selected
    cases hv : v.base with
    | none =>
      cases mode with
      | none => exact ⟨rfl, fun _ no => by cases no⟩
      | some => simp [hv] at selected
    | some b =>
      cases mode with
      | none => simp [hv] at selected
      | some =>
        exact ⟨rfl, fun _ same => by cases same; simpa [hv] using selected.symm⟩
  | false =>
    have ordinary : mode.isSome = false := by
      cases hm : mode.isSome with
      | false => rfl
      | true => exact False.elim (by rw [written hm] at has; cases has)
    rw [ordinary]
    cases hv : v.base with
    | none => exact ⟨rfl, fun _ no => by cases no⟩
    | some _ =>
      have found : ((R.cells src).rangeElem? t).isSome = true := by simpa [hv] using kind
      obtain ⟨el, elem⟩ := Option.isSome_iff_exists.1 found
      rw [h.types.ranges rty t el own elem] at has
      cases has

/-- A binding of the activation that a completed row consumed whole is declared
to own its value, so it held no reference before the row. -/
private theorem moved_owned {C P Ty : Type} [Code C P] [DecidableEq Ty] (d : RowDone C P Ty)
    (names : ReferenceNames.Names d.m.store d.f.act d.b) {y : String}
    (moved : ∃ a ∈ RowEvent.accesses d.events, a.kind = .consume ∧ a.place = Place.binding d.f.act y) {held : Held}
    (root : d.m.store.root? (.binding d.f.act y) = some held) : held.targets = none := by
  obtain ⟨a, mem, take, at_⟩ := moved
  obtain ⟨t, decl⟩ := OwnedMoves.moved_own d mem take at_
  cases targets : held.targets with
  | none => rfl
  | some ts => exact absurd rfl (SharesKept.own_free d.reached d.body decl names y held ts root targets)

/-- `moved_owned`, of the row a frame executes, however that row ends. -/
theorem consumed_owned (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) {m : Machine SourcePt}
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt}
    (ready : Ready m s f) (found : m.strand? s = some strand)
    {store : Store} {events : List RowEvent} {c : Control SourcePt}
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events c)
    {y : String} (moved : ∃ a ∈ RowEvent.accesses events, a.kind = .consume ∧ a.place = Place.binding f.act y)
    {held : Held} (root : m.store.root? (.binding f.act y) = some held) : held.targets = none := by
  obtain ⟨owned, agreed⟩ := (h.runsAt free reach).owned
  obtain ⟨live, strand', there, _, pending, mode, rest, stack⟩ := ready
  obtain rfl : strand' = strand := Option.some.inj (there.symm.trans found)
  have running : (w.realized src env start received).run.Running
      m s strand' f := ⟨⟨owned.2.2.1, rfl, Realized.run_calm⟩, live, found, pending, mode, rest, stack⟩
  have row : (w.realized src env start received).result m strand' f = .ok store events c := ran
  obtain ⟨_, _, _, _, _, _, at'⟩ := SharesKept.at_of owned running row
  let d : RowDone (Started SiteCode) SourcePt R.BodyTy := SharesKept.contextOf owned agreed running stack row at'
  have names : ReferenceNames.NamesAt (w.realized src env start received).run m.store f := by
    have held := FrameSteps.ready (ReferenceNames.nameTracking (w.realized src env start received).run) owned live
      (List.mem_of_find?_eq_some found)
    unfold FrameSteps.Ready at held
    simp only [mode, stack] at held
    exact held.1.2.2
  exact moved_owned d (names d.fn d.j d.b d.point d.body) moved root

theorem passed_store {m : Machine SourcePt} (h : RunsAt w permits src env start received m)
    {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt}
    (ready : Ready m s f) (found : m.strand? s = some strand)
    {st : State (R.setting src)} {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    (state : R.stateAt src (SPt.of f.point) = some st)
    (listed : (SPt.of f.point, before, info) ∈ (R.symbolic src).owedCalls)
    {store : Store} {events : List RowEvent} {c : Control SourcePt} {pt : SourcePt} {args : List (String × Held)}
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events c)
    (enters : Entering c pt args)
    {a a1 : ArrivalAt (R.setting src)} {inputs values : SValuation → Prop}
    (given : ArgumentsGiven R src m s f st before info a inputs store events c a1 values)
    {v : SValuation} (hv : values v) (cover : CoversUnder (R.setting src) (st.applyAll before) a1 v)
    {x r : String} {u : Held} {ty rty : (R.setting src).Ty}
    (ref : info.refs.lookup x = some r)
    (content : contentIn (evalAll (R.setting src) v (st.applyAll before)) ((st.applyAll before).canon r) = some u)
    (type : (st.applyAll before).tyOf ((st.applyAll before).canon r) = some ty)
    (referent : (R.setting src).referent ty = some rty) :
    u.targets = some (heldPlaces u) ∧ selectorRootsLive (w.realized src env start received).run.lent store u = true ∧
    (∀ q ∈ heldPlaces u, a1.store.get? q = store.get? q) ∧
    (∀ y, (∃ a ∈ RowEvent.accesses events, a.kind = .consume ∧ a.place = Place.binding f.act y) →
      ∀ held, m.store.root? (.binding f.act y) = some held → held.targets = none) ∧
    (∀ b, u.base = some b → ∀ y, b.toPlace.root = .binding f.act y → store.root? (.binding f.act y) ≠ none) ∧
    ∃ boundary p, boundaryOf (R.functions src) info.callee = some boundary ∧ p ∈ boundary.params ∧
      p.name = x ∧ (∃ rt, ReferenceAt (R.cells src) store rt p.type u) ∧
      (∀ sig, R.SignatureOf src pt info.callee sig →
        ∃ q, captureTyped (R.setting src) rty (sig.ranges.lookup x) store q u = true) := by
  obtain ⟨_, _, i, g, sig, node, mem, point, name, key, lookup, entered, unique⟩ :=
    passed_entry h ready found state listed ran enters
  obtain ⟨param, passed, target, control⟩ :=
    reference_call ran enters.passes given (owed_formed h.accepts listed state) hv cover ref content type
  obtain ⟨owned, agreed⟩ := h.owned
  obtain ⟨live, strand', there, _, pending, mode, rest, stack⟩ := ready
  have sameStrand : strand' = strand := Option.some.inj (there.symm.trans found)
  subst strand'
  have running : (w.realized src env start received).run.Running m s strand f :=
    Realized.run_running.mpr ⟨h.reaches, live, found, pending, mode, rest, stack⟩
  have names : ReferenceNames.NamesAt (w.realized src env start received).run m.store f := by
    have held := FrameSteps.ready (ReferenceNames.nameTracking (w.realized src env start received).run) owned live
      (List.mem_of_find?_eq_some found)
    unfold FrameSteps.Ready at held
    simp only [mode, stack] at held
    exact held.1.2.2
  rcases control with ⟨entry, dests, resume, ctl⟩ | ⟨entry, rel, rfl⟩
  rotate_left
  · have same : entry = pt := Entering.unique (.inr (.inr ⟨rel, rfl⟩)) enters
    subst entry
    have row : (w.realized src env start received).run.result m strand f =
        .ok store events (.tail pt args rel) := ran
    obtain ⟨_, _, _, _, _, _, at'⟩ := SharesKept.at_of owned running row
    let d : RowDone (Started SiteCode) SourcePt R.BodyTy := SharesKept.contextOf owned agreed running stack row at'
    have enter := TailSteps.enters (d := d) (entry := pt) (bindings := args) (rel := rel) rfl
    have eq : i = d.fn := (Prod.mk.inj (Option.some.inj (node.symm.trans enter))).1
    subst i
    obtain ⟨_, _, _, _, _, _, _, ⟨_, bind⟩, _⟩ := d.checkedTail (entry := pt) (bindings := args) (rel := rel) rfl
    obtain ⟨boundary, p, of_g, hp, pname, inBody, own, _, written, table⟩ :=
      passed_parameter h.static d.body bind.distinct mem key (by rw [← point]; exact node) lookup entered param referent
    rw [name] at of_g
    have values := (d.tailValues rowBoundarySelected (entry := pt) (bindings := args) (rel := rel) rfl).1
    obtain ⟨fit, kind⟩ := values.reference x p.type inBody u passed
    have targets : u.targets = some (heldPlaces u) := by
      cases u with
      | owned => cases target
      | ref | range => rfl
    have sameStore : a1.store = store := given.2.2.2.2.1
    refine ⟨targets, values.selectors x p.type inBody u passed, fun q _ => by rw [sameStore],
      fun y moved held root => moved_owned d (names d.fn d.j d.b d.point d.body) moved root,
      fun b base y root => ?_, boundary, p, of_g, hp, pname, ⟨_, fit⟩, ?_⟩
    · have outside := StackOrder.tail_outside d.toRowWhole (entry := pt) (args := args) (rel := rel)
        rfl (x, u) passed _ targets
      have memBase : b.toPlace ∈ u.base.toList.map RunBase.toPlace ++ u.selectors := by
        simp [base]
      exact absurd root (outside_root (List.all_eq_true.mp outside.2 b.toPlace memBase) y)
    intro other actual
    rw [(unique other).1 actual]
    have initial := ReferenceKinds.held_before (R := (w.realized src env start received).run) h.ownership.named h.rows.references
      (fun u at_ => h.counted u (Realized.run_passedBy.mp at_)) owned live found stack
    have after := ReferenceKinds.row_held (R := (w.realized src env start received).run) h.ownership.named h.rows.references h.countedAt
      owned running stack row initial d.point d.body
    have selected := transferred_kind d h.ownership.named h.rows.references after
      (entry := pt) (args := args) (rel := rel) rfl inBody passed target
    obtain ⟨matches_, keyed⟩ := passed_mode (v := u) h.static own kind written table selected
    exact passed_capture h.static own fit kind matches_ keyed
  subst c
  have same : entry = pt := Entering.unique (.inl ⟨dests, resume, rfl⟩) enters
  subst entry
  have row : (w.realized src env start received).run.result m strand f =
      .ok store events (.call pt args dests resume) := ran
  obtain ⟨_, _, _, _, _, _, at'⟩ := SharesKept.at_of_outside owned running row
  let d : RowDone (Started SiteCode) SourcePt R.BodyTy := SharesKept.contextOf owned agreed running stack row at'
  obtain ⟨_, fa, cb, _, _, enter, body, _⟩ := rowCallArguments d rfl
  have eq : fa = i := (Prod.mk.inj (Option.some.inj (enter.symm.trans node))).1
  subst fa
  obtain ⟨_, fa', _, _, _, _, enter', last', called', _⟩ := callEdge at'.atNode at'.control
  have sameFn : fa' = i := (Prod.mk.inj (Option.some.inj (enter'.symm.trans enter))).1
  subst fa'
  obtain ⟨⟨_, bind⟩, _⟩ := d.checkedCall rfl last' called' body
  obtain ⟨boundary, p, of_g, hp, pname, inBody, own, _, written, table⟩ :=
    passed_parameter h.static body bind.distinct mem key (by rw [← point]; exact node) lookup entered param referent
  obtain ⟨targets, fit, kind, selectors, kept⟩ :=
    passed_contents d rfl enter body inBody passed given.2.2.2.2.1.1
  rw [name] at of_g
  refine ⟨targets, selectors, kept, fun y moved held root =>
      moved_owned d (names d.fn d.j d.b d.point d.body) moved root,
    fun b base y root => ?_, boundary, p, of_g, hp, pname, ⟨_, fit⟩, ?_⟩
  · obtain ⟨v', one, two, _⟩ := entry_pair bind.names bind.copies inBody
    have eq : u = v' := Option.some.inj ((bind.lookup passed).symm.trans (bind.lookup one))
    rw [← eq] at two
    exact base_present d rfl last' called' body bind.fresh inBody two base root
  intro other actual
  rw [(unique other).1 actual]
  have initial := ReferenceKinds.held_before (R := (w.realized src env start received).run) h.ownership.named h.rows.references
    (fun u at_ => h.counted u (Realized.run_passedBy.mp at_)) owned live found stack
  have after := ReferenceKinds.row_held (R := (w.realized src env start received).run) h.ownership.named h.rows.references h.countedAt
    owned running stack row initial d.point d.body
  have selected := passed_kind d h.ownership.named h.rows.references after rfl last' called' body inBody passed target
  obtain ⟨matches_, keyed⟩ := passed_mode (v := u) h.static own kind written table selected
  exact passed_capture h.static own fit kind matches_ keyed

end Kernel.DescribeProof.EntryRows
