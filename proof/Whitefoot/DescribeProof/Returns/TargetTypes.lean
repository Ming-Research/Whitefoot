module

public import Whitefoot.DescribeProof.Forms.Points
public import Whitefoot.DescribeProof.ReferentVersions.ActivationRows
public import Whitefoot.DescribeProof.Returns.CallBeside
public import Whitefoot.DescribeProof.Returns.TerminalKept
public import Whitefoot.DescribeProof.WaysKept.Enters
public import Whitefoot.OwnProofs.RowEntriesTyped
public import Whitefoot.OwnProofs.RowEstablished

/-!
# The types above a destination in a parameter's storage

At the end of its row a frame has a typed place for what each parameter it writes was
passed (`RowEntriesTyped`), and the value there fits but at the destinations the row's
control writes later. So each value from that place down to an update's destination has
the kind its type asks for, though the row took the value at the destination
(`target_typed`). The roots are typed as chapter 7 types them in the row's own store, as
the places the row passes are. The store the arguments were evaluated in has the same
shapes above the destination, which is what a way down to it reads (`destination_typed`).
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open StateProof StateProof.CallWrites _root_.Kernel.WaysKept

/-! ## After the row -/

section Row

variable {C P T : Type} [Code C P] [DecidableEq T]

/-- What the capture of a parameter of the type `t` selects has the type `e`. -/
def SelectedType (tc : TypeCells T) (t : T) : Held → T → Prop
  | .range .., e => tc.elem t = some e
  | _, e => t = e

/-- A place a written parameter was passed has its type after the row, and its value fits
but at the destinations still to be written. -/
theorem written_entry_typed (d : RowDone C P T) {x : String} {t : T} (param : (x, t, BindMode.ref) ∈ d.b.params)
    (writes : d.b.writesParam x = true) {c : Held} {ts : List Place}
    (saved : d.m.store.root? (.binding d.f.act (entryName x)) = some c) (targets : c.targets = some ts) {q : Place}
    (mem : q ∈ ts) (fixed : ∀ k, q.root ≠ .constant k) :
    ∃ e, SelectedType d.R.tc t c e ∧
      RowEdit.addressTy d.R.tc d.store (d.R.rootTy d.st.frames d.store) q = some e ∧
      holdsFitExcept d.R.tc d.store e q d.ctl.pendingDest = true := by
  have inRow : d.b.inRow x = true := by
    obtain ⟨e, he, both⟩ := List.any_eq_true.1 writes
    exact List.any_eq_true.2 ⟨e, he, (Bool.and_eq_true_iff.1 both).1⟩
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 param
  have typed := rowEntriesTyped C P T d
  unfold entriesTyped at typed
  have typed := List.all_eq_true.1 typed k (List.mem_range.2 (List.getElem?_eq_some_iff.1 hk).1)
  simp only [hk, inRow, Bool.not_true, Bool.false_or, argTyped, writes, Bool.false_and, Bool.or_false] at typed
  have fits := List.all_eq_true.1 (rowEntryTargetsFit C P T d) _ param
  have fits : selFitsExcept d.R.tc d.store d.ctl.pendingDest t (rootSel d.store d.f.act (.refParam x)) = true := by
    simpa [inRow] using fits
  have same := (rowPrefixReferences C P T d (rowPrefixBindings C P T d).1).2.1 x
  cases c with
  | owned => cases targets
  | ref p ks =>
    obtain rfl : [p] = ts := Option.some.inj targets
    obtain rfl := List.mem_singleton.1 mem
    have sel : rootSel d.store d.f.act (.refParam x) = some (.one q) := by
      rw [same]
      simp only [rootSel, saved]
    obtain ⟨ks', root⟩ := RowHeldFit.rootSel_param sel
    simp only [bindingTyped, root] at typed
    rw [sel] at fits
    exact ⟨t, rfl, CallFill.address_of_typed fixed typed, fits⟩
  | range b es ks =>
    obtain rfl : es = ts := Option.some.inj targets
    have sel : rootSel d.store d.f.act (.refParam x) = some (.elems b es) := by
      rw [same]
      simp only [rootSel, saved]
    obtain ⟨ks', root⟩ := RowHeldFit.rootSel_param sel
    simp only [bindingTyped, root] at typed
    rw [sel] at fits
    unfold selFitsExcept at fits
    cases run : d.R.tc.rangeElem? t with
    | none => simp [run] at fits
    | some e =>
      have elem := rangeElem_eq run
      simp only [run] at fits
      simp only [elem] at typed
      exact ⟨e, elem, CallFill.address_of_typed fixed (List.all_eq_true.1 typed q mem), List.all_eq_true.1 fits q mem⟩

omit [DecidableEq T] in
private theorem tag_of_fit {tc : TypeCells T} {t : T} (open_ : (tc.primitive t || tc.handle t) = false) {m : Nat}
    {a : Owned} {ps : List Path} (free : ps.contains [] = false) (fit : fitsF tc m t a ps = true) :
    a.tag?.isSome = true := by
  obtain ⟨np, nh⟩ := Bool.or_eq_false_iff.1 open_
  cases m with
  | zero => simp [fitsF] at fit
  | succ m =>
    cases a with
    | agg heap n parts => rfl
    | _ =>
      rw [fitsF] at fit
      simp only [free, np, nh, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at fit

private theorem tag_of_shape {v v' : Owned} (h : (Held.owned v).shape = (Held.owned v').shape) :
    v'.tag?.isSome = true → v.tag?.isSome = true := by
  intro tag
  cases v' <;> cases v <;> simp_all [Held.shape, Owned.tag?]

/-- From such a place down to a destination of the row every value has a tag where its type
is no storage, in any store with the shapes the row left above the destination. -/
theorem target_typed (d : RowDone C P T) (law : LawfulCells d.R.tc) {x : String} {t : T}
    (param : (x, t, BindMode.ref) ∈ d.b.params) (writes : d.b.writesParam x = true) {c : Held} {ts : List Place}
    (saved : d.m.store.root? (.binding d.f.act (entryName x)) = some c) (targets : c.targets = some ts) {q dest : Place}
    (mem : q ∈ ts) (pending : dest ∈ d.ctl.pendingDest) (over : q.covers dest = true) {s : Store}
    (agree : ∀ z : Place, dest.covers z = false → (s.get? z).map Held.shape = (d.store.get? z).map Held.shape) :
    ∃ e, SelectedType d.R.tc t c e ∧
      RowEdit.addressTy d.R.tc s (d.R.rootTy d.st.frames d.store) q = some e ∧
      ∀ z b v, q.covers z = true → z.covers dest = true → z ≠ dest →
        RowEdit.addressTy d.R.tc s (d.R.rootTy d.st.frames d.store) z = some b →
        (d.R.tc.primitive b || d.R.tc.handle b) = false → d.R.tc.elem b = none → s.get? z = some (.owned v) →
        v.tag?.isSome = true := by
  have inRow : d.b.inRow x = true := by
    obtain ⟨e, he, both⟩ := List.any_eq_true.1 writes
    exact List.any_eq_true.2 ⟨e, he, (Bool.and_eq_true_iff.1 both).1⟩
  have outside : outsideAct d.f.act q = true := by
    refine RowHeldFit.entry_outside d.toRowContext.toInput (z := q) ?_
    unfold rowEntryTargets rowHoles
    refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨(x, t, .ref), param, ?_⟩))
    simp only [inRow, beq_self_eq_true, Bool.and_self, ↓reduceIte, heldTargets, saved, Option.bind_some, targets,
      Option.getD_some]
    exact mem
  have alone : d.ctl.pendingDest = [dest] := by
    have acts := d.stepChecks.1
    simp only [stepActs, Bool.and_eq_true] at acts
    rcases RowOwners.pending_shape acts.2 pending with ⟨_, y, _, _, eq⟩ | ⟨_, _, _, _, _, alone, _⟩
    · have root : q.root = .binding d.f.act y := (ov_covers_iff.1 over).1.symm.trans (by rw [eq]; rfl)
      simp [outsideAct, root] at outside
    · exact alone
  have fixed : ∀ k, q.root ≠ .constant k := fun k root =>
    d.updateNotConstant d.history.agree alone ((ov_covers_iff.1 over).1.trans root)
  obtain ⟨e, type, address, fit⟩ := written_entry_typed d param writes saved targets mem fixed
  have moved : ∀ z : Place, z.covers dest = true → RowEdit.addressTy d.R.tc s (d.R.rootTy d.st.frames d.store) z =
      RowEdit.addressTy d.R.tc d.store (d.R.rootTy d.st.frames d.store) z := fun z above =>
    address_shapes fun y outer strict => agree y (Bool.eq_false_iff.2 fun hit =>
      Bool.false_ne_true (strict.symm.trans (ov_covers_trans above hit)))
  refine ⟨e, type, (moved q over).trans address, fun z b v below above strict typed plain _ there => ?_⟩
  have off : dest.covers z = false := Bool.eq_false_iff.2 fun hit => strict (covers_antisymm above hit)
  have shape := agree z off
  rw [there] at shape
  obtain ⟨v', there', shape⟩ : ∃ v', d.store.get? z = some (.owned v') ∧ (Held.owned v).shape = (Held.owned v').shape := by
    cases now : d.store.get? z with
    | none => rw [now] at shape; cases shape
    | some y =>
      rw [now] at shape
      have shape : (Held.owned v).shape = y.shape := Option.some.inj shape
      cases y with
      | owned v' => exact ⟨v', rfl, shape⟩
      | ref => cases v <;> simp [Held.shape] at shape
      | range => cases v <;> simp [Held.shape] at shape
  have around : ∀ n, n < z.path.length → d.store.holds ⟨z.root, z.path.take n⟩ = true := by
    intro n lt
    have eq : (⟨z.root, z.path.take n⟩ : Place).below (z.path.drop n) = z := by
      simp [Place.below, List.take_append_drop]
    obtain ⟨u, hu⟩ := EntriesTyped.get_owned_of_below (s := d.store) (a := ⟨z.root, z.path.take n⟩) (l := z.path.drop n)
      (w := v') (fun nil => by
        have len := congrArg List.length nil
        simp only [List.length_drop, List.length_nil] at len
        omega) (by rw [eq]; exact there')
    simp [Store.holds, hu]
  have here := RowHeldFit.project law fit address ((moved z above).symm.trans typed) below around
    (.inl (by simp [Store.holds, there']))
  have free : (exemptUnder z d.ctl.pendingDest).contains [] = false := by
    rw [alone]
    refine Bool.eq_false_iff.2 fun hit => ?_
    obtain ⟨y, hy, at_⟩ := List.mem_filterMap.1 (List.contains_iff_mem.1 hit)
    obtain rfl := List.mem_singleton.1 hy
    simp only [above, ↓reduceIte] at at_
    have nil := congrArg List.length (Option.some.inj at_)
    have le := (ov_covers_iff.1 above).2.length_le
    simp only [List.length_drop, List.length_nil] at nil
    have eq := (ov_covers_iff.1 above).2.eq_of_length (by omega)
    exact Bool.false_ne_true (off.symm.trans (ov_covers_iff.2 ⟨(ov_covers_iff.1 above).1.symm, by rw [eq]; exact List.prefix_refl _⟩))
  obtain ⟨u, hu, kind⟩ := holdsFit_get here free
  obtain rfl : v' = u := by
    rw [there'] at hu
    exact Held.owned.inj (Option.some.inj hu)
  exact tag_of_shape shape (tag_of_fit plain free kind)

end Row

/-! ## At the arguments of a call -/

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed} {made : Machine SourcePt} {earlier : List (Machine SourcePt)} {s : StrandId}
  {g : Frame SourcePt} {i j : Nat} {body : Body R.BodyTy} {fn : Fn R.BodyTy R.Clause} {view : BodyView R.BodyTy}
  {n : Nat} {o : OverlapAt R.BodyTy}

/-- A parameter at which the node contributes a write is one the body's row writes. -/
theorem path_written (h : StaticPremises w permits src env start received)
    (node : OwnWriteApart.NodeRow R w src made g i j body fn view n o) {y : PathAccess}
    (listed : y ∈ nodeContributes (R.functions src) view n) (write : y.write = true) {x : String}
    (root : y.path.root = .refParam x) {k : Node R.BodyTy} (atNode : body.nodes[j]? = some k) :
    body.writesParam x = true := by
  letI := R.bodyTypes src
  obtain ⟨e, member, same, cuts⟩ := ViewsProof.exhibited_cut (self := fn.boundary) node.bound listed root
  obtain ⟨z, hz, cat, len, path⟩ := ViewsProof.entry_states node.eff2 member
  have named : z.root = x := by
    have one := (CodePath.mk.inj (cuts z.steps.length len).2).1
    have two := (CodePath.mk.inj path).1
    exact SRoot.refParam.inj (two.symm.trans (one.trans root))
  obtain ⟨found, _⟩ := ViewsProof.viewAt_some node.view
  have here := (Bool.and_eq_true_iff.1 (ViewsProof.functionsAll_at
    (ViewsProof.clauses h.ownership.views.agree.program).rows node.code found)).1
  have rows := List.all_eq_true.1 here _ (List.mem_range.2 (List.getElem?_eq_some_iff.1 atNode).1)
  unfold OverlapAt.sameRow at rows
  have one := List.all_eq_true.1 (Bool.and_eq_true_iff.1 rows).1 z hz
  obtain ⟨e₇, he, entry⟩ := List.any_eq_true.1 (Bool.and_eq_true_iff.1 one).1
  unfold OverlapAt.sameEntry at entry
  simp only [Bool.and_eq_true] at entry
  obtain ⟨⟨cats, param⟩, _⟩ := entry
  rw [cat (same.trans write)] at cats
  refine List.any_eq_true.2 ⟨e₇, he, Bool.and_eq_true_iff.2 ⟨?_, by simpa using cats⟩⟩
  rw [← named]
  exact param

/-- **What a written parameter holds is typed down to the destination of a call** in the
store its arguments were evaluated in, by the roots as the calling row leaves them. -/
theorem destination_typed (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (node : OwnWriteApart.NodeRow R w src made g i j body fn view n o)
    {prior : List (Machine SourcePt)} {act : ActId} {strand : Strand SourcePt} {store : Store} {events : List RowEvent}
    {ctl : Control SourcePt} (outside : ctl.suppliedRow = false)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) made)
    (row : CallRow R src prior s act made earlier g strand store events ctl)
    {dest : Place} (pending : dest ∈ ctl.pendingDest) {now : Store}
    (agree : ∀ z : Place, dest.covers z = false → (now.get? z).map Held.shape = (store.get? z).map Held.shape)
    {placeTy : (R.setting src).Ty → Option R.BodyTy}
    (places : PlaceTypes (R.setting src) (R.cells src) (R.ownType src) placeTy (R.bodies src) w.nodeOf)
    {st : State (R.setting src)} {pre post : List (Act (R.setting src))}
    (state : R.stateAt src (SPt.of g.point) = some st)
    (listed : (SPt.of g.point, some st, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src))
    {root ver : String} {d : FormalReads} {ty : (R.setting src).Ty} {t : R.BodyTy}
    (formal : (st.applyAll pre).formal? root = some d) (version : (st.applyAll pre).rootVer root = some ver)
    (type : (st.applyAll pre).tyOf ver = some ty) (param : (d.parameter, t, BindMode.ref) ∈ body.params)
    {y : PathAccess} (contributes : y ∈ nodeContributes (R.functions src) view n) (write : y.write = true)
    (at_ : y.path.root = .refParam d.parameter) {c : Held}
    (saved : made.store.root? (.binding g.act (entryName d.parameter)) = some c) :
    ∀ x ∈ c.typedPlaces ty, x.1.covers dest = true →
      TypedAt (R.cells src) ((w.realized src env start received).run.rootTy strand.frames store) placeTy now dest x.1 x.2 ∧
        Rooted (R.cells src) placeTy (heldRange c) ty t := by
  letI := R.bodyTypes src
  obtain ⟨owned, run⟩ := (h.runsAt free reach).owned
  obtain ⟨going, other, found, _, idle, mode, rest, stack⟩ := id row.ready
  obtain rfl : other = strand := Option.some.inj (found.symm.trans row.running)
  have running : (w.realized src env start received).run.Running made s other g :=
    ⟨⟨owned.2.2.1, rfl, Realized.run_calm⟩, going, found, idle, mode, rest, stack⟩
  have res : (w.realized src env start received).run.result made other g = .ok store events ctl := row.row
  obtain ⟨k, l, b, step, _, _, place⟩ := SharesKept.at_of_outside owned running res outside
  have law : LawfulCells (R.cells src) := CountRows.cells_lawful owned
  have point : w.nodeOf g.point = some (k, l) := place.point
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (node.node.symm.trans point))
  obtain rfl : body = b := Option.some.inj (node.code.symm.trans place.body)
  have writes := path_written h.static node contributes write at_ place.atNode
  -- The type the declaration gives the parameter's referent.
  obtain ⟨_, mem⟩ := Formed.stated_entry h.reads state
  have own : R.ownType src ty = some t := by
    rw [Formed.symbolic_table] at mem
    obtain ⟨f, hf, mem⟩ := List.mem_flatMap.1 mem
    have name : (SPt.of g.point).fn = f.name := Formed.part_named R src h.reads hf _ mem
    obtain ⟨sig, x, xty, _, _, referent, rfl, fixed⟩ :=
      ReferentVersions.referent_fixed h.static hf listed name formal version type
    obtain ⟨rootTy, pageTy, pages, given, each⟩ := h.bindings f hf g.point i j body name node.node node.code
    have own : ((R.setting src).referent xty).bind (R.ownType src) = some t :=
      each x xty t .ref (fixed rootTy pageTy ⟨pages, given⟩)
        (StructuralRow.param_decl (boundNames_nodup (h.ownership.realizes free h.unlaunched).2.1
          (List.mem_of_getElem? node.code)) param)
    rw [referent] at own
    exact own
  have known : ∀ {q : Place} {tp : (R.setting src).Ty} {e : R.BodyTy}, R.ownType src tp = some e →
      RowEdit.addressTy (R.cells src) now ((w.realized src env start received).run.rootTy other.frames store) q = some e →
      placeTy tp = some e := by
    intro q tp e is address
    have roots := DescribeProof.WaysKept.rootType_match (placeTy := placeTy)
      (rt := (w.realized src env start received).run.rootTy other.frames store) fun r s at_ =>
        DescribeProof.WaysKept.root_typed places
          (show stackRootTy (R.bodies src) w.nodeOf other.frames store r = some s from at_)
    obtain ⟨tp', known, _⟩ := DescribeProof.WaysKept.addressTy_led places.steps roots address
    rwa [← places.one tp tp' e is known] at known
  have below := fun {ts : List Place} (targets : c.targets = some ts) {q : Place} (mem : q ∈ ts)
      (over : q.covers dest = true) =>
    target_typed (SharesKept.contextOf owned run running stack res place) law param writes saved targets mem pending over agree
  intro x mem over
  cases c with
  | owned => cases mem
  | ref p ks =>
    obtain rfl := List.mem_singleton.1 mem
    obtain ⟨e, is, address, tagged⟩ := below rfl (List.mem_singleton_self p) over
    obtain rfl : t = e := is
    exact ⟨⟨t, known own address, address, tagged⟩, fun _ => known own address, fun range => (Bool.false_ne_true range).elim⟩
  | range base es ks =>
    obtain ⟨el, element, mem⟩ := List.mem_flatMap.1 mem
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 mem
    obtain ⟨e, is, address, tagged⟩ := below rfl hq over
    obtain ⟨u, ownEl, elem⟩ := h.types.elements ty el t own (Option.mem_toList.1 element)
    obtain rfl : e = u := Option.some.inj ((show (R.cells src).elem t = some e from is).symm.trans elem)
    refine ⟨⟨e, known ownEl address, address, tagged⟩, fun range => (Bool.false_ne_true range.symm).elim,
      fun _ el' u element' elem' => ?_⟩
    obtain rfl : el = el' := Option.some.inj ((Option.mem_toList.1 element).symm.trans element')
    obtain rfl : e = u := Option.some.inj (elem.symm.trans elem')
    exact known ownEl address

end Kernel.DescribeProof.Returns
