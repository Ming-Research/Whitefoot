import Whitefoot.OwnProofs.OccupiedSlots
import Whitefoot.OwnProofs.RowKeeps
import Whitefoot.OwnProofs.RowPop

/-!
# An event keeps the boundary shaped (part L4, block D, part 4c)

`rowShapeStep` proves `RowShapeStep`. Before a node's last event the boundary
of a node exempts nothing, and the event is one of those that do not end their
step. Whole bindings are `RowKeeps.lean`'s. An assignment over a value and
each write of an exchange put a fitting value over a value (`put_keeps`): the
place holds one where it is a value a whole place reaches through filled slots
(`Whole.occupied`), which the boundary's occupancy and the steps written after
a reference give (`Here.occupied_at`). An end take leaves its window without
its last element and with the length one less (`FitEdit.take_fit`). After the
node's last event the row's end gives the shape (`rowLiveFit`,
`rowEntryTargetsFit`, `openStateFit`).

`rowShapeStart_of_openState` gives the first boundary its shape from the
frame's agreement on entry and `OpenStateShapedOnEntry`.
-/

namespace Kernel.RowShape

open RowHeldFit

section Row

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {d : RowContext C P Ty}
variable {pre : List (Ev Ty)} {e : Ev Ty} {post : List (Ev Ty)} {s : Store} {prior : List RowEvent}

/-! ## Values under a whole place -/

/-- A place on an unchanged root is a filled slot in both stores or in
neither. -/
theorem filled_same {s u : Store} {q : Place} (r : u.root? q.root = s.root? q.root) :
    slotFilled d.R.tc u (RowKept.startTy d) q = slotFilled d.R.tc s (RowKept.startTy d) q := by
  rcases EntryOccupancy.slot_cases (tc := d.R.tc) q with all | ⟨p, j, rfl⟩
  · rw [all, all]
  · have r' : u.root? p.root = s.root? p.root := r
    refine EntryOccupancy.slotFilled_same (RowTail.storageAt_congr r' rfl) fun _ _ => ?_
    have word : ∀ i, wordAt u p i = wordAt s p i := fun i => by
      unfold wordAt
      rw [RowTail.get_congr (s := u) (u := s) (p := p.below [i]) r']
    unfold descriptor
    simp only [word]

theorem fit_value {u : Store} {T : Ty} {q : Place} (h : holdsFitExcept d.R.tc u T q [] = true) :
    ∃ w, u.get? q = some (.owned w) := by
  obtain ⟨v, hv, _⟩ := holdsFit_get h (by simp [exemptUnder])
  exact ⟨v, hv⟩

/-- A typed place under a whole one holds a value where it is no vacant
slot. -/
theorem Whole.occupied {u : Store} {T t : Ty} {Z q : Place} (h : Whole d u T Z) (cov : Z.covers q = true)
    (tq : RowEdit.addressTy d.R.tc u (RowKept.startTy d) q = some t) (ex : u.placeExists q = true)
    (filled : slotFilled d.R.tc u (RowKept.startTy d) q = true) : ∃ w, u.get? q = some (.owned w) :=
  fit_value (project (RowEditAccess.lawful d) h.1 (h.address cov tq) tq cov ex (.inr filled))

/-- A place a valid reference selects at the boundary holds a value or is a
filled slot. -/
theorem Here.target_occupied (H : Here d pre e post s prior) {g : Holder Ty}
    (gm : g ∈ (d.captures pre).input.holders) (valid : g.invalid = none) {x0 : Sel}
    (hx0 : (s.root? (.binding d.f.act g.name)).bind Held.sel? = some x0) {q : Place} (hq : q ∈ x0.places) :
    (∃ w, s.get? q = some (.owned w)) ∨ slotFilled d.R.tc s (RowKept.startTy d) q = true := by
  by_cases qual : RowOccupied.Qualifies d q
  · obtain ⟨held, ts, hr, ht, filled⟩ := H.occupied g gm valid
    rw [hr] at hx0
    have targets := (RowFormedStep.held_parts (held := held) hx0).1
    obtain rfl : ts = x0.places := Option.some.inj (ht.symm.trans targets)
    have f := filled q hq qual
    rw [H.before.types] at f
    exact .inr f
  · obtain ⟨t, x1, _, hx1, ty, fits⟩ := H.holder gm valid
    obtain rfl : x0 = x1 := Option.some.inj (hx0.symm.trans hx1)
    have out : outsideAct d.f.act q = true := by
      cases h : outsideAct d.f.act q with
      | true => rfl
      | false => exact absurd (.inl h) qual
    obtain ⟨v, _, each⟩ := RowFormedStep.selFits_iff.mp (fits (RowFormedStep.all_outside ty hq out))
    have f := each q hq
    left
    cases ex : (exemptUnder q (rowEntryTargets d.m.store d.b d.f.act d.j)).contains [] with
    | false =>
      obtain ⟨v, hv, _⟩ := holdsFit_get f ex
      exact ⟨v, hv⟩
    | true =>
      obtain ⟨l, hl, cov⟩ := covers_of_exempt ex
      have eq : l = q := Classical.byContradiction fun ne => qual (.inr ⟨l, hl, cov, ne⟩)
      subst eq
      have hl' : l ∈ rowHoles d.m.store d.b d.f.act [] ++ (d.b.openState d.j d.m.store d.f.act).toList := hl
      rcases List.mem_append.mp hl' with hE | hO
      · obtain ⟨_, fit, _⟩ := RowFormedStep.entry_at H.before hE
        exact fit_value fit
      · obtain ⟨_, _, _, _, fit⟩ := RowFormedStep.open_at H.before hO
        exact fit_value fit

/-- The parameter a written place of an access is rooted at is one the row
reaches. -/
theorem param_row {x : RowAccess d.toRowRun} {sa : SAccess Ty} (ev : x.atEvent pre e sa) {p : RPlace Ty} {n : String}
    (root : p.root = .refParam n) (direct : ∀ l ∈ sa.locs, l = .path p) : d.b.inRow n = true := by
  obtain ⟨_, matched, _⟩ := x.positions.2 _ _ _ ev
  obtain ⟨_, l, hl, _⟩ := RowOwners.match_loc matched
  obtain ⟨_, _, _, _, _, rowsCovered, _⟩ := d.reached.1
  have mem : sa ∈ nodeAccesses d.context d.input d.node.evs := List.mem_of_getElem? (x.static_at ev)
  have under := List.all_eq_true.mp (List.all_eq_true.mp
    (nodeAccessesUnderRow (RowEditEvents.node_at d.toRowRun) rowsCovered) sa mem) l hl
  obtain rfl := direct l hl
  exact inRow_of (c := d.context) under root

/-- An access at a written place of a type finds a value there. -/
theorem Here.occupied_at (H : Here d pre e post s prior) {a : AState Ty} {u : Store} (M : Mid d pre s a u)
    {x : RowAccess d.toRowRun} (bef : x.before = u) {sa : SAccess Ty} (ev : x.atEvent pre e sa) {p : RPlace Ty}
    (hp : sa.place = some p) (ready : FirstEvent.Ready d.context a p) (noPart : namesPart p = false)
    (noState : ∀ z, p.root ≠ .state z)
    (locs : ∀ l ∈ sa.locs, ((∃ r, holderOf d.context p = some r) ∧ LiveTargets.LiveRoot a.live l.root) ∨
      (holderOf d.context p = none ∧ l = .path p))
    {t : Ty} (ty : RowEdit.addressTy d.R.tc u (RowKept.startTy d) x.access.place = some t) :
    ∃ w, u.get? x.access.place = some (.owned w) := by
  obtain ⟨_, _, _, operand⟩ := x.positions.2 _ _ _ ev
  obtain ⟨sel, _, mem, fresh, _⟩ := operand p hp
  obtain ⟨T0, hT0⟩ := root_typed ty
  obtain ⟨T, Z, cov, whole, same⟩ := H.cover_at M bef ev hp ready noPart noState locs hT0
  have sameW : u.root? x.access.place.root = s.root? x.access.place.root := by
    rw [(ov_covers_iff.mp cov).1]
    exact same
  have exist : u.placeExists x.access.place = true := by
    rw [← bef]
    exact advance_exists x.advance
  have occ : (∃ w, u.get? x.access.place = some (.owned w)) ∨
      slotFilled d.R.tc u (RowKept.startTy d) x.access.place = true := by
    cases hh : holderOf d.context p with
    | some r =>
      obtain ⟨g, gm, valid, x0, hx0, places⟩ := H.through M bef hh ready noPart fresh
      rcases (places _ mem).2 with f | m
      · exact .inr f
      · rcases H.target_occupied gm valid hx0 m with ⟨w, hw⟩ | f
        · exact .inl ⟨w, (RowTail.get_congr sameW).trans hw⟩
        · exact .inr ((filled_same sameW).trans f)
    | none =>
      obtain ⟨ss, x0, part, fold, origin⟩ := RowFormedStep.start d (s := x.before) (prior := x.prior)
        (a := (d.captures pre).input) (fun _ _ => access_lookup x)
        (fun g gm valid => by
          obtain ⟨t, x1, hd, hx, _⟩ := H.holder gm valid
          exact ⟨x1, by rw [bef, M.reference hd]; exact hx⟩)
        (M.restricts.back ready) noPart noState fresh
      rcases SlotFilled.steps ss (some x0) fold mem part with filled | ⟨x2, eq, m⟩
      · right
        rw [← bef, ← types_at H.before.noBegin x]
        exact filled
      obtain rfl := Option.some.inj eq
      rcases origin with ⟨n, root, hx⟩ | ⟨n, _, _, rfl⟩ | ⟨c, _, rfl⟩ | ⟨g, _, _, hg, _⟩
      · have direct : ∀ l ∈ sa.locs, l = .path p := fun l hl => by
          rcases locs l hl with ⟨⟨r, hr⟩, _⟩ | ⟨_, eq⟩
          · rw [hh] at hr
            cases hr
          · exact eq
        have hole := EntryOccupancy.target_hole d (param_row ev root direct)
          (EntryOccupancy.rootSel_targets hx _ m)
        obtain ⟨_, fit, _⟩ := RowFormedStep.entry_at H.before hole
        obtain ⟨w, hw⟩ := fit_value fit
        exact .inl ⟨w, (RowTail.get_congr sameW).trans hw⟩
      · right
        rw [List.mem_singleton.mp m]
        rfl
      · right
        rw [List.mem_singleton.mp m]
        rfl
      · rw [hh] at hg
        cases hg
  rcases occ with h | filled
  · exact h
  · exact whole.occupied cov ty exist filled

/-- The state after more roots change that the body does not declare. -/
theorem Mid.undeclared {a : AState Ty} {u u' : Store} (M : Mid d pre s a u) {ns : List String}
    (roots : ∀ R, (∀ n ∈ ns, R ≠ .binding d.f.act n) → u'.root? R = u.root? R)
    (none : ∀ n ∈ ns, d.b.decl? n = none) : Mid d pre s a u' where
  restricts := M.restricts
  inv := M.inv
  nodup := M.nodup
  res := M.res
  same := by
    intro R hR
    rw [roots R fun n hn eq => ?_, M.same R hR]
    have h := (hR n eq).1
    rw [none n hn] at h
    cases h

/-! ## Written places with a type -/

/-- An access of a written place that names no stored word is at an address
of the place's type. -/
theorem Here.place_ty (H : Here d pre e post s prior) {x : RowAccess d.toRowRun} {sa : SAccess Ty}
    (ev : x.atEvent pre e sa) {p : RPlace Ty} (hp : sa.place = some p)
    (kept : RowEditEvents.Kept d.context (d.captures pre).input p)
    (locs : sa.locs = resolve (d.captures pre).input p) (write : x.access.kind = .write) :
    ∃ t, d.b.placeTy d.R.tc p = some t ∧
      RowEdit.addressTy d.R.tc x.before (RowKept.startTy d) x.access.place = some t := by
  obtain ⟨_, matched, _, operand⟩ := x.positions.2 _ _ _ ev
  obtain ⟨_, l, hl, _⟩ := RowOwners.match_loc matched
  rw [locs] at hl
  have nm := RowEditEvents.nonmeasure_of_kept kept hl
  obtain ⟨_, _, _, _, edit⟩ := operand p hp
  rw [types_at H.before.noBegin x] at edit
  cases ty : d.b.placeTy d.R.tc p with
  | some t => exact ⟨t, rfl, edit_address edit nm ty⟩
  | none =>
    exfalso
    have ty' : d.context.body.placeTy d.context.tc p = none := ty
    unfold RowEdit.editTyped at edit
    rw [write] at edit
    simp only [show (AccessKind.write == AccessKind.read) = false from rfl, Bool.false_eq_true, ↓reduceIte] at edit
    simp [ty'] at edit

/-- A binding an event writes whole is the written place's owner. -/
theorem whole_owner {p : RPlace Ty} {n : String} (h : n ∈ p.wholeBinding.toList) (own : d.b.isOwn n = true) :
    ownRoot d.context p = some n := by
  obtain ⟨root, steps⟩ := p
  cases root <;> cases steps <;> simp [RPlace.wholeBinding] at h
  subst h
  have own' : d.context.body.isOwn n = true := own
  simp [ownRoot, own']

/-! ## An assignment -/

theorem Here.assign {p : RPlace Ty} {src : Src Ty} (H : Here d pre (.assign p src) post s prior) (next : post ≠ [])
    {u : Store} {prior' : List RowEvent} (cut' : d.boundary (pre ++ [.assign p src]) u prior') :
    BoundaryShaped d (pre ++ [.assign p src]) u := by
  have clean := (RowEditEvents.assign_shape d.context _ p src H.clean).1
  have after := RowOwners.assign_after H.clean
  have typed := H.typed
  simp only [evTyped, Bool.and_eq_true, Bool.not_eq_true'] at typed
  obtain ⟨noPart, typed⟩ := typed
  have quiet : RowOwners.NoWrites (src.leaves.flatMap (leafAccesses d.context (d.captures pre).input) ++
      resolveAccesses d.context (useLeaves d.context (d.captures pre).input src.leaves).1 p) :=
    RowOwners.noWrites_append.mpr ⟨RowWrites.noWrites_leaves _ _ _, RowOwners.noWrites_resolve _ _ _⟩
  have held := H.held
  have facts := RowEditEvents.ev_facts d H.split
  have kept := facts.keptAssign p src rfl
  have moved : ∀ n ∈ (d.captures pre).input.live,
      (∀ q, Leaf.use q .move ∈ src.leaves → ownRoot d.context q ≠ some n) →
      n ∈ (useLeaves d.context (d.captures pre).input src.leaves).1.live := by
    intro n hn no
    rcases RowOwners.leaves_keep d.context _ src.leaves hn with h | ⟨q, hq, ho⟩
    · exact h
    · exact absurd ho (no q hq)
  cases hj : targetJudgment d.context (useLeaves d.context (d.captures pre).input src.leaves).1 p with
  | rejected r => exact absurd hj (after.2.1 r)
  | reinit x =>
    have inside : evAccesses d.context (d.captures pre).input pre.length (.assign p src) =
        src.leaves.flatMap (leafAccesses d.context (d.captures pre).input) ++
          (resolveAccesses d.context (useLeaves d.context (d.captures pre).input src.leaves).1 p ++
            [⟨.write, resolve (useLeaves d.context (d.captures pre).input src.leaves).1 p, false, some p⟩]) := by
      simp [evAccesses, hj]
    obtain ⟨u1, M1, at1, good⟩ := H.source_step src (fun q hq => List.mem_cons_of_mem _ hq) inside clean
    have at2 := H.reads_keep _ _ _ (RowEditEvents.allRead_resolveAccesses _ _ p) inside at1
    have inside' : evAccesses d.context (d.captures pre).input pre.length (.assign p src) =
        (src.leaves.flatMap (leafAccesses d.context (d.captures pre).input) ++
          resolveAccesses d.context (useLeaves d.context (d.captures pre).input src.leaves).1 p) ++
            ⟨.write, resolve (useLeaves d.context (d.captures pre).input src.leaves).1 p, false, some p⟩ :: [] := by
      rw [inside, List.append_assoc]
    have entries : evWrites d.context (d.captures pre).input d.snapshot (RowEvent.accesses d.events) pre.length
        (d.captures pre).accesses (.assign p src) = [.source src (leafValues d.context (d.captures pre).input
          d.snapshot (RowEvent.accesses d.events) (d.captures pre).accesses src.leaves)] := by
      simp only [evWrites, hj, List.nil_append]
    rw [entries, inside', RowWrites.held_skip quiet] at held
    obtain ⟨y, _, ev, kind, bef, at3, val, _⟩ := H.write_at inside' rfl held at2
    obtain rfl := finish cut' (inside'.trans rfl) at3
    have whole : p = wholeOf x := by
      have h := ExitPlaces.reinit_whole hj
      obtain ⟨root, steps⟩ := p
      cases root <;> cases steps <;> simp [RPlace.wholeBinding] at h
      subst h
      rfl
    subst whole
    have place : y.access.place = Place.binding d.f.act x := bind_place ev rfl
    refine H.shaped_binds next cut' M1 [x] (fun R hR => ?_) (fun n hn => ?_) (fun n hn t hd => ?_)
    · rw [← bef]
      exact RowTail.advance_root y.advance R fun _ eq =>
        hR x (List.mem_singleton.mpr rfl) (eq.symm.trans (congrArg Place.root place))
    · rcases H.live_from hn with h | ⟨h, no⟩
      · exact .inl h
      · exact .inr (moved n h no)
    · obtain rfl := List.mem_singleton.mp hn
      have ty : d.b.placeTy d.R.tc (wholeOf n) = some t := by
        simp [Body.placeTy, wholeOf, stepsTy, hd]
      rw [ty] at typed
      rw [place] at val
      cases hw : y.after.get? (Place.binding d.f.act n) with
      | none => simp [hw, Written.leaves] at val
      | some w =>
        rw [hw] at val
        obtain ⟨v, m, rfl, fit⟩ := good w t typed val
        exact FitEdit.fit_of_get hw fit
  | displaces =>
    have inside : evAccesses d.context (d.captures pre).input pre.length (.assign p src) =
        src.leaves.flatMap (leafAccesses d.context (d.captures pre).input) ++
          (resolveAccesses d.context (useLeaves d.context (d.captures pre).input src.leaves).1 p ++
            (⟨.read, resolve (useLeaves d.context (d.captures pre).input src.leaves).1 p, false, some p⟩ ::
              ([tempName "old" pre.length].map bindWrite ++
              [⟨.write, resolve (useLeaves d.context (d.captures pre).input src.leaves).1 p, false, some p⟩]))) := by
      simp [evAccesses, hj, bindWrite]
    obtain ⟨u1, M1, at1, good⟩ := H.source_step src (fun q hq => List.mem_cons_of_mem _ hq) inside clean
    have at2 := H.reads_keep _ _ _ (RowEditEvents.allRead_resolveAccesses _ _ p) inside at1
    generalize hL : src.leaves.flatMap (leafAccesses d.context (d.captures pre).input) ++
      resolveAccesses d.context (useLeaves d.context (d.captures pre).input src.leaves).1 p = L at at2 quiet
    have inside2 := inside.trans (List.append_assoc ..).symm
    rw [hL] at inside2
    obtain ⟨_, _, _, _, at3, _⟩ := H.read_at inside2 rfl at2
    have inside3 := inside2.trans (List.append_cons ..)
    have entries : evWrites d.context (d.captures pre).input d.snapshot (RowEvent.accesses d.events) pre.length
        (d.captures pre).accesses (.assign p src) = [.value (foundAt d.snapshot (RowEvent.accesses d.events)
          ((d.captures pre).accesses +
            (evAccesses d.context (d.captures pre).input pre.length (.assign p src)).length - 3))] ++
          [.source src (leafValues d.context (d.captures pre).input
          d.snapshot (RowEvent.accesses d.events) (d.captures pre).accesses src.leaves)] := by
      simp only [evWrites, hj]
    have quiet3 : RowOwners.NoWrites (L ++
        [(⟨.read, resolve (useLeaves d.context (d.captures pre).input src.leaves).1 p, false, some p⟩ : SAccess Ty)]) :=
      RowOwners.noWrites_append.mpr ⟨quiet, fun z hz => by
        rw [List.mem_singleton.mp hz]
        exact fun h => nomatch h⟩
    rw [entries, inside3, RowWrites.held_skip quiet3] at held
    obtain ⟨u2, at4, roots, held4, _⟩ := H.binds [tempName "old" pre.length] inside3 held rfl at3
    have inside4 := inside3.trans (List.append_assoc ..).symm
    obtain ⟨y, _, ev, kind, bef, at5, val, _⟩ := H.write_at inside4 rfl held4 at4
    obtain rfl := finish cut' (inside4.trans (List.append_cons ..) |>.trans (List.append_nil _)) at5
    have M2 := M1.undeclared roots fun n hn => by
      rw [List.mem_singleton.mp hn]
      exact facts.machine _ (WholeNames.machineName_tempName _ _)
    have ready : FirstEvent.Ready d.context (useLeaves d.context (d.captures pre).input src.leaves).1 p :=
      ⟨after.1, fun n hn => RowOwners.displaces_live hj hn⟩
    obtain ⟨t, ty, addr⟩ := H.place_ty ev rfl kept (M1.res p) kind
    have ty' : d.b.placeTy d.R.tc p = some t := ty
    rw [ty'] at typed
    have noState := RowTail.place_not_state d.toRowRun H.mem (p := p) (List.mem_cons_self ..)
    have locs := H.locs_at M2 ready
    rw [← M1.res p] at locs
    rw [bef] at addr
    have occ := H.occupied_at M2 bef ev rfl ready noPart noState locs addr
    cases hw : y.after.get? y.access.place with
    | none => simp [hw, Written.leaves] at val
    | some w =>
      rw [hw] at val
      obtain ⟨v, m, rfl, fit⟩ := good w t typed val
      have keeps := put_keeps y (useLeaves d.context (d.captures pre).input src.leaves).1.live kind
        (by rw [bef]; exact addr) (by rw [bef]; exact occ) hw fit
      rw [bef] at keeps
      refine H.shaped_roots next cut' _ M2.restricts.live (M2.keeps.trans keeps) [] (fun _ _ => rfl) (fun n hn => .inr ?_)
        (fun n hn => by cases hn)
      rcases H.live_from hn with h | ⟨h, no⟩
      · exact RowOwners.displaces_live hj (whole_owner h (H.ok.values n h))
      · exact moved n h no

/-! ## An exchange -/

/-- An access of a run at a static place is ready where the event's judgment
admits it, and names no window's part. -/
theorem admitted {a : AState Ty} {p : RPlace Ty} (accept : accessRejection d.context a p = none) :
    FirstEvent.Ready d.context a p ∧ namesPart p = false := by
  refine ⟨FirstEvent.access accept, ?_⟩
  cases h : namesPart p with
  | false => rfl
  | true => simp [accessRejection, h] at accept

/-- A valid reference the exchange's second operand goes through selects no
place strictly under the first's. -/
theorem Here.swap_apart {p q : RPlace Ty} (H : Here d pre (.swap p q) post s prior) {L right : List (SAccess Ty)}
    {wp wq : SAccess Ty}
    (inside : evAccesses d.context (d.captures pre).input pre.length (.swap p q) = L ++ wp :: wq :: right)
    (kq : wq.kind = .write) (hq : wq.place = some q)
    {x : RowAccess d.toRowRun} (count : (RowEvent.accesses x.prior).length = (d.captures pre).accesses + L.length)
    (bef : x.before = s) (kind : x.access.kind = .write) (wr : x.access.writes = true)
    {g : Holder Ty} (hg : holderOf d.context q = some g.name) {x0 : Sel}
    (hx : (s.root? (.binding d.f.act g.name)).bind Held.sel? = some x0) {z : Place} (hz : z ∈ x0.places)
    (cov : x.access.place.covers z = true) : z.path.length ≤ x.access.place.path.length := by
  obtain ⟨G, entry⟩ := d.shares
  have atBoundary : RowShares.Witnessed d G s (d.captures pre).input :=
    RowShares.rowBoundaryWitnesses C P Ty d G entry pre s prior H.cut
  obtain ⟨h, found, passes⟩ := RowShares.held_passes H.split
    (inside.trans (List.append_cons ..)) (by rw [kq]; exact fun h => nomatch h) (fun _ _ eq => by cases eq) hq hg
  have named : h.name = g.name := by simpa using List.find?_some found
  obtain ⟨w, hw⟩ := atBoundary h passes.1 passes.2.1
  have keeps := (RowShares.access_edit H.split H.cut atBoundary inside count
    (fun h ph => by rw [bef]; exact atBoundary h ph.1 ph.2.1)
    (passes.mono (by simp)) (by rw [bef]; exact hw) (by rw [kind]; exact fun h => nomatch h)
    (fun _ _ _ eq => by cases eq)).1
  unfold RowAccess.Keeps keepsAccess at keeps
  simp only [Bool.and_eq_true] at keeps
  have known := hw.1
  rw [← named, known.1] at hx
  have targets := (RowFormedStep.held_parts (held := w.held) hx).1
  have eq : w.targets = x0.places := Option.some.inj (known.2.1.symm.trans targets)
  exact safe_of_protected (RowKept.protected_targets keeps.1.1 wr (by rw [eq]; exact hz)) cov

theorem value_leaves {v : Held} {o h : Option Held} (found : o = some v)
    (w : (Written.value o : Written Ty).leaves d.R.tc h = true) : h = some v := by
  subst found
  simpa [Written.leaves] using w

theorem Here.swap {p q : RPlace Ty} (H : Here d pre (.swap p q) post s prior) (next : post ≠ [])
    {u : Store} {prior' : List RowEvent} (cut' : d.boundary (pre ++ [.swap p q]) u prior') :
    BoundaryShaped d (pre ++ [.swap p q]) u := by
  have both : swapOperandRejection d.context (d.captures pre).input p = none ∧
      swapOperandRejection d.context (d.captures pre).input q = none := by
    have h := H.clean
    simp only [evStep] at h
    split at h
    · simp at h
    · simp at h
    · exact ⟨by assumption, by assumption⟩
  obtain ⟨readyP, noPartP⟩ := admitted (swapOperandAccess both.1)
  obtain ⟨readyQ, noPartQ⟩ := admitted (swapOperandAccess both.2)
  have noStateP := RowTail.place_not_state d.toRowRun H.mem (p := p) (List.mem_cons_self ..)
  have noStateQ := RowTail.place_not_state d.toRowRun H.mem (p := q)
    (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have facts := (RowEditEvents.ev_facts d H.split).keptSwap p q rfl
  have locsP := H.locs_at H.mid readyP
  have locsQ := H.locs_at H.mid readyQ
  have places := d.toRowRun.swap_positions pre p q post H.split
  have readsPQ : RowEditEvents.AllRead (resolveAccesses d.context (d.captures pre).input p ++
      resolveAccesses d.context (d.captures pre).input q) :=
    .append (RowEditEvents.allRead_resolveAccesses _ _ p) (RowEditEvents.allRead_resolveAccesses _ _ q)
  have inside : evAccesses d.context (d.captures pre).input pre.length (.swap p q) =
      (resolveAccesses d.context (d.captures pre).input p ++ resolveAccesses d.context (d.captures pre).input q) ++
        (⟨.read, resolve (d.captures pre).input p, false, some p⟩ ::
          ⟨.read, resolve (d.captures pre).input q, false, some q⟩ ::
          ⟨.write, resolve (d.captures pre).input p, false, some p⟩ ::
          [⟨.write, resolve (d.captures pre).input q, false, some q⟩]) := rfl
  have at0 := H.reads_keep _ [] _ readsPQ inside (by simpa using H.start)
  rw [List.nil_append] at at0
  dsimp only at places
  rw [Nat.add_assoc, ← List.length_append] at places
  generalize resolveAccesses d.context (d.captures pre).input p ++
    resolveAccesses d.context (d.captures pre).input q = L at inside at0 places readsPQ
  obtain ⟨x1, c1, ev1, bef1, at1, found1, v1, hv1⟩ := H.read_at inside rfl at0
  have inside1 := inside.trans (List.append_cons ..)
  obtain ⟨x2, c2, ev2, bef2, at2, found2, v2, hv2⟩ := H.read_at inside1 rfl at1
  have inside2 := inside1.trans (List.append_cons ..)
  have quiet : RowOwners.NoWrites ((L ++ [(⟨.read, resolve (d.captures pre).input p, false, some p⟩ : SAccess Ty)]) ++
      [(⟨.read, resolve (d.captures pre).input q, false, some q⟩ : SAccess Ty)]) := by
    intro z hz
    have rd : z.kind = .read := by
      rcases List.mem_append.mp hz with hz | hz
      · rcases List.mem_append.mp hz with hz | hz
        · exact readsPQ z hz
        · rw [List.mem_singleton.mp hz]
      · rw [List.mem_singleton.mp hz]
    rw [rd]
    exact fun h => nomatch h
  have held := H.held
  have entries : evWrites d.context (d.captures pre).input d.snapshot (RowEvent.accesses d.events) pre.length
      (d.captures pre).accesses (.swap p q) =
      [.value (foundAt d.snapshot (RowEvent.accesses d.events) ((d.captures pre).accesses +
          (L ++ [(⟨.read, resolve (d.captures pre).input p, false, some p⟩ : SAccess Ty)]).length)),
        .value (foundAt d.snapshot (RowEvent.accesses d.events) ((d.captures pre).accesses + L.length))] := by
    have e1 : (d.captures pre).accesses +
        (evAccesses d.context (d.captures pre).input pre.length (.swap p q)).length - 3 =
        (d.captures pre).accesses +
          (L ++ [(⟨.read, resolve (d.captures pre).input p, false, some p⟩ : SAccess Ty)]).length := by
      rw [inside]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    have e2 : (d.captures pre).accesses +
        (evAccesses d.context (d.captures pre).input pre.length (.swap p q)).length - 4 =
        (d.captures pre).accesses + L.length := by
      rw [inside]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    rw [← e1, ← e2]
    rfl
  rw [entries, inside2, RowWrites.held_skip quiet] at held
  obtain ⟨x3, c3, ev3, k3, bef3, at3, val3, held3⟩ := H.write_at inside2 rfl held at2
  have inside3 := inside2.trans (List.append_cons ..)
  obtain ⟨x4, c4, ev4, k4, bef4, at4, val4, _⟩ := H.write_at inside3 rfl held3 at3
  obtain rfl := finish cut' (inside3.trans (List.append_cons ..) |>.trans (List.append_nil _)) at4
  -- each write is at the place its operand's read is at
  obtain ⟨⟨r1, w1, hr1, hw1, same1⟩, ⟨r2, w2, hr2, hw2, same2⟩⟩ := places
  have placeP : x1.access.place = x3.access.place := by
    have h1 := x1.access_get
    have h3 := x3.access_get
    rw [c1, hr1] at h1
    rw [c3, show (d.captures pre).accesses + ((L ++ [(⟨.read, resolve (d.captures pre).input p, false, some p⟩ :
      SAccess Ty)]) ++ [(⟨.read, resolve (d.captures pre).input q, false, some q⟩ : SAccess Ty)]).length =
      (d.captures pre).accesses + L.length + 2 by simp [Nat.add_assoc], hw1] at h3
    rw [← Option.some.inj h1, ← Option.some.inj h3]
    exact same1
  have placeQ : x2.access.place = x4.access.place := by
    have h2 := x2.access_get
    have h4 := x4.access_get
    rw [c2, show (d.captures pre).accesses + (L ++ [(⟨.read, resolve (d.captures pre).input p, false, some p⟩ :
      SAccess Ty)]).length = (d.captures pre).accesses + L.length + 1 by simp [Nat.add_assoc], hr2] at h2
    rw [c4, show (d.captures pre).accesses + (((L ++ [(⟨.read, resolve (d.captures pre).input p, false, some p⟩ :
      SAccess Ty)]) ++ [(⟨.read, resolve (d.captures pre).input q, false, some q⟩ : SAccess Ty)]) ++
      [(⟨.write, resolve (d.captures pre).input p, false, some p⟩ : SAccess Ty)]).length =
      (d.captures pre).accesses + L.length + 3 by simp [Nat.add_assoc], hw2] at h4
    rw [← Option.some.inj h2, ← Option.some.inj h4]
    exact same2
  rw [placeP] at hv1 found1
  rw [placeQ] at hv2 found2
  have left3 := value_leaves (found2.trans hv2) val3
  have left4 := value_leaves (found1.trans hv1) val4
  -- both operands have one type, and each read finds a value of it
  obtain ⟨t, tyP, addrP⟩ := H.place_ty ev3 rfl facts.1 rfl k3
  obtain ⟨t', tyQ, addrQ⟩ := H.place_ty ev4 rfl facts.2 rfl k4
  have typed := H.typed
  simp only [evTyped, tyP, tyQ] at typed
  obtain rfl := beq_iff_eq.mp typed
  rw [bef3] at addrP
  obtain ⟨o1, m1, rfl, fit1⟩ := H.value_at H.mid bef1 ev1 rfl readyP noPartP noStateP locsP tyP
    (by rw [placeP]; exact hv1)
  obtain ⟨o2, m2, rfl, fit2⟩ := H.value_at H.mid bef2 ev2 rfl readyQ noPartQ noStateQ locsQ tyQ
    (by rw [placeQ]; exact hv2)
  have first := put_keeps x3 (d.captures pre).input.live k3 (by rw [bef3]; exact addrP)
    ⟨o1, by rw [bef3]; exact hv1⟩ left3 fit2
  have put3 := advance_write x3.advance k3 left3
  rw [bef3] at first put3
  have occ : ∃ w, x3.after.get? x4.access.place = some (.owned w) := by
    rcases RowKept.edit_of_advance x3.advance with eq | ⟨wr, _, nc⟩
    · rw [← eq, bef3]
      exact ⟨o2, hv2⟩
    by_cases strict : x3.access.place.covers x4.access.place = true ∧
        x3.access.place.path.length < x4.access.place.path.length
    · have wholeP : Whole d x3.after t x3.access.place := by
        refine ⟨FitEdit.fit_of_get left3 fit2, .inl ?_⟩
        rcases put3 with put | eq
        · rw [RowEdit.addressTy_put put fun _ => Nat.le_refl _]
          exact addrP
        · rw [eq]
          exact addrP
      have refs : ∀ {n : String} {tr : Ty}, d.b.decl? n = some (tr, .ref) →
          x4.before.root? (.binding d.f.act n) = s.root? (.binding d.f.act n) := by
        intro n tr hd
        rw [bef4, RowTail.advance_root x3.advance (.binding d.f.act n) fun _ eq => ?_, bef3]
        obtain ⟨T0, hT0⟩ := root_typed addrP
        rw [eq] at hT0
        have own := own_of_typed d (s := d.m.store) hT0
        rw [hd] at own
        cases own
      obtain ⟨_, _, _, operand⟩ := x4.positions.2 _ _ _ ev4
      obtain ⟨sel, _, mem, fresh, _⟩ := operand q rfl
      obtain ⟨ss, x0, part, fold, origin⟩ := RowFormedStep.start d (s := x4.before) (prior := x4.prior)
        (a := (d.captures pre).input) (fun _ _ => access_lookup x4)
        (fun g gm valid => by
          obtain ⟨tr, x5, hd, hx, _⟩ := H.holder gm valid
          exact ⟨x5, by rw [refs hd]; exact hx⟩)
        readyQ noPartQ noStateQ fresh
      refine wholeP.occupied strict.1 (by rw [← bef4]; exact addrQ) (by rw [← bef4]; exact advance_exists x4.advance) ?_
      rcases SlotFilled.steps ss (some x0) fold mem part with filled | ⟨x5, eq, m⟩
      · rw [← bef4, ← types_at H.before.noBegin x4]
        exact filled
      obtain rfl := Option.some.inj eq
      exfalso
      refine absurd strict.2 (Nat.not_lt.mpr ?_)
      rcases origin with ⟨n, root, hx⟩ | ⟨n, _, _, rfl⟩ | ⟨c, _, rfl⟩ | ⟨g, gm, valid, hg, hx⟩
      · have direct : ∀ l ∈ resolve (d.captures pre).input q, l = .path q := fun l hl => by
          rcases locsQ l hl with ⟨⟨r, hr⟩, _⟩ | ⟨_, eq⟩
          · obtain ⟨_, hb, _⟩ := RowTail.holder_some hr
            rw [root] at hb
            cases hb
          · exact eq
        have hole := EntryOccupancy.target_hole d (param_row ev4 root direct)
          (EntryOccupancy.rootSel_targets hx _ m)
        exact base_safe x3 wr nc (names := []) (.inr (List.mem_append_left _ hole)) strict.1
      · rw [List.mem_singleton.mp m]
        exact Nat.zero_le _
      · rw [List.mem_singleton.mp m]
        exact Nat.zero_le _
      · obtain ⟨tr, _, hd, _⟩ := H.holder gm valid
        rw [refs hd] at hx
        exact H.swap_apart inside2 rfl rfl c3 bef3 k3 wr hg hx m strict.1
    · have wholeQ : Whole d s t x4.access.place := by
        refine ⟨FitEdit.fit_of_get hv2 fit2, .inl ?_⟩
        obtain ⟨_, _, _, operand⟩ := x2.positions.2 _ _ _ ev2
        obtain ⟨_, _, _, _, edit⟩ := operand q rfl
        obtain ⟨_, matched, _⟩ := x4.positions.2 _ _ _ ev4
        obtain ⟨_, l, hl, _⟩ := RowOwners.match_loc matched
        rw [types_at H.before.noBegin x2, bef2] at edit
        rw [← placeQ]
        exact edit_address edit (RowEditEvents.nonmeasure_of_kept facts.2 hl) tyQ
      exact fit_value (wholeQ.put put3 addrP ⟨o1, hv1⟩ fit2 fun c =>
        Nat.le_of_not_lt fun lt => strict ⟨c, lt⟩).1
  have second := put_keeps x4 (d.captures pre).input.live k4 addrQ (by rw [bef4]; exact occ) left4 fit1
  rw [bef4] at second
  refine H.shaped_roots next cut' _ (fun _ h => h) (first.trans second) [] (fun _ _ => rfl) (fun n hn => .inr ?_)
    (fun n hn => by cases hn)
  rcases H.live_from hn with h | ⟨h, _⟩
  · have own := H.ok.values n h
    rcases List.mem_append.mp h with h | h
    · exact readyP.2 n (whole_owner h own)
    · exact readyQ.2 n (whole_owner h own)
  · exact h

/-! ## An end take -/

theorem advance_consume {r : StrandReach} {row next : Row P} {s t : Store} {a : Access} {added : List RowEvent}
    (adv : RowAdvance r row s a added next t) (kind : a.kind = .consume) :
    s.put a.place none = some t ∧ ∀ c, a.place.root ≠ .constant c := by
  cases adv with
  | read ha _ _ => rw [ha] at kind; cases kind
  | consume ha hd _ hp =>
    refine ⟨hp, fun c eq => ?_⟩
    have admits := (Bool.and_eq_true_iff.mp hd).2
    simp [Access.admitted, eq, kind] at admits
  | write ha _ _ => rw [ha] at kind; cases kind
  | claim ha _ _ _ _ => rw [ha] at kind; cases kind

/-- A put strictly below a place that is neither above nor below another keeps
the other whole. -/
theorem Whole.put_below {s u : Store} {T : Ty} {Z W : Place} {l : Path} {x : Option Held} (h : Whole d s T Z)
    (put : s.put (W.below l) x = some u) (above : Z.covers W = false) (below : W.covers Z = false) :
    Whole d u T Z := by
  have c1 : (W.below l).covers Z = false := Bool.eq_false_iff.mpr fun c => by
    have k : W.covers Z = true := ov_covers_trans (ov_covers_below W l) c
    rw [below] at k
    cases k
  have c2 : Z.covers (W.below l) = false := Bool.eq_false_iff.mpr fun c => by
    obtain ⟨r, pz⟩ := ov_covers_iff.mp c
    have pw : W.path <+: (W.below l).path := List.prefix_append _ _
    rcases Nat.le_total Z.path.length W.path.length with le | le
    · have k : Z.covers W = true := ov_covers_iff.mpr ⟨r, List.prefix_of_prefix_length_le pz pw le⟩
      rw [above] at k
      cases k
    · have k : W.covers Z = true := ov_covers_iff.mpr ⟨r.symm, List.prefix_of_prefix_length_le pw pz le⟩
      rw [below] at k
      cases k
  have safe : (W.below l).covers Z = true → Z.path.length ≤ (W.below l).path.length := fun c => by
    rw [c1] at c
    cases c
  refine ⟨FitEdit.fit_of_same (StateProof.get?_put_apart put (by simp [Place.overlaps, c1, c2])) h.1, ?_⟩
  rcases h.2 with ty | ⟨ty, nc⟩
  · left
    rw [RowEdit.addressTy_put put safe]
    exact ty
  · exact .inr ⟨RowKept.Edit.typed (.inr ⟨_, put⟩) (RowKept.protect safe) ty, nc⟩

/-- The part an end take consumes is of the window type its place has, and is
the slot of the last element. -/
theorem part_slot {c : Ctx Ty} {val : Valuation} {entry now : Store} {rt : Root → Option Ty} {act : ActId}
    {refs : List (String × Option Sel)} {p : RPlace Ty} {t : Ty} {q : Place} {last sel : Sel} {W : Place}
    (fresh : RowEdit.fresh c val entry now rt act refs (p.extend [.part t .last]) = some sel)
    (base : resolvePlaceWith (formationStep c.tc val now) c.body (formationStore entry now act p.root) act refs p =
      some (.one q))
    (step : formationStep c.tc val now (.one q) (.part t .last) = some last) (mem : W ∈ last.places) :
    RowEdit.storageAt c.tc now rt q = some t ∧
      ∃ n h k, descriptor now q = some (n, h, k) ∧ 0 < n ∧
        W = q.below [Layout.slots, (c.tc.subscript t).slot h k (n - 1)] := by
  constructor
  · unfold RowEdit.fresh at fresh
    rw [resolve_final_step _ _ _ _ _ p (.part t .last) (by simp)] at fresh
    obtain ⟨z, hz, tail⟩ := Option.bind_eq_some_iff.mp fresh
    have first : RowEdit.fresh c val entry now rt act refs p = some z := hz
    obtain rfl : z = .one q := Option.some.inj ((RowEdit.fresh_resolves first).symm.trans base)
    unfold RowEdit.freshStep at tail
    split at tail
    · rename_i parent
      have h : (RowEdit.storageAt c.tc now rt q == some t) = true := parent
      exact beq_iff_eq.mp h
    · cases tail
  · unfold formationStep at step
    split at step
    · simp only [selStep, Option.map_eq_some_iff] at step
      obtain ⟨⟨n, h, k⟩, desc, rfl⟩ := step
      simp only [Sel.places, slotPlaces, List.mem_map] at mem
      obtain ⟨j, hj, rfl⟩ := mem
      by_cases pos : 0 < n
      · simp only [partOffsets, pos, ↓reduceIte, List.mem_singleton] at hj
        subst hj
        exact ⟨n, h, k, desc, pos, rfl⟩
      · simp [partOffsets, pos] at hj
    · cases step

theorem part_window {tc : TypeCells Ty} {b : Body Ty} {p : RPlace Ty} {t : Ty} (ty : b.placeTy tc p = some t)
    (typed : stepsTyped tc b (p.extend [.part t .last]) = true) : tc.window t = true := by
  have slot : (p.extend [.part t .last]).steps.any StepR.isSlot = true := by
    simp [RPlace.extend, StepR.isSlot]
  unfold stepsTyped at typed
  rw [slot] at typed
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at typed
  have h := List.all_eq_true.mp typed.2 p.steps.length (List.mem_range.mpr (by simp [RPlace.extend]))
  have take : (p.extend [.part t .last]).take p.steps.length = p := by
    simp [RPlace.take, RPlace.extend]
  have get : (p.extend [.part t .last]).steps[p.steps.length]? = some (.part t .last) := by
    simp [RPlace.extend]
  unfold slotStepTyped at h
  simp only [take, get, ty, Bool.and_eq_true] at h
  exact h.2.1

theorem Here.pop {p : RPlace Ty} {dest : String} (H : Here d pre (.pop p dest) post s prior) (next : post ≠ [])
    {u : Store} {prior' : List RowEvent} (cut' : d.boundary (pre ++ [.pop p dest]) u prior') :
    BoundaryShaped d (pre ++ [.pop p dest]) u := by
  have accept : accessRejection d.context (d.captures pre).input p = none := by
    have h := H.clean
    simp only [evStep, popStep] at h
    split at h
    · simp at h
    · assumption
  obtain ⟨ready, noPart⟩ := admitted accept
  have noState := RowTail.place_not_state d.toRowRun H.mem (p := p) (List.mem_cons_self ..)
  obtain ⟨k⟩ := d.toRowRun.take_accesses pre p dest post H.split s prior H.cut
  obtain ⟨t, q, last, len, head, cap, take, shorten, put, ty, resolves, step, six, lenPlace, _, _, _, _, takePlace,
    _, _, shortenPlace⟩ := k.agrees
  have window : k.window = q := Sel.one.inj (Option.some.inj (k.resolves.symm.trans resolves))
  have ty' : d.context.body.placeTy d.context.tc p = some t := ty
  have typed := H.typed
  simp only [evTyped, ty, Bool.and_eq_true] at typed
  obtain ⟨steps, destTy⟩ := typed
  have isWindow := part_window ty steps
  obtain ⟨tx, hdest, elemT⟩ : ∃ tx, d.b.decl? dest = some (tx, .own) ∧ d.R.tc.elem t = some tx := by
    split at destTy
    · rename_i tx hd
      exact ⟨tx, hd, beq_iff_eq.mp destTy⟩
    · cases destTy
  have nth : ∀ (i : Nat) a, [len, head, cap, take, shorten, put][i]? = some a →
      (RowEvent.accesses d.events)[(d.captures pre).accesses +
        (resolveAccesses d.context (d.captures pre).input p).length + i]? = some a := by
    intro i a h
    rw [← six, List.getElem?_take] at h
    split at h
    · rw [List.getElem?_drop] at h
      exact h
    · cases h
  have inside : evAccesses d.context (d.captures pre).input pre.length (.pop p dest) =
      resolveAccesses d.context (d.captures pre).input p ++
        (wordRead (resolve (d.captures pre).input p) p Layout.len ::
          wordRead (resolve (d.captures pre).input p) p Layout.head ::
          wordRead (resolve (d.captures pre).input p) p Layout.cap ::
          ⟨.consume, (resolve (d.captures pre).input p).map (·.extend [.part t .last]), false,
            some (p.extend [.part t .last])⟩ ::
          ⟨.write, (resolve (d.captures pre).input p).map (·.extend [.measure Layout.len]), false,
            some (p.extend [.measure Layout.len])⟩ :: ([dest].map bindWrite ++ [])) := by
    simp only [evAccesses, ty', Option.map_some]
    rfl
  have entries : evWrites d.context (d.captures pre).input d.snapshot (RowEvent.accesses d.events) pre.length
      (d.captures pre).accesses (.pop p dest) =
      .value (heldPred (foundAt d.snapshot (RowEvent.accesses d.events) ((d.captures pre).accesses +
        (resolveAccesses d.context (d.captures pre).input p).length))) ::
      ([.value (foundAt d.snapshot (RowEvent.accesses d.events) ((d.captures pre).accesses +
        (resolveAccesses d.context (d.captures pre).input p).length + 3))] ++ []) := by
    have e1 : (d.captures pre).accesses +
        (evAccesses d.context (d.captures pre).input pre.length (.pop p dest)).length - 6 =
        (d.captures pre).accesses + (resolveAccesses d.context (d.captures pre).input p).length := by
      rw [inside]
      simp only [List.length_append, List.length_cons, List.length_map, List.length_nil]
      omega
    have e2 : (d.captures pre).accesses +
        (evAccesses d.context (d.captures pre).input pre.length (.pop p dest)).length - 3 =
        (d.captures pre).accesses + (resolveAccesses d.context (d.captures pre).input p).length + 3 := by
      rw [inside]
      simp only [List.length_append, List.length_cons, List.length_map, List.length_nil]
      omega
    rw [← e2, ← e1]
    rfl
  have at0 := H.reads_keep _ [] _ (RowEditEvents.allRead_resolveAccesses _ _ p) inside (by simpa using H.start)
  rw [List.nil_append] at at0
  have quiet := RowOwners.noWrites_resolve d.context (d.captures pre).input p
  have reads := RowEditEvents.allRead_resolveAccesses d.context (d.captures pre).input p
  have held := H.held
  rw [entries, inside, RowWrites.held_skip quiet] at held
  generalize resolveAccesses d.context (d.captures pre).input p = L at inside at0 nth held quiet reads
  -- the three words, read at the boundary
  obtain ⟨x1, c1, ev1, bef1, at1, found1, v1, hv1⟩ := H.read_at inside rfl at0
  have inside1 := inside.trans (List.append_cons ..)
  obtain ⟨_, _, _, _, at2, _⟩ := H.read_at inside1 rfl at1
  have inside2 := inside1.trans (List.append_cons ..)
  obtain ⟨_, _, _, _, at3, _⟩ := H.read_at inside2 rfl at2
  have inside3 := inside2.trans (List.append_cons ..)
  -- the consumption of the last slot
  obtain ⟨x4, c4, ev4⟩ := H.access inside3
  have bef4 := before_eq c4 at3
  have at4 := after_eq c4
  have k4 : x4.access.kind = .consume := kind_eq ev4
  obtain ⟨put4, nc⟩ := advance_consume x4.advance k4
  have inside4 := inside3.trans (List.append_cons ..)
  have held4 : writesHeld d.R.tc d.snapshot (RowEvent.accesses d.events) ((d.captures pre).accesses + L.length + 4)
      (⟨.write, (resolve (d.captures pre).input p).map (·.extend [.measure Layout.len]), false,
        some (p.extend [.measure Layout.len])⟩ :: ([dest].map bindWrite ++ []))
      (.value (heldPred (foundAt d.snapshot (RowEvent.accesses d.events) ((d.captures pre).accesses + L.length))) ::
      ([.value (foundAt d.snapshot (RowEvent.accesses d.events) ((d.captures pre).accesses + L.length + 3))] ++ [])) =
      true := held
  have four : (d.captures pre).accesses + (((((L ++ [wordRead (resolve (d.captures pre).input p) p Layout.len]) ++
      [wordRead (resolve (d.captures pre).input p) p Layout.head]) ++
      [wordRead (resolve (d.captures pre).input p) p Layout.cap]) ++
      [(⟨.consume, (resolve (d.captures pre).input p).map (·.extend [.part t .last]), false,
        some (p.extend [.part t .last])⟩ : SAccess Ty)])).length = (d.captures pre).accesses + L.length + 4 := by
    simp [Nat.add_assoc]
  obtain ⟨x5, c5, ev5, k5, bef5, at5, val5, held5⟩ := H.write_at inside4 rfl (by rw [four]; exact held4)
    (by simpa [Nat.add_assoc] using at4)
  have inside5 := inside4.trans (List.append_cons ..)
  obtain ⟨u6, at6, roots, _, vals⟩ := H.binds [dest] inside5 held5 rfl at5
  obtain rfl := finish cut' (inside5.trans (by simp)) at6
  -- where the accesses are
  have count4 : (RowEvent.accesses x4.prior).length = (d.captures pre).accesses + L.length + 3 := by
    rw [c4]
    simp [Nat.add_assoc]
  have acc1 : x1.access = len := by
    have h := x1.access_get
    rw [c1] at h
    exact Option.some.inj (h.symm.trans (nth 0 len rfl))
  have acc4 : x4.access = take := by
    have h := x4.access_get
    rw [count4] at h
    exact Option.some.inj (h.symm.trans (nth 3 take rfl))
  have acc5 : x5.access = shorten := by
    have h := x5.access_get
    rw [c5, four] at h
    exact Option.some.inj (h.symm.trans (nth 4 shorten rfl))
  obtain ⟨_, _, _, operand4⟩ := x4.positions.2 _ _ _ ev4
  obtain ⟨_, _, _, fresh4, edit4⟩ := operand4 _ rfl
  rw [types_at H.before.noBegin x4, bef4] at fresh4 edit4
  have refs4 : boundSoFar d.f.act x4.prior = boundSoFar d.f.act prior := by
    obtain ⟨_, count, _, path, _⟩ := H.cut
    have start : (d.captures pre).accesses = (RowEvent.accesses prior).length :=
      (d.capturePositions pre).2.1.trans count.symm
    have static : ∀ i < L.length + 3, ∃ sa,
        (nodeAccesses d.context d.input d.node.evs)[(RowEvent.accesses prior).length + i]? = some sa ∧
          sa.kind = .read := by
      intro i lt
      have lt' : i < (((L ++ [wordRead (resolve (d.captures pre).input p) p Layout.len]) ++
          [wordRead (resolve (d.captures pre).input p) p Layout.head]) ++
          [wordRead (resolve (d.captures pre).input p) p Layout.cap]).length := by
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      have rd : RowEditEvents.AllRead (((L ++ [wordRead (resolve (d.captures pre).input p) p Layout.len]) ++
          [wordRead (resolve (d.captures pre).input p) p Layout.head]) ++
          [wordRead (resolve (d.captures pre).input p) p Layout.cap]) := by
        intro z hz
        simp only [List.mem_append, List.mem_singleton] at hz
        rcases hz with ((hz | rfl) | rfl) | rfl
        · exact reads z hz
        all_goals rfl
      generalize (((L ++ [wordRead (resolve (d.captures pre).input p) p Layout.len]) ++
          [wordRead (resolve (d.captures pre).input p) p Layout.head]) ++
          [wordRead (resolve (d.captures pre).input p) p Layout.cap]) = K at inside3 lt' rd
      refine ⟨K[i], ?_, rd _ (List.getElem_mem lt')⟩
      have cutK : K = K.take i ++ K[i] :: K.drop (i + 1) := by
        rw [← List.drop_eq_getElem_cons lt', List.take_append_drop]
      have here := RowShares.static_at H.split (left := K.take i) (sa := K[i])
        (inside3.trans ((congrArg (· ++ _) cutK).trans (List.append_assoc ..)))
      rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt lt'), start] at here
      exact here
    obtain ⟨_, records, cut4, length, refs⟩ := read_prefix d.toRowRun path (L.length + 3) static _ (Nat.le_refl _)
    obtain ⟨_, same⟩ := x4.path.same_cut d.f.point cut4 (by rw [count4, length, ← start]; omega)
    rw [same]
    exact refs
  rw [refs4] at fresh4
  obtain ⟨storage, n, hd, c, desc, pos, slot⟩ := part_slot fresh4 resolves step takePlace
  have tq := (RowEdit.storage_facts storage).1
  have place4 : x4.access.place = q.below [Layout.slots, (d.R.tc.subscript t).slot hd c (n - 1)] := by
    rw [acc4]
    exact slot
  have place1 : x1.access.place = q.below [Layout.len] := by
    rw [acc1]
    exact lenPlace
  have place5 : x5.access.place = q.below [Layout.len] := by
    rw [acc5]
    exact shortenPlace
  -- the window is under a whole place
  have deref : StepR.deref ∉ [(StepR.measure Layout.len : StepR Ty)] := by simp
  have holder : holderOf d.context (p.extend [.measure Layout.len]) = holderOf d.context p :=
    FirstEvent.holder_extend _ _ _ deref
  have readyW : FirstEvent.Ready d.context (d.captures pre).input (p.extend [.measure Layout.len]) := by
    unfold FirstEvent.Ready
    rw [holder, FirstEvent.owner_extend _ _ _ deref]
    exact ready
  have locs := H.locs_at H.mid ready
  obtain ⟨T0, hT0⟩ := root_typed tq
  obtain ⟨T, Z, cov, whole, _⟩ := H.cover_at H.mid bef1 ev1 rfl readyW
    (by simpa [namesPart, RPlace.extend] using noPart) (fun z hz => noState z hz) (fun l hl => by
      obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp hl
      rw [holder]
      rcases locs l0 hl0 with ⟨hr, live⟩ | ⟨none, rfl⟩
      · refine .inl ⟨hr, ?_⟩
        have same : (l0.extend [.measure Layout.len]).root = l0.root := by cases l0 <;> rfl
        rw [same]
        exact live
      · exact .inr ⟨none, rfl⟩) (T0 := T0) (by rw [place1]; exact hT0)
  rw [place1] at cov hv1 found1
  have cq := whole.over_word storage (by decide) cov
  obtain ⟨vw, _, hvw, _⟩ := whole.value
  have owned : ∃ w, v1 = .owned w := by
    obtain ⟨hr, ⟨l, hl⟩⟩ := ov_covers_iff.mp cov
    rw [EntryOccupancy.place_below hr hl.symm, EntryOccupancy.get_below hvw] at hv1
    obtain ⟨w, _, hw⟩ := Option.map_eq_some_iff.mp hv1
    exact ⟨w, hw.symm⟩
  obtain ⟨w1, rfl⟩ := owned
  obtain ⟨vq, hvq⟩ := EntriesTyped.get_owned_of_below (by simp) hv1
  have own : ∃ m v, s.get? q = some (.owned v) ∧ fitsF d.R.tc m t v [] = true := by
    obtain ⟨m, hm⟩ := FitEdit.fit_down whole.1 (whole.address cq tq) tq cq hvq
    exact ⟨m, vq, hvq, hm⟩
  -- the length read is an integer, and the write leaves one less
  rw [found1, hv1] at val5
  obtain ⟨b, sg, x, rfl⟩ : ∃ b sg x, w1 = .int b sg x := by
    cases w1 with
    | int b sg x => exact ⟨b, sg, x, rfl⟩
    | _ => simp [Written.leaves, heldPred] at val5
  have left5 : x5.after.get? (q.below [Layout.len]) = some (.owned (.int b sg (x - 1))) := by
    rw [← place5]
    exact value_leaves rfl val5
  rw [bef4, place4] at put4
  have put5 : x4.after.put (q.below [Layout.len]) (some (.owned (.int b sg (x - 1)))) = some x5.after := by
    have h := advance_write x5.advance k5 (by rw [place5]; exact left5)
    rw [bef5, place5] at h
    rcases h with h | h
    · exact h
    · exfalso
      have apart : (q.below [Layout.slots, (d.R.tc.subscript t).slot hd c (n - 1)]).overlaps
          (q.below [Layout.len]) = false := FitEdit.word_apart (ov_covers_refl _) (by decide)
      have old := (StateProof.get?_put_apart put4 apart).trans hv1
      rw [h, old] at left5
      simp only [Option.some.injEq, Held.owned.injEq, Owned.int.injEq, true_and] at left5
      omega
  have keeps : Keeps d (d.captures pre).input.live s x5.after := by
    intro A Z base wh
    have outer : q.covers Z = true → Z = q := by
      intro cqz
      rcases base with ⟨m, _, rfl⟩ | hz
      · exact (FitEdit.same_of_cover cqz (Nat.zero_le _)).symm
      · rcases List.mem_append.mp (show Z ∈ rowHoles d.m.store d.b d.f.act [] ++
            (d.b.openState d.j d.m.store d.f.act).toList from hz) with hE | hO
        · obtain ⟨hr, ⟨l, hl⟩⟩ := ov_covers_iff.mp cqz
          have eq : Z = q.below l := EntryOccupancy.place_below hr hl.symm
          by_cases nil : l = []
          · subst nil
            rw [eq]
            simp [Place.below]
          · exfalso
            rw [eq] at hE
            refine EntryOccupancy.no_take d nil hE (fun c hc => nc c ?_) H.split H.cut k window
            rw [place4]
            exact hc
        · obtain ⟨_, o, rfl, _⟩ := RowFormedStep.open_at H.before hO
          exact (FitEdit.same_of_cover cqz (Nat.zero_le _)).symm
    by_cases above : Z.covers q = true
    · obtain ⟨f, ta⟩ := FitEdit.take_fit (RowEditAccess.lawful d) put4 put5 hv1 desc pos storage isWindow own wh.1
        (wh.address above tq) outer
      exact ⟨f, .inl ta⟩
    · have a : Z.covers q = false := Bool.eq_false_iff.mpr above
      have b : q.covers Z = false := Bool.eq_false_iff.mpr fun c => by
        rw [outer c, ov_covers_refl] at above
        exact above rfl
      exact (wh.put_below put4 a b).put_below put5 a b
  refine H.shaped_roots next cut' _ (fun _ hn => hn) keeps [dest] roots (fun n hn => ?_) (fun n hn t' hd => ?_)
  · rcases H.live_from hn with h | ⟨h, _⟩
    · exact .inl h
    · exact .inr h
  · obtain rfl := List.mem_singleton.mp hn
    rw [hdest] at hd
    obtain rfl : tx = t' := (Prod.mk.inj (Option.some.inj hd)).1
    have val := vals (by simp) 0 n _ rfl rfl
    have found4 := x4.found
    rw [count4, bef4] at found4
    obtain ⟨ve, hve⟩ := advance_found x4.advance (by rw [k4]; exact fun h => nomatch h)
    rw [bef4] at hve
    have stored := value_leaves (found4.trans hve) val
    have elemTy : d.context.body.placeTy d.context.tc (p.extend [.part t .last]) = some tx :=
      OccupiedSlots.append_type ty elemT
    have addr := edit_address edit4 (by simp [RPlace.extend]) elemTy
    have cz : Z.covers x4.access.place = true := by
      rw [place4]
      exact ov_covers_trans cq (ov_covers_iff.mpr ⟨rfl, List.prefix_append _ _⟩)
    obtain ⟨o, m, rfl, fit⟩ := whole.below cz addr hve
    exact FitEdit.fit_of_get stored fit

/-! ## Every event -/

/-- The references a cut's store holds are as the row's entry and form
require. -/
theorem held_cut {cut : List (Ev Ty)} {u : Store} {prior' : List RowEvent} (at' : d.boundary cut u prior') :
    heldWellFormed u d.f.act = true := by
  have snap : d.snapshot (d.captures cut).accesses = some u :=
    (d.toRowRun.position_of_boundary _ _ _ at').2.2.2.1
  have refs := rowPrefixReferences C P Ty d (rowPrefixBindings C P Ty d).1
  have le : (d.captures cut).accesses ≤ (RowEvent.accesses d.events).length := by
    obtain ⟨tail, ht⟩ := at'.1
    have h := RowShares.accesses_le d.toRowRun cut tail
    rw [ht, captures_total] at h
    exact h
  rcases Nat.lt_or_eq_of_le le with lt | eq
  · obtain ⟨y, hy⟩ := d.toRowRun.access_at _ lt
    have same := before_eq hy snap
    have held := (refs.1 y).2
    rw [same] at held
    exact held
  · have last : d.snapshot (d.captures d.node.evs).accesses = some d.store :=
      (d.toRowRun.position_of_boundary _ _ _ d.finalBoundary).2.2.2.1
    rw [captures_total, ← eq, snap] at last
    obtain rfl := Option.some.inj last
    exact refs.2.2

theorem before_any (split : d.node.evs = pre ++ e :: post) (cut : d.boundary pre s prior)
    (noBegin : d.node.beginsAtomic = false) (shaped : BoundaryShaped d pre s) : RowFormedStep.Before d pre s := by
  obtain ⟨_, roots, _⟩ := PlaceFrame.reached d.reached.2.2.1
  obtain ⟨live, entries, opened⟩ := shaped
  rw [RowFormedStep.boundaryHoles_nil d split] at live entries opened
  exact {
    cut := ⟨prior, cut⟩
    noBegin
    types := RowShares.boundary_types d noBegin cut
    params := params_cut cut
    outside := (Bool.and_eq_true_iff.mp (held_cut cut)).1
    roots := d.toRowRun.boundary_invariant (Q := RootsExist) roots
      (fun x h => RowFormedStep.advance_roots x.advance h) cut
    consts := d.toRowRun.boundary_invariant (Q := ConstantsKept.ConstsSame d.m.store) (ConstantsKept.ConstsSame.refl _)
      (fun x h => h.trans (RowFormedStep.advance_consts x.advance)) cut
    live, entries, opened }

/-- An event that another follows does not end its step. -/
theorem goes_on (split : d.node.evs = pre ++ e :: post) (next : post ≠ []) : e.endsStep = false := by
  obtain ⟨_, hform, _⟩ := d.reached.1
  have formed := nodeFormed_of_programFormed hform (RowEditEvents.node_at d.toRowRun)
  unfold nodeFormed at formed
  simp only [Bool.and_eq_true] at formed
  have ends := formed.1.1.1.1.1.1.1.1.1.1
  have mem : e ∈ d.node.evs.dropLast := by
    cases post with
    | nil => exact absurd rfl next
    | cons e' rest =>
      rw [split, List.dropLast_append_of_ne_nil (by simp)]
      exact List.mem_append_right _ (List.mem_cons_self ..)
  simpa using List.all_eq_true.mp ends e mem

/-- A node whose event another follows begins no statement. -/
theorem no_begin (split : d.node.evs = pre ++ e :: post) (next : post ≠ []) : d.node.beginsAtomic = false := by
  cases h : d.node.beginsAtomic with
  | false => rfl
  | true =>
    exfalso
    unfold Node.beginsAtomic at h
    obtain ⟨e', he', hm⟩ := List.any_eq_true.mp h
    cases e' with
    | atomicBegin x p g =>
      have only := d.toRowRun.atomic_only he'
      have len := congrArg List.length only
      rw [split] at len
      cases post with
      | nil => exact next rfl
      | cons _ _ =>
        simp only [List.length_append, List.length_cons, List.length_nil] at len
        omega
    | _ => simp at hm

theorem Here.step (H : Here d pre e post s prior) (next : post ≠ []) {u : Store} {prior' : List RowEvent}
    (cut' : d.boundary (pre ++ [e]) u prior') : BoundaryShaped d (pre ++ [e]) u := by
  have goes := goes_on H.split next
  cases e with
  | init x src => exact H.init next cut'
  | assign p src => exact H.assign next cut'
  | swap p q => exact H.swap next cut'
  | read p => exact H.read next cut'
  | formRef r p => exact H.formRef next cut'
  | formRange r b lo hi => exact H.formRange next cut'
  | selectRef p v bs => exact H.selectRef next cut'
  | select l v bs cov => exact H.select next cut'
  | destructure l bs cov => exact H.destructure next cut'
  | storeRef r p => exact H.storeRef next cut'
  | pop p dest => exact H.pop next cut'
  | call fn args writes dest tail =>
    cases tail with
    | true => exact H.tailCall next cut'
    | false => cases goes
  | _ => cases goes

theorem mem_of_guard {α : Type} {g : Prop} [Decidable g] {z : α} {l : List α} (h : z ∈ if g then l else []) :
    z ∈ l := by
  by_cases hg : g
  · simpa [hg] using h
  · simp [hg] at h

/-- After the node's last event the row's end is shaped but at the pending
destination. -/
theorem shaped_end (split : d.node.evs = pre) (cut : d.boundary pre s prior) : BoundaryShaped d pre s := by
  subst split
  have last : d.snapshot (d.captures d.node.evs).accesses = some d.store :=
    (d.toRowRun.position_of_boundary _ _ _ d.finalBoundary).2.2.2.1
  have here : d.snapshot (d.captures d.node.evs).accesses = some s :=
    (d.toRowRun.position_of_boundary _ _ _ cut).2.2.2.1
  obtain rfl : s = d.store := Option.some.inj (here.symm.trans last)
  have holes : boundaryHoles d d.node.evs = d.ctl.pendingDest := by simp [boundaryHoles]
  unfold BoundaryShaped
  rw [holes]
  refine ⟨?_, rowEntryTargetsFit C P Ty d, fun x t q hb hd ho => ?_⟩
  · have fit := rowLiveFit C P Ty d
    rw [d.output_after, ← (d.capturePositions d.node.evs).2.2.1] at fit
    exact fit
  · have ofit : openStateFit d.context d.m.store d.store d.f.act d.node d.ctl = true := by
      have h := d.stepChecks.2
      simp only [stepLeaves, Bool.and_eq_true] at h
      exact h.1.1.1.1.1.1.1.1.1.1.1.1
    have hs : boundState d.m.store d.f.act x = some q := by
      unfold Body.openState at ho
      rw [hb] at ho
      exact ho
    unfold openStateFit at ofit
    simp only [RowRun.context, ctxAt, hb, hd, hs] at ofit
    refine holdsFit_mono (fun z hz => ?_) ofit
    split at hz
    · rename_i hc
      rw [hc]
      exact mem_of_guard hz
    · cases hz

/-- The first boundary's store is the row's. -/
theorem start_store (cut : d.boundary [] s prior) : s = d.m.store := by
  have here : d.snapshot (d.captures []).accesses = some s :=
    (d.toRowRun.position_of_boundary _ _ _ cut).2.2.2.1
  obtain ⟨_, count, row, path, _⟩ := cut
  have same := path.same_cut d.f.point
    (RowPrefix.entry (r := d.st.reach) (start := Code.rowAt d.R.code d.f.point d.f.act)
      (initial := d.m.store)) (by rw [count]; rfl)
  exact same.1

end Row

/-- The first boundary is shaped where the open statement's state is on
entry. -/
theorem rowShapeStart_of_openState (opened : OpenStateShapedOnEntry) : RowShapeStart := by
  intro C P Ty _ _ d s prior cut
  obtain rfl := start_store cut
  have agrees := d.agrees
  simp only [frameAgrees, fitsIn, Bool.and_eq_true] at agrees
  have live := agrees.1.1.1.1.1
  have entries := agrees.1.1.1.1.2
  have input : (d.captures []).input = d.input := (d.capturePositions []).2.2.1
  by_cases empty : d.node.evs = []
  · exact shaped_end empty cut
  · have holes : boundaryHoles d [] = [] := by
      have pos : 0 < d.node.evs.length := List.length_pos_iff.mpr empty
      simp [boundaryHoles, pos]
    unfold BoundaryShaped
    rw [holes, input]
    exact ⟨live, entries, opened C P Ty d⟩

/-- An event keeps the boundary shaped. -/
theorem rowShapeStep : RowShapeStep := by
  intro C P Ty _ _ d pre e post s s' prior prior' split cut cut' shaped selected occupied
  by_cases next : post = []
  · subst next
    exact shaped_end split cut'
  · have noBegin := no_begin split next
    exact Here.step ⟨split, cut, before_any split cut noBegin shaped, selected, occupied⟩ next cut'

end Kernel.RowShape
