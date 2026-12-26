import Whitefoot.OwnProofs.RowBinding
import Whitefoot.OwnProofs.RowPrefixReferences

/-!
# Part L4, block D. The row that begins an atomic statement

An atomic begin is its node's only event (`RowRun.atomic_only`). Its accesses
read the places of its handles and then write the bindings it names, in
order (`begin_slot`), each with its record (`begin_record`), and no two of
these writes are of one binding (`begin_same`). So at each cut of the row a
binding holds what it held on entry or what it holds at the row's end
(`begin_mid`), and every other root is the one on entry (`begin_outside`).
The bindings that name one object are declared alike (`rowNamesAlike`), so
the state a binding of the frame references has the type the binding declares
at every cut (`begin_types`).
-/

namespace Kernel.RowBegins

variable {kw : ReadWidths}

section Shape
variable {Ty : Type} [DecidableEq Ty]

/-- A begin reads, then writes each binding it names. -/
theorem begin_shape (c : Ctx Ty) (a : AState Ty) (k : Nat) (n : String) (p : RPlace Ty) (g : AtomicHead Ty) :
    ∃ lead : List (SAccess Ty), evAccesses kw c a k (.atomicBegin n p g) =
        lead ++ (Ev.atomicBegin n p g).begun.map (fun y => ⟨.write, [bindingLoc y], false, none, none⟩) ∧
      ∀ sa ∈ lead, sa.kind = .read := by
  refine ⟨(g.named n p).flatMap fun y => resolveAccesses kw c a y.2 ++
    [⟨.read, resolve a y.2, false, some y.2, none⟩], ?_, ?_⟩
  · simp only [evAccesses, Ev.begun, List.map_map]
    rfl
  · intro sa mem
    obtain ⟨y, _, here⟩ := List.mem_flatMap.mp mem
    rcases List.mem_append.mp here with read | read
    · exact resolveAccesses_read read
    · rw [List.mem_singleton.mp read]

/-- The holder a begin leaves for a binding it names goes through the state
that binding opens. -/
theorem begin_holder (c : Ctx Ty) (a : AState Ty) (n : String) (p : RPlace Ty) (g : AtomicHead Ty) :
    (∀ h ∈ (evStep c a (.atomicBegin n p g)).1.holders, h.name ∈ (Ev.atomicBegin n p g).begun →
      h.targets = [.path ⟨.state h.name, []⟩]) ∧
    ∀ y ∈ (Ev.atomicBegin n p g).begun,
      ∃ h ∈ (evStep c a (.atomicBegin n p g)).1.holders, h.name = y := by
  have out : (evStep c a (.atomicBegin n p g)).1 = a.bindStates (g.named n p) := rfl
  rw [out]
  refine ⟨fun h mem begun => ?_, fun y begun => ?_⟩
  · rcases AState.mem_bindStates.mp mem with ⟨_, other⟩ | ⟨y, _, rfl⟩
    · obtain ⟨y, hy, eq⟩ := List.mem_map.mp begun
      exact absurd eq.symm (other y hy)
    · rfl
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp begun
    exact ⟨_, AState.mem_bindStates.mpr (.inr ⟨z, hz, rfl⟩), rfl⟩

/-- The control of a begin names, for each binding the begin names, the state
it waits for, and the binding holds a reference to it. -/
theorem control_waits {P : Type} {c : Ctx Ty} {fn : Nat} {prog : OwnProgram Ty}
    {nodeOf : P → Option (Nat × Nat)} {val : Valuation} {st0 : AState Ty} {node : Node Ty}
    {store : Store} {act : ActId} {ctl : Control P}
    (hc : controlMatches c fn prog nodeOf val st0 node.evs store act ctl = true) {x : String}
    {h : RPlace Ty} {g : AtomicHead Ty} (hl : node.evs = [.atomicBegin x h g]) :
    (∃ o hd n, ctl = .atomicBegin o hd n) ∧ ∀ y ∈ (Ev.atomicBegin x h g).begun,
      ∃ i, (y, ⟨.state i, []⟩) ∈ ctl.waitingBinder node ∧
        store.root? (.binding act y) = some (.ref ⟨.state i, []⟩) := by
  have hl' : node.evs.getLast? = some (.atomicBegin x h g) := by rw [hl]; rfl
  unfold controlMatches at hc
  generalize nodeReleases c st0 node.evs = pair at hc
  obtain ⟨rels, ends⟩ := pair
  cases ctl
  case atomicBegin o hd n =>
    simp only [hl', Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨_, ⟨⟨root, _⟩, len, zips⟩, _⟩ := hc
    refine ⟨⟨o, hd, n, rfl⟩, fun y hy => ?_⟩
    have waits : (Control.atomicBegin o hd n : Control P).waitingBinder node = (x, ⟨.state o, []⟩) ::
        (g.beside.zip hd.beside).map fun ((y, _), i) => (y, ⟨.state i, []⟩) := by
      simp only [Control.waitingBinder, hl]
    rw [waits]
    rcases Ev.mem_begun.mp hy with rfl | ⟨q, mem⟩
    · exact ⟨o, List.mem_cons_self, root⟩
    · obtain ⟨i, _, both⟩ := zip_of_left len mem
      have here := List.all_eq_true.mp zips _ both
      simp only [Bool.and_eq_true, beq_iff_eq] at here
      exact ⟨i, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, both, rfl⟩), here.1⟩
  case create k w v dest n =>
    cases k <;> simp [hl'] at hc
  all_goals simp [hl', Ev.goesOn, Ev.endsStep] at hc

/-- What a holder through the state its own binding opens selects, in a store
where the binding references a state of the type it declares. -/
theorem begin_witness {tc : TypeCells Ty} {val : Valuation} {act : ActId} {G : TargetMap} {s : Store}
    {rt : Root → Option Ty} {b : Body Ty} {h : Holder Ty} {o : ObjId} {t : Ty}
    (targets : h.targets = [.path ⟨.state h.name, []⟩])
    (stored : s.root? (.binding act h.name) = some (.ref ⟨.state o, []⟩))
    (decl : b.decl? h.name = some (t, .ref)) (stateTy : rt (.state o) = some t) :
    (⟨.ref ⟨.state o, []⟩, [⟨.state o, []⟩], .path ⟨.state h.name, []⟩⟩ : RowSelection Ty).Witness
      tc val act G s rt b h := by
  refine ⟨⟨stored, rfl, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [targets]
    simp
  · simp [locHolds, locSelects, concretize, rootSel, stored, Sel.matchesCapture, Held.base, Loc.boundedAt,
      boundedIn, shapedAlong, Loc.known]
  · simp [Held.qualified, decl, Held.sel?, RowEdit.selectionTyped, RowEdit.addressTy, stateTy, RowEdit.route]
  · simp [Loc.knownTyped, basesTyped, Loc.known]
  · simp [Loc.typedBelow, Loc.readsBelow]

/-- Bindings a row's facts list for one object are declared alike. -/
theorem listed_alike {P : Type} {c : Ctx Ty} {a : AState Ty} {node : Node Ty} {st : Store} {act : ActId}
    {res : RowResult P} (h : rowNamesAlike (some (c, a, node)) st act res = true) {x y : String} {o : ObjId}
    (listed : ∀ z, z = x ∨ z = y → ∃ ks,
      (z ∈ c.body.atomicBinders ∧ st.root? (.binding act z) = some (.ref ⟨.state o, []⟩ ks)) ∨
      ∃ store es o' hd n, res = .ok store es (.atomicBegin o' hd n) ∧ z ∈ node.evs.flatMap Ev.begun ∧
        store.root? (.binding act z) = some (.ref ⟨.state o, []⟩ ks)) :
    c.body.decl? x = c.body.decl? y := by
  have both : ∀ named : List (ObjId × Option (Ty × BindMode)),
      (named.all fun x => named.all fun y => x.1 != y.1 || x.2 == y.2) = true →
      (∀ z, z = x ∨ z = y → (o, c.body.decl? z) ∈ named) → c.body.decl? x = c.body.decl? y := by
    intro named all into
    have same := List.all_eq_true.mp (List.all_eq_true.mp all _ (into x (.inl rfl))) _ (into y (.inr rfl))
    simpa using same
  have old : ∀ z ks, z ∈ c.body.atomicBinders → st.root? (.binding act z) = some (.ref ⟨.state o, []⟩ ks) →
      (o, c.body.decl? z) ∈ c.body.statesNamed st act c.body.atomicBinders := fun z ks mem root =>
    List.mem_filterMap.mpr ⟨z, mem, by simp [root]⟩
  unfold rowNamesAlike at h
  dsimp only at h
  refine both _ h fun z hz => ?_
  obtain ⟨ks, ⟨mem, root⟩ | ⟨store, es, o', hd, n, eq, mem, root⟩⟩ := listed z hz
  · exact List.mem_append_left _ (old z ks mem root)
  · clear listed
    subst eq
    exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨z, mem, by simp [root]⟩)

end Shape

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- Every record of the row belongs to one of its accesses. -/
theorem record_access (d : RowRun C P Ty) {ev : RowEvent} (mem : ev ∈ d.events) :
    ∃ y : RowAccess d, ev ∈ y.added := by
  refine execRow_induction d.st.reach d.start d.m.store
    d.store d.events d.ctl d.result
    (fun _ es => ∀ ev ∈ es, ∃ y : RowAccess d, ev ∈ y.added) (by simp) ?_ ev mem
  intro row s prior a added next t path step rest ih ev hm
  rcases List.mem_append.mp hm with old | here
  · exact ih ev old
  · exact ⟨⟨row, s, prior, a, added, next, t, path, step, rest⟩, here⟩

/-- An access is one of the row's. -/
theorem access_lt {d : RowRun C P Ty} (x : RowAccess d) :
    (RowEvent.accesses x.prior).length < (RowEvent.accesses d.events).length := by
  obtain ⟨pre, e, sa, at'⟩ := x.positions.1
  have lt := (List.getElem?_eq_some_iff.mp (x.static_at at')).1
  rw [d.access_count]
  exact lt

/-- The bindings of the body's atomic statements that a node's event begins. -/
theorem binder_of_begun (d : RowRun C P Ty) {e : Ev Ty} (he : e ∈ d.node.evs) {y : String} (hy : y ∈ e.begun) :
    y ∈ d.b.atomicBinders :=
  Body.mem_atomicBinders.mpr ⟨d.whole, List.mem_of_getElem? d.atWhole, e, d.mem_whole he, hy⟩

/-- A binding of an atomic statement of the body is a reference variable. -/
theorem binder_decl (d : RowRun C P Ty) {y : String} (hy : y ∈ d.b.atomicBinders) :
    ∃ t, d.b.decl? y = some (t, .ref) := by
  obtain ⟨node, hn, ev, hev, begun⟩ := Body.mem_atomicBinders.mp hy
  obtain ⟨_, _, _, _, rfl, named⟩ := Ev.begin_of_begun begun
  obtain ⟨t, _, decl, _⟩ := Ev.begun_typed (callsTyped_at d.reached.1.2.2.2.1 d.body hn hev).1 named
  exact ⟨t, decl⟩

theorem begun_nodup (d : RowRun C P Ty) {e : Ev Ty} (he : e ∈ d.node.evs) : e.begun.Nodup := by
  have form := d.reached.1.2.1
  simp only [programFormed, Bool.and_eq_true] at form
  have shape := List.all_eq_true.mp form.2.2.1 d.b (List.mem_of_getElem? d.body)
  have all : (d.b.nodes.flatMap (·.evs.flatMap Ev.begun)).Nodup := Body.binders_nodup shape
  exact flatMap_member_nodup (flatMap_member_nodup all (List.mem_of_getElem? d.atWhole)) (d.mem_whole he)

section Begin
variable {d : RowContext C P Ty} {n : String} {p : RPlace Ty} {g : AtomicHead Ty}

/-- An access of a begin's row reads, or writes the binding at its offset
after the reads. -/
theorem begin_slot {d : RowRun C P Ty} (only : d.node.evs = [.atomicBegin n p g]) :
    ∃ lead : Nat, ∀ x : RowAccess d, x.access.kind = .read ∨
      ∃ i y, (Ev.atomicBegin n p g).begun[i]? = some y ∧ (RowEvent.accesses x.prior).length = lead + i ∧
        x.access.place = .binding d.f.act y := by
  obtain ⟨lead, shape, reads⟩ := begin_shape (kw := d.widths) d.context d.input 0 n p g
  have whole : nodeAccesses d.widths d.context d.input d.node.evs =
      lead ++ (Ev.atomicBegin n p g).begun.map (fun y => ⟨.write, [bindingLoc y], false, none, none⟩) := by
    rw [only]
    simp only [nodeAccesses, nodeAccessesFrom, List.append_nil]
    exact shape
  refine ⟨lead.length, fun x => ?_⟩
  obtain ⟨pre, e, sa, at'⟩ := x.positions.1
  have get := RowAccess.static_at at'
  have matched := (x.positions.2 _ _ _ at').2.1
  simp only [accessMatches, Bool.and_eq_true, beq_iff_eq] at matched
  rw [whole] at get
  by_cases lt : (RowEvent.accesses x.prior).length < lead.length
  · rw [List.getElem?_append_left lt] at get
    exact .inl (matched.1.1.1.trans (reads sa (List.mem_of_getElem? get)))
  · rw [List.getElem?_append_right (Nat.le_of_not_lt lt), List.getElem?_map] at get
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp get
    refine .inr ⟨_, y, hy, by omega, ?_⟩
    obtain ⟨l, hl, hit⟩ := List.any_eq_true.mp matched.2
    obtain rfl : l = bindingLoc y := List.mem_singleton.mp hl
    have conc := (Bool.and_eq_true_iff.mp hit).1
    simpa [bindingLoc, concretizesB, concretize, formationStore, rootSel, Sel.places, Loc.known] using conc

/-- Two writes of one binding by a begin are one access. -/
theorem begin_same {d : RowRun C P Ty} (only : d.node.evs = [.atomicBegin n p g]) {x v : RowAccess d} {y : String}
    (hx : x.access.kind ≠ .read) (hv : v.access.kind ≠ .read) (px : x.access.place = .binding d.f.act y)
    (pv : v.access.place = .binding d.f.act y) :
    (RowEvent.accesses x.prior).length = (RowEvent.accesses v.prior).length := by
  obtain ⟨lead, slots⟩ := begin_slot only
  obtain ⟨i, a, ha, ci, pa⟩ := (slots x).resolve_left hx
  obtain ⟨j, b, hb, cj, pb⟩ := (slots v).resolve_left hv
  have ea : a = y := (Root.binding.inj (congrArg Place.root (pa.symm.trans px))).2
  have eb : b = y := (Root.binding.inj (congrArg Place.root (pb.symm.trans pv))).2
  subst ea
  subst eb
  have eq := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp ha).1
    (begun_nodup d (by rw [only]; exact List.mem_singleton_self _))).mp (ha.trans hb.symm)
  omega

/-- A begin writes each binding it names, with the binding's record. -/
theorem begin_access (only : d.node.evs = [.atomicBegin n p g]) {y : String}
    (hy : y ∈ (Ev.atomicBegin n p g).begun) :
    ∃ v : RowAccess d.toRowRun, v.access.kind ≠ .read ∧ v.access.place = .binding d.f.act y ∧
      BindsRoot (.binding d.f.act y) v.added := by
  obtain ⟨ts, base, record⟩ := d.toRowRun.binds_of_refWrites (x := y)
    (List.mem_flatMap.mpr ⟨.atomicBegin n p g, by rw [only]; exact List.mem_singleton_self _,
      List.mem_append_right _ hy⟩)
  obtain ⟨v, inV⟩ := record_access d.toRowRun record
  obtain ⟨kind, place, _⟩ := v.advance.binding_write inV
  exact ⟨v, (fun h => nomatch kind.symm.trans h), place, ts, base, inV⟩

/-- An access of a begin that is no read writes a binding the begin names, and
records it. -/
theorem begin_record (only : d.node.evs = [.atomicBegin n p g]) (x : RowAccess d.toRowRun)
    (nonread : x.access.kind ≠ .read) :
    ∃ y ∈ (Ev.atomicBegin n p g).begun, x.access.place = .binding d.f.act y ∧
      BindsRoot (.binding d.f.act y) x.added := by
  obtain ⟨_, slots⟩ := begin_slot only
  obtain ⟨_, y, hy, _, place⟩ := (slots x).resolve_left nonread
  have begun := List.mem_of_getElem? hy
  obtain ⟨v, kind, place', ts, base, record⟩ := begin_access only begun
  have same := begin_same only nonread kind place place'
  exact ⟨y, begun, place, ts, base, by rw [(RowAccess.same_records x v same).2]; exact record⟩

theorem entry_snapshot (d : RowContext C P Ty) : d.snapshot 0 = some d.m.store :=
  (RowPrefix.entry (r := d.st.reach) (start := d.start) (initial := d.m.store)).storeBefore

/-- A root a begin does not write is the one on entry at every cut. -/
theorem begin_outside (only : d.node.evs = [.atomicBegin n p g]) {r : Root}
    (out : ∀ y ∈ (Ev.atomicBegin n p g).begun, r ≠ .binding d.f.act y) {i : Nat} {s : Store}
    (le : i ≤ (RowEvent.accesses d.events).length) (cut : d.snapshot i = some s) :
    s.root? r = d.m.store.root? r := by
  have kept := RowBinding.root_interval d (root := r) (start := 0) (count := i) (entry_snapshot d) (by omega)
    fun x _ _ => by
      by_cases read : x.access.kind = .read
      · rw [x.advance.read_store read]
      · obtain ⟨y, hy, place, _⟩ := begin_record only x read
        exact RowPrefixReferencesProof.advance_other x.advance (by rw [place]; exact out y hy)
  rw [Nat.zero_add, cut, Option.map_some, Option.some.injEq] at kept
  exact kept

/-- Up to its write a binding holds what it held on entry. -/
theorem begin_early (only : d.node.evs = [.atomicBegin n p g]) {v : RowAccess d.toRowRun} {y : String}
    (nonread : v.access.kind ≠ .read) (place : v.access.place = .binding d.f.act y) {i : Nat} {s : Store}
    (before : i ≤ (RowEvent.accesses v.prior).length) (cut : d.snapshot i = some s) :
    s.root? (.binding d.f.act y) = d.m.store.root? (.binding d.f.act y) := by
  have inside := access_lt v
  have kept := RowBinding.root_interval d (root := .binding d.f.act y) (start := 0) (count := i) (entry_snapshot d)
    (by omega) fun x _ hi => by
      by_cases read : x.access.kind = .read
      · rw [x.advance.read_store read]
      · refine RowPrefixReferencesProof.advance_other x.advance fun eq => ?_
        obtain ⟨z, _, place', _⟩ := begin_record only x read
        rw [place'] at eq
        obtain rfl := (Root.binding.inj eq).2
        have := begin_same only read nonread place' place
        omega
  rw [Nat.zero_add, cut, Option.map_some, Option.some.injEq] at kept
  exact kept

/-- From its write on a binding holds what it holds at the row's end. -/
theorem begin_late (only : d.node.evs = [.atomicBegin n p g]) {v : RowAccess d.toRowRun} {y : String}
    (nonread : v.access.kind ≠ .read) (place : v.access.place = .binding d.f.act y) {i : Nat} {s : Store}
    (after : (RowEvent.accesses v.prior).length < i) (le : i ≤ (RowEvent.accesses d.events).length)
    (cut : d.snapshot i = some s) :
    s.root? (.binding d.f.act y) = d.store.root? (.binding d.f.act y) := by
  have kept := RowBinding.root_interval d (root := .binding d.f.act y) (start := i)
    (count := (RowEvent.accesses d.events).length - i) cut (by omega) fun x lo _ => by
      by_cases read : x.access.kind = .read
      · rw [x.advance.read_store read]
      · refine RowPrefixReferencesProof.advance_other x.advance fun eq => ?_
        obtain ⟨z, _, place', _⟩ := begin_record only x read
        rw [place'] at eq
        obtain rfl := (Root.binding.inj eq).2
        have := begin_same only read nonread place' place
        omega
  rw [Nat.add_sub_cancel' le, RowPrefixReferencesProof.final_snapshot d, Option.map_some, Option.some.injEq] at kept
  exact kept.symm

/-- At each cut a binding of the begin holds what it held on entry or what it
holds at the row's end. -/
theorem begin_mid (only : d.node.evs = [.atomicBegin n p g]) {y : String} (hy : y ∈ (Ev.atomicBegin n p g).begun)
    {i : Nat} {s : Store} (le : i ≤ (RowEvent.accesses d.events).length) (cut : d.snapshot i = some s) :
    s.root? (.binding d.f.act y) = d.m.store.root? (.binding d.f.act y) ∨
      s.root? (.binding d.f.act y) = d.store.root? (.binding d.f.act y) := by
  obtain ⟨v, kind, place, _⟩ := begin_access only hy
  rcases Nat.lt_or_ge (RowEvent.accesses v.prior).length i with after | before
  · exact .inr (begin_late only kind place after le cut)
  · exact .inl (begin_early only kind place before cut)

/-- What the control of a begin's row waits for (`control_waits`). -/
theorem begin_waits (only : d.node.evs = [.atomicBegin n p g]) :
    (∃ o hd nx, d.ctl = .atomicBegin o hd nx) ∧ ∀ y ∈ (Ev.atomicBegin n p g).begun,
      ∃ i, (y, ⟨.state i, []⟩) ∈ d.ctl.waitingBinder d.node ∧
        d.store.root? (.binding d.f.act y) = some (.ref ⟨.state i, []⟩) := by
  have begins : d.node.beginsAtomic = true := by simp [Node.beginsAtomic, only]
  have acts := (d.toRowRun.asWhole begins).stepChecks.1
  simp only [stepActs, Bool.and_eq_true] at acts
  exact control_waits acts.2 only

end Begin

/-- The statement bindings of the frame that name one object in a store are
declared alike, where each reference such a binding holds there it held on
entry, or the row begins a statement with the binding and leaves it that
reference. -/
theorem names_alike (d : RowContext C P Ty) {now : Store}
    (source : ∀ y ∈ d.b.atomicBinders, ∀ q ks, now.root? (.binding d.f.act y) = some (.ref q ks) →
      d.m.store.root? (.binding d.f.act y) = some (.ref q ks) ∨
        ∃ e ∈ d.node.evs, y ∈ e.begun ∧ d.store.root? (.binding d.f.act y) = some (.ref q ks))
    {x y : String} {o : ObjId} {kx ky : List Place} (hx : x ∈ d.b.atomicBinders) (hy : y ∈ d.b.atomicBinders)
    (rx : now.root? (.binding d.f.act x) = some (.ref ⟨.state o, []⟩ kx))
    (ry : now.root? (.binding d.f.act y) = some (.ref ⟨.state o, []⟩ ky)) : d.b.decl? x = d.b.decl? y := by
  have facts := d.reached.known.namesAlike d.strand d.st d.f d.fn d.j d.running d.point
  rw [d.toRowRun.nodeAtRow] at facts
  have listed : ∀ z ∈ d.b.atomicBinders, ∀ ks, now.root? (.binding d.f.act z) = some (.ref ⟨.state o, []⟩ ks) →
      (z ∈ d.b.atomicBinders ∧ d.m.store.root? (.binding d.f.act z) = some (.ref ⟨.state o, []⟩ ks)) ∨
      ∃ store es o' hd n, execRow d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store [] =
          .ok store es (.atomicBegin o' hd n) ∧ z ∈ d.whole.evs.flatMap Ev.begun ∧
        store.root? (.binding d.f.act z) = some (.ref ⟨.state o, []⟩ ks) := by
    intro z hz ks root
    rcases source z hz _ _ root with old | ⟨e, he, begun, new⟩
    · exact .inl ⟨hz, old⟩
    · obtain ⟨n, p, g, _, rfl, _⟩ := Ev.begin_of_begun begun
      have only := d.toRowRun.atomic_only he
      obtain ⟨⟨o', hd, nx, ctl⟩, _⟩ := begin_waits only
      have begins : d.node.beginsAtomic = true := by simp [Node.beginsAtomic, only]
      have ran : execRow d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store [] =
          .ok d.store d.events d.ctl := (d.toRowRun.asWhole begins).ran
      rw [ctl] at ran
      exact .inr ⟨d.store, d.events, o', hd, nx, ran, List.mem_flatMap.mpr ⟨_, d.mem_whole he, begun⟩, new⟩
  exact listed_alike facts (x := x) (y := y) (o := o) fun z hz => by
    rcases hz with rfl | rfl
    · exact ⟨_, listed _ hx _ rx⟩
    · exact ⟨_, listed _ hy _ ry⟩

/-- A state a statement binding of the frame references has the type the
binding declares as its root type, where the frame's bindings that name one
object are declared alike. -/
theorem named_type (d : RowRun C P Ty) {now : Store}
    (alike : ∀ x ∈ d.b.atomicBinders, ∀ y ∈ d.b.atomicBinders, ∀ o,
      now.root? (.binding d.f.act x) = some (.ref ⟨.state o, []⟩) →
      now.root? (.binding d.f.act y) = some (.ref ⟨.state o, []⟩) → d.b.decl? x = d.b.decl? y)
    {y : String} {o : ObjId} (hy : y ∈ d.b.atomicBinders)
    (root : now.root? (.binding d.f.act y) = some (.ref ⟨.state o, []⟩)) :
    ∃ t, d.b.decl? y = some (t, .ref) ∧ d.R.rootTy d.st.frames now (.state o) = some t := by
  obtain ⟨t, decl⟩ := binder_decl d hy
  refine ⟨t, decl, ?_⟩
  obtain ⟨rest, frames⟩ := d.running.2.2.2.2.2
  have pick : ∃ z, d.b.atomicBinders.find?
      (fun x => now.root? (.binding d.f.act x) == some (.ref ⟨.state o, []⟩)) = some z := by
    cases hf : d.b.atomicBinders.find?
        (fun x => now.root? (.binding d.f.act x) == some (.ref ⟨.state o, []⟩)) with
    | some z => exact ⟨z, rfl⟩
    | none =>
      have absent := List.find?_eq_none.mp hf y hy
      simp [root] at absent
  obtain ⟨z, hz⟩ := pick
  have rootZ : now.root? (.binding d.f.act z) = some (.ref ⟨.state o, []⟩) := by
    simpa using List.find?_some hz
  have declZ : d.b.decl? z = some (t, .ref) :=
    (alike z (List.mem_of_find?_eq_some hz) y hy o rootZ root).trans decl
  simp only [Realized.rootTy, stackRootTy, frames, List.findSome?_cons, d.point, d.body, Option.bind_some, hz, declZ]

section Cuts
variable {d : RowContext C P Ty} {n : String} {p : RPlace Ty} {g : AtomicHead Ty}

/-- Where a reference a statement binding holds at a cut of a begin's row is
from. -/
theorem begin_source (only : d.node.evs = [.atomicBegin n p g]) {i : Nat} {s : Store}
    (le : i ≤ (RowEvent.accesses d.events).length) (cut : d.snapshot i = some s) :
    ∀ y ∈ d.b.atomicBinders, ∀ q ks, s.root? (.binding d.f.act y) = some (.ref q ks) →
      d.m.store.root? (.binding d.f.act y) = some (.ref q ks) ∨
        ∃ e ∈ d.node.evs, y ∈ e.begun ∧ d.store.root? (.binding d.f.act y) = some (.ref q ks) := by
  intro y _ q ks root
  by_cases begun : y ∈ (Ev.atomicBegin n p g).begun
  · rcases begin_mid only begun le cut with old | new
    · exact .inl (old.symm.trans root)
    · exact .inr ⟨_, by rw [only]; exact List.mem_singleton_self _, begun, new.symm.trans root⟩
  · refine .inl ((begin_outside only (fun z hz eq => ?_) le cut).symm.trans root)
    exact begun ((Root.binding.inj eq).2 ▸ hz)

/-- At each cut of a begin's row the state a statement binding of the frame
references has the type the binding declares. -/
theorem begin_types (only : d.node.evs = [.atomicBegin n p g]) {i : Nat} {s : Store}
    (le : i ≤ (RowEvent.accesses d.events).length) (cut : d.snapshot i = some s) {y : String} {o : ObjId}
    (hy : y ∈ d.b.atomicBinders) (root : s.root? (.binding d.f.act y) = some (.ref ⟨.state o, []⟩)) :
    ∃ t, d.b.decl? y = some (t, .ref) ∧ d.R.rootTy d.st.frames s (.state o) = some t :=
  named_type d.toRowRun (fun _ hx _ hz _ rx rz => names_alike d (begin_source only le cut) hx hz rx rz) hy root

end Cuts

end Kernel.RowBegins
