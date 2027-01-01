module

public import Whitefoot.OwnProofs.CallFill
public import Whitefoot.OwnProofs.CallReplay
public import Whitefoot.OwnProofs.EventHandles
public import Whitefoot.OwnProofs.RowOperands

/-!
# A row keeps the types of the handles it moves

A row of a machine whose handles name objects of a list at their types leaves
a store of which the same holds, and hands its control only handles of the
list, at their types (`row_typed`). The store is sound at each event boundary
of the node (`boundaries_sound`, from `event_kept`), and an event that hands the
step's control a value hands it what the row premise finds among its reads
(`carried_kept`). A begin is the one event of its node (`begin_kept`). It is on objects of the list, each at the
type of its handle and of each binding that names it (`begin_typed`), so the
statement bindings of a frame that name one object are declared alike
(`names_alike`). Both ask only that the run reaches the machine.
-/

@[expose] public section


namespace Kernel
namespace HandleTypes

open RowShape

/-! ## Frozen handles at a cut -/

section Origins
variable {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty}
  {o : ObjId} {t : Ty}

/-- The enumeration descends into occupied parts only. A successful
physical address and a handle there suffice, including in a partial move. -/
theorem head_in_root {q : Place} (head : RowEdit.handleHead tc s rt q = some (o, t)) :
    (∃ h, s.root? q.root = some h) ∧ (o, ObjKind.frozen, t) ∈ rootHandles tc rt s q.root := by
  unfold RowEdit.handleHead at head
  split at head
  · rename_i x u get typed
    obtain ⟨hx, hu⟩ := Prod.mk.inj (Option.some.inj head)
    subst o t
    obtain ⟨e, addr, frozen⟩ := Option.bind_eq_some_iff.mp typed
    obtain ⟨T, root, walk⟩ := address_held addr get
    obtain ⟨kind, handle⟩ := frozenType_object frozen
    have atRoot : HeldAt tc s ⟨q.root, []⟩ T x (.frozen, u) :=
      ⟨q.path, e, by simpa [Place.below] using get, walk, handle, kind⟩
    obtain ⟨v, here⟩ := heldAt_owned atRoot
    have value : s.root? q.root = some (.owned v) := here
    refine ⟨⟨_, value⟩, ?_⟩
    rw [rootHandles, value, root]
    exact (heldAt_value here).mp atRoot
  · cases head

/-- A finite list of object and type pairs witnessing fit. Every declared
frozen head must be listed and every child is checked at its own path.
The list need not assign unique types to identities. -/
def closedContents (tc : TypeCells Ty) (rt : Root → Option Ty) (s : Store)
    (claims : List (ObjId × Ty)) : Bool :=
  ((storedHandles tc rt s).all fun
    | (x, .frozen, a) => claims.contains (x, a)
    | _ => true) &&
  claims.all fun (x, a) =>
    match s.root? (.frozen x) with
    | some (.owned v) => fitsTy tc a v && (frozenHandles tc a v).all claims.contains
    | _ => false

theorem fits_of_closed {claims : List (ObjId × Ty)} (ok : closedContents tc rt s claims = true) :
    FrozenFits tc rt s := by
  obtain ⟨heads, children⟩ := Bool.and_eq_true_iff.mp ok
  intro x a found
  have listed : (x, a) ∈ claims := by
    induction found with
    | @head q o t head =>
      obtain ⟨⟨h, root⟩, mem⟩ := head_in_root head
      have inStore : (o, ObjKind.frozen, t) ∈ storedHandles tc rt s :=
        List.mem_flatMap.mpr ⟨(q.root, h), ov_root?_mem root, mem⟩
      exact List.contains_iff_mem.mp (List.all_eq_true.mp heads _ inStore)
    | @nested x t v l y e u _ root get ty kind ih =>
      have row := List.all_eq_true.mp children (x, t) ih
      dsimp only at row
      rw [root] at row
      have child : (y, u) ∈ frozenHandles tc t v :=
        List.mem_filterMap.mpr ⟨l, mem_paths l v get, by simp [get, ty, kind]⟩
      exact List.contains_iff_mem.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp row).2 _ child)
  have row := List.all_eq_true.mp children (x, a) listed
  dsimp only at row
  split at row
  · rename_i v root
    exact ⟨v, root, (Bool.and_eq_true_iff.mp row).1⟩
  · cases row

omit [DecidableEq Ty] in
/-- Recover the actual address of an enumerated frozen handle. -/
theorem head_of_stored (listed : (o, ObjKind.frozen, t) ∈ storedHandles tc rt s) :
    ∃ p, RowEdit.handleHead tc s rt p = some (o, t) := by
  obtain ⟨⟨r, _⟩, _, mem⟩ := List.mem_flatMap.mp listed
  change (o, ObjKind.frozen, t) ∈ rootHandles tc rt s r at mem
  unfold rootHandles at mem
  split at mem
  · rename_i h T here top
    cases h with
    | owned v =>
      have get : s.get? ⟨r, []⟩ = some (.owned v) := here
      obtain ⟨l, e, found, walk, handle, kind⟩ :=
        (heldAt_value (tc := tc) (ty := T) (o := o) (u := (.frozen, t)) get).mpr mem
      have addr : RowEdit.addressTy tc s rt (Place.below ⟨r, []⟩ l) = some e := by
        simpa [RowEdit.addressTy, Place.below, top] using CallFill.walk_route l walk
      exact ⟨Place.below ⟨r, []⟩ l, by simp [RowEdit.handleHead, found, addr, TypeCells.frozenType, kind, handle]⟩
    | _ => cases mem
  · cases mem

/-- Checking the actual roots at each successful cut discharges the
prefix clause independently of the control the row ultimately returns. -/
theorem origins_of_roots {C P : Type} [Code C P] [PointReading P] {R : Realized C P Ty} {m : Machine P}
    (checks : ∀ s st f, RunningFrame R.code R.env m s st f →
      ∀ n u, rowStoreBefore R.code m st f n = some u →
        (u.roots.all fun x => rootKeepsTypes R.tc (stackRootTy R.prog R.nodeOf (readFrames R.nodeOf st.frames) m.store)
          (stackRootTy R.prog R.nodeOf (readFrames R.nodeOf st.frames) u) m.store u x.1) = true) : PrefixHandleOrigins R m := by
  intro s st f run n u cut q x T head
  obtain ⟨⟨_, here⟩, mem⟩ := head_in_root head
  have ok := List.all_eq_true.mp (checks s st f run n u cut) _ (ov_root?_mem here)
  change rootKeepsTypes R.tc (stackRootTy R.prog R.nodeOf (readFrames R.nodeOf st.frames) m.store) (stackRootTy R.prog R.nodeOf (readFrames R.nodeOf st.frames) u) m.store u q.root = true at ok
  unfold rootKeepsTypes at ok
  rcases Bool.or_eq_true_iff.mp ok with listed | state
  · exact .inl (head_of_stored (List.contains_iff_mem.mp (List.all_eq_true.mp listed _ mem)))
  obtain ⟨same, named⟩ := Bool.and_eq_true_iff.mp state
  have eq := eq_of_beq same
  split at named
  · rename_i i a root ty
    refine .inr ⟨i, a, root, root ▸ eq, root ▸ ty, List.contains_iff_mem.mp named, ?_⟩
    refine (RowEdit.handleHead_root eq ?_).symm.trans head
    simpa [root] using ty
  · cases named

end Origins

/-! ## The checks of a node, at one event -/

section Checks
variable {P Ty : Type} [DecidableEq Ty]

/-- The row premise at an event, from that of the node's events. -/
theorem keeps_at (c : Ctx Ty) (val : Valuation) (act : ActId) (prog : OwnProgram Ty) (before : Nat → Option Store)
    (accs : List Access) (ctl : Control P) (e : Ev Ty) (post : List (Ev Ty)) :
    ∀ (pre : List (Ev Ty)) (s : CaptureState Ty),
      handleTypesKeptFrom (keyWidths val) c prog before accs ctl s.index s.accesses s.input (pre ++ e :: post) = true →
      let a := pre.foldl (captureEvent c val act before) s
      (handlesHandedOn (keyWidths val) c prog a.input before accs ctl a.index a.accesses e).all
        (handlesFound (keyWidths val) c a.input before accs a.index a.accesses e).contains = true
  | [], _, h => (Bool.and_eq_true_iff.mp h).1
  | f :: pre, s, h =>
    keeps_at c val act prog before accs ctl e post pre (captureEvent c val act before s f)
      (Bool.and_eq_true_iff.mp h).2

/-- The value a creation's control carries is its source's. -/
theorem creates_at (c : Ctx Ty) (val : Valuation) (act : ActId) (before : Nat → Option Store)
    (accs : List Access) (ctl : Control P) (x : String) (src : Src Ty) (t : Ty) (post : List (Ev Ty)) {k : ObjKind}
    {walk : Owned → List ObjId} {v : Owned} {q : Place} {n : P} (is : ctl = .create k walk v q n) :
    ∀ (pre : List (Ev Ty)) (s : CaptureState Ty),
      writesMatchSourcesFrom (keyWidths val) c before accs ctl s.index s.accesses s.input
        (pre ++ .share x src t :: post) = true →
      let a := pre.foldl (captureEvent c val act before) s
      srcGives c.tc src (leafValues (keyWidths val) c a.input before accs a.accesses src.leaves) (.owned v) = true
  | [], _, h => by
    subst is
    exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1).1
  | f :: pre, s, h =>
    creates_at c val act before accs ctl x src t post is pre (captureEvent c val act before s f)
      (RowWrites.matches_cons h).2.2

end Checks

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {H : List (ObjId × ObjKind × Ty)}

section Run
variable {d : RowRun C P Ty}

/-- `RowsKeepHandleTypes` of a row, over all its node's events. -/
def Kept (d : RowRun C P Ty) : Prop :=
  handleTypesKeptFrom d.widths d.context d.R.prog d.snapshot (RowEvent.accesses d.events) d.ctl 0 0 d.input
    d.node.evs = true

theorem kept_at (kept : Kept d) {pre post : List (Ev Ty)} {e : Ev Ty} (split : d.node.evs = pre ++ e :: post) :
    (Handed d pre e).all (FoundBy d pre e).contains = true := by
  unfold Kept at kept
  rw [split] at kept
  have h : (handlesHandedOn d.widths d.context d.R.prog (d.captures pre).input d.snapshot (RowEvent.accesses d.events)
        d.ctl (d.captures pre).index (d.captures pre).accesses e).all
      (handlesFound d.widths d.context (d.captures pre).input d.snapshot (RowEvent.accesses d.events)
        (d.captures pre).index (d.captures pre).accesses e).contains = true :=
    keeps_at d.context (d.R.val d.m d.f) d.f.act d.R.prog d.snapshot (RowEvent.accesses d.events) d.ctl e post pre
      ⟨d.input, 0, 0, []⟩ kept
  rw [(d.capturePositions pre).1] at h
  exact h

theorem created_at {pre post : List (Ev Ty)} {x : String} {src : Src Ty} {t : Ty}
    (split : d.node.evs = pre ++ .share x src t :: post) {k : ObjKind} {walk : Owned → List ObjId} {v : Owned}
    {q : Place} {n : P} (is : d.ctl = .create k walk v q n) :
    srcGives d.R.tc src (leafValues d.widths d.context (d.captures pre).input d.snapshot (RowEvent.accesses d.events)
      (d.captures pre).accesses src.leaves) (.owned v) = true := by
  have checked := d.compared
  simp only [rowCompared, Bool.and_eq_true] at checked
  have check := checked.2
  unfold writesMatchSources at check
  rw [split] at check
  exact creates_at d.context (d.R.val d.m d.f) d.f.act d.snapshot (RowEvent.accesses d.events) d.ctl x src t post is
    pre ⟨d.input, 0, 0, []⟩ check

end Run

/-! ## A node that begins no statement -/

section Ordinary
variable {d : RowDone C P Ty}

/-- What an event of a completed row meets at the boundary before it. -/
theorem here_at (noBegin : d.node.beginsAtomic = false) {pre post : List (Ev Ty)} {e : Ev Ty} {s : Store}
    {prior : List RowEvent} (split : d.node.evs = pre ++ e :: post) (cut : d.toRowRun.boundary pre s prior) :
    Here d.toRowContext.toInput pre e post s prior := by
  have keys := EntryKeys.entryKeySetsHeld d.toRowContext
  have B := RowBoundary.boundary_sound d.toRowContext keys (endShaped d) _ pre s prior rfl cut
  exact ⟨split, cut, RowFormedStep.before_at (d := d.toRowContext.toInput) split cut noBegin B.shaped, B.fits keys split cut, B.occupied cut⟩

/-- The store at each event boundary of a completed row is sound. -/
theorem boundaries_sound (noBegin : d.node.beginsAtomic = false) (plain : literalsWithoutHandles d.R.prog = true)
    (registry : HandleMoves.Registry d.m) (typed : Typed d.R H d.m)
    (once : ∀ o t t', (o, t) ∈ H → (o, t') ∈ H → t = t') (kept : Kept d.toRowRun) :
    ∀ (n : Nat) (pre : List (Ev Ty)) (s : Store) (prior : List RowEvent), pre.length = n →
      d.toRowRun.boundary pre s prior → Sound d.toRowRun H s
  | 0, pre, s, prior, len, cut => by
    obtain rfl := List.eq_nil_of_length_eq_zero len
    obtain ⟨rfl, _⟩ := start_cut (d := d.toRowContext.toInput) cut
    exact sound_start registry typed
  | n + 1, pre, s, prior, len, cut => by
    rcases List.eq_nil_or_concat pre with rfl | ⟨pre0, e, rfl⟩
    · cases len
    rw [List.concat_eq_append] at len cut
    obtain ⟨⟨post, whole⟩, _⟩ := id cut
    have split : d.node.evs = pre0 ++ e :: post := by rw [← whole]; simp
    obtain ⟨s0, prior0, cut0⟩ := d.toRowRun.boundary_exists pre0 ⟨e :: post, split.symm⟩
    have before := boundaries_sound noBegin plain registry typed once kept n pre0 s0 prior0 (by simpa using len) cut0
    exact event_kept (here_at noBegin split cut0) plain typed once before (kept_at kept split) cut

/-- A call, update or start can consume earlier operands before evaluating
a reference argument. At every cut of its final event the remaining handles
still have their types in the same list, even if a later operand takes one. -/
theorem argument_sound (noBegin : d.node.beginsAtomic = false) (plain : literalsWithoutHandles d.R.prog = true)
    (registry : HandleMoves.Registry d.m) (typed : Typed d.R H d.m)
    (once : ∀ o t t', (o, t) ∈ H → (o, t') ∈ H → t = t') (kept : Kept d.toRowRun)
    {pre : List (Ev Ty)} {e : Ev Ty} {s now : Store} {prior : List RowEvent} {n : Nat}
    (last : d.node.evs = pre ++ [e]) (cut : d.boundary pre s prior)
    (quiet : evWrites d.widths d.context (d.captures pre).input d.snapshot (RowEvent.accesses d.events)
      pre.length (d.captures pre).accesses e = [])
    (span : CallReplay.Interval d (d.captures pre).accesses n s now) :
    Sound d.toRowRun H now ∧ d.R.rootTy d.st.frames now = d.R.rootTy d.st.frames d.m.store := by
  let input := d.toRowContext.toInput
  have types := RowShares.boundary_types input noBegin cut
  have before := boundaries_sound noBegin plain registry typed once kept _ pre s prior rfl cut
  let steps := evAccesses d.widths d.context (d.captures pre).input pre.length e
  let k := n - (d.captures pre).accesses
  have limit : k ≤ steps.length := by
    have bound := span.within
    rw [d.toRowRun.access_count, last, (d.toRowRun.capturePositions pre).2.2.2,
      nodeAccessesFrom, nodeAccessesFrom, List.append_nil, List.length_append,
      ← (d.toRowRun.capturePositions pre).2.1, (d.toRowRun.capturePositions pre).1] at bound
    change n ≤ (d.captures pre).accesses + steps.length at bound
    unfold k
    omega
  have reads : RowOwners.NoWrites (steps.take k) := by
    have len := RowWrites.evWrites_length (kw := d.widths) d.context (d.captures pre).input d.snapshot
      (RowEvent.accesses d.events) pre.length (d.captures pre).accesses e
    rw [quiet] at len
    intro sa mem kind
    exact List.filter_eq_nil_iff.mp (List.eq_nil_of_length_eq_zero len.symm) sa
      (List.mem_of_mem_take mem) (by simp [kind])
  obtain ⟨u, atCut, good, _⟩ := reads_sound (d := d.toRowRun) typed once
    (fun x _ => RowShares.access_types input noBegin x) last (steps.take k) [] (steps.drop k)
    reads (by simp [steps]) (by simpa using span.lo) before types
  have index : (d.captures pre).accesses + k = n := Nat.add_sub_of_le span.order
  rw [List.nil_append, List.length_take, Nat.min_eq_left limit, index] at atCut
  have eq := Option.some.inj (atCut.symm.trans span.hi)
  subst u
  exact ⟨good, span.forward (fun u => d.R.rootTy d.st.frames u = d.R.rootTy d.st.frames d.m.store)
    types (fun x _ _ h => (RowShares.access_types input noBegin x).trans h)⟩

/-- Every frozen type recovered by the argument's own lookup belongs to
the creation list. The occurrence proof follows nested handles as well. -/
theorem argument_listed {now : Store} (typed : Typed d.R H d.m)
    (facts : Sound d.toRowRun H now ∧ d.R.rootTy d.st.frames now = d.R.rootTy d.st.frames d.m.store)
    {a : CaptureState Ty} {p : RPlace Ty} {o : ObjId} {t : Ty}
    (found : d.typesIn now a p (.frozen o) = some t) : (o, ObjKind.frozen, t) ∈ H :=
  (reach_listed (fun _ => True) (rt := d.R.rootTy d.st.frames now)
    (fun r u root => facts.1 r u (known_of typed (by rw [← facts.2]; exact root)))
    (fun x u listed => facts.1 _ u (.inl listed)) (fun _ _ _ => trivial) found).1

/-- Transfer a frozen selection from its evaluation cut to the result
using one map for the entire call. Only the frozen root must persist.
In particular the handle used to find it need no longer be present. -/
theorem argument_frozen {now : Store} (typed : Typed d.R H d.m)
    (facts : Sound d.toRowRun H now ∧ d.R.rootTy d.st.frames now = d.R.rootTy d.st.frames d.m.store)
    {T : Root → Option Ty} (history : ∀ o t, (o, ObjKind.frozen, t) ∈ H → T (.frozen o) = some t)
    {a : CaptureState Ty} {p : RPlace Ty} {t : Ty} {z : Sel}
    (placed : RowEdit.selectionPlaced d.R.tc now (d.typesIn now a p) t z = true)
    (side : z.inFrozen = true) {i j : Nat} (later : CallReplay.Interval d i j now d.store) :
    RowEdit.selectionPlaced d.R.tc d.store T t z = true ∧
      RowEdit.selectionTyped d.R.tc d.store T t z =
        RowEdit.selectionTyped d.R.tc now (d.typesIn now a p) t z := by
  obtain ⟨o, root⟩ : ∃ o, z.storage.root = .frozen o := by
    unfold Sel.inFrozen at side
    cases hr : z.storage.root <;> simp [hr, Root.isFrozen] at side
    exact ⟨_, rfl⟩
  have declared : ∃ u, d.typesIn now a p z.storage.root = some u := by
    cases z with
    | one q => exact (RowEdit.placed_of_selection placed).rooted
    | elems base es =>
      rw [selectionPlaced_elems] at placed
      simp only [RowEdit.selectionTyped, Bool.and_eq_true] at placed
      cases stored : RowEdit.storageAt d.R.tc now (d.typesIn now a p) base.toPlace with
      | none => simp [stored] at placed
      | some u => exact RowEdit.Placed.rooted (.inl ⟨u, (RowEdit.storage_facts stored).1⟩)
  have agree : T z.storage.root = d.typesIn now a p z.storage.root := by
    rw [root] at declared ⊢
    obtain ⟨u, found⟩ := declared
    exact (history o u (argument_listed (d := d) typed facts found)).trans found.symm
  have same := later.forward (fun s => s.frozenRoots = now.frozenRoots) rfl
    fun x _ _ prev => (RowEdit.advance_frozen x.advance).trans prev
  have anchor : (RowOperands.anchor z).root = .frozen o := by cases z <;> exact root
  have atRoot : d.store.root? (RowOperands.anchor z).root = now.root? (RowOperands.anchor z).root := by
    rw [anchor]
    exact RowEdit.frozen_root same o
  rw [RowOperands.placed_congr atRoot, RowOperands.typed_congr atRoot,
    RowEdit.selectionPlaced_root agree, RowEdit.selectionTyped_root agree]
  exact ⟨placed, rfl⟩

end Ordinary

/-- What an event hands its step's control is of the list. -/
theorem carried_kept {d : RowInput C P Ty} {pre post : List (Ev Ty)} {e : Ev Ty} {s : Store} {prior : List RowEvent}
    (S : Here d pre e post s prior) (plain : literalsWithoutHandles d.R.prog = true) (typed : Typed d.R H d.m)
    (once : ∀ o t t', (o, t) ∈ H → (o, t') ∈ H → t = t') (sound : Sound d.toRowRun H s) (kept : Kept d.toRowRun)
    {u : Store} {prior' : List RowEvent} (cut' : d.boundary (pre ++ [e]) u prior') :
    ∀ p ∈ handlesCarried d.R.tc d.R.prog d.b e d.ctl, p ∈ H := by
  have here := kept_at kept S.split
  intro p mem
  cases e with
  | share x src t =>
    obtain ⟨_, founds, handed⟩ := event_quiet S typed once sound rfl here cut'
    cases hc : d.ctl with
    | create k walk v q n =>
      rw [hc] at mem
      have made := created_at S.split hc
      have st := S.typed
      simp only [evTyped] at st
      split at st
      rotate_left
      · cases st
      simp only [Bool.and_eq_true] at st
      unfold Handed at handed
      rw [hc] at handed
      have inside : evAccesses d.widths d.context (d.captures pre).input pre.length (.share x src t) =
          src.leaves.flatMap (leafAccesses d.widths d.context (d.captures pre).input) ++ [] :=
        (List.append_nil _).symm
      refine source_kept S plain (fun _ h => h) (fun _ h => h) inside S.clean founds st.2.2 made
        (fun q' ls eq => ?_) p.1 p.2 mem
      subst eq
      obtain rfl : q' = t := by simpa [srcTyped] using st.2.2
      exact fun o w h => handed (o, w) h
    | _ =>
      rw [hc] at mem
      exact (List.not_mem_nil mem).elim
  | call f args ws dest tail =>
    have handed := (event_quiet S typed once sound rfl here cut').2.2
    unfold Handed at handed
    generalize d.ctl = ctl at handed mem
    cases tail <;> cases ctl <;> first | exact (List.not_mem_nil mem).elim | exact handed p mem
  | update q f args ws =>
    have handed := (event_quiet S typed once sound rfl here cut').2.2
    unfold Handed at handed
    generalize d.ctl = ctl at handed mem
    cases ctl <;> first | exact (List.not_mem_nil mem).elim | exact handed p mem
  | start f args dest =>
    have handed := (event_quiet S typed once sound rfl here cut').2.2
    unfold Handed at handed
    generalize d.ctl = ctl at handed mem
    cases ctl <;> first | exact (List.not_mem_nil mem).elim | exact handed p mem
  | handle x h =>
    have handed := (event_quiet S typed once sound rfl here cut').2.2
    unfold Handed at handed
    generalize d.ctl = ctl at handed mem
    cases ctl <;> first | exact (List.not_mem_nil mem).elim | exact handed p mem
  | ret src r =>
    have handed := (event_quiet S typed once sound rfl here cut').2.2
    unfold Handed at handed
    generalize d.ctl = ctl at handed mem
    cases ctl with
    | ret vs => exact handed p mem
    | _ => exact (List.not_mem_nil mem).elim
  | atomicBegin x h g => exact (List.any_eq_false.mp S.before.noBegin _ S.mem rfl).elim
  | _ => exact (List.not_mem_nil mem).elim

/-! ## A begin -/

/-- The accesses of a begin before those that write its bindings. -/
abbrev beginReads (d : RowRun C P Ty) (x : String) (h : RPlace Ty) (g : AtomicHead Ty) : List (SAccess Ty) :=
  (g.named x h).flatMap fun y => resolveAccesses d.widths d.context (d.captures []).input y.2 ++
    [⟨.read, resolve (d.captures []).input y.2, false, some y.2, none⟩]

private theorem begin_inside (d : RowRun C P Ty) (x : String) (h : RPlace Ty) (g : AtomicHead Ty) :
    evAccesses d.widths d.context (d.captures []).input ([] : List (Ev Ty)).length (.atomicBegin x h g) =
      beginReads d x h g ++ (g.named x h).map fun y => bindWrite y.1 := rfl

private theorem begin_quiet (d : RowRun C P Ty) (x : String) (h : RPlace Ty) (g : AtomicHead Ty) :
    RowEditEvents.AllRead (beginReads d x h g) := by
  intro z hz
  obtain ⟨y, _, hz⟩ := List.mem_flatMap.mp hz
  rcases List.mem_append.mp hz with hz | hz
  · exact RowEditEvents.allRead_resolveAccesses _ _ y.2 z hz
  · rw [List.mem_singleton.mp hz]

/-- The reads of a begin leave a sound store and find the objects it hands its
control. Nothing here asks the running frame's agreement. -/
theorem begin_reads {d : RowRun C P Ty} {x : String} {h : RPlace Ty} {g : AtomicHead Ty}
    (only : d.node.evs = [.atomicBegin x h g]) (registry : HandleMoves.Registry d.m) (typed : Typed d.R H d.m)
    (once : ∀ o t t', (o, t) ∈ H → (o, t') ∈ H → t = t') (kept : Kept d) :
    ∃ u, d.snapshot ((d.captures []).accesses + (beginReads d x h g).length) = some u ∧ Sound d H u ∧
      ∀ p ∈ Handed d [] (.atomicBegin x h g), p ∈ H := by
  have split : d.node.evs = [] ++ .atomicBegin x h g :: [] := only
  have inside := begin_inside d x h g
  have reads := begin_quiet d x h g
  have quiet : RowOwners.NoWrites (beginReads d x h g) := by
    intro z hz
    rw [reads z hz]
    exact fun h => nomatch h
  have loud : ∀ sa ∈ (g.named x h).map (fun y => (bindWrite y.1 : SAccess Ty)), sa.kind = .write := by
    intro sa mem
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
    rfl
  have keeps : ∀ y : RowAccess d, y.access.kind = .consume →
      d.R.rootTy d.st.frames y.after = d.R.rootTy d.st.frames y.before := by
    intro y consume
    exfalso
    obtain ⟨⟨pre, e, sa, ev⟩, _⟩ := y.positions
    have kind := kind_at ev
    obtain ⟨post, left, right, events, at_, _⟩ := ev
    obtain ⟨rfl, rfl, _⟩ : pre = [] ∧ e = .atomicBegin x h g ∧ post = [] := by
      rw [only] at events
      cases pre with
      | nil =>
        obtain ⟨eq, nil⟩ := List.cons.inj events
        exact ⟨rfl, eq.symm, nil.symm⟩
      | cons _ pre =>
        have none_ := (List.cons.inj events).2
        cases pre <;> cases none_
    have mem : sa ∈ beginReads d x h g ++ (g.named x h).map fun y => bindWrite y.1 := by
      rw [← inside, at_]
      simp
    rw [kind] at consume
    rcases List.mem_append.mp mem with mem | mem
    · rw [reads sa mem] at consume
      cases consume
    · rw [loud sa mem] at consume
      cases consume
  obtain ⟨s, prior, cut⟩ := d.boundary_exists [] ⟨_, rfl⟩
  have at0 := (d.position_of_boundary _ _ _ cut).2.2.2.1
  obtain rfl : s = d.m.store := by
    obtain ⟨_, count, row, path, _⟩ := cut
    exact (path.same_cut d.f.point (RowPrefix.entry (r := d.st.reach) (start := d.start) (initial := d.m.store))
      (by rw [count]; rfl)).1
  obtain ⟨u, at1, sound, founds⟩ := reads_sound typed once keeps split (beginReads d x h g) []
    ((g.named x h).map fun y : String × RPlace Ty => bindWrite y.1) quiet inside (by simpa using at0) (sound_start registry typed) rfl
  exact ⟨u, at1, sound, fun p hp =>
    founds_all inside loud founds p (List.contains_iff_mem.mp (List.all_eq_true.mp (kept_at kept split) p hp))⟩

/-- The objects a begin names are of the list, each at the kind and the content type
its handle's type names. -/
theorem begin_held {d : RowRun C P Ty} {x : String} {h : RPlace Ty} {g : AtomicHead Ty}
    (only : d.node.evs = [.atomicBegin x h g]) (registry : HandleMoves.Registry d.m) (typed : Typed d.R H d.m)
    (once : ∀ o t t', (o, t) ∈ H → (o, t') ∈ H → t = t') (kept : Kept d) {o : ObjId} {hd : Atomic} {n : P}
    (is : d.ctl = .atomicBegin o hd n) : ∀ p ∈ handlesBegun d.R.tc d.b h g o hd, p ∈ H := by
  obtain ⟨_, _, _, handed⟩ := begin_reads only registry typed once kept
  intro p mem
  refine handed p ?_
  unfold Handed
  rw [is]
  exact mem

/-- The writes of a begin's bindings leave a sound store. -/
private theorem begin_writes {d : RowDone C P Ty} {x : String} {h : RPlace Ty} {g : AtomicHead Ty}
    (only : d.node.evs = [.atomicBegin x h g]) (typed : Typed d.R H d.m)
    (once : ∀ o t t', (o, t) ∈ H → (o, t') ∈ H → t = t') :
    ∀ (ys : List (String × RPlace Ty)) (left : List (SAccess Ty)) {u : Store}, (∀ y ∈ ys, y ∈ g.named x h) →
      evAccesses d.widths d.context (d.captures []).input ([] : List (Ev Ty)).length (.atomicBegin x h g) =
        left ++ ys.map (fun y : String × RPlace Ty => bindWrite y.1) →
      d.snapshot ((d.captures []).accesses + left.length) = some u → Sound d.toRowRun H u →
      ∃ u', d.snapshot ((d.captures []).accesses + (left ++ ys.map fun y : String × RPlace Ty => bindWrite y.1).length) = some u' ∧
        Sound d.toRowRun H u'
  | [], left, u, _, _, at_, sound => ⟨u, by simpa using at_, sound⟩
  | y :: ys, left, u, sub, inside, at_, sound => by
    have split : d.node.evs = [] ++ .atomicBegin x h g :: [] := only
    obtain ⟨z, count, ev⟩ := event_access split (left := left) (right := ys.map fun y : String × RPlace Ty => bindWrite y.1)
      (sa := bindWrite y.1) inside
    have bef := before_at count at_
    have kind : z.access.kind = .write := kind_at ev
    obtain ⟨v, there⟩ := advance_leaves z.advance kind
    obtain ⟨t, hd⟩ := (RowEditEvents.ev_facts d.toRowContext.toInput split).begin y.1
      (List.mem_map.mpr ⟨y, sub y List.mem_cons_self, rfl⟩)
    have after : Sound d.toRowRun H z.after :=
      write_sound typed once z (by rw [bef]; exact sound) kind there
        (.inr (.inl ⟨y.1, bind_place (d := d.toRowContext.toInput) ev rfl, fun T named => by
          cases (named.decl d.body hd).2⟩))
    have next := z.snapshot_after
    rw [count] at next
    obtain ⟨u', at', sound'⟩ := begin_writes only typed once ys (left ++ [bindWrite y.1])
      (fun w hw => sub w (List.mem_cons_of_mem _ hw)) (by rw [inside]; simp)
      (by rw [List.length_append, List.length_singleton, ← Nat.add_assoc]; exact next) after
    exact ⟨u', by simpa using at', sound'⟩

/-- The node of a begin reads the handles and binds references: its store stays
sound, and it hands its control the objects of the handles it read. -/
theorem begin_kept {d : RowDone C P Ty} {x : String} {h : RPlace Ty} {g : AtomicHead Ty}
    (only : d.node.evs = [.atomicBegin x h g]) (registry : HandleMoves.Registry d.m) (typed : Typed d.R H d.m)
    (once : ∀ o t t', (o, t) ∈ H → (o, t') ∈ H → t = t') (kept : Kept d.toRowRun) :
    Sound d.toRowRun H d.store ∧ ∀ p ∈ handlesCarried d.R.tc d.R.prog d.b (.atomicBegin x h g) d.ctl, p ∈ H := by
  have inside := begin_inside d.toRowRun x h g
  obtain ⟨u1, at1, sound1, handed⟩ := begin_reads only registry typed once kept
  obtain ⟨u2, at2, sound2⟩ := begin_writes only typed once (g.named x h) _ (fun _ h => h) inside at1 sound1
  have final : d.toRowRun.boundary ([] ++ [.atomicBegin x h g]) d.store d.events := by
    have last := d.toRowRun.finalBoundary
    rw [only] at last
    exact last
  have same := finish (d := d.toRowContext.toInput) final inside at2
  refine ⟨by rw [← same]; exact sound2, fun p mem => ?_⟩
  unfold Handed at handed
  generalize d.ctl = ctl at handed mem
  cases ctl <;> first | exact (List.not_mem_nil mem).elim | exact handed p mem

/-- Each binding of a begun statement references the state of an object its
control names, which the statement was handed at the state type of the handle
the binding was read from. -/
theorem begin_pairs {c : Ctx Ty} {fn : Nat} {prog : OwnProgram Ty} {nodeOf : NodeMap P Ty}
    {val : Valuation} {st0 : AState Ty} {evs : List (Ev Ty)} {store : Store} {act : ActId} {o : ObjId} {hd : Atomic}
    {n : P} (hc : controlMatches c fn prog nodeOf val st0 evs store act (.atomicBegin o hd n) = true) {x : String}
    {h : RPlace Ty} {g : AtomicHead Ty} (last : evs.getLast? = some (.atomicBegin x h g)) {y : String}
    {p : RPlace Ty} (named : (y, p) ∈ g.named x h) :
    ∃ i, store.root? (.binding act y) = some (.ref ⟨.state i, []⟩) ∧
      ∀ (tc : TypeCells Ty) (b : Body Ty) (t : Ty), (b.placeTy tc p).bind tc.state = some t →
        (i, .shared, t) ∈ handlesBegun tc b h g o hd := by
  have found : ∀ (tc : TypeCells Ty) (b : Body Ty) (t : Ty) (i : ObjId), (b.placeTy tc p).bind tc.state = some t →
      ((b.placeTy tc p).bind tc.object).map (i, ·) = some (i, .shared, t) := fun _ _ _ _ ty => by
    obtain ⟨th, at_, state⟩ := Option.bind_eq_some_iff.mp ty
    rw [at_, Option.bind_some, TypeCells.object_of_state state]
    rfl
  unfold controlMatches at hc
  generalize nodeReleases c st0 evs = pair at hc
  obtain ⟨rels, ends⟩ := pair
  simp only [last, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨_, ⟨⟨root, _⟩, len, zips⟩, _⟩ := hc
  rcases AtomicHead.mem_named.mp named with same | beside
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact ⟨o, root, fun tc b t ty => List.mem_filterMap.mpr ⟨(p, o), List.mem_cons_self, found tc b t o ty⟩⟩
  · obtain ⟨i, _, both⟩ := zip_of_left len beside
    have here := List.all_eq_true.mp zips _ both
    simp only [Bool.and_eq_true, beq_iff_eq] at here
    refine ⟨i, here.1, fun tc b t ty => List.mem_filterMap.mpr ⟨(p, i), List.mem_cons_of_mem _ ?_, found tc b t i ty⟩⟩
    rw [List.zip_map_left]
    exact List.mem_map.mpr ⟨((y, p), i), both, rfl⟩

/-! ## Every row -/

/-- `row_typed` of a completed row. -/
theorem done_typed (d : RowDone C P Ty) (plain : literalsWithoutHandles d.R.prog = true)
    (registry : HandleMoves.Registry d.m) (typed : Typed d.R H d.m)
    (once : ∀ o t t', (o, t) ∈ H → (o, t') ∈ H → t = t') (kept : Kept d.toRowRun) :
    (∀ r t, TypedRoot d.R H d.m.strands r t → Good d.R.tc H d.store r t) ∧
      ∀ e ∈ d.node.evs, ∀ p ∈ handlesCarried d.R.tc d.R.prog d.b e d.ctl, p ∈ H := by
  cases begins : d.node.beginsAtomic with
  | true =>
    obtain ⟨e, he, isBegin⟩ := List.any_eq_true.mp begins
    obtain ⟨x, h, g, rfl⟩ : ∃ x h g, e = .atomicBegin x h g := by
      cases e with
      | atomicBegin x h g => exact ⟨x, h, g, rfl⟩
      | _ => simp at isBegin
    have only := d.toRowRun.atomic_only he
    obtain ⟨sound, handed⟩ := begin_kept only registry typed once kept
    refine ⟨fun r t root => sound r t (.inl root), fun e there => ?_⟩
    rw [only] at there
    obtain rfl := List.mem_singleton.mp there
    exact handed
  | false =>
    have sounds := boundaries_sound begins plain registry typed once kept
    refine ⟨fun r t root => sounds _ _ _ _ rfl d.toRowRun.finalBoundary r t (.inl root), fun e there => ?_⟩
    obtain ⟨pre, post, split⟩ := List.append_of_mem there
    obtain ⟨s, prior, cut⟩ := d.toRowRun.boundary_exists pre ⟨e :: post, split.symm⟩
    obtain ⟨u, prior', cut'⟩ := d.toRowRun.boundary_exists (pre ++ [e]) ⟨post, by rw [split]; simp⟩
    exact carried_kept (here_at begins split cut) plain typed once (sounds _ _ _ _ rfl cut) kept cut'

variable {R : SeqRun C P Ty} {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P} {store : Store}
  {evs : List RowEvent} {ctl : Control P}

/-- The store a source row leaves and the values its control carries hold only
handles of the list, at their types. -/
theorem row_typed (rows : R.RowsKeepHandleTypesAt m) (plain : literalsWithoutHandles R.prog = true) (reach : R.Reached m)
    (run : R.AgreedRun m) (registry : HandleMoves.Registry m)
    (once : ∀ o t t', (o, t) ∈ H → (o, t') ∈ H → t = t') (typed : Typed R H m)
    (running : R.Running m s st f) (res : R.result m st f = .ok store evs ctl)
    {fn j : Nat} {b : Body Ty} {node : Node Ty} (point : R.nodeOf f.point = some (fn, j))
    (body : R.prog[fn]? = some b) (atNode : b.nodes[j]? = some node) :
    (∀ r t, TypedRoot R H m.strands r t → Good R.tc H store r t) ∧
      ∀ e ∈ node.evs, ∀ p ∈ handlesCarried R.tc R.prog b e ctl, p ∈ H := by
  have real := reach.1
  have hz := realizes_at_node real running point
  have exec := res
  unfold Realized.result at exec
  rw [exec] at hz
  obtain ⟨c, a, foundNode, at_, _, _⟩ := stepRealizes_ok hz
  obtain ⟨foundBody, lookup, input, index, context⟩ := nodeAt?_some at_
  have sameBody := Option.some.inj (lookup.symm.trans body)
  subst foundBody
  have sameNode := Option.some.inj (index.symm.trans atNode)
  subst foundNode
  have kept := rows s st f fn j c a node store evs ctl running point at_ res
  have state := Realized.stateAt_of (R := R) body input
  obtain ⟨callers, stack⟩ := running.2.2.2.2.2
  obtain ⟨⟨fn', j', b', a', point', body', state', agree⟩, _⟩ := OpenStates.running_agrees run running stack
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (point.symm.trans point'))
  obtain rfl := Option.some.inj (body.symm.trans body')
  obtain rfl := Option.some.inj (state.symm.trans state')
  have pass := (Joins.final_pass real.1 real.2.1 body).choose_spec
  let d : RowDone C P Ty := StepRowContext.done
    { R, m, strand := s, st, f, fn, j, b, node, input := a, output := _
      store, events := evs, ctl, reached := reach, running, point, body, atNode, state
      out := SeqRun.outAt_of (R := R) body (pass.atNode (List.getElem?_eq_some_iff.mp atNode).1).after
      result := res, agrees := agree, shared := SeqRun.shares_of_running run.share running point body state
      history := run }
  subst context
  exact done_typed d plain registry typed once kept

/-! ## The statement a begin opens -/

/-- A strand that begins a statement at a machine whose handles name objects of
the list at their types begins it on objects of the list, each of the type of
the handle and of the declaration of each of the statement's bindings that
names it. Of the machine this asks no frame's agreement and no fact but that
the run reaches it. -/
theorem begin_names (rows : R.RowsKeepHandleTypesAt m) (reach : R.ReachedWith (fun _ => True) m)
    (registry : HandleMoves.Registry m) (once : ∀ o t t', (o, t) ∈ H → (o, t') ∈ H → t = t') (typed : Typed R H m)
    (running : R.Running m s st f) {after : Store} {o : ObjId} {hd : Atomic} {n : P}
    (ran : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] = .ok after evs (.atomicBegin o hd n))
    {fn j : Nat} {b : Body Ty} {node : Node Ty} (point : R.nodeOf f.point = some (fn, j))
    (body : R.prog[fn]? = some b) (atNode : b.nodes[j]? = some node) :
    ∃ x h g, node.evs = [.atomicBegin x h g] ∧
      (∀ i ∈ hd.held o, ∃ y ∈ (Ev.atomicBegin x h g).begun,
        after.root? (.binding f.act y) = some (.ref ⟨.state i, []⟩)) ∧
      ∀ y p, (y, p) ∈ g.named x h → ∃ i t, after.root? (.binding f.act y) = some (.ref ⟨.state i, []⟩) ∧
        b.decl? y = some (t, .ref) ∧ (b.placeTy R.tc p).bind R.tc.state = some t ∧ (i, .shared, t) ∈ H := by
  have res : R.result m st f = .ok after evs (.atomicBegin o hd n) := ran
  have hz := realizes_at_node reach.1 running point
  rw [ran] at hz
  obtain ⟨c, a, node', at_, acts, _⟩ := stepRealizes_ok hz
  have kept := rows s st f fn j c a node' after evs _ running point at_ res
  obtain ⟨b', body', input, atNode', context⟩ := nodeAt?_some at_
  obtain rfl := Option.some.inj (body.symm.trans body')
  obtain rfl := Option.some.inj (atNode.symm.trans atNode')
  obtain ⟨fn', j', b', node', rf⟩ := Hold.row_facts_outside reach running res
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (point.symm.trans rf.point))
  obtain rfl := Option.some.inj (body.symm.trans rf.body)
  obtain rfl := Option.some.inj (atNode.symm.trans rf.hn)
  obtain ⟨x, h, g, last, names⟩ := rf.opens o hd n rfl
  have state := Realized.stateAt_of (R := R) body input
  have pass := (Joins.final_pass reach.1.1 reach.1.2.1 body).choose_spec
  let d : RowWhole C P Ty := StepRow.whole
    { R, m, strand := s, st, f, fn, j, b, node, input := a, output := _
      store := after, events := evs, ctl := .atomicBegin o hd n, runs := reach, running, point, body, atNode
      state
      out := SeqRun.outAt_of (R := R) body (pass.atNode (List.getElem?_eq_some_iff.mp atNode).1).after
      result := res }
  have there : Ev.atomicBegin x h g ∈ node.evs := Ev.mem_of_getLast? last
  have only : node.evs = [.atomicBegin x h g] := d.toRowRun.atomic_only there
  have typing := (callsTyped_at reach.1.2.2.2.1 body (List.mem_of_getElem? atNode) there).1
  simp only [stepActs, Bool.and_eq_true] at acts
  subst context
  refine ⟨x, h, g, only, names.all, fun y p named => ?_⟩
  obtain ⟨i, root, listed⟩ := begin_pairs acts.2 last named
  obtain ⟨t, th, decl, place, _, names⟩ := Ev.begun_typed typing named
  have ty : (b.placeTy R.tc p).bind R.tc.state = some t := by
    rw [place]
    exact names
  exact ⟨i, t, root, decl, ty, begin_held (d := d.toRowRun) only registry typed once kept rfl _ (listed _ _ _ ty)⟩

/-- Each object a strand begins a statement on is of the list, at the type
`beginAtType` asks of the statement's bindings and handles and of each binding
of the strand that names the object. -/
theorem begin_typed (rows : R.RowsKeepHandleTypesAt m) (reach : R.ReachedWith (fun _ => True) m)
    (registry : HandleMoves.Registry m) (once : ∀ o t t', (o, t) ∈ H → (o, t') ∈ H → t = t') (typed : Typed R H m)
    (mem : st ∈ m.strands) (live : m.ended = none) (calm : R.Calm m) {after : Store} {os : List ObjId}
    (cap : beginCapture R.code m st = some (f, after, os)) {o : ObjId} (ho : o ∈ os) :
    ∃ u, (o, .shared, u) ∈ H ∧ beginAtType R.tc R.prog R.nodeOf st.frames f after o u = true := by
  have found := strand?_of_nodup (reached_inv1 reach.1 reach.2.2.1).1.1 mem
  obtain ⟨callers, evs, target, hd, n, owed, mode, frames, rfl, ran⟩ : ∃ callers evs target hd n, st.pending = [] ∧
      st.mode = .run ∧ st.frames = f :: callers ∧ os = hd.held target ∧
      execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] = .ok after evs (.atomicBegin target hd n) := by
    unfold beginCapture at cap
    split at cap
    · rename_i owed mode frames
      split at cap
      · rename_i ran
        cases cap
        exact ⟨_, _, _, _, _, owed, mode, frames, rfl, ran⟩
      · cases cap
    · cases cap
  have running : R.Running m st.id st f := ⟨⟨reach.2.2.1, reach.2.2.1.busy_row ran, calm⟩, live, found, owed, mode, callers, frames⟩
  have res : R.result m st f = .ok after evs (.atomicBegin target hd n) := ran
  obtain ⟨fn, j, b, node, rf⟩ := Hold.row_facts_outside reach running res
  have point := rf.point
  have body := rf.body
  obtain ⟨x, h, g, only, names, each⟩ := begin_names rows reach registry once typed running ran point body rf.hn
  have last : node.evs.getLast? = some (.atomicBegin x h g) := by rw [only]; rfl
  obtain ⟨y, hy, root⟩ := names o ho
  obtain ⟨⟨y, p⟩, named, rfl⟩ := List.mem_map.mp hy
  obtain ⟨i, u, root', _, _, held⟩ := each y p named
  obtain rfl : i = o := by
    have eq := root'.symm.trans root
    cases eq
    rfl
  have opens : statementAt R.prog R.nodeOf f = some (b, g.named x h) := by
    simp [statementAt, point, body, rf.hn, last]
  -- each binding of the statement that names the object is of the handle's type
  have mine : ∀ y p, (y, p) ∈ g.named x h → after.root? (.binding f.act y) = some (.ref ⟨.state i, []⟩) →
      b.decl? y = some (u, .ref) ∧ (b.placeTy R.tc p).bind R.tc.state = some u := by
    intro y p named root
    obtain ⟨k, t, root', decl, ty, held'⟩ := each y p named
    obtain rfl : k = i := by
      have eq := root'.symm.trans root
      cases eq
      rfl
    rw [(Prod.mk.inj (once _ _ _ held held')).2]
    exact ⟨decl, ty⟩
  have state_of : ∀ {a : ActId} {y : String}, boundState after a y = some ⟨.state i, []⟩ →
      after.root? (.binding a y) = some (.ref ⟨.state i, []⟩) := by
    intro a y bound
    unfold boundState at bound
    split at bound
    · rename_i eq
      cases bound
      exact eq
    · cases bound
  refine ⟨u, held, ?_⟩
  unfold beginAtType
  rw [opens]
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨List.any_eq_true.mpr ⟨(y, p), named, by
    simp [boundState, root]⟩, List.all_eq_true.mpr ?_⟩, List.all_eq_true.mpr fun g' hg' => ?_⟩
  · rintro ⟨y, p⟩ named
    by_cases bound : boundState after f.act y = some ⟨.state i, []⟩
    · obtain ⟨decl, ty⟩ := mine y p named (state_of bound)
      simp [decl, ty]
    · simp [bound]
  cases point' : R.nodeOf g'.point with
  | none => rfl
  | some at' =>
    obtain ⟨fn', j'⟩ := at'
    cases body' : R.prog[fn']? with
    | none => simp [body']
    | some b' =>
      suffices all : b'.atomicBinders.all (fun y =>
          boundState after g'.act y != some ⟨.state i, []⟩ || b'.decl? y == some (u, .ref)) = true by
        simpa [body'] using all
      refine List.all_eq_true.mpr fun y hy => ?_
      by_cases bound : boundState after g'.act y = some ⟨.state i, []⟩
      rotate_left
      · simp [bound]
      have got := state_of bound
      suffices declared : b'.decl? y = some (u, .ref) by simp [declared]
      by_cases here : g'.act = f.act ∧ y ∈ (Ev.atomicBegin x h g).begun
      · obtain ⟨act, begun⟩ := here
        obtain ⟨_, same⟩ := ExitActs.frames_unique reach mem mem hg' (by rw [frames]; exact List.mem_cons_self) act
        rw [same, point] at point'
        obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj point')
        obtain rfl := Option.some.inj (body.symm.trans body')
        obtain ⟨⟨y, p⟩, named, rfl⟩ := List.mem_map.mp begun
        rw [act] at got
        exact (mine y p named got).1
      · have binder : BinderSet.Binder R m g' b' y := ⟨st, mem, hg', fn', j', point', body', hy⟩
        rw [StatementBindings.row_root reach running res rf binder fun act e last' begun => here ⟨act, by
          obtain rfl := Option.some.inj (last'.symm.trans last)
          exact begun⟩] at got
        obtain ⟨t', decl', mem'⟩ := typed.binders i _ ⟨g', b', y, binder, ⟨[], got⟩, rfl⟩
        rw [decl', (Prod.mk.inj (once i _ _ mem' held)).2]

omit [DecidableEq Ty] in
private theorem states_named {b : Body Ty} {t : Store} {act : ActId} {ys : List String}
    {p : ObjId × Option (Ty × BindMode)} (hp : p ∈ b.statesNamed t act ys) :
    ∃ y ∈ ys, ∃ ks, t.root? (.binding act y) = some (.ref ⟨.state p.1, []⟩ ks) ∧ p.2 = b.decl? y := by
  obtain ⟨y, hy, eq⟩ := List.mem_filterMap.mp hp
  split at eq
  · rename_i root
    cases eq
    exact ⟨y, hy, _, root, rfl⟩
  · cases eq

private theorem alike_of_typed (once : ∀ o t t', (o, t) ∈ H → (o, t') ∈ H → t = t')
    {xs : List (ObjId × Option (Ty × BindMode))} (each : ∀ p ∈ xs, ∃ t, p.2 = some (t, .ref) ∧ (p.1, .shared, t) ∈ H) :
    (xs.all fun p => xs.all fun q => p.1 != q.1 || p.2 == q.2) = true := by
  refine List.all_eq_true.mpr fun p hp => List.all_eq_true.mpr fun q hq => ?_
  obtain ⟨t, dp, hp⟩ := each p hp
  obtain ⟨u, dq, hq⟩ := each q hq
  by_cases same : p.1 = q.1
  · rw [same] at hp
    rw [dp, dq, (Prod.mk.inj (once _ _ _ hp hq)).2]
    simp
  · simp [same]

/-- The statement bindings of a running frame that name one object of the list
are declared alike, those its row begins a statement with among them. -/
theorem names_alike (rows : R.RowsKeepHandleTypesAt m) (reach : R.ReachedWith (fun _ => True) m)
    (registry : HandleMoves.Registry m) (once : ∀ o t t', (o, t) ∈ H → (o, t') ∈ H → t = t') (typed : Typed R H m)
    (running : R.Running m s st f) {fn j : Nat} (point : R.nodeOf f.point = some (fn, j)) :
    rowNamesAlike (nodeAt? R.tc R.prog R.pr fn j) m.store f.act
      (execRow st.reach (Code.rowAt R.code f.point f.act) m.store []) = true := by
  unfold rowNamesAlike
  cases at_ : nodeAt? R.tc R.prog R.pr fn j with
  | none => rfl
  | some got =>
    obtain ⟨c, a, node⟩ := got
    obtain ⟨b, body, input, atNode, rfl⟩ := nodeAt?_some at_
    obtain ⟨callers, frames⟩ := running.2.2.2.2.2
    refine alike_of_typed once fun p hp => ?_
    rcases List.mem_append.mp hp with old | new
    · obtain ⟨y, hy, ks, root, decl⟩ := states_named old
      obtain ⟨t, eq, listed⟩ := typed.binders p.1 _
        ⟨f, b, y, ⟨st, List.mem_of_find?_eq_some running.2.2.1, by rw [frames]; exact List.mem_cons_self, fn, j, point,
          body, hy⟩, ⟨ks, root⟩, rfl⟩
      exact ⟨t, decl.trans eq, listed⟩
    · split at new
      · rename_i ran
        obtain ⟨x, h, g, only, _, each⟩ := begin_names rows reach registry once typed running ran point body atNode
        obtain ⟨y, hy, ks, root, decl⟩ := states_named new
        rw [only] at hy
        obtain ⟨e, he, begun⟩ := List.mem_flatMap.mp hy
        rw [List.mem_singleton.mp he] at begun
        obtain ⟨⟨y, q⟩, named, rfl⟩ := List.mem_map.mp begun
        obtain ⟨i, t, root', declared, _, held⟩ := each y q named
        have eq := root'.symm.trans root
        obtain rfl : i = p.1 := by
          cases eq
          rfl
        exact ⟨t, decl.trans declared, held⟩
      · cases new

end HandleTypes
end Kernel
