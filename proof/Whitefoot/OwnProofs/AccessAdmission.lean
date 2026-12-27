import Whitefoot.OwnProofs.CallHistory
import Whitefoot.OwnProofs.EventCut
import Whitefoot.OwnProofs.WritableStates
import Whitefoot.OwnProofs.WrittenUnfrozen

/-!
# The strand may make the accesses of an event (part L4)

An access of a binding is always admitted, and one of a constant where it
reads (`Access.admitted`). A place in an object's state is reached through a
reference variable, and a valid one selects a state only where an entry
binding of the activation names it, or the statement open at the node holds
its object (`state_src`). A frozen value is read under no guard. The strand holds the object either way
(`read_admitted`).

A write or a consumption also needs the strand not to be read-only. The row
check covers its location for a write. Where a `writes` entry covers it, the
state is one a caller's open statement lets it write
(`WritableStates.writableTracking`). Otherwise the statement open at the node
does, since `readOnlyStatesKept` refuses the location where its handle is
read-only. A strand is read-only only inside statements on read-only handles
(`OpenStates.openReadOnly`), so this one is not (`write_admitted`).
-/

namespace Kernel
namespace EventCut

open PlaceReads FirstAccess

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {d : RowPart C P Ty}
variable {row₁ : Row P} {s₁ : Store} {acc₁ : List RowEvent} {pre : List (Ev Ty)}

/-- What a selection reaches is one of its places, or lies at the root of its
range's base. -/
theorem reach_root {z : Sel} {q : Place} (h : q ∈ z.reach) :
    q ∈ z.places ∨ ∃ b, z.base? = some b ∧ q.root = b.root := by
  cases z with
  | one p => exact .inl h
  | elems b es =>
    rcases ov_reach_elems.mp h with inside | ⟨_, rfl⟩
    · exact .inl inside
    · exact .inr ⟨b, rfl, rfl⟩

/-- A state one of a valid holder's targets lies in at a boundary has an
origin: an entry binding names it, or it is the open statement's, reached
through a target of the holder. -/
theorem holder_src (S : CutRow.Standing d pre) (ordinary : d.node.transfers = false) {g : Holder Ty}
    (mem : g ∈ (d.after pre).holders) (valid : g.invalid = none) {o : ObjId}
    (here : ExitFacts.holdsState d.store d.f.act g.name o) : StateLanding.Src S.row.toRowRun g.targets [] o := by
  have ref : d.b.isRef g.name = true := (d.inv ordinary ⟨S.e :: S.post, S.split.symm⟩).declared g mem
  have user : machineName g.name = false := by
    unfold Body.isRef at ref
    cases found : d.b.decl? g.name with
    | none => simp [found] at ref
    | some m => exact RowTail.decl_not_machine S.row.toRowRun found
  obtain ⟨callers, stack⟩ := d.running.2.2.2.2.2
  have tin : StateLanding.TrackedIn S.row.toRowRun :=
    StateHeld.tracked_in atomicStackHolds d.reached d.running stack d.fn d.j d.b d.input d.point d.body d.state
  refine StateLanding.boundary_src S.row.toRowRun tin (g := g) ?_ valid user ?_ ?_
  · show g ∈ (S.row.captures pre).input.holders
    rw [S.state]
    exact mem
  · intro p gs at_
    have goes := S.goes (x := .atomicBegin g.name p gs) at_
    simp [Ev.endsStep] at goes
  · obtain ⟨held, ts, root, rest⟩ := here
    exact ⟨held, ts, (S.kept.stores.root _ (CutRow.Standing.named_lasting d user)).trans root, rest⟩

/-- The strand holds the object of a state with an origin. -/
theorem src_holding (S : CutRow.Standing d pre) {ts : List (Loc Ty)} {ds : List (SelectionDep Ty)} {o : ObjId}
    (src : StateLanding.Src S.row.toRowRun ts ds o) : o ∈ d.st.holding := by
  rcases src with named | ⟨_, _, held, _⟩
  · obtain ⟨callers, stack⟩ := d.running.2.2.2.2.2
    exact StateHeld.named_held atomicStackHolds d.reached d.running.2.1 d.running.2.2.1 d.f
      (by rw [stack]; exact List.mem_cons_self) o (.inl named)
  · exact held

/-- No `writes` entry of the row selects a place of a constant. -/
theorem not_constant (d : RowPart C P Ty) {z : Place} (write : z ∈ writeEntryPlaces d.m.store d.b d.f.act) (c : String) :
    z.root ≠ .constant c := by
  obtain ⟨callers, stack⟩ := d.running.2.2.2.2.2
  have below := d.reached.stack d.running.2.1 d.running.2.2.1
  rw [stack] at below
  exact writesNotConstant callers [] d.f _ (OpenStates.running_agrees d.history d.running stack).2 below
    d.fn d.j d.b d.point d.body z write c

/-- A place the row could write is in no frozen value [SHARE-1]. -/
theorem stores_unfrozen {path₁ : RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row₁ s₁ acc₁}
    (S : CutRow.Standing (d.cut path₁) pre) {l : Loc Ty} (under : underRow d.R.tc (d.R.pr d.fn d.j) d.b.row true l = true) {W : Place}
    (stored : l.stored d.R.tc (d.R.val d.m d.f) (formationStore d.m.store d.store d.f.act l.known.root) d.f.act W =
      true) : W.root.isFrozen = false := by
  rcases WriteSource.location_source S.row.toRowRun (st := formationStore d.m.store d.store d.f.act l.known.root)
    under stored (fun name eq => by rw [eq]; exact RowTail.rootSel_formationStore _ _ _ _) with
    ⟨e, mem, writes, z, hz, cover⟩ | ⟨y, _, root⟩ | ⟨y, o, _, root, _⟩
  · rw [ov_frozen_covers cover]
    exact S.row.entry_unfrozen mem writes hz
  · rw [root]
    rfl
  · rw [root]
    rfl

section Cut
variable (ordinary : d.node.transfers = false)
  (path₁ : RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row₁ s₁ acc₁)
  (S : CutRow.Standing (d.cut path₁) pre) (B : (d.cut path₁).Boundary pre)
  (refs : ∀ x, d.b.isRef x = true → d.store.root? (.binding d.f.act x) = s₁.root? (.binding d.f.act x))
include ordinary S B refs

/-- A state a resolution inside an event finds a valid reference variable
selecting has an origin, and the root of what it reaches has a type but in a
frozen value. -/
theorem state_src {x : String} (valid : FirstEvent.Valid (d.after pre).holders x) {z : Sel}
    (hz : heldSel d.store d.f.act (boundSoFar d.f.act d.events) x = some z) {q : Place} (hq : q ∈ z.reach) :
    (q.root.isFrozen = true ∨ ∃ T, d.R.rootTy d.st.frames s₁ q.root = some T) ∧ ∀ o, q.root = .state o →
      ∃ g, (d.after pre).holders.find? (·.name == x) = some g ∧
        StateLanding.Src S.row.toRowRun g.targets [] o := by
  have inside : pre <+: d.node.evs := ⟨S.e :: S.post, S.split.symm⟩
  obtain ⟨g, found, ok⟩ := valid
  have name : g.name = x := by simpa using List.find?_some found
  subst name
  have mem := List.mem_of_find?_eq_some found
  rcases B.held g mem ok with ⟨w, selected, qualified, _⟩ | ⟨held, root, into, _, present, _⟩
  rotate_left
  · have now : d.store.root? (.binding d.f.act g.name) = some held :=
      (refs _ ((d.inv ordinary inside).declared g mem)).trans root
    obtain ⟨z0, eq, frozen⟩ := RowBinding.frozen_start into
    have sel : held.sel? = some z0 := by rw [eq]; cases z0 <;> rfl
    obtain rfl : z = z0 := held_chosen d now sel hz
    have at_ : q.root.isFrozen = true := by
      rcases reach_root hq with hq | ⟨b, hb, same⟩
      · refine (present q ?_).1
        rw [(RowFormedStep.held_parts sel).1]
        exact hq
      · cases z with
        | one => cases hb
        | elems c es =>
          obtain rfl := Option.some.inj hb
          rw [same]
          exact frozen
    exact ⟨.inl at_, fun o root => by rw [root] at at_; cases at_⟩
  obtain ⟨root, places, _⟩ := selectedIn_iff.mp selected
  have root : s₁.root? (.binding d.f.act g.name) = some w.held := root
  have now : d.store.root? (.binding d.f.act g.name) = some w.held :=
    (refs _ ((d.inv ordinary inside).declared g mem)).trans root
  obtain ⟨z0, sel⟩ : ∃ z0, w.held.sel? = some z0 := by
    cases h : w.held with
    | owned v => rw [h] at places; cases places
    | ref q ks => exact ⟨_, rfl⟩
    | range c es ks => exact ⟨_, rfl⟩
  obtain rfl : z = z0 := held_chosen d now sel hz
  obtain ⟨targets, based⟩ := RowFormedStep.held_parts sel
  rcases reach_root hq with hq | ⟨b, hb, same⟩
  · refine ⟨?_, fun o at_ => ⟨g, found, ?_⟩⟩
    · obtain ⟨_, ⟨frozen, _⟩ | ⟨v, placed, _⟩⟩ := S.holder_fit B mem ok root targets hq
      · exact .inl frozen
      · exact .inr placed.rooted
    · exact holder_src S ordinary mem ok ⟨w.held, _, root, targets, .inl ⟨q, hq, at_⟩⟩
  · have base : w.held.base = some b := based.trans hb
    refine ⟨?_, fun o at_ => ⟨g, found, ?_⟩⟩
    · obtain ⟨t, storage⟩ := (RowEditAccess.targets_typed (h := g) places qualified).2 b base
      rw [same]
      refine .inr ?_
      exact RowFormedStep.PlaceAt.rooted (.inl (RowEdit.storage_facts storage).1)
    · exact holder_src S ordinary mem ok ⟨w.held, _, root, targets, .inr ⟨b, base, same.symm.trans at_⟩⟩

/-- The strand may read a place the reads of `p` reach, where the reference
variables they go through are valid. -/
theorem read_admitted {p : RPlace Ty} (valid : ∀ x, Through d.context p x → FirstEvent.Valid (d.after pre).holders x)
    {a : Access} (origin : Origin d.context d.store d.f.act (boundSoFar d.f.act d.events) p a.place.root)
    (kind : a.kind = .read) : a.admitted d.st.reach.holding = true := by
  unfold Access.admitted
  have readable : a.place.root.isFrozen = true → a.admitted d.st.reach.holding = true := by
    intro inside
    unfold Access.admitted
    cases hr : a.place.root <;> simp [hr, Root.isFrozen] at inside
    simp [kind]
  unfold Access.admitted at readable
  rcases origin with ⟨x, root⟩ | ⟨x, _, root⟩ | ⟨x, z, through, hz, q, hq, root⟩ | inside
  · simp [root]
  · simp [root, kind]
  rotate_left
  · exact readable inside
  · obtain ⟨inside | ⟨T, ty⟩, src⟩ := state_src ordinary path₁ S B refs (valid x through) hz hq
    · exact readable (by rw [root]; exact inside)
    cases at_ : a.place.root with
    | binding => rfl
    | constant => simp [kind]
    | state o =>
      obtain ⟨g, _, src⟩ := src o (root.symm.trans at_)
      have held : o ∈ d.st.holding := src_holding S src
      have some_ : d.st.holding.isEmpty = false := by
        cases h : d.st.holding with
        | nil => rw [h] at held; cases held
        | cons => rfl
      simp only [Strand.reach, some_, Bool.false_eq_true, ↓reduceIte]
      exact List.contains_iff_mem.mpr held
    | word => rw [← root, at_] at ty; simp [Realized.rootTy, stackRootTy] at ty
    | frozen => rw [← root, at_] at ty; simp [Realized.rootTy, stackRootTy] at ty

/-- The strand may write or consume a place `p` reaches, where the row covers
the location matched for a write and `readOnlyStatesKept` accepts the
locations of `p`. -/
theorem write_admitted (readOnly : readOnlyStatesKept d.R.tc d.R.pr d.R.prog = true)
    (headers : HeadersMatchTheirStatements d.R) {p : RPlace Ty}
    (valid : ∀ x, holderOf d.context p = some x → FirstEvent.Valid (d.after pre).holders x) {a : Access}
    (origin : OwnOrigin d.context d.store d.f.act (boundSoFar d.f.act d.events) p a.place.root)
    (kept : ∀ l ∈ resolve (d.after pre) p, ∀ x, l.root = .state x → d.b.readsOnly d.R.tc x = false)
    {l : Loc Ty} (binder : ∀ y, l.known.root = .state y → y ∈ d.b.atomicBinders)
    (under : underRow d.R.tc (d.R.pr d.fn d.j) d.b.row true l = true)
    (stored : l.stored d.R.tc (d.R.val d.m d.f) (formationStore d.m.store d.store d.f.act l.known.root) d.f.act
      a.place = true) :
    a.admitted d.st.writes = true := by
  obtain ⟨callers, stack⟩ := d.running.2.2.2.2.2
  have strand : d.st ∈ d.m.strands := List.mem_of_find?_eq_some d.running.2.2.1
  -- where the matched location comes from
  have source := WriteSource.location_source S.row.toRowRun (st := formationStore d.m.store d.store d.f.act l.known.root)
    under stored (fun name eq => by rw [eq]; exact RowTail.rootSel_formationStore _ _ _ _)
  unfold Access.admitted
  cases at_ : a.place.root with
  | binding => rfl
  | constant c =>
    exfalso
    rcases source with ⟨e, mem, writes, z, hz, cover⟩ | ⟨y, _, root⟩ | ⟨y, o, _, root, _⟩
    · exact not_constant d (WriteSource.entry_place mem writes hz) c ((ov_covers_iff.mp cover).1.symm.trans at_)
    · cases at_.symm.trans root
    · cases at_.symm.trans root
  | word =>
    rcases origin with ⟨x, root⟩ | ⟨x, _, root⟩ | ⟨x, z, through, hz, q, hq, root⟩ | inside
    · cases at_.symm.trans root
    · cases at_.symm.trans root
    · obtain ⟨inside | ⟨T, ty⟩, _⟩ := state_src ordinary path₁ S B refs (valid x through) hz hq
      · rw [← root, at_] at inside
        cases inside
      rw [← root, at_] at ty
      simp [Realized.rootTy, stackRootTy] at ty
    · rw [at_] at inside
      cases inside
  | frozen =>
    have no := stores_unfrozen S under stored
    rw [at_] at no
    cases no
  | state o =>
    rcases origin with ⟨x, root⟩ | ⟨x, _, root⟩ | ⟨x, z, through, hz, q, hq, root⟩ | inside
    rotate_right
    · rw [at_] at inside
      cases inside
    · cases at_.symm.trans root
    · cases at_.symm.trans root
    obtain ⟨_, src⟩ := state_src ordinary path₁ S B refs (valid x through) hz hq
    obtain ⟨g, found, src⟩ := src o (root.symm.trans at_)
    have held : o ∈ d.st.holding := src_holding S src
    have free : d.st.readOnly = false := by
      cases ro : d.st.readOnly with
      | false => rfl
      | true =>
        exfalso
        rcases src with named | ⟨y, label, _, has | ⟨_, none_, _⟩⟩
        · rcases source with ⟨e, mem, writes, z', hz', cover⟩ | ⟨y, _, root'⟩ | ⟨y, o', known, root', ks, bound⟩
          · -- a caller's statement lets it write
            have ready := FrameSteps.ready (WritableStates.writableTracking d.R readOnly) d.reached d.running.2.1 strand
            have all := ready.running d.running.2.2.2.2.1
            rw [stack] at all
            simp only [FrameSteps.Stack] at all
            have input := (show WritableStates.Kept d.R d.m.store d.m.trace d.f callers from all.1.2.2).1
              d.fn d.j d.b d.point d.body
            obtain ⟨k, hk, fnk, jk, bk, xk, point, body, label, writable⟩ :=
              input.entry (ExitHistory.recordedAt d.reached) mem writes hz' cover at_
            have atomic := StateLanding.atomic_of_binder (BinderSet.label_binder jk (Pr.label_lt label) xk label)
            have no := OpenStates.openReadOnly headers d.history strand ro (g := k)
              (by rw [stack]; exact List.mem_cons_of_mem _ hk) ⟨fnk, jk, point, body, atomic, label⟩
            rw [writable] at no
            cases no
          · cases at_.symm.trans root'
          · -- a statement's binding names no state an entry binding does
            have same : o' = o := Root.state.inj (root'.symm.trans at_)
            have opens := binder y known
            rw [known, same] at bound
            have bound : d.store.root? (.binding d.f.act y) = some (.ref ⟨.state o, []⟩ ks) := bound
            have start := binder_before S opens ((refs y (binder_ref d opens)).symm.trans bound)
            exact OpenBelow.binder_unnamed d.reached d.running d.point d.body opens
              ⟨_, [⟨.state o, []⟩], start, rfl, .inl (.inl ⟨_, List.mem_singleton_self _, rfl⟩)⟩ (.inl named)
        · -- the statement open at the node lets it write
          obtain ⟨l', hl', at'⟩ := StateLanding.has_resolve through found y has
          have writable := kept l' hl' y at'
          have atomic := StateLanding.atomic_of_binder (BinderSet.label_binder d.j (Pr.label_lt label) y label)
          have no := OpenStates.openReadOnly headers d.history strand ro (g := d.f)
            (by rw [stack]; exact List.mem_cons_self) ⟨d.fn, d.j, d.point, d.body, atomic, label⟩
          rw [writable] at no
          cases no
        · cases none_
    have some_ : d.st.holding.isEmpty = false := by
      cases h : d.st.holding with
      | nil => rw [h] at held; cases held
      | cons => rfl
    have first : d.st.holding.take 1 = d.st.holding := by
      rcases ((reached_strands d.reached.1 d.reached.2.2.1).2.2 d.st strand).holding with none_ | ⟨_, one⟩
      · rw [none_]
        rfl
      · rw [one]
        rfl
    simp only [Strand.writes, Strand.reach, some_, StrandReach.writeHolding, free, Bool.false_eq_true, ↓reduceIte, first]
    exact List.contains_iff_mem.mpr held

end Cut

end EventCut
end Kernel
