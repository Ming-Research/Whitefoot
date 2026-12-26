import Whitefoot.OwnProofs.SlotFilled
import Whitefoot.OwnProofs.RowEntries

/-!
# Occupancy at a binding (part L4, block D, part 4c)

A reference variable's selection after its last binding names slots the
store's descriptors count as filled (`RowBindingOccupied`). The binding
selects them from the event's incoming snapshot, by the steps of the written
place (checked against the descriptors there) and from the reference it
starts through, if any, which this event only reads. So the selection is
filled in that snapshot once each valid reference of the event's state is
(`BoundaryOccupied`), and the binding's own writes leave the declared roots
as they were.

Nothing here proves the boundary clause itself. Its part on entry targets
(`EntryInnerFilled`) is `entryInnerFilled`. The statement that every
valid holder's qualifying slots are filled at each event boundary carries
occupancy through the accesses between bindings, which is the part that
needs `RowKeepsSharing`'s induction; `rowBindingOccupied_of_boundaries`
takes both as its premises.
-/

namespace Kernel
namespace RowOccupied

variable {Ty : Type} [DecidableEq Ty]

omit [DecidableEq Ty] in
/-- A declared name of an accepted program is no machine name. -/
theorem declared_user {prog : OwnProgram Ty} {b : Body Ty} (hn : namesFormed prog = true)
    (hb : b ∈ prog) {x : String} (hd : (b.decl? x).isSome = true) : machineName x = false := by
  unfold Body.decl? at hd
  cases h : (b.params ++ b.locals).find? (·.1 == x) with
  | none => simp [h] at hd
  | some p =>
    have he : p.1 = x := by simpa using List.find?_some h
    have hm : x ∈ (b.params ++ b.locals).map Prod.fst :=
      List.mem_map.mpr ⟨p, List.mem_of_find?_eq_some h, he⟩
    have hall := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hn b hb)).2
    have hx := List.all_eq_true.mp hall x (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl hm))))
    simpa using hx

omit [DecidableEq Ty] in
/-- An atomic statement's binding record names one object's whole state, with
no range base and no key set. -/
theorem atomic_shape {act : ActId} {evs : List (Ev Ty)} {r : Root} {ts : List Place}
    {base : RefSupport} (h : atomicBindMatches act evs r ts base = true) :
    ∃ o, ts = [⟨.state o, []⟩] ∧ base = ⟨none, []⟩ := by
  unfold atomicBindMatches at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨_, hb⟩, ht⟩ := h
    subst hb
    rcases ts with _ | ⟨⟨root, path⟩, _ | ⟨q2, rest⟩⟩
    · simp at ht
    · cases root <;> cases path <;> try cases ht
      exact ⟨_, rfl, rfl⟩
    · simp at ht
  · cases h

/-- A reference or range the store holds names the places it selects. -/
private theorem sel_of_targets {held : Held} {ts : List Place} (targets : held.targets = some ts) :
    ∃ x, held.sel? = some x ∧ x.places = ts := by
  cases held with
  | owned => cases targets
  | ref q => exact ⟨.one q, rfl, Option.some.inj targets⟩
  | range b es => exact ⟨.elems b es, rfl, Option.some.inj targets⟩

/-- The place a binder is formed at has no part step and starts through a
reference only if the analysis keeps it valid: what the event's check
(`evStep`) leaves no rejection of. -/
theorem formed_ready {c : Ctx Ty} {a : AState Ty} {e : Ev Ty} {name : String} {p : RPlace Ty}
    (clean : (evStep c a e).2 = []) (bound : name ∈ e.boundRefs)
    (place : e.formedPlace c name = some p) :
    FirstEvent.Ready c a p ∧ namesPart p = false := by
  cases e with
  | formRef x q =>
    have eq : name = x := by simpa [Ev.boundRefs] using bound
    have ep : q = p := by simpa [Ev.formedPlace, eq] using place
    subst p
    simp only [evStep, formRef] at clean
    cases check : formationRejection c a q with
    | some _ => simp [check] at clean
    | none => exact ⟨FirstEvent.formation check, (RowPrefixReferencesProof.formation_checks check).1⟩
  | formRange x base lo hi =>
    have eq : name = x := by simpa [Ev.boundRefs] using bound
    cases ht : c.body.placeTy c.tc base with
    | none => simp [Ev.formedPlace, eq, ht] at place
    | some t =>
      have ep : base.extend [.range t lo hi] = p := by simpa [Ev.formedPlace, eq, ht] using place
      subst p
      simp only [evStep, formRange, ht, formRef] at clean
      cases check : formationRejection c a (base.extend [.range t lo hi]) with
      | some _ => simp [check] at clean
      | none => exact ⟨FirstEvent.formation check, (RowPrefixReferencesProof.formation_checks check).1⟩
  | selectRef q tag bs =>
    obtain ⟨⟨y, i⟩, _, eqp⟩ := Option.map_eq_some_iff.mp place
    have ep : q.extend [.payload tag i] = p := eqp
    subst p
    simp only [evStep] at clean
    cases check : accessRejection c a q with
    | some _ => simp [check] at clean
    | none =>
      have read := FirstEvent.access check
      have nq : namesPart q = false := by
        cases he : namesPart q with
        | false => rfl
        | true => simp [accessRejection, placeRejection, he] at check
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro x hx
        apply read.1 x
        simpa only [FirstEvent.holder_extend _ _ _ (by simp : .deref ∉ ([.payload tag i] : List (StepR Ty)))] using hx
      · intro x hx
        apply read.2 x
        simpa only [FirstEvent.owner_extend _ _ _ (by simp : .deref ∉ ([.payload tag i] : List (StepR Ty)))] using hx
      · cases h : namesPart (q.extend [.payload tag i]) with
        | false => rfl
        | true =>
          unfold namesPart at h
          obtain ⟨k, mem, hk⟩ := List.any_eq_true.mp h
          simp only [RPlace.extend, List.mem_append, List.mem_singleton] at mem
          rcases mem with inq | rfl
          · have named : namesPart q = true := by
              unfold namesPart
              exact List.any_eq_true.mpr ⟨k, inq, hk⟩
            rw [nq] at named
            cases named
          · simp at hk
  | formEntries x m keys i =>
    have eq : name = x := by simpa [Ev.boundRefs] using bound
    have ep : m.extend [.keys i] = p := by simpa [Ev.formedPlace, eq] using place
    subst p
    simp only [evStep] at clean
    cases check : formationRejection c a m with
    | some _ =>
      cases checkKeys : formationRejection c a keys <;> simp [check, checkKeys] at clean
    | none =>
      have ready := FirstEvent.formation check
      have nm := (RowPrefixReferencesProof.formation_checks check).1
      have hd : .deref ∉ ([.keys i] : List (StepR Ty)) := by simp
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro y hy
        exact ready.1 y (by simpa only [FirstEvent.holder_extend _ _ _ hd] using hy)
      · intro y hy
        exact ready.2 y (by simpa only [FirstEvent.owner_extend _ _ _ hd] using hy)
      · cases h : namesPart (m.extend [.keys i]) with
        | false => rfl
        | true =>
          unfold namesPart at h
          obtain ⟨k, mem, hk⟩ := List.any_eq_true.mp h
          simp only [RPlace.extend, List.mem_append, List.mem_singleton] at mem
          rcases mem with inm | rfl
          · have named : namesPart m = true := by
              unfold namesPart
              exact List.any_eq_true.mpr ⟨k, inm, hk⟩
            rw [nm] at named
            cases named
          · simp at hk
  | _ => simp [Ev.boundRefs] at bound

/-- The place a binder is formed at is typed at its root as a slot path's
(`slotRootTyped`), through a place with that root: a formation's own place
or a range's base, an entries formation's map, or a selection's scrutinee
[REF-1, EFF-1]. -/
theorem formed_root_typed {c : Ctx Ty} {prog : OwnProgram Ty} {fn : Nat} {e : Ev Ty} {name : String}
    {p : RPlace Ty} (typed : evTyped c.tc prog fn c.body e = true)
    (place : e.formedPlace c name = some p) :
    ∃ q : RPlace Ty, q.root = p.root ∧ slotRootTyped c.body q = true := by
  cases e with
  | formRef x q =>
    simp only [Ev.formedPlace] at place
    split at place
    · have ep : q = p := Option.some.inj place
      subst ep
      simp only [evTyped] at typed
      split at typed
      · exact ⟨q, rfl, (Bool.and_eq_true_iff.mp typed).1⟩
      · contradiction
    · cases place
  | formRange x base lo hi =>
    simp only [Ev.formedPlace] at place
    split at place
    · obtain ⟨t, ht, ep⟩ := Option.map_eq_some_iff.mp place
      subst ep
      simp only [evTyped] at typed
      split at typed
      · rename_i _ tb _ hp
        have eq : tb = t := Option.some.inj (hp.symm.trans ht)
        subst eq
        have steps := (Bool.and_eq_true_iff.mp typed).1
        have slot : (base.extend [.range tb lo hi]).steps.any StepR.isSlot = true := by
          simp [RPlace.extend, StepR.isSlot]
        simp only [stepsTyped, slot, Bool.not_true, Bool.false_or, Bool.and_eq_true] at steps
        exact ⟨_, rfl, steps.1⟩
      · contradiction
    · cases place
  | selectRef q v bs =>
    obtain ⟨⟨_, _⟩, _, ep⟩ := Option.map_eq_some_iff.mp place
    subst ep
    simp only [evTyped, Bool.and_eq_true] at typed
    obtain ⟨_, typed⟩ := typed
    split at typed
    · try simp only [Bool.and_eq_true] at typed
      exact ⟨q, rfl, typed.1⟩
    · contradiction
  | formEntries x m keys i =>
    simp only [Ev.formedPlace] at place
    split at place
    · have ep : m.extend [.keys i] = p := Option.some.inj place
      subst ep
      simp only [evTyped] at typed
      split at typed
      · simp only [Bool.and_eq_true] at typed
        exact ⟨m, rfl, typed.1.1.1.1⟩
      · contradiction
    · cases place
  | _ => simp [Ev.formedPlace] at place

/-- A place a binder is formed at that starts at a reference parameter's
target names a parameter the row reaches [EFF-1]. -/
theorem formed_root_reached {c : Ctx Ty} {prog : OwnProgram Ty} {fn : Nat} {e : Ev Ty} {name n : String}
    {p : RPlace Ty} (typed : evTyped c.tc prog fn c.body e = true)
    (place : e.formedPlace c name = some p) (root : p.root = .refParam n) : c.body.inRow n = true := by
  obtain ⟨q, same, slot⟩ := formed_root_typed typed place
  have hq : q.root = .refParam n := same.trans root
  simp only [slotRootTyped, hq, Bool.and_eq_true] at slot
  exact slot.1

section Occupancy

variable {C P : Type} [Code C P]

/-- The places the occupancy statement speaks of (`OccupancyAsked`). -/
abbrev Qualifies (d : RowContext C P Ty) (q : Place) : Prop :=
  OccupancyAsked d.m.store d.b d.f.act d.j q

/-- Each reference variable the node's state holds valid before the event
at the boundary `pre` holds a reference in the store, and each place of it
that qualifies is a filled slot of its storage there. -/
def BoundaryOccupied (d : RowContext C P Ty) (pre : List (Ev Ty)) (s : Store) : Prop :=
  ∀ g ∈ (d.captures pre).input.holders, g.invalid = none →
    ∃ held ts, s.root? (.binding d.f.act g.name) = some held ∧ held.targets = some ts ∧
      ∀ q ∈ ts, Qualifies d q → slotFilled d.R.tc s (d.R.rootTy d.st.frames s) q = true

/-- Each place the entry target of a reference parameter the row reaches
holds that lies strictly under another reached entry target is a filled slot
in the store `s`: the reached entry targets keep the occupancy they started
the row with. A formation reads an entry target only through a parameter the
row reaches (`formed_root_reached`); an unreached parameter's target may lie
in a window the row shortens. `entryInnerFilled` proves it at every event
boundary. -/
def EntryInnerFilled (d : RowContext C P Ty) (s : Store) : Prop :=
  ∀ name x, d.b.inRow name = true → rootSel s d.f.act (.refParam name) = some x →
    ∀ q ∈ x.places, Qualifies d q → slotFilled d.R.tc s (d.R.rootTy d.st.frames s) q = true

/-- A place a binder's formation selects is a filled slot at the event's
incoming snapshot, where it qualifies: its steps are checked there, and the
rest comes from a valid reference of the event's state, or from a reference
parameter's entry target. -/
theorem formed_filled (d : RowContext C P Ty) {pre post : List (Ev Ty)} {e : Ev Ty} {s : Store}
    {prior : List RowEvent} {name : String} {sel : Sel} {reads : List (Nat × Place)}
    (split : d.node.evs = pre ++ e :: post) (cut : d.boundary pre s prior)
    (bound : name ∈ e.boundRefs)
    (capture : captureSelection d.context (d.R.val d.m d.f) d.f.act (d.captures pre) (some s) e name =
      some (s, sel, reads))
    (occupied : BoundaryOccupied d pre s) (inner : EntryInnerFilled d s) :
    ∀ q ∈ sel.places, Qualifies d q →
      slotFilled d.R.tc s (d.R.rootTy d.st.frames s) q = true := by
  intro q hq qual
  have he : e ∈ d.node.evs := by simp [split]
  obtain ⟨p, sel', reads', place, capture', resolved, _, _, _, fresh⟩ :=
    (((rowPrefixBindings C P Ty d).2 pre s prior cut).2 e post split) name bound
  have eqSel : sel' = sel := congrArg (fun x : Store × Sel × List (Nat × Place) => x.2.1)
    (Option.some.inj (capture'.symm.trans capture))
  subst sel'
  obtain ⟨ready, noPart⟩ := formed_ready (RowBinding.event_clean (d := d) split) bound place
  have source : name ∈ d.node.evs.flatMap Ev.boundRefs := List.mem_flatMap.mpr ⟨e, he, bound⟩
  have roots : ∀ n, p.root = .refParam n →
      rootSel s d.f.act (.refParam n) = rootSel d.m.store d.f.act (.refParam n) :=
    fun n hn => (d.entry_root_agrees cut source (RowBinding.refParam_present resolved hn)).symm
  have held : ∀ g ∈ (d.captures pre).input.holders, g.invalid = none →
      ∃ x, (s.root? (.binding d.f.act g.name)).bind Held.sel? = some x := by
    intro g mem valid
    obtain ⟨hd, ts, root, targets, _⟩ := occupied g mem valid
    obtain ⟨x, hx, _⟩ := sel_of_targets targets
    exact ⟨x, by rw [root]; exact hx⟩
  cases nf : q.root.isFrozen with
  | true =>
    exact SlotFilled.of_physical fun u typed => by
      rw [Realized.unfrozen_of_address typed] at nf
      cases nf
  | false =>
  have closed := (RowBinding.boundary_fresh cut (fun _ => d.toRowRun.typesIn_of) (fun n hn => by
      obtain ⟨g, found, valid⟩ := ready.1 n hn
      obtain rfl : g.name = n := by simpa using List.find?_some found
      exact held g (List.mem_of_find?_eq_some found) valid)
    (fun n hn => (roots n hn).symm) fresh hq nf).2
  rcases SlotFilled.fresh (r := d) cut held ready roots noPart closed hq with
    ok | ⟨n, x, hroot, hx, mem⟩ | ⟨g, gm, valid, _, x, hx, mem⟩
  · exact ok
  · have typed : evTyped d.context.tc d.R.prog d.fn d.context.body e = true :=
      (callsTyped_at d.reached.1.2.2.2.1 d.body (List.mem_of_getElem? d.atWhole) (d.mem_whole he)).1
    exact inner n x (formed_root_reached (c := d.context) typed place hroot) hx q mem qual
  · obtain ⟨hd, ts, root, targets, filled⟩ := occupied g gm valid
    obtain ⟨y, hy, places⟩ := sel_of_targets targets
    rw [root, Option.bind_some, hy] at hx
    have eqx : y = x := Option.some.inj hx
    exact filled q (by rw [← places, eqx]; exact mem) qual

/-- The record of a binding write names the selection the store then holds. -/
private theorem selected_targets (d : RowContext C P Ty) {x : RowAccess d.toRowRun} {h : Holder Ty}
    {w : RowSelection Ty} {ts : List Place} {base : RefSupport} {sel : Sel}
    (record : .refBind (.binding d.f.act h.name) ts base ∈ x.added)
    (pick : recordSel ts base.base = some sel)
    (selected : RowSelected d.toRowRun h x.after (x.prior ++ x.added) w) :
    w.targets = sel.places := by
  have write := RowBinding.recorded_write x.advance record pick
  have stored : x.after.root? (.binding d.f.act h.name) = some (sel.capture base.selectors) := by
    rw [write, Store.root?_setRoot_self]
  have eq : w.held = sel.capture base.selectors := Option.some.inj (selected.root.symm.trans stored)
  have t := selected.places
  have captured : (sel.capture base.selectors).targets = some sel.places := by cases sel <;> rfl
  rw [eq, captured] at t
  exact (Option.some.inj t).symm

/-- After the last binding of a reference variable, each place its
selection holds that qualifies is a filled slot in the store the binding
leaves, where the event boundaries no later than the binding satisfy
`BoundaryOccupied` and `EntryInnerFilled`. The access need not be one a valid holder survives. -/
theorem occupied_of_boundary (d : RowContext C P Ty) (x : RowAccess d.toRowRun) {h : Holder Ty}
    {w : RowSelection Ty}
    (binds : BindsRoot (.binding d.f.act h.name) x.added)
    (selected : RowSelected d.toRowRun h x.after (x.prior ++ x.added) w)
    (boundaries : ∀ pre s prior, d.boundary pre s prior →
      (RowEvent.accesses prior).length ≤ (RowEvent.accesses x.prior).length →
      BoundaryOccupied d pre s ∧ EntryInnerFilled d s) :
    ∀ q ∈ w.targets, Qualifies d q →
      slotFilled d.R.tc x.after (d.R.rootTy d.st.frames x.after) q = true := by
  intro q hq qual
  obtain ⟨ts, base, record⟩ := binds
  have user : machineName h.name = false := by
    have qualified := selected.2.1
    have decl : (d.b.decl? h.name).isSome = true := by
      cases hd : d.b.decl? h.name with
      | none => simp [Held.qualified, hd] at qualified
      | some _ => rfl
    obtain ⟨_, _, _, _, _, _, _, _, names, _⟩ := d.reached.1
    exact declared_user names (List.mem_of_getElem? d.body) decl
  rcases (rowPrefixBindings C P Ty d).1.2 x _ ts base record with
    transfer | atomic | ⟨pre, e, post, i, name, split, slot, hroot, source⟩
  · simp [d.source_not_transfer user ts base] at transfer
  · obtain ⟨o, rfl, rfl⟩ := atomic_shape atomic
    have targets := selected_targets d record (sel := .one ⟨.state o, []⟩) rfl selected
    rw [targets] at hq
    have path : (⟨.state o, []⟩ : Place) = q := (List.mem_singleton.mp hq).symm
    subst path
    simp [slotFilled]
  · have nameEq : name = h.name := ((Root.binding.inj hroot).2).symm
    subst nameEq
    unfold RowAccess.sourceAt at source
    obtain ⟨lower, index, record', s', sel, reads, snap, capture, pick, _⟩ := source
    have targets := selected_targets d record pick selected
    have he : e ∈ d.node.evs := by simp [split]
    have bound : h.name ∈ e.boundRefs := List.mem_of_getElem? slot
    obtain ⟨s, prior, before⟩ := d.boundary_exists pre ⟨e :: post, split.symm⟩
    have startStore : d.snapshot (d.captures pre).accesses = some s :=
      (d.position_of_boundary pre s prior before).2.2.2.1
    have eqs : s' = s := Option.some.inj (snap.symm.trans startStore)
    subst s'
    have atCut : (RowEvent.accesses prior).length = (d.captures pre).accesses := by
      rw [(d.capturePositions pre).2.1]
      exact before.2.1
    obtain ⟨occ, inner⟩ := boundaries pre s prior before (by omega)
    have filled := formed_filled d split before bound capture occ inner q
      (by rw [← targets]; exact hq) qual
    obtain ⟨u, later, after⟩ := d.boundary_exists (pre ++ [e]) ⟨post, by simp [split]⟩
    have records : d.sourceRecords := (rowPrefixBindings C P Ty d).1
    have within : i < e.boundRefs.length := (List.getElem?_eq_some_iff.mp slot).1
    have lo : (d.captures pre).accesses ≤ (RowEvent.accesses x.prior).length + 1 := by omega
    have hi : (RowEvent.accesses x.prior).length + 1 ≤ (d.captures (pre ++ [e])).accesses := by omega
    have kept := (RowBinding.binding_lookups split bound before after records).2.2
      ((RowEvent.accesses x.prior).length + 1) x.after lo hi x.snapshot_after
    have unique : ∀ g ∈ d.st.frames, g.act = d.f.act → g = d.f :=
      framesDistinct C P Ty d.R d.m d.strand d.st d.f d.reached d.running
    have sameTypes := RowBinding.root_types_kept (d := d) he unique kept
    have same : ∀ r, (d.R.rootTy d.st.frames s r).isSome = true → x.after.root? r = s.root? r := by
      intro r ht
      apply kept r
      intro n hn eq
      rw [eq, RowBinding.binding_untyped (d := d) he hn] at ht
      simp at ht
    rw [sameTypes, SlotFilled.slotFilled_eq (tc := d.R.tc) same q]
    exact filled

/-- `RowBindingOccupied` follows from the occupancy of each event boundary:
the valid references of the event's state, and the inner places of the
reference parameters' entry targets. -/
theorem rowBindingOccupied_of_boundaries
    (boundaries : ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (d : RowDone C P Ty)
      (pre : List (Ev Ty)) (s : Store) (prior : List RowEvent), d.boundary pre s prior →
      BoundaryOccupied d.toRowContext pre s ∧ EntryInnerFilled d.toRowContext s) :
    RowBindingOccupied := by
  intro C P Ty instCode instEq d x h w _ _ binds selected q hq qual
  exact occupied_of_boundary d.toRowContext x binds selected (fun pre s prior cut _ => boundaries C P Ty d pre s prior cut) q hq qual

end Occupancy

end RowOccupied
end Kernel
