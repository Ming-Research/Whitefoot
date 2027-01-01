module

public import Whitefoot.DescribeProof.Forms.BeginBinding
public import Whitefoot.OwnProofs.ExitGuards
public import Whitefoot.OwnProofs.GuardReads
public import Whitefoot.OwnProofs.StateRuns
public import Whitefoot.OwnProofs.UpdateEvents

/-!
# An atomic binding is not read before it is written (part L8, #2123)

A binding of an atomic statement can have a valid holder only where
the statement is open. A captured index or a key cannot read that
binding either. A key's bytes lie in the storage its holder selects.
-/

@[expose] public section


namespace Kernel.FormsProof

open EventCut PlaceReads

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]
  {n : String} {p : RPlace Ty} {guard : AtomicHead Ty}

private theorem binder_invalid (d : RowDone C P Ty)
    (only : d.node.evs = [.atomicBegin n p guard]) {y : String} (begun : y ∈ (Ev.atomicBegin n p guard).begun) :
    ¬ FirstEvent.Valid d.input.holders y := by
  rintro ⟨h, found, valid⟩
  obtain ⟨callers, frames⟩ := d.running.2.2.2.2.2
  have ready := FrameSteps.ready (StateRuns.stateTracking atomicStackHolds stateOriginsLanding d.R)
    d.runs d.running.2.1 (List.mem_of_find?_eq_some d.running.2.2.1)
  simp only [FrameSteps.Ready, d.running.2.2.2.2.1] at ready
  obtain ⟨_, tracked⟩ := ready.mem d.f (by rw [frames]; exact List.mem_cons_self)
  have here := tracked d.fn d.j d.b d.input d.point d.body d.state
  have binder := RowShares.binder_mem (d := d.toRowRun) only begun
  obtain ⟨⟨_, label, _⟩, _⟩ := here.2.1 y binder h (List.mem_of_find?_eq_some found)
    (by simpa using List.find?_some found) valid
  obtain ⟨_, _, at_, after, _⟩ := StateLanding.alone_labels d.toRowWhole atomicStackHolds frames only
    (StateLanding.atomic_of_binder binder)
  rw [(StateLanding.begin_open after).1, label] at at_
  cases at_

private theorem key_root (d : RowDone C P Ty) {x : RowAccess d.toRowRun} {sa : SAccess Ty}
    (same : x.before = d.m.store) (refs : boundSoFar d.f.act x.prior = [])
    (at' : x.atEvent [] (.atomicBegin n p guard) sa)
    {q : RPlace Ty} (mem : sa ∈ directAccesses d.widths d.context d.input q) (byte : KeyByte sa)
    (judged : EventCut.Judges d.context d.input d.input [] q) :
    ∃ t, d.R.rootTy d.st.frames d.m.store x.access.place.root = some t := by
  obtain ⟨k, b, es, ref, _, fresh, inside, _⟩ := byte_place mem byte (x.positions.2 _ _ _ at').2.2.1
  obtain ⟨g, found, valid⟩ := judged.keys k ref
  have name : g.name = k := by simpa using List.find?_some found
  obtain ⟨_, shared⟩ := d.shared
  obtain ⟨v, _, sel, _, root, _, chosen, _, each⟩ :=
    GuardReads.holder_placed d.agrees shared (List.mem_of_find?_eq_some found) valid
  rw [name] at root
  unfold RowEdit.fresh at fresh
  rw [RowOperands.resolve_split, key_below ref.holder, List.foldl_nil, same, refs] at fresh
  rw [RowOperands.startSel, ref.holder] at fresh
  change (d.m.store.root? (.binding d.f.act k)).bind Held.sel? = some (.elems b es) at fresh
  rw [root, Option.bind_some, chosen] at fresh
  obtain rfl : sel = .elems b es := Option.some.inj fresh
  exact (each _ inside).2.1.rooted

/-- The element read of a map's key that is written as a range lies at a root
that has a type. -/
private theorem direct_root (d : RowDone C P Ty) {x : RowAccess d.toRowRun} {q : RPlace Ty} {i : Sym} {sp : Spell}
    {k : Nat} (same : x.before = d.m.store) (refs : boundSoFar d.f.act x.prior = [])
    (at' : x.atEvent [] (.atomicBegin n p guard) (keyByte d.input i q k))
    (slot : d.context.body.offset? i = some (q, sp)) (range : q.formsRange = true)
    (judged : EventCut.Judges d.context d.input d.input [] q) :
    ∃ t, d.R.rootTy d.st.frames d.m.store x.access.place.root = some t := by
  obtain ⟨b, es, fresh, inside, _⟩ := direct_fresh (c := d.context) slot (x.positions.2 _ _ _ at').2.2.1
  rw [same, refs] at fresh
  have sibs : SibsO (RowOperands.startSel d.context (formationStore d.m.store d.m.store d.f.act q.root) d.f.act [] q) := by
    have ranges := ExitOthers.rangesWellFormed_of_frameAgrees d.agrees
    have whole : formationStore d.m.store d.m.store d.f.act q.root = d.m.store := by
      rcases judged.named.root with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> rfl
    rw [whole, RowOperands.startSel]
    cases through : holderOf d.context q with
    | none => exact (ov_root_sibs ranges _).1
    | some y =>
      obtain ⟨g, found, valid⟩ := judged.ready.1 y through
      have name : g.name = y := by simpa using List.find?_some found
      obtain ⟨_, shared⟩ := d.shared
      obtain ⟨v, _, sel, _, root, _, chosen, _⟩ :=
        GuardReads.holder_placed d.agrees shared (List.mem_of_find?_eq_some found) valid
      rw [name] at root
      change SibsO ((d.m.store.root? (.binding d.f.act y)).bind Held.sel?)
      rw [root, Option.bind_some, chosen]
      cases v with
      | owned => cases chosen
      | ref => cases chosen; trivial
      | range => cases chosen; exact (ov_root_range ranges root).1
  obtain ⟨_, typed⟩ := direct_address range sibs fresh
  exact RowFormedStep.PlaceAt.rooted (.inl (typed _ inside))

/-- Every read of the handle walks avoids the roots that the row's
last instructions overwrite, including reads through map keys. -/
theorem begin_apart (d : RowDone C P Ty)
    (named : programPlacesNamed d.R.tc d.R.pr d.R.prog = true)
    (only : d.node.evs = [.atomicBegin n p guard]) {y : String} (begun : y ∈ (Ev.atomicBegin n p guard).begun)
    {a : Access} (mem : a ∈ RowEvent.accesses d.events) (read : a.kind = .read) :
    a.place.root ≠ .binding d.f.act y := by
  intro root
  obtain ⟨x, sa, rfl, same, refs, at', handle, inside, res, absent⟩ :=
    begin_binding_read d.toRowRun only begun mem read root
  have split : d.node.evs = [] ++ .atomicBegin n p guard :: [] := only
  have J : EventJudged d.context d.input (.atomicBegin n p guard) :=
    EventJudged.of_node d.reached.1.1 d.reached.1.2.1 d.reached.1.2.2.1 d.reached.1.2.2.2.1
      d.reached.1.2.2.2.2.2.2.2.2.1 named d.body d.toRowWhole.atNode (Realized.ins_of_stateAt d.body d.state) split
  have clean := J.clean
  simp only [evStep, List.append_eq_nil_iff] at clean
  have base := J.named handle.2 (List.mem_map.mpr ⟨handle, inside, rfl⟩)
  have ready := FirstEvent.access (List.filterMap_eq_nil_iff.mp clean.1 handle inside)
  obtain ⟨q, hq, _, use, src⟩ := OffsetReads.source (c := d.context) (a := d.input) (kw := d.widths)
    (s := sa) (p := handle.2) (List.mem_append_left _ res)
  have judged : EventCut.Judges d.context d.input d.input [] q := by
    rcases List.mem_cons.mp hq with eq | inner
    · subst q
      exact J.bare ready base
    · exact (bare_inner (.start J.inv J.good.liveNodup) base q inner).1
  have binder := RowShares.binder_mem (d := d.toRowRun) only begun
  rcases List.mem_append.mp src with res | used
  rotate_left
  · cases use with
    | value =>
      rw [valueRead_mem used] at absent
      cases absent
    | bytes slot range =>
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp used
      obtain ⟨_, typed⟩ := direct_root d same refs at' slot range judged
      rw [root, RowShares.binder_untyped (d := d.toRowRun) binder _] at typed
      cases typed
  rcases resolve_kinds res with ⟨z, locs, _, why⟩ | ⟨_, _, _, eq, _⟩ | ⟨byte, _⟩
  · have hit := at_binding (x.positions.2 _ _ _ at').2.1 locs
    rw [hit] at root
    have zy : z = y := (Root.binding.inj root).2
    rw [zy] at why
    rcases why with through | cap | state
    · exact binder_invalid d only begun (judged.ready.1 _ through)
    · have readable := (judged.captured _ cap).1
      unfold AState.readable at readable
      rcases Bool.or_eq_true_iff.mp readable with live | ok
      · have own : d.b.isOwn y = true := J.inv.own _ (List.contains_iff_mem.mp live)
        obtain ⟨_, decl⟩ := Guards.binder_ref d.reached.1.2.2.2.1 d.body binder
        simp [Body.isOwn, decl] at own
      · obtain ⟨g, found, valid⟩ := any_witness ok
        exact binder_invalid d only begun ⟨g, found, Option.isNone_iff_eq_none.mp valid⟩
    · exact judged.no_state _ state
  · rw [eq] at absent
    cases absent
  · obtain ⟨_, typed⟩ := key_root d same refs at' res byte judged
    rw [root, RowShares.binder_untyped (d := d.toRowRun) binder _] at typed
    cases typed

end Kernel.FormsProof
