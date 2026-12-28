import Whitefoot.OwnProofs.RowShares

/-!
# Part L4, block D, part 5b. The invalidation judgment is sound

An access after the last binding of a reference that the analysis keeps
valid keeps every selection of that reference (`RowInvalidationSound`): its
targets, range base and the words its path reads (`RowAccess.KeepsPath`). The
key sets the selection depends on are `RowSelectorsApart`'s (`RowKeySets`). The
node induction (`RowShares`) carries a witness of the reference to the access
under the frame's map of target identities; the statement asks the same of
any selection, whose location may be another of the reference's possible
locations. REF-2's tests read only what the binding holds, so they hold for
every selection once they hold for the witness, but the words a selection's
known path reads, and the descriptor words of the slots a cover selects,
depend on the location, so they are proved again for the selection's own
location.

* A read changes nothing.
* An event that writes no reference carries the reference across it
  (`RowShares.carried_of_unwritten`). An end take's window edits keep the
  selection by the take's entry comparison (`RowPop.keeps_selected`), and
  every other access by the judgment's answers at the access and the walk of
  the selection's known path (`RowEditAccess.Case.keeps_selected`).
* An event that writes a reference reads its operands and then writes whole
  bindings: the binding of a name it binds, or an atomic begin's binder. Such
  a binding has no root type, so the write is apart from every typed place a
  selection holds, and it is not the reference's own binding, whose record
  the access would then add (`RowRun.source_records`, `atomicBindingRecorded`).
-/

namespace Kernel.RowInvalidation

variable {kw : ReadWidths}

open RowShares

section
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-! ## The records of the row -/

/-- At a node whose only event is an atomic begin, an event boundary after
an access of the row is the node's end, holding every access of the row. -/
theorem begin_boundary {d : RowContext C P Ty} {x : RowAccess d.toRowRun} {n : String} {q : RPlace Ty}
    {g : AtomicHead Ty} (only : d.node.evs = [.atomicBegin n q g]) {pre : List (Ev Ty)} {s : Store}
    {prior tail : List RowEvent} (cut : d.toRowRun.boundary pre s prior)
    (htail : prior = (x.prior ++ x.added) ++ tail) :
    pre = d.node.evs ∧ (RowEvent.accesses prior).length = (RowEvent.accesses d.events).length := by
  obtain ⟨⟨rest, whole⟩, counted, _⟩ := cut
  have xCount : (RowEvent.accesses x.prior).length + 1 ≤ (RowEvent.accesses prior).length := by
    have total := accesses_length_append (x.prior ++ x.added) tail
    rw [← htail] at total
    have := added_count x
    omega
  have hpre : pre = d.node.evs := by
    rw [only] at whole ⊢
    cases pre with
    | nil =>
      simp only [nodeAccesses, nodeAccessesFrom, List.length_nil] at counted
      omega
    | cons a as =>
      have len := congrArg List.length whole
      simp only [List.length_append, List.length_cons, List.length_nil] at len
      have h1 : as = [] := List.eq_nil_of_length_eq_zero (by omega)
      have h2 : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst h1
      subst h2
      simpa using whole
  refine ⟨hpre, ?_⟩
  rw [hpre] at counted
  exact counted.trans d.finalBoundary.2.1.symm

/-- A begin's write unbound by it leaves alone the reference that survives it:
the write is of another binding the begin names. -/
theorem begin_other {d : RowContext C P Ty} {x : RowAccess d.toRowRun} {h : Holder Ty}
    {n : String} {q : RPlace Ty} {g : AtomicHead Ty} (only : d.node.evs = [.atomicBegin n q g])
    (free : ¬ BindsRoot (.binding d.f.act h.name) x.added) (read : x.access.kind ≠ .read) :
    ∃ y ∈ (Ev.atomicBegin n q g).begun, x.access.place = .binding d.f.act y ∧ y ≠ h.name := by
  obtain ⟨y, begun, place, record⟩ := RowBegins.begin_record only x read
  exact ⟨y, begun, place, fun eq => free (eq ▸ record)⟩

/-- The binding of a reference that a begin names and that survives an access
of its row unbound by it was written before that access, for the begin records
each of its bindings [SHARE-2]: around the access it holds what it holds at
the row's end, a reference to a whole state. -/
theorem begin_held {d : RowContext C P Ty} {x : RowAccess d.toRowRun} {h : Holder Ty}
    {n : String} {q : RPlace Ty} {g : AtomicHead Ty}
    (only : d.node.evs = [.atomicBegin n q g]) (survives : x.SurvivesTo h)
    (free : ¬ BindsRoot (.binding d.f.act h.name) x.added) (begun : h.name ∈ (Ev.atomicBegin n q g).begun) :
    ∃ o, x.before.root? (.binding d.f.act h.name) = some (.ref ⟨.state o, []⟩) ∧
      x.after.root? (.binding d.f.act h.name) = some (.ref ⟨.state o, []⟩) := by
  obtain ⟨_, _, _, cut, _, _, tail, htail, unbound⟩ := survives
  have full := (begin_boundary only cut htail).2
  obtain ⟨v, kind, place, binds⟩ := RowBegins.begin_access only begun
  have inside := RowBegins.access_lt x
  have earlier : (RowEvent.accesses v.prior).length < (RowEvent.accesses x.prior).length := by
    rcases Nat.lt_trichotomy (RowEvent.accesses v.prior).length (RowEvent.accesses x.prior).length with
      lt | same | gt
    · exact lt
    · obtain ⟨ts, base, inV⟩ := binds
      exact (free ⟨ts, base, by rw [(RowAccess.same_records x v same.symm).2]; exact inV⟩).elim
    · exact (unbound (RowAccess.later_binds_to x v cut gt (by
        have := RowBegins.access_lt v
        omega) htail binds)).elim
  obtain ⟨o, _, state⟩ := (RowBegins.begin_waits only).2 h.name begun
  exact ⟨o, (RowBegins.begin_late only kind place earlier (Nat.le_of_lt inside) x.path.storeBefore).trans state,
    (RowBegins.begin_late only kind place (Nat.lt_succ_of_lt earlier) inside x.snapshot_after).trans state⟩

/-- A holder of a begin's row that survives one of its accesses is one the
row's end has. -/
theorem begin_output {d : RowContext C P Ty} {x : RowAccess d.toRowRun} {h : Holder Ty}
    {n : String} {q : RPlace Ty} {g : AtomicHead Ty} (only : d.node.evs = [.atomicBegin n q g])
    (survives : x.SurvivesTo h) :
    h ∈ (evStep d.context d.input (.atomicBegin n q g)).1.holders ∧ h.invalid = none := by
  obtain ⟨pre', s', prior', cut, member', valid, tail, htail, _⟩ := survives
  rw [(begin_boundary only cut htail).1, only, (d.capturePositions [Ev.atomicBegin n q g]).2.2.1] at member'
  exact ⟨member', valid⟩

/-- A reference that a begin does not name and that survives one of its
accesses was held when the row started. -/
theorem begin_input {d : RowContext C P Ty} {x : RowAccess d.toRowRun} {h : Holder Ty}
    {n : String} {q : RPlace Ty} {g : AtomicHead Ty} (only : d.node.evs = [.atomicBegin n q g])
    (survives : x.SurvivesTo h) (fresh : h.name ∉ (Ev.atomicBegin n q g).begun) : h ∈ d.input.holders := by
  obtain ⟨mem, valid⟩ := begin_output only survives
  exact EntryHolder.earlier_of_unbound (h := h) (input := d.input) d.context [.atomicBegin n q g]
    (by simpa [refWrites, Ev.boundRefs, Ev.begun] using fresh) valid mem

/-- What a reference that survives an atomic begin's binding write and that
the begin does not name selects is no object's state: the reference was valid
when the row started, and a begin has no other statement's state to use
(`atomicSources`). -/
theorem begin_not_state {d : RowContext C P Ty} {x : RowAccess d.toRowRun} {h : Holder Ty}
    {n : String} {q : RPlace Ty} {g : AtomicHead Ty} (only : d.node.evs = [.atomicBegin n q g])
    (survives : x.SurvivesTo h) (fresh : h.name ∉ (Ev.atomicBegin n q g).begun)
    (read : x.access.kind ≠ .read) {held : Held} {ts : List Place}
    (root : x.before.root? (.binding d.f.act h.name) = some held) (places : held.targets = some ts) :
    ∀ z, (z ∈ ts ∨ held.basePlace = some z) → ∀ o, z.root ≠ .state o := by
  intro z hz o
  have begins : d.node.beginsAtomic = true := by simp [Node.beginsAtomic, only]
  exact atomicSources_holder ((d.toRowRun.asWhole begins).outside_state d.reached).1 begins
    (begin_input only survives fresh) (begin_output only survives).2
    (((begin_write d only x read).2 _ fresh).symm.trans root) (by rw [places]; exact hz) o

/-- A begin's binding write keeps the root types of what a reference that
survives it unbound by it selects: no state, or the state its own binding
names, whose type is the one that binding declares (`RowBegins.begin_types`). -/
theorem begin_agree {d : RowContext C P Ty} {x : RowAccess d.toRowRun} {h : Holder Ty}
    {n : String} {q : RPlace Ty} {g : AtomicHead Ty} (only : d.node.evs = [.atomicBegin n q g])
    (survives : x.SurvivesTo h) (free : ¬ BindsRoot (.binding d.f.act h.name) x.added)
    (read : x.access.kind ≠ .read) {held : Held} {ts : List Place}
    (root : x.before.root? (.binding d.f.act h.name) = some held) (places : held.targets = some ts) :
    ∀ z, (z ∈ ts ∨ held.basePlace = some z) →
      d.R.rootTy d.st.frames x.after z.root = d.R.rootTy d.st.frames x.before z.root := by
  intro z hz
  by_cases begun : h.name ∈ (Ev.atomicBegin n q g).begun
  · obtain ⟨o, before, after⟩ := begin_held only survives free begun
    obtain rfl := Option.some.inj (before.symm.trans root)
    obtain rfl : z = ⟨.state o, []⟩ := by
      rcases hz with mem | base
      · rw [← Option.some.inj places] at mem
        exact List.mem_singleton.mp mem
      · cases base
    have binder := binder_mem (d := d.toRowRun) only begun
    have inside := RowBegins.access_lt x
    obtain ⟨t, decl, now⟩ := RowBegins.begin_types only (Nat.le_of_lt inside) x.path.storeBefore binder before
    obtain ⟨t', decl', next⟩ := RowBegins.begin_types only inside x.snapshot_after binder after
    rw [now, next, ← (Prod.mk.inj (Option.some.inj (decl.symm.trans decl'))).1]
  · exact rootTy_off_state d.R d.st.frames x.before x.after
      (begin_not_state only survives begun read root places z hz)

/-! ## The accesses of an event that binds references -/

/-- The write of a whole binding, the access an event that binds references
makes for each name it binds. -/
def bindWrite (y : String) : SAccess Ty := ⟨.write, [bindingLoc y], false, none, none⟩

/-- An event that binds references reads, then writes the binding of each
name it binds, in order. -/
theorem bound_lead (c : Ctx Ty) (st : AState Ty) (k : Nat) (e : Ev Ty) (bound : e.boundRefs ≠ [])
    (nonempty : evAccesses kw c st k e ≠ []) :
    ∃ lead, evAccesses kw c st k e = lead ++ e.boundRefs.map bindWrite ∧ ∀ y ∈ lead, y.kind = .read := by
  cases e with
  | formRef r q => exact ⟨_, rfl, RowEditEvents.allRead_resolveAccesses c st q⟩
  | formRange r b lo hi =>
    cases ht : c.body.placeTy c.tc b with
    | none => exact (nonempty (by simp [evAccesses, ht])).elim
    | some t =>
      exact ⟨_, by simp [evAccesses, ht, Ev.boundRefs, bindWrite],
        RowEditEvents.allRead_resolveAccesses (kw := kw) c st (b.extend [.range t lo hi])⟩
  | selectRef q v bs =>
    exact ⟨_, by simp [evAccesses, Ev.boundRefs, List.map_map, Function.comp_def, bindWrite],
      RowEditEvents.allRead_resolveAccesses (kw := kw) c st q⟩
  | formEntries r m keys i =>
    refine ⟨resolveAccesses kw c st m ++ resolveAccesses kw c st keys ++
        [⟨.read, resolve st keys, false, some keys, none⟩],
      by simp [evAccesses, Ev.boundRefs, bindWrite], ?_⟩
    intro y hy
    simp only [List.mem_append, List.mem_singleton] at hy
    rcases hy with (hy | hy) | rfl
    · exact RowEditEvents.allRead_resolveAccesses c st m y hy
    · exact RowEditEvents.allRead_resolveAccesses c st keys y hy
    · rfl
  | _ => exact (bound rfl).elim

/-- A non-read access of an event that binds references writes the binding
of the name at its offset among the event's last accesses. -/
theorem bound_write_at (c : Ctx Ty) (st : AState Ty) (k : Nat) (e : Ev Ty) (bound : e.boundRefs ≠ [])
    {left right : List (SAccess Ty)} {sa : SAccess Ty} (inside : evAccesses kw c st k e = left ++ sa :: right)
    (nonread : sa.kind ≠ .read) :
    ∃ i y0, e.boundRefs[i]? = some y0 ∧ sa = bindWrite y0 ∧
      left.length + e.boundRefs.length = (evAccesses kw c st k e).length + i := by
  obtain ⟨lead, shape, reads⟩ := bound_lead c st k e bound (by rw [inside]; simp)
  have get : (lead ++ e.boundRefs.map bindWrite)[left.length]? = some sa := by
    rw [← shape, inside, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  have afterLead : lead.length ≤ left.length := by
    by_cases le : lead.length ≤ left.length
    · exact le
    · rw [List.getElem?_append_left (Nat.lt_of_not_ge le)] at get
      exact (nonread (reads sa (List.mem_of_getElem? get))).elim
  rw [List.getElem?_append_right afterLead, List.getElem?_map] at get
  obtain ⟨y0, hy, eq⟩ := Option.map_eq_some_iff.mp get
  refine ⟨left.length - lead.length, y0, hy, eq.symm, ?_⟩
  rw [shape, List.length_append, List.length_map]
  omega

/-! ## The cases of an access -/

/-- A read keeps every selection. -/
theorem keeps_of_read {d : RowRun C P Ty} {x : RowAccess d} (read : x.access.kind = .read)
    (h : Holder Ty) (w : RowSelection Ty) : x.KeepsPath h w := by
  simp [RowAccess.KeepsPath, keepsPathTests, invEvOf, wordsKept, slotWordsKept, read]

/-- A write of a whole binding of the running activation that has no root
type keeps a selection whose known path takes no referent step, where the
binding is neither the reference's own nor one its location's root reads:
every place the selection holds is typed from its root, so none lies under
the written binding (`untyped_root_apart`). -/
theorem keeps_binding_write {d : RowContext C P Ty} {x : RowAccess d.toRowRun} {h : Holder Ty}
    {w : RowSelection Ty}
    (known : w.Known d.R.tc (d.R.val d.m d.f) d.f.act x.before (d.R.rootTy d.st.frames x.before) d.b h)
    (hd : .deref ∉ w.loc.known.steps) (wf : rangesWellFormed x.before = true)
    {y0 : String} (place : x.access.place = Place.binding d.f.act y0)
    (untyped : d.R.rootTy d.st.frames x.before (.binding d.f.act y0) = none)
    (named : y0 ≠ h.name) (entries : ∀ z, y0 ≠ entryName z)
    (states : ∀ z, w.loc.root = .state z → y0 ≠ z) :
    x.KeepsPath h w := by
  obtain ⟨typedT, typedB⟩ := RowEditAccess.targets_typed (h := h) known.2.1 known.2.2.2.2.1
  have apart := RowEditAccess.untyped_root_apart (w := w) (a := x.access.place)
    (tc := d.R.tc) (s := x.before) (rt := d.R.rootTy d.st.frames x.before)
    (by rw [place]; exact untyped) typedT typedB
  have proper : ∀ q ∈ w.targets, machineRel.properPrefix x.access.place q = false :=
    fun q hq => (apart.1 q hq).1
  have tests : keepsPathTests d.strand (d.m.originOf d.strand) x.access w = true := by
    cases hk : x.access.kind with
    | read => exact RowEditAccess.keeps_read hk _ _ _
    | write => exact RowEditAccess.keeps_write (.inl hk) w _ _ proper apart.2
    | consume =>
      cases hm : x.access.updateTarget with
      | true => exact RowEditAccess.keeps_write (.inr ⟨hk, hm⟩) w _ _ proper apart.2
      | false => exact RowEditAccess.keeps_consume hk hm w _ _ (fun q hq => (apart.1 q hq).2) apart.2
  have whole : x.access.place.path = [] := by rw [place]; rfl
  have binds : RowEdit.bindingsKept d.f.act h.name w.loc.root x.access := by
    refine .inr ⟨fun eq => ?_, ?_⟩
    · rw [place] at eq
      exact named (Root.binding.inj eq).2
    · cases hr : w.loc.root with
      | refParam z =>
        show x.access.place.root ≠ Root.binding d.f.act (entryName z)
        intro eq
        rw [place] at eq
        exact entries z (Root.binding.inj eq).2
      | state z =>
        show x.access.place.root ≠ Root.binding d.f.act z
        intro eq
        rw [place] at eq
        exact states z hr (Root.binding.inj eq).2
      | binding z => exact trivial
      | constant z => exact trivial
  have words := (RowEdit.rowEditKnown (RowEditAccess.lawful d) wf x.advance hd binds tests
    (RowEdit.known_outside known fun _ => rfl) known
    (Or.inr (Or.inl whole))).1
  exact ⟨tests, words, RowEditClass.slot_words_kept (Or.inr (Or.inl whole)) proper apart.2⟩

/-- An access of an event that writes no reference keeps every selection of a
reference that survives it: the event carries the reference
(`carried_of_unwritten`), the induction's witness at the access gives the
judgment's comparison, and the selection's own words are kept by an end
take's entry comparison (`RowPop.keeps_selected`) or the walk of its known
path (`RowEditAccess.Case.keeps_selected`). -/
theorem keeps_unwritten {d : RowContext C P Ty} {x : RowAccess d.toRowRun} {h : Holder Ty}
    {w : RowSelection Ty} (survives : x.SurvivesTo h) (selected : RowSelected d.toRowRun h x.before x.prior w)
    (read : x.access.kind ≠ .read) {pre : List (Ev Ty)} {e : Ev Ty} {sa : SAccess Ty}
    (atEvent : x.atEvent pre e sa) (facts : x.factsAt sa) (nonread : sa.kind ≠ .read)
    (writes : refWrites e = []) :
    x.KeepsPath h w := by
  have known := RowEdit.selected_known selected
  have hd : .deref ∉ w.loc.known.steps := by
    obtain ⟨_, _, _, cut, hm, _⟩ := survives
    exact (RowEdit.witness_resolved (d := d.toRowRun) cut.1 hm selected.member).1
  obtain ⟨G, entry⟩ := d.shares
  have hc := carried_of_unwritten atEvent writes survives
  obtain ⟨post, left, right, events, inside, count⟩ := id atEvent
  obtain ⟨s, prior, boundary⟩ := (rowPrefixCorrespondence C P Ty d).1 pre ⟨e :: post, events.symm⟩
  have atBoundary := boundaries_of (begin_obligations d G) entry pre s prior boundary
  have shared := shared_of_witnesses atBoundary
  by_cases pop : ∃ p dest, e = .pop p dest ∧ sa.kind ≠ .read ∧ sa.place ≠ none
  · obtain ⟨p, dest, rfl, _, place⟩ := pop
    exact RowPop.keeps_selected events boundary shared hc.1 hc.2.2.1 hc.2.1 atEvent facts nonread place
      known hd
  have popOnly : ∀ p dest, e = .pop p dest → sa.kind = .read ∨ sa.place = none := by
    intro p dest he
    by_cases nowhere : sa.place = none
    · exact .inr nowhere
    · exact absurd ⟨p, dest, he, nonread, nowhere⟩ pop
  have le : left.length ≤ (evAccesses d.widths d.context (d.captures pre).input pre.length e).length := by
    rw [inside, List.length_append, List.length_cons]
    omega
  have snap : d.snapshot ((d.captures pre).accesses + left.length) = some x.before := by
    rw [← count]
    exact x.path.storeBefore
  have carried : ∀ h, Passes d pre e left.length h → WitnessedAt d G x.before h :=
    walk (begin_obligations d G) events boundary atBoundary left.length le x.before snap
  rcases carried h (passes_of_carried events hc _) with frozen | ⟨w', hw'⟩
  · exact (RowEdit.known_not_frozen known (fun _ => rfl) frozen).elim
  have mem : sa ∈ evAccesses d.widths d.context (d.captures pre).input pre.length e := by rw [inside]; simp
  exact RowEditAccess.Case.keeps_selected (d := d)
    ⟨pre, e, s, prior, G, x, sa, h, w', boundary, (rowPrefixCorrespondence C P Ty d).2.1 pre s prior boundary,
      atEvent, facts, popOnly, compare_at d facts, select_at events inside count read popOnly carried,
      (fun n q g he => by
        have named : n ∈ refWrites (Ev.atomicBegin n q g) := List.mem_append_right _ (Ev.target_begun n q g)
        rw [← he, writes] at named
        exact (List.not_mem_nil named).elim), shared, hc.1,
      RowEditAccess.answers_of_survives events mem popOnly hc.2.2.1 hc.2.1,
      hc.2.1, (fun m => hc.2.2.2 (List.mem_append_left _ m)), hw'⟩
    read known hd

omit [DecidableEq Ty] in
/-- An event that writes a reference and is no atomic begin binds one. -/
theorem bound_of_writes {e : Ev Ty} (writes : refWrites e ≠ []) (opens : ¬ ∃ n q g, e = .atomicBegin n q g) :
    e.boundRefs ≠ [] := by
  intro empty
  apply writes
  unfold refWrites
  rw [empty]
  cases e with
  | atomicBegin n q g => exact (opens ⟨n, q, g, rfl⟩).elim
  | _ => rfl

/-- A non-read access of an event that binds references writes the whole binding
of a name the event binds, and not that of a reference it leaves unbound. -/
theorem bound_access {d : RowContext C P Ty} {x : RowAccess d.toRowRun} {h : Holder Ty}
    (free : ¬ BindsRoot (.binding d.f.act h.name) x.added)
    {pre : List (Ev Ty)} {e : Ev Ty} {sa : SAccess Ty} (atEvent : x.atEvent pre e sa) (facts : x.factsAt sa)
    (nonread : sa.kind ≠ .read) (bound : e.boundRefs ≠ []) :
    ∃ y0 ∈ e.boundRefs, x.access.place = Place.binding d.f.act y0 ∧ y0 ≠ h.name := by
  obtain ⟨post, left, right, events, inside, count⟩ := id atEvent
  obtain ⟨i, y0, hi, hsa, len⟩ := bound_write_at d.context _ _ e bound inside nonread
  subst hsa
  have matched := facts.2.1
  simp only [accessMatches, Bool.and_eq_true, beq_iff_eq] at matched
  refine ⟨y0, List.mem_of_getElem? hi, ?_, ?_⟩
  · obtain ⟨l, hl, hit⟩ := List.any_eq_true.mp matched.2
    obtain rfl : l = bindingLoc y0 := List.mem_singleton.mp (show l ∈ [bindingLoc y0] from hl)
    have conc := (Bool.and_eq_true_iff.mp hit).1
    simpa [bindingLoc, concretizesB, concretize, formationStore, rootSel, Sel.places, Loc.known] using conc
  · intro eq
    obtain ⟨v, ts, base, src⟩ := d.toRowRun.source_records.1 pre e post events i y0 hi
    obtain ⟨lower, index, record⟩ := RowAccess.sourceAt_parts src
    have stop := accesses_event d.toRowRun pre e
    have ord : (RowEvent.accesses x.prior).length = (RowEvent.accesses v.prior).length := by omega
    apply free
    rw [← eq]
    exact ⟨ts, base, by rw [(RowAccess.same_records x v ord).2]; exact record⟩

/-- An access that is no read leaves the binding of a reference that survives it
unbound by it. -/
theorem binding_kept {d : RowContext C P Ty} {x : RowAccess d.toRowRun} {h : Holder Ty}
    (survives : x.SurvivesTo h) (free : ¬ BindsRoot (.binding d.f.act h.name) x.added)
    (ref : d.b.isRef h.name = true) (read : x.access.kind ≠ .read) :
    x.access.place.root ≠ .binding d.f.act h.name := by
  obtain ⟨pre, e, sa, atEvent⟩ := ((rowPrefixCorrespondence C P Ty d).2.2.1 x).1
  have facts := ((rowPrefixCorrespondence C P Ty d).2.2.1 x).2 pre e sa atEvent
  have nonread : sa.kind ≠ .read := by
    have matched := facts.2.1
    simp only [accessMatches, Bool.and_eq_true, beq_iff_eq] at matched
    rw [← matched.1.1.1]
    exact read
  obtain ⟨post, _, _, events, _⟩ := id atEvent
  by_cases writes : refWrites e = []
  · obtain ⟨s, prior, boundary⟩ := (rowPrefixCorrespondence C P Ty d).1 pre ⟨e :: post, events.symm⟩
    exact reference_kept events boundary atEvent read ref (by rw [writes]; exact List.not_mem_nil)
  by_cases opens : ∃ n q g, e = .atomicBegin n q g
  · obtain ⟨n, q, g, rfl⟩ := opens
    obtain ⟨rfl, rfl, only⟩ := begin_alone (d := d.toRowRun) events
    obtain ⟨y, _, place, binds⟩ := (begin_write d only x read).1
    rw [place]
    intro eq
    have name : y = h.name := (Root.binding.inj eq).2
    exact free (name ▸ binds)
  · obtain ⟨y0, _, place, named⟩ := bound_access free atEvent facts nonread (bound_of_writes writes opens)
    rw [place]
    exact fun eq => named (Root.binding.inj eq).2

/-- An access of an event that writes a reference keeps every selection of a
reference that survives it unbound by it: such an access is the write of a
whole binding with no root type, the binding of a name the event binds, and
not the reference's own. A location rooted at a statement's state is at a
statement binder, which only a begin binds, and at a begin a surviving
reference selects no state (`atomicSources`) or is a binding the begin wrote
before, whose location is at its own state. -/
theorem keeps_written {d : RowContext C P Ty} {x : RowAccess d.toRowRun} {h : Holder Ty}
    {w : RowSelection Ty} (survives : x.SurvivesTo h) (free : ¬ BindsRoot (.binding d.f.act h.name) x.added)
    (selected : RowSelected d.toRowRun h x.before x.prior w) (read : x.access.kind ≠ .read)
    {pre : List (Ev Ty)} {e : Ev Ty} {sa : SAccess Ty} (atEvent : x.atEvent pre e sa) (facts : x.factsAt sa)
    (nonread : sa.kind ≠ .read) (writes : refWrites e ≠ []) :
    x.KeepsPath h w := by
  have known := RowEdit.selected_known selected
  obtain ⟨_, _, _, cut, member', _⟩ := id survives
  have hd : .deref ∉ w.loc.known.steps :=
    (RowEdit.witness_resolved (d := d.toRowRun) cut.1 member' selected.member).1
  have wf : rangesWellFormed x.before = true := (Bool.and_eq_true_iff.mp facts.2.2.2.2.2.1).2
  obtain ⟨post, left, right, events, inside, count⟩ := id atEvent
  have evFacts := RowEditEvents.ev_facts d events
  have entries_of : ∀ {y0 : String} {t : Ty}, d.b.decl? y0 = some (t, .ref) → ∀ z, y0 ≠ entryName z := by
    intro y0 t hdecl z eq
    have none : d.b.decl? (entryName z) = none := evFacts.machine _ (Creation.entry_machine z)
    rw [← eq, hdecl] at none
    cases none
  by_cases opens : ∃ n q g, e = .atomicBegin n q g
  · obtain ⟨n, q, g, rfl⟩ := opens
    obtain ⟨rfl, rfl, only⟩ := begin_alone (d := d.toRowRun) events
    obtain ⟨y0, begun, place, named⟩ := begin_other only free read
    have binders := binder_mem (d := d.toRowRun) only begun
    obtain ⟨t, hdecl⟩ := RowEditEvents.atomic_ref d.toRowRun binders
    by_cases own : h.name ∈ (Ev.atomicBegin n q g).begun
    · refine keeps_binding_write known hd wf place (binder_untyped binders x.before) named (entries_of hdecl)
        fun z hr eq => named (eq.trans ?_)
      have mem := selected.member
      rw [(RowBegins.begin_holder d.context d.input n q g).1 h (begin_output only survives).1 own,
        List.mem_singleton] at mem
      rw [mem] at hr
      exact (SRoot.state.inj hr).symm
    have outside := begin_not_state only survives own read known.1 known.2.1
    obtain ⟨z0, hz0⟩ : ∃ z, z ∈ w.targets ∨ w.held.basePlace = some z := by
      have places := known.2.1
      cases hh : w.held with
      | owned v => rw [hh] at places; cases places
      | ref z =>
        rw [hh] at places
        exact ⟨z, .inl (by rw [← Option.some.inj places]; simp)⟩
      | range b es => exact ⟨b, .inr rfl⟩
    have notState := (knownTyped_rt (rt' := d.R.rootTy d.st.frames x.before) hd wf known.2.2.2.1 outside hz0
      ((RowEdit.known_outside known fun _ => rfl).all z0 hz0) (fun _ _ => rfl)).2
    exact keeps_binding_write known hd wf place (binder_untyped binders x.before) named
      (entries_of hdecl) (fun z hr _ => notState z (by rw [← RowEditAccess.loc_root_known]; exact hr))
  · have bound := bound_of_writes writes opens
    obtain ⟨y0, member, place, named⟩ := bound_access free atEvent facts nonread bound
    obtain ⟨t, hdecl0⟩ := evFacts.refs y0 member
    have hdecl : d.b.decl? y0 = some (t, .ref) := hdecl0
    have untyped := RowEditAccess.rootTy_none d x.before (y := y0) (fun u hu => by rw [hdecl] at hu; cases hu)
    have em : e ∈ d.node.evs := by rw [events]; simp
    have states : ∀ z, w.loc.root = .state z → y0 ≠ z := by
      intro z hr eq
      have atomic := RowBinding.state_root_at (d := d) cut.1 member' known.2.2.1 z
        (by rw [← RowEditAccess.loc_root_known w.loc]; exact hr)
      exact RowBinding.binder_not_atomic (d := d) em member (by rw [eq]; exact atomic)
    exact keeps_binding_write known hd wf place untyped named (entries_of hdecl) states

end

/-! ## The statement -/

/-- Part 5b: if the analysis keeps a reference valid, an access after its
last binding keeps every selection of it (`RowAccess.KeepsPath`). -/
theorem rowInvalidationSound : RowInvalidationSound := by
  intro C P Ty _ _ d x h w _ survives free selected
  by_cases read : x.access.kind = .read
  · exact keeps_of_read read h w
  obtain ⟨pre, e, sa, atEvent⟩ := ((rowPrefixCorrespondence C P Ty d).2.2.1 x).1
  have facts := ((rowPrefixCorrespondence C P Ty d).2.2.1 x).2 pre e sa atEvent
  have nonread : sa.kind ≠ .read := by
    have matched := facts.2.1
    simp only [accessMatches, Bool.and_eq_true, beq_iff_eq] at matched
    rw [← matched.1.1.1]
    exact read
  by_cases writes : refWrites e = []
  · exact keeps_unwritten survives selected read atEvent facts nonread writes
  · exact keeps_written survives free selected read atEvent facts nonread writes

end Kernel.RowInvalidation
