import Whitefoot.ConcurrencyProof.SerialMemberEffect
import Whitefoot.ConcurrencyProof.SerialMemberRebuilt
import Whitefoot.ConcurrencyProof.SerialAbove
import Whitefoot.ConcurrencyProof.SerialOthers

/-!
# A site the running member reaches

The member that runs in an open site reaches a site of its own. Its origin is
longer than those of the level's sites, so both levels execute the inner site in
order. The member above, its starter below and the member's two runs alone then
make the same change (`launched`): the members' first activations are begun and
their frames are pushed.

`member_launch` puts the open site back after it. The starter's store stays
beside that of the run `LevelSite.varied` (`beside_order`), since both begin the
same activations with the arguments of one row. The two machines share what
`LevelShared` names (`like_order`): the row above may read other values from the
member's copy, but it has as many entries and makes the same accesses
(`row_actual`, `launched_accesses`), so it claims the same one-word cells.
-/

namespace Kernel.SerialLaunchMember

open FrameSites (atSite bindings)
open ReplaySteps (rowMachine)

/-! ## A launch in order -/

section launch
variable {P : Type} {m n u w : Machine P} {o z : StrandId} {site : Nat} {f : Frame P} {fs : List (Frame P)}
  {es es' : List (P × List (String × Held))} {next : P} {t t₀ : Strand P}

/-- The machine `u`, whose strand with record `t` has executed the row of its
frame `f`, after the entries `es` of the site the row reaches are executed in
order. -/
def launched (u : Machine P) (t : Strand P) (f : Frame P) (fs : List (Frame P))
    (es : List (P × List (String × Held))) (next : P) : Machine P :=
  ((inOrderMembers (atSite u f.origin) f.origin (u.counts f.origin).sites 0 es).1.emit t.id
      (bindings (inOrderMembers (atSite u f.origin) f.origin (u.counts f.origin).sites 0 es).2 es)).setStrand
    { t with frames := (inOrderMembers (atSite u f.origin) f.origin (u.counts f.origin).sites 0 es).2 ++
        { f with point := next } :: fs }

/-- The frames pushed are the entries' and depend on the machine by the count
of its origin's starts alone. -/
theorem order_frames : ∀ (es : List (P × List (String × Held))) (i : Nat) (u : Machine P),
    (inOrderMembers u o site i es).2 = Launch.column (Launch.childFrame o) (u.counts o).started es
  | [], _, _ => rfl
  | (_, args) :: es, i, u => by
    have rest := order_frames es (i + 1) (inOrderNext u o site i args)
    have count : ((inOrderNext u o site i args).counts o).started = (u.counts o).started + 1 := by
      simp only [inOrderNext, StepWalk.counts_setCounts]
    rw [count] at rest
    rw [inOrderMembers_cons]
    exact congrArg (_ :: ·) rest

theorem site_frames (u : Machine P) (o : StrandId) (es : List (P × List (String × Held))) :
    (inOrderMembers (atSite u o) o site 0 es).2 = Launch.column (Launch.childFrame o) (u.counts o).started es := by
  rw [order_frames]
  simp only [atSite, StepWalk.counts_setCounts]

theorem order_quiet : ∀ (es : List (P × List (String × Held))) (i : Nat) (u : Machine P),
    (inOrderMembers u o site i es).1.trace = u.trace ∧ (inOrderMembers u o site i es).1.record = u.record
  | [], _, _ => ⟨rfl, rfl⟩
  | (_, args) :: es, i, u => order_quiet es (i + 1) (inOrderNext u o site i args)

theorem quiet_bindings (fs : List (Frame P)) (es : List (P × List (String × Held))) :
    ∀ k ∈ bindings fs es, SerialJoins.hostKind k = false := by
  intro k hk
  obtain ⟨⟨_, _, _⟩, _, hk⟩ := List.mem_flatMap.mp hk
  exact SerialLike.quiet_bind _ _ k hk

theorem launched_store (u : Machine P) (t : Strand P) :
    (launched u t f fs es next).store =
      (inOrderMembers (atSite u f.origin) f.origin (u.counts f.origin).sites 0 es).1.store :=
  FrameStep.emit_store _ _ _

theorem launched_strands (u : Machine P) (t : Strand P) (z : StrandId) :
    ((inOrderMembers (atSite u f.origin) f.origin (u.counts f.origin).sites 0 es).1.emit t.id
      (bindings (inOrderMembers (atSite u f.origin) f.origin (u.counts f.origin).sites 0 es).2 es)).strand? z =
      u.strand? z :=
  ReplayControl.strand?_congr
    ((Machine.emit_strands _ _ _).trans (OwnStep.inOrderMembers_strands _ _ _ _ _)) z

theorem launched_trace (u : Machine P) (t : Strand P) :
    (launched u t f fs es next).trace =
      ((inOrderMembers (atSite u f.origin) f.origin (u.counts f.origin).sites 0 es).1.emit t.id
        (bindings (inOrderMembers (atSite u f.origin) f.origin (u.counts f.origin).sites 0 es).2 es)).trace :=
  rfl

theorem launched_self (id : t.id = z) (look : u.strand? z = some t₀) :
    (launched u t f fs es next).strand? z =
      some { t with frames := Launch.column (Launch.childFrame f.origin) (u.counts f.origin).started es ++
        { f with point := next } :: fs } := by
  refine (FrameStep.strand?_setStrand_self (st := { t with
    frames := (inOrderMembers (atSite u f.origin) f.origin (u.counts f.origin).sites 0 es).2 ++
      { f with point := next } :: fs })
    _ id ((launched_strands (f := f) (es := es) u t z).trans look)).trans ?_
  rw [site_frames]

theorem launched_other (ne : z ≠ t.id) : (launched u t f fs es next).strand? z = u.strand? z :=
  (FrameStep.strand?_setStrand_other (st := { t with
    frames := (inOrderMembers (atSite u f.origin) f.origin (u.counts f.origin).sites 0 es).2 ++
      { f with point := next } :: fs })
    _ ne).trans (launched_strands (f := f) (es := es) u t z)

/-! ## The accesses a launch's step makes -/

def accessOf : EvKind → Option Access
  | .access a => some a
  | _ => none

theorem accessOf_some {k : EvKind} {a : Access} (eq : accessOf k = some a) : k = .access a := by
  cases k with
  | access b => exact congrArg EvKind.access (Option.some.inj eq)
  | _ => cases eq

theorem mem_accesses {es : List Event} {a : Access} :
    a ∈ (es.map (·.kind)).filterMap accessOf ↔ ∃ ev ∈ es, ev.kind = .access a := by
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨k, hk, eq⟩
    obtain ⟨ev, he, rfl⟩ := List.mem_map.mp hk
    exact ⟨ev, he, accessOf_some eq⟩
  · rintro ⟨ev, he, eq⟩
    exact ⟨ev.kind, List.mem_map.mpr ⟨ev, he, rfl⟩, by rw [eq]; rfl⟩

theorem row_accesses : ∀ evs : List RowEvent,
    (evs.map RowEvent.toEvKind).filterMap accessOf = RowEvent.accesses evs
  | [] => rfl
  | .access a _ :: evs => congrArg (a :: ·) (row_accesses evs)
  | .refBind _ _ _ :: evs => row_accesses evs

theorem bindings_accesses (fs : List (Frame P)) (es : List (P × List (String × Held))) :
    (bindings fs es).filterMap accessOf = [] := by
  have bound : ∀ (act : ActId) (args : List (String × Held)), ∀ k ∈ bindEvents act args, accessOf k = none := by
    intro act args k hk
    obtain ⟨⟨_, v⟩, _, eq⟩ := List.mem_filterMap.mp hk
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp eq
    rfl
  rw [List.filterMap_eq_nil_iff]
  intro k hk
  obtain ⟨⟨_, _, _⟩, _, hk⟩ := List.mem_flatMap.mp hk
  exact bound _ _ k hk

/-- The accesses of the step are those of its row, in order. -/
theorem launched_accesses {store : Store} {evs : List RowEvent} {e : List Effect} (record : u.record = true) :
    ((stepEvents u (commit (launched (rowMachine u z store evs) t f fs es next) e)).map (·.kind)).filterMap
      accessOf = RowEvent.accesses evs := by
  obtain ⟨os, eq⟩ := FrameReads.noteClaims_objects (RowEvent.accesses evs)
    (({ u with store } : Machine P).emit z (evs.map RowEvent.toEvKind))
  have row : rowMachine u z store evs =
      { ({ u with store } : Machine P).emit z (evs.map RowEvent.toEvKind) with objects := os } := eq
  have first : (rowMachine u z store evs).trace.toList =
      u.trace.toList ++ FrameStep.emitted ({ u with store } : Machine P) z (evs.map RowEvent.toEvKind) := by
    rw [row, FrameStep.emit_eq ({ u with store } : Machine P) z _ record]
    exact FrameStep.trace_toList_append _ _
  have recordR : (rowMachine u z store evs).record = true := by
    rw [row]
    exact (Machine.emit_record _ _ _).trans record
  generalize rowMachine u z store evs = r at first recordR ⊢
  have order := order_quiet (o := f.origin) (site := (r.counts f.origin).sites) es 0 (atSite r f.origin)
  have whole : (launched r t f fs es next).trace.toList = r.trace.toList ++
      FrameStep.emitted (inOrderMembers (atSite r f.origin) f.origin (r.counts f.origin).sites 0 es).1 t.id
        (bindings (inOrderMembers (atSite r f.origin) f.origin (r.counts f.origin).sites 0 es).2 es) := by
    rw [launched_trace, FrameStep.emit_eq _ _ _ (order.2.trans recordR)]
    exact (FrameStep.trace_toList_append _ _).trans (congrArg (fun tr : Array Event => tr.toList ++ _) order.1)
  have events : stepEvents u (commit (launched r t f fs es next) e) =
      FrameStep.emitted ({ u with store } : Machine P) z (evs.map RowEvent.toEvKind) ++
        FrameStep.emitted (inOrderMembers (atSite r f.origin) f.origin (r.counts f.origin).sites 0 es).1 t.id
          (bindings (inOrderMembers (atSite r f.origin) f.origin (r.counts f.origin).sites 0 es).2 es) := by
    show (launched r t f fs es next).trace.toList.drop u.trace.size = _
    rw [whole, first, List.append_assoc, ← Array.length_toList, List.drop_left]
  rw [events, List.map_append, FrameReads.emitted_kinds, FrameReads.emitted_kinds, List.filterMap_append,
    row_accesses, bindings_accesses, List.append_nil]

/-- An access that names no one-word cell counts no claim. -/
theorem note_none {a : Access} (off : ∀ i, a.place.root ≠ .word i) (u : Machine P) : u.noteClaims [a] = u := by
  obtain ⟨kind, ⟨r, l⟩, claim, target⟩ := a
  cases claim <;> cases r <;> first | rfl | exact (off _ rfl).elim

/-- No cell of the site is a one-word cell, so the row claims the same cells
with each copy read as its cell. -/
theorem note_onStack {b : MemberSite P} (cells : ∀ cl ∈ b.cells, ∀ i, (b.starter.reached cl.cell).root ≠ .word i) :
    ∀ evs : List RowEvent, (∀ a ∈ RowEvent.accesses evs, ReplayKeep.OnSite b z a.place) → ∀ u : Machine P,
      u.noteClaims (RowEvent.accesses (evs.map (RowEvent.onStack b z))) = u.noteClaims (RowEvent.accesses evs)
  | [], _, _ => rfl
  | .refBind _ _ _ :: evs, sites, u => note_onStack cells evs sites u
  | .access a _ :: evs, sites, u => by
    have rest := note_onStack cells evs (fun y hy => sites y (List.mem_cons_of_mem _ hy))
    have one : u.noteClaims [({ a with place := b.onStack z a.place } : Access)] = u.noteClaims [a] := by
      rcases ReplayKeep.placeCases (sites a List.mem_cons_self) with ⟨i, cl, hi, at', stack⟩ | ⟨_, stack⟩
      · refine (note_none (fun w root => ?_) u).trans (note_none (fun w root => ?_) u).symm
        · have root : (b.onStack z a.place).root = .word w := root
          exact cells cl (List.mem_of_getElem? hi) w ((congrArg Place.root stack).symm.trans root)
        · have root : (copyPlace (z, 0) i).root = .word w := (congrArg Place.root at').symm.trans root
          cases root
      · exact congrArg (fun p => u.noteClaims [({ a with place := p } : Access)]) stack
    show u.noteClaims (({ a with place := b.onStack z a.place } : Access) ::
        RowEvent.accesses (evs.map (RowEvent.onStack b z))) = u.noteClaims (a :: RowEvent.accesses evs)
    refine (FrameStep.noteClaims_cons u _ _).trans ((rest _).trans ?_)
    rw [one]
    exact (FrameStep.noteClaims_cons u a _).symm

/-! ## Two machines that launch in order -/

section like
open SerialLike
variable {G : StrandId → Bool} {L : Nat} {S : StrandId}

/-- The machines share the same after they execute as many entries in order,
where no root and no record is compared. -/
theorem like_order : ∀ (es' es : List (P × List (String × Held))) (i : Nat) (u w : Machine P),
    es'.length = es.length → Like (fun _ => False) (fun _ => False) G L S u w →
      Like (fun _ => False) (fun _ => False) G L S (inOrderMembers u o site i es').1 (inOrderMembers w o site i es).1
  | [], [], _, _, _, _, h => h
  | [], _ :: _, _, _, _, len, _ => by simp at len
  | _ :: _, [], _, _, _, len, _ => by simp at len
  | (_, args') :: es', (_, args) :: es, i, u, w, len, h => by
    have begun := ((h.store (s := bindArgs u.store (o ++ [(w.counts o).started], 0) args')
      (t := bindArgs w.store (o ++ [(w.counts o).started], 0) args) (fun _ no => no.elim) fun _ no => no.elim).key
        (o ++ [(w.counts o).started]) { origin := o, site, index := i, taken := false } fun t => by cases t).setCounts
          o { w.counts o with started := (w.counts o).started + 1 }
    simp only [inOrderMembers, h.counts]
    exact like_order es' es (i + 1) _ _ (Nat.succ.inj len) begun

/-- Two strands' events that are not the host's leave the machines alike. -/
theorem like_quiet {Z : Root → Prop} {K : StrandId → Prop} (h : Like Z K G L S u w) (y z : StrandId)
    {ks ks' : List EvKind} (q : ∀ k ∈ ks, SerialJoins.hostKind k = false)
    (q' : ∀ k ∈ ks', SerialJoins.hostKind k = false) : Like Z K G L S (u.emit y ks) (w.emit z ks') := by
  have left := (SerialJoins.changed_emit (fun _ => False) u y q).history
  have right := (SerialJoins.changed_emit (fun _ => False) w z q').history
  rw [FrameStep.emit_eq u y ks h.recordL] at left ⊢
  rw [FrameStep.emit_eq w z ks' h.recordR] at right ⊢
  exact h.trace ((congrArg (·.map Event.proj) left).trans
    (h.history.trans (congrArg (·.map Event.proj) right).symm))

theorem quiet_row (evs : List RowEvent) : ∀ k ∈ evs.map RowEvent.toEvKind, SerialJoins.hostKind k = false := by
  intro k hk
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hk
  cases e <;> rfl

/-- What the machines share after each launches as many entries in order. -/
theorem like_launched (h : Like (fun _ => False) (fun _ => False) G L S u w) (len : es'.length = es.length)
    (t t' : Strand P) (fs' : List (Frame P)) (next' : P) (e : List Effect) :
    (commit (launched u t f fs es' next) e).LevelShared (commit (launched w t' f fs' es next') e) ∧
      ∀ x, x ∈ (launched u t f fs es' next).members ↔ x ∈ (launched w t' f fs' es next').members.map
        fun (y, k) => (y, { k with taken := k.taken && k.origin.length != L }) := by
  have base : Like (fun _ => False) (fun _ => False) G L S (atSite u f.origin) (atSite w f.origin) := by
    unfold atSite
    rw [h.counts]
    exact h.setCounts _ _
  have order : Like (fun _ => False) (fun _ => False) G L S
      (inOrderMembers (atSite u f.origin) f.origin (u.counts f.origin).sites 0 es').1
      (inOrderMembers (atSite w f.origin) f.origin (w.counts f.origin).sites 0 es).1 := by
    rw [h.counts]
    exact like_order es' es 0 _ _ len base
  have all := like_quiet order t.id t'.id
    (quiet_bindings (inOrderMembers (atSite u f.origin) f.origin (u.counts f.origin).sites 0 es').2 es')
    (quiet_bindings (inOrderMembers (atSite w f.origin) f.origin (w.counts f.origin).sites 0 es).2 es)
  exact ⟨⟨all.objects, all.walks, all.counts, all.history, all.ended, ⟨congrArg (· + e.count .shared) all.taken.1,
    congrArg (· + e.count .host) all.taken.2.1, congrArg (· + e.count .ending) all.taken.2.2⟩,
    all.recordL.trans all.recordR.symm⟩, all.members⟩

end like

/-! ## The stores beside each other -/

section beside
variable {b : MemberSite P} {base s s' : Store} {log : List Access} {freed freed' : Root → Prop}

theorem beside_iff {acts acts' : ActId → Prop} (ha : ∀ a, acts a ↔ acts' a) (hf : ∀ r, freed r ↔ freed' r)
    (S : b.Beside z base acts log freed s s') : b.Beside z base acts' log freed' s s' := by
  obtain rfl : acts = acts' := funext fun a => propext (ha a)
  obtain rfl : freed = freed' := funext fun r => propext (hf r)
  exact S

/-- An activation the origin has not started has no binding. -/
theorem fresh_root (inv : FrameStep.Inv u) {j : Nat} (le : (u.counts o).started ≤ j) (name : String) :
    u.store.root? (.binding (o ++ [j], 0) name) = none := by
  cases found : u.store.root? (.binding (o ++ [j], 0) name) with
  | none => rfl
  | some _ =>
    exact absurd (inv.bound _ name (by rw [found]; rfl)) (FrameSites.fresh_absent inv ⟨j, le, rfl⟩).2

/-- The stores stay beside each other where both execute one site's entries in
order, the activations begun counting as the member's. -/
theorem beside_order (under : z <+: o) : ∀ (es : List (P × List (String × Held))) (i : Nat) (u w : Machine P)
    (acts : ActId → Prop), u.counts o = w.counts o → SerialBeside.Near b z acts →
    (∀ y ∈ log, ReplayKeep.OnSite b z y.place) →
    (∀ j name, (u.counts o).started ≤ j → w.store.root? (.binding (o ++ [j], 0) name) = none ∧
      u.store.root? (.binding (o ++ [j], 0) name) = none) →
    b.Beside z base acts log freed u.store w.store →
      b.Beside z base (fun a => acts a ∨ ∃ g ∈ (inOrderMembers u o site i es).2, a = g.act) log freed
        (inOrderMembers u o site i es).1.store (inOrderMembers w o site i es).1.store
  | [], _, _, _, _, _, _, _, _, S =>
    beside_iff (fun _ => ⟨.inl, fun h => h.resolve_right fun ⟨_, hg, _⟩ => List.not_mem_nil hg⟩) (fun _ => Iff.rfl) S
  | (_, args) :: es, i, u, w, acts, count, near, sites, fresh, S => by
    have first : ((o ++ [(u.counts o).started], 0) : ActId) ≠ (z, 0) := by
      intro eq
      have same : o ++ [(u.counts o).started] = z := (Prod.mk.inj eq).1
      have le := Lineage.lengthLe under
      rw [← same, List.length_append, List.length_singleton] at le
      omega
    have below : z <+: o ++ [(u.counts o).started] := under.trans (List.prefix_append _ _)
    have begun := S.begin (act := (o ++ [(u.counts o).started], 0)) (args := args) near sites first below
      fun name => fresh _ name (Nat.le_refl _)
    have near' : SerialBeside.Near b z fun a => acts a ∨ a = (o ++ [(u.counts o).started], 0) :=
      ⟨near.apart, near.cells, fun a ha => ha.elim (near.under a) fun eq => by rw [eq]; exact below⟩
    have started : ((inOrderNext u o site i args).counts o).started = (u.counts o).started + 1 := by
      simp only [inOrderNext, StepWalk.counts_setCounts]
    have counts : (inOrderNext u o site i args).counts o =
        (inOrderNext w o site i args).counts o := by
      simp only [inOrderNext, StepWalk.counts_setCounts, count]
    have stores : b.Beside z base (fun a => acts a ∨ a = (o ++ [(u.counts o).started], 0)) log freed
        (inOrderNext u o site i args).store (inOrderNext w o site i args).store := by
      show b.Beside z base _ log freed (bindArgs u.store (o ++ [(u.counts o).started], 0) args)
        (bindArgs w.store (o ++ [(w.counts o).started], 0) args)
      rw [← count]
      exact begun
    have rest := beside_order under es (i + 1) _ _ _ counts near' sites (fun j name le => by
      rw [started] at le
      have old := fresh j name (Nat.le_of_succ_le le)
      have ne : ∀ (k : Nat) (x : String), k < j → Root.binding (o ++ [j], 0) name ≠ .binding (o ++ [k], 0) x := by
        intro k x lt eq
        have same : o ++ [j] = o ++ [k] := (Prod.mk.inj (Root.binding.inj eq).1).1
        have same : j = k := (Lineage.sameEdge same).2
        omega
      exact ⟨(PlaceFrame.bind_root w.store (o ++ [(w.counts o).started], 0) args _
          fun x => ne _ x (by rw [← count]; exact le)).trans old.1,
        (PlaceFrame.bind_root u.store (o ++ [(u.counts o).started], 0) args _ fun x => ne _ x le).trans old.2⟩)
      stores
    rw [inOrderMembers_cons, inOrderMembers_cons]
    refine beside_iff (fun a => ?_) (fun _ => Iff.rfl) rest
    constructor
    · rintro ((h | h) | ⟨g, hg, h⟩)
      · exact .inl h
      · exact .inr ⟨_, List.mem_cons_self, h⟩
      · exact .inr ⟨g, List.mem_cons_of_mem _ hg, h⟩
    · rintro (h | ⟨g, hg, h⟩)
      · exact .inl (.inl h)
      · rcases List.mem_cons.mp hg with rfl | hg
        · exact .inl (.inr h)
        · exact .inr ⟨g, hg, h⟩

end beside

/-- Frames pushed over a strand's own begin the pushed activations. -/
theorem pushed_activations {x x' : Strand P} {g : Frame P} {added : List (Frame P)} (frames : x.frames = f :: fs)
    (frames' : x'.frames = added ++ g :: fs) (act : g.act = f.act) (pending : x'.pending = x.pending) (a : ActId) :
    (a ∈ x.activations ∨ ∃ r ∈ added, a = r.act) ↔ (a ∈ x.activations ∨ a ∈ x'.activations) := by
  have new : a ∈ x'.activations ↔ (∃ r ∈ added, a = r.act) ∨ a ∈ x.activations := by
    unfold Strand.activations
    rw [frames, frames', pending, List.map_append, List.map_cons, List.map_cons, act, List.append_assoc,
      List.mem_append, List.mem_map]
    exact or_congr ⟨fun ⟨r, hr, eq⟩ => ⟨r, hr, eq.symm⟩, fun ⟨r, hr, eq⟩ => ⟨r, hr, eq.symm⟩⟩ Iff.rfl
  rw [new]
  exact ⟨fun h => h.elim .inl fun r => .inr (.inl r), fun h => h.elim .inl fun r => r.elim .inr .inl⟩

theorem bare_of {y : Strand P} {a b : List (Frame P)} {p : List Pending} {k : Nat} (frames : a = b)
    (pending : y.pending = p) :
    ({ y with steps := k, frames := a } : Strand P).bare =
      ({ y with frames := b, pending := p } : Strand P).bare := by
  subst frames pending
  rfl

end launch

/-! ## The running member -/

section member
open SerialSites SerialMember SerialMemberStart SerialMemberStep SerialMemberTwin

variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {T : Place → Owned → Prop} {L : Nat}
  {m n n' : Machine P} {os : List (LevelSite P)} {o : LevelSite P} {x y st : Strand P} {later : List (Strand P)}
  {k : MemberKey}

/-- The run from the launch executes the member's row with the same events and
control: every place it accesses holds the same in both. -/
theorem row_actual (h : Runner c env J T L n os o x st k) (first : (o.split n).2 = x :: later)
    {f : Frame P} {fs : List (Frame P)} (empty : x.pending = []) (frames : x.frames = f :: fs)
    {above : Store} {evs : List RowEvent} {ctl : Control P}
    (row : execRow x.reach (Code.rowAt c f.point f.act) n.store [] = .ok above evs ctl) :
    ∃ (t : Strand P) (store : Store), o.actual.strand? x.id = some t ∧ t.pending = [] ∧ t.mode = .run ∧
      t.frames = f :: fs ∧ x.id <+: f.origin ∧ FrameStep.Inv o.actual ∧
      execRow t.reach (Code.rowAt c f.point f.act) o.actual.store [] = .ok store evs ctl := by
  obtain ⟨_, _, mf⟩ := SerialMemberStart.facts h
  obtain ⟨t, look, control, _⟩ := h.position.control
  obtain ⟨valid, unended, _, _, safe, rows⟩ := Launch.pause mf h.position h.stage.live
  obtain ⟨framesE, completed, reach, _, _, _, mode, _⟩ := id control
  have emptyT := none_owed control empty
  have framesT : t.frames = f :: fs := framesE.symm.trans frames
  have active : t.completed = false := completed.symm.trans h.live
  obtain ⟨store, evsA, ctlA, a₁, goes, step, needs⟩ :=
    Launch.soloStep valid unended look active emptyT mode framesT safe rows
  have rowA := goes.row
  have solo := ReplaySides.soloFacts mf h.position.birth h.stage.live h.position.alone
  obtain ⟨_, _, _, access, _⟩ := twin_step h first step
  obtain ⟨_, _, _, _, _, rowA', _, _, seen⟩ := row_events solo.frame step look active emptyT mode framesT
  rw [rowA] at rowA'
  injection rowA' with _ eqE _
  subst eqE
  obtain ⟨sameC, sameE⟩ := row_same o.site (solo.names t f fs store evsA ctlA look mode emptyT framesT rowA)
    (by rw [← reach]; exact row) fun a ha => by
      obtain ⟨i, ev, le, found, kind⟩ := seen a ha
      obtain ⟨_, _, defined, _⟩ := row_defined rowA a ha
      have shape := kind_shape defined
      exact StorePut.agrees_symm (event_facts h frames look control step access rowA needs le found kind shape.1
        shape.2 fun j root => by rw [reach]; exact SerialSites.row_held rowA a ha j root).2.2.2
  rw [sameC, sameE] at rowA
  exact ⟨t, store, look, emptyT, mode, framesT,
    ((PendingStep.soloRecord h.position.birth h.position.alone look).origins f
      (by rw [framesT]; exact List.mem_cons_self)).1, solo.frame, rowA⟩

/-- A run alone executes the site its row reaches in order. -/
theorem solo_launch {u u' : Machine P} {z : StrandId} {t : Strand P} {f : Frame P} {fs : List (Frame P)}
    {store : Store} {evs : List RowEvent} {es : List (P × List (String × Held))} {cells : List Cell} {next : P}
    (step : stepBy c env.solo u z = some u') (look : u.strand? z = some t) (empty : t.pending = [])
    (mode : t.mode = .run) (frames : t.frames = f :: fs)
    (row : execRow t.reach (Code.rowAt c f.point f.act) u.store [] = .ok store evs (.overlap es cells next)) :
    ∃ e, u' = commit (launched (rowMachine u t.id store evs) { t with steps := t.steps + 1 } f fs es next) e := by
  obtain ⟨_, e, made, done⟩ := ReplaySteps.rowNextOf step look empty mode frames row
  have shape := (FrameSites.inOrder_shape (by exact Bool.false_ne_true)).symm.trans made
  exact ⟨e, done.trans (congrArg (commit · e) (StrandStep.next.inj shape).1.symm)⟩

/-- The two machines share what `LevelShared` names and have the members of the
level's sites as executed in order. No root and no record is compared. -/
theorem like_running (h : Runner c env J T L n os o x st k) (run : m.Running c env T L n os o x later y) :
    SerialLike.Like (fun _ => False) (fun _ => False) (n.levelMember L) L x.id m n where
  recordL := (FrameStep.inv_reaches run.pair.inside.reaches (FrameStep.inv_start c)).record
  recordR := (FrameStep.inv_reaches run.pair.outside.reaches (FrameStep.inv_start c)).record
  ended := run.pair.related.1.ended
  taken := run.pair.related.1.taken
  objects := run.pair.related.1.objects
  walks := run.pair.related.1.walks
  counts := run.pair.related.1.counts
  history := run.pair.related.1.history
  roots := fun _ no => no.elim
  live := fun _ no => no.elim
  strands := fun _ no => no.elim
  gone := run.holds.gone
  members := run.holds.members
  level := fun _ => rfl
  here := by rw [h.look]; rfl

theorem launch_control {ctl : Control P} (kind : ctl.serialKind = .launch) :
    ∃ es cells next, ctl = .overlap es cells next := by
  cases ctl <;> cases kind
  exact ⟨_, _, _, rfl⟩

/-- The running member's step that reaches a site is its starter's step below,
and the open site is put back after it. -/
theorem member_launch (faithful : ChoiceFaithful (P := P) c env J T) (run : m.Running c env T L n os o x later y)
    (early : ¬ AfterIncomplete n (n.originOf x.id)) (kind : serialKind c n (.strand x.id) = .launch)
    (step : stepAt c (env.below (L + 1)) n (.strand x.id) = some n') :
    ¬ AfterIncomplete m (m.originOf ((StepSource.strand x.id).under L n).concerns) ∧
      ∃ m', stepAt c (env.below L) m ((StepSource.strand x.id).under L n) = some m' ∧
        LevelRelated c env T L m' n' := by
  obtain ⟨st, k, h⟩ := runner faithful run
  have b := running_between faithful run
  obtain ⟨empty, mode, f, fs, above, evs, es, cells, next, frames, row⟩ := SerialAbove.kind_launch kind h.look
  obtain ⟨⟨member, starter, _, _, layer⟩, framesY, ⟨modeY, pendingY, liveY⟩, _⟩ :=
    memberStands C P Q c env J T L m n os o x later y faithful run
  obtain ⟨v, alone, evs', ctl', lookV, emptyV, framesV, _, rowV, _, sameKind, _, _, known⟩ :=
    row_known h b run.listed run.first layer empty frames row
  obtain ⟨_, _, below, _, _, lookV', _, _, _, rowV', rowM, _, beside⟩ :=
    memberRowLowers C P Q c env J T L m n os o x later y f fs above evs _ faithful run empty mode frames row
  obtain rfl := Option.some.inj (lookV.symm.trans lookV')
  rw [rowV] at rowV'
  injection rowV' with eqS eqE eqC
  subst eqS eqE eqC
  obtain ⟨es', cells', next', rfl⟩ := launch_control sameKind
  obtain ⟨t, storeA, lookA, emptyA, modeA, framesA, under, invA, rowA⟩ :=
    row_actual h run.first empty frames row
  -- Both levels execute the inner site in order.
  have long : L + 1 ≤ f.origin.length := by
    obtain ⟨i, edge⟩ := h.waiter.members _ h.listed
    have le := Lineage.lengthLe under
    rw [edge, List.length_append, h.waiter.level, List.length_singleton] at le
    exact le
  have inner : ∀ M, M ≤ L + 1 → ∀ s, ¬ (env.below M).overlap f.origin s = true := by
    intro M le s yes
    have yes : (env.overlap f.origin s && decide (f.origin.length < M)) = true := yes
    have short := of_decide_eq_true (Bool.and_eq_true_iff.mp yes).2
    omega
  have source : (StepSource.strand x.id).under L n = .strand o.site.starter.id := by
    simp [StepSource.under, member, h.look, starter]
  obtain ⟨_, late, room, turns⟩ := serialTurnKept C P Q c env J T L m n (.strand x.id) faithful run.pair
    (fun _ eq => by cases eq)
    ⟨x, h.look, h.live, fun _ _ _ joins _ => by rw [mode] at joins; cases joins⟩ early
  have rawN : stepStrand c (env.below (L + 1)) n x.id =
      .next (launched (rowMachine n x.id above evs) { x with steps := x.steps + 1 } f fs es next)
        (((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared) :=
    (stepStrand_row run.unended h.look h.live room.1 empty mode).trans
      ((SerialLower.rowStep_of (st := { x with steps := x.steps + 1 }) frames row).trans
        (FrameSites.inOrder_shape (inner _ (Nat.le_refl _) _)))
  have framesM : y.frames =
      f :: (fs ++ later.flatMap (·.frames) ++ (Strand.goto o.site.starter o.site.next).frames) := by
    rw [framesY, frames]
    rfl
  have rawM : stepStrand c (env.below L) m o.site.starter.id =
      .next (launched (rowMachine m y.id below (evs'.map (RowEvent.onStack o.site x.id)))
        { y with steps := y.steps + 1 } f
        (fs ++ later.flatMap (·.frames) ++ (Strand.goto o.site.starter o.site.next).frames) es' next')
        (((RowEvent.accesses (evs'.map (RowEvent.onStack o.site x.id))).filter Access.shared).map
          fun _ => Effect.shared) :=
    (stepStrand_row (run.pair.related.1.ended.1.trans run.unended) run.starter liveY room.2
      (by rw [pendingY, empty]; rfl) (modeY.trans mode)).trans
      ((SerialLower.rowStep_of (st := { y with steps := y.steps + 1 }) framesM rowM).trans
        (FrameSites.inOrder_shape (inner _ (Nat.le_succ _) _)))
  obtain ⟨_, same⟩ := memberEffect C P Q c env J T L m n _ x.id _ faithful run.pair member early rawN
  rw [source] at late turns same ⊢
  have effects := (StrandStep.next.inj (rawM.symm.trans same)).2
  obtain ⟨n₁, e, ok, turn, rfl⟩ := FrameSample.stepAt_next step
  obtain ⟨rfl, rfl⟩ := StrandStep.next.inj (rawN.symm.trans ok)
  rw [effects] at rawM
  have stepM := FrameSample.stepAt_of rawM ((turns _).trans turn)
  -- The two runs alone take the same step.
  obtain ⟨x', a₁, v₁, a, w, now, goes, ⟨_, _, pos⟩, _⟩ :=
    memberRunsExtend C P Q c env J T L m n _ os o x later y faithful run step
  have rests : ¬ n.OwesCleanup x.id := by
    rintro ⟨s, q, rest, look, owes, _⟩
    rw [Option.some.inj (h.look.symm.trans look), owes] at empty
    cases empty
  obtain ⟨_, moveA, moveV⟩ := goes.matched.resolve_left fun owes => rests owes.1
  obtain ⟨_, _, _, _, invV, _⟩ := twin_step h run.first moveA
  have modeV : v.mode = .run := by
    rw [Option.some.inj (lookV.symm.trans (h.twin.strand.trans lookA))]
    exact modeA
  obtain ⟨eA, madeA⟩ := solo_launch moveA lookA emptyA modeA framesA rowA
  obtain ⟨eV, madeV⟩ := solo_launch moveV lookV emptyV modeV (framesV.trans frames) rowV
  have logs : ∀ y, y ∈ RowEvent.accesses evs' ↔ ∃ ev ∈ stepEvents o.varied v₁, ev.kind = .access y := by
    intro y
    rw [← mem_accesses, madeV, launched_accesses invV.record]
  have claims : RowEvent.accesses evs' = RowEvent.accesses evs := by
    have events : stepEvents o.varied v₁ = stepEvents o.actual a₁ := by
      unfold stepEvents
      rw [h.twin.trace, goes.beside.2]
    rw [madeV, madeA] at events
    exact (launched_accesses invV.record).symm.trans
      ((congrArg (fun l : List Event => (l.map (·.kind)).filterMap accessOf) events).trans
        (launched_accesses invA.record))
  -- The records the step leaves.
  have selfN := launched_self (u := rowMachine n x.id above evs) (t := { x with steps := x.steps + 1 }) (f := f)
    (fs := fs) (es := es) (next := next) rfl
    ((ReplayControl.strand?_congr (ReplaySteps.rowMachine_strands n x.id above evs) x.id).trans h.look)
  have selfV := launched_self (u := rowMachine o.varied v.id alone evs') (t := { v with steps := v.steps + 1 })
    (f := f) (fs := fs) (es := es') (next := next')
    (show v.id = x.id from ReplaySteps.foundId lookV)
    ((ReplayControl.strand?_congr (ReplaySteps.rowMachine_strands o.varied v.id alone evs') x.id).trans lookV)
  have selfM := launched_self (u := rowMachine m y.id below (evs'.map (RowEvent.onStack o.site x.id)))
    (t := { y with steps := y.steps + 1 }) (f := f)
    (fs := fs ++ later.flatMap (·.frames) ++ (Strand.goto o.site.starter o.site.next).frames) (es := es')
    (next := next') (show y.id = o.site.starter.id from ReplaySteps.foundId run.starter)
    ((ReplayControl.strand?_congr (ReplaySteps.rowMachine_strands m y.id below _) o.site.starter.id).trans
      run.starter)
  have nowV := (congrArg (fun r : Machine P => r.strand? x.id) madeV).trans selfV
  have last : w = v₁ := by
    have still : ¬ v₁.OwesCleanup x.id := by
      rintro ⟨s, q, rest, look, owes, _⟩
      rw [← Option.some.inj (nowV.symm.trans look)] at owes
      exact absurd (owes.symm.trans emptyV) (List.cons_ne_nil _ _)
    cases goes.cleaned.2 with
    | refl => rfl
    | step _ _ _ owes _ _ => exact absurd owes still
  obtain rfl := Option.some.inj (now.symm.trans selfN)
  have pushed : Launch.column (Launch.childFrame f.origin) ((rowMachine n x.id above evs).counts f.origin).started es ++
        { f with point := next } :: fs =
      Launch.column (Launch.childFrame f.origin)
        ((rowMachine o.varied v.id alone evs').counts f.origin).started es' ++ { f with point := next' } :: fs := by
    obtain ⟨s, look, control, _⟩ := pos.control
    have after := goes.after.1
    rw [last] at after
    exact control.1.trans (congrArg Strand.frames (Option.some.inj (look.symm.trans (after.symm.trans nowV))))
  have size : es'.length = es.length := by
    have sizes := congrArg List.length pushed
    rw [List.length_append, List.length_append, Launch.columnSize, Launch.columnSize, List.length_cons,
      List.length_cons] at sizes
    omega
  have counts : (rowMachine m y.id below (evs'.map (RowEvent.onStack o.site x.id))).counts f.origin =
      (rowMachine o.varied v.id alone evs').counts f.origin := by
    have origins : o.varied.counts f.origin = o.actual.counts f.origin := by
      unfold Machine.counts
      rw [h.twin.origins]
    rw [ReplaySteps.rowMachine_counts, ReplaySteps.rowMachine_counts, origins]
    exact (run.pair.related.1.counts _).trans (h.position.counts _ under)
  -- The stores are beside each other.
  have invM : FrameStep.Inv (rowMachine m y.id below (evs'.map (RowEvent.onStack o.site x.id))) :=
    (FrameStep.Rel.row (s := y.id)
      (FrameStep.Rel.refl (FrameStep.inv_reaches run.pair.inside.reaches (FrameStep.inv_start c))) rowM).now
  have invR : FrameStep.Inv (rowMachine o.varied v.id alone evs') :=
    (FrameStep.Rel.row (s := v.id) (FrameStep.Rel.refl invV) rowV).now
  have placed := beside_order (site := ((rowMachine o.varied v.id alone evs').counts f.origin).sites) under es' 0
    (atSite (rowMachine m y.id below (evs'.map (RowEvent.onStack o.site x.id))) f.origin)
    (atSite (rowMachine o.varied v.id alone evs') f.origin) (· ∈ x.activations)
    (by simp only [atSite, StepWalk.counts_setCounts, counts]) (near h) (fun a ha => (known a ha).1)
    (fun j name le => by
      simp only [atSite, StepWalk.counts_setCounts] at le
      exact ⟨fresh_root invR (by rw [← counts]; exact le) name, fresh_root invM le name⟩)
    (by
      show o.site.Beside x.id m.store _ _ _ (rowMachine m y.id below _).store
        (rowMachine o.varied v.id alone evs').store
      rw [ReplaySteps.rowMachine_store, ReplaySteps.rowMachine_store]
      exact beside)
  have stores : o.site.Beside x.id m.store
      (fun act => act ∈ x.activations ∨ act ∈ ({ x with
        steps := x.steps + 1
        frames := Launch.column (Launch.childFrame f.origin)
          ((rowMachine n x.id above evs).counts f.origin).started es ++
            { f with point := next } :: fs } : Strand P).activations)
      (RowEvent.accesses evs') (n.Frees x)
      (launched (rowMachine m y.id below (evs'.map (RowEvent.onStack o.site x.id)))
        { y with steps := y.steps + 1 } f
        (fs ++ later.flatMap (·.frames) ++ (Strand.goto o.site.starter o.site.next).frames) es' next').store
      v₁.store := by
    rw [madeV]
    show o.site.Beside x.id m.store _ _ _ _ (launched (rowMachine o.varied v.id alone evs') _ f fs es' next').store
    rw [launched_store, launched_store, counts]
    refine beside_iff (fun act => ?_) (fun r => ⟨False.elim, ?_⟩) placed
    · rw [site_frames, counts]
      exact pushed_activations (g := { f with point := next' }) (x' := { x with
        steps := x.steps + 1
        frames := Launch.column (Launch.childFrame f.origin)
          ((rowMachine n x.id above evs).counts f.origin).started es ++
            { f with point := next } :: fs }) frames pushed rfl rfl act
    · rintro ⟨_, _, _, _, owes, _⟩
      rw [empty] at owes
      cases owes
  -- What the machines share.
  have cells : ∀ cl ∈ o.site.cells, ∀ i, (o.site.starter.reached cl.cell).root ≠ .word i := by
    intro cl hc i root
    rcases SerialMemberOwed.cell_counted h run.listed hc with ⟨_, _, eq⟩ | ⟨_, _, eq, _⟩ <;>
      rw [eq] at root <;> cases root
  have like : SerialLike.Like (fun _ => False) (fun _ => False) (n.levelMember L) L x.id
      (rowMachine m y.id below (evs'.map (RowEvent.onStack o.site x.id))) (rowMachine n x.id above evs) := by
    unfold rowMachine
    rw [note_onStack cells evs' (fun a ha => (known a ha).1), claims]
    exact (like_quiet ((like_running h run).store (s := below) (t := above) (fun _ no => no.elim)
      fun _ no => no.elim) y.id x.id (quiet_row _) (quiet_row _)).noteClaims _
  obtain ⟨shared, members⟩ := like_launched (f := f) (next := next') like size { y with steps := y.steps + 1 }
    { x with steps := x.steps + 1 } fs next
    (((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared)
    (fs := fs ++ later.flatMap (·.frames) ++ (Strand.goto o.site.starter o.site.next).frames)
  have stacked : Launch.column (Launch.childFrame f.origin)
        ((rowMachine m y.id below (evs'.map (RowEvent.onStack o.site x.id))).counts f.origin).started es' ++
        { f with point := next' } ::
          (fs ++ later.flatMap (·.frames) ++ (Strand.goto o.site.starter o.site.next).frames) =
      (Launch.column (Launch.childFrame f.origin) ((rowMachine n x.id above evs).counts f.origin).started es ++
        { f with point := next } :: fs) ++ later.flatMap (·.frames) ++
          (Strand.goto o.site.starter o.site.next).frames := by
    rw [pushed, counts]
    simp only [List.append_assoc, List.cons_append]
  obtain ⟨sites, holds⟩ := memberLevelRebuilt C P Q c env J T L m n
    (commit (launched (rowMachine m y.id below (evs'.map (RowEvent.onStack o.site x.id)))
      { y with steps := y.steps + 1 } f
      (fs ++ later.flatMap (·.frames) ++ (Strand.goto o.site.starter o.site.next).frames) es' next')
      (((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared))
    _ os o x _ later y _ a₁ v₁ a w (RowEvent.accesses evs') faithful run step now h.live goes logs stores
    (fun r ⟨_, _, _, _, owes, _⟩ => by rw [empty] at owes; cases owes) selfM (bare_of stacked pendingY)
    (fun s ne => (launched_other (by rw [← ReplaySteps.foundId run.starter] at ne; exact ne)).trans
      (ReplayControl.strand?_congr (ReplaySteps.rowMachine_strands m y.id below _) s))
    members
  exact ⟨late, _, stepM,
    related_of ⟨faithful, serial_tail (src := .strand x.id) run.pair.outside early step⟩ shared sites holds⟩

end member

end Kernel.SerialLaunchMember
