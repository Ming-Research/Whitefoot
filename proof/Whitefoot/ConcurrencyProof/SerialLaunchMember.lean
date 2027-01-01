module

public import Whitefoot.ConcurrencyProof.SerialMemberShared
public import Whitefoot.ConcurrencyProof.SerialMemberClose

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
`LevelShared` names (`like_launched`): the row above may read other values from
the member's copy, but the site it reaches has as many entries, since the two
runs alone push the same frames.
-/

@[expose] public section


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
  (((inOrderMembers (atSite u f.origin) f.origin (u.counts f.origin).sites 0 es).1.emit t.id
      (bindings (inOrderMembers (atSite u f.origin) f.origin (u.counts f.origin).sites 0 es).2 es)).noteLaunch
        f.origin (u.counts f.origin).sites f.point).setStrand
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
    (((inOrderMembers (atSite u f.origin) f.origin (u.counts f.origin).sites 0 es).1.emit t.id
      (bindings (inOrderMembers (atSite u f.origin) f.origin (u.counts f.origin).sites 0 es).2 es)).noteLaunch
        f.origin (u.counts f.origin).sites f.point).strand? z =
      u.strand? z :=
  ReplayControl.strand?_congr
    ((Machine.noteLaunch_strands _ _ _ _).trans
      ((Machine.emit_strands _ _ _).trans (OwnStep.inOrderMembers_strands _ _ _ _ _))) z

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
  have all := order.quietBoth t.id t'.id
    (quiet_bindings (inOrderMembers (atSite u f.origin) f.origin (u.counts f.origin).sites 0 es').2 es')
    (quiet_bindings (inOrderMembers (atSite w f.origin) f.origin (w.counts f.origin).sites 0 es).2 es)
  exact ⟨⟨all.objects, all.walks, all.counts, all.history, all.ended, ⟨congrArg (· + e.count .shared) all.taken.1,
    congrArg (· + e.count .host) all.taken.2.1, congrArg (· + e.count .ending) all.taken.2.2⟩,
    all.recordL.trans all.recordR.symm⟩, all.members⟩

end like

/-! ## The stores beside each other -/

section beside
variable {b : MemberSite P} {parts : List CellPart} {base s s' : Store} {log : List Access} {freed freed' : Root → Prop}

theorem beside_iff {acts acts' : ActId → Prop} (ha : ∀ a, acts a ↔ acts' a) (hf : ∀ r, freed r ↔ freed' r)
    (S : b.Beside parts z base acts log freed s s') : b.Beside parts z base acts' log freed' s s' := by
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
    (acts : ActId → Prop), u.counts o = w.counts o → SerialBeside.Near b parts z acts →
    (∀ y ∈ log, ReplayKeep.OnSite b (· ∈ parts) z y.place) →
    (∀ j name, (u.counts o).started ≤ j → w.store.root? (.binding (o ++ [j], 0) name) = none ∧
      u.store.root? (.binding (o ++ [j], 0) name) = none) →
    b.Beside parts z base acts log freed u.store w.store →
      b.Beside parts z base (fun a => acts a ∨ ∃ g ∈ (inOrderMembers u o site i es).2, a = g.act) log freed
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
    have near' : SerialBeside.Near b parts z fun a => acts a ∨ a = (o ++ [(u.counts o).started], 0) :=
      ⟨near.inside, near.apart, near.cells, fun a ha => ha.elim (near.under a) fun eq => by rw [eq]; exact below⟩
    have started : ((inOrderNext u o site i args).counts o).started = (u.counts o).started + 1 := by
      simp only [inOrderNext, StepWalk.counts_setCounts]
    have counts : (inOrderNext u o site i args).counts o =
        (inOrderNext w o site i args).counts o := by
      simp only [inOrderNext, StepWalk.counts_setCounts, count]
    have stores : b.Beside parts z base (fun a => acts a ∨ a = (o ++ [(u.counts o).started], 0)) log freed
        (inOrderNext u o site i args).store (inOrderNext w o site i args).store := by
      show b.Beside parts z base _ log freed (bindArgs u.store (o ++ [(u.counts o).started], 0) args)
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

/-- A choice that does not take the site executes it in order. -/
theorem launched_of {env : Env} {r r' : Machine P} {cells : List Cell} {accs : List Access} {eff e : List Effect}
    (no : ∀ i, ¬ env.overlap f.origin i = true)
    (made : applyControl env r t f fs (.overlap es cells next) accs eff = .next r' e) :
    r' = launched r t f fs es next :=
  (StrandStep.next.inj (made.symm.trans (FrameSites.inOrder_shape (no _)))).1

end launch

/-! ## The running member -/

section member
open SerialSites SerialMember SerialMemberStart SerialMemberStep SerialMemberTwin

variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {T : CellDomain} {L : Nat}
  {m n n₁ : Machine P} {os : List (LevelSite P)} {o : LevelSite P} {x y : Strand P} {later : List (Strand P)}
  {e : List Effect}

theorem launch_control {ctl : Control P} (kind : ctl.serialKind = .launch) :
    ∃ es cells next, ctl = .overlap es cells next := by
  cases ctl <;> cases kind
  exact ⟨_, _, _, rfl⟩

/-- The running member's step that reaches a site is its starter's step below,
and the open site is put back after it. -/
theorem member_launch (faithful : ChoiceFaithful (P := P) c env J T) (run : m.Running c env T L n os o x later y)
    (early : ¬ AfterIncomplete n (n.originOf x.id)) (kind : serialKind c n (.strand x.id) = .launch)
    (step : stepBy c (env.below (L + 1)) n x.id = some (commit n₁ e))
    (raw : stepStrand c (env.below (L + 1)) n x.id = .next n₁ e) {ps : List Place}
    (held : ∀ q ∈ os, q.Holds c env ps) (sub : ∀ p ∈ n₁.touches, p ∈ ps) :
    ¬ AfterIncomplete m (m.originOf ((StepSource.strand x.id).under L n).concerns) ∧
      ∃ m', stepAt c (env.below L) m ((StepSource.strand x.id).under L n) = some m' ∧
        LevelRelatedAt c env T L ps m' (commit n₁ e) := by
  obtain ⟨st, k, h⟩ := runner faithful run
  obtain ⟨empty, mode, f, fs, above, evs, es, cells, next, frames, row⟩ := SerialAbove.kind_launch kind h.look
  obtain ⟨⟨member, _⟩, framesY, ⟨modeY, pendingY, liveY⟩, _⟩ :=
    memberStands C P Q c env J T L m n os o x later y faithful run
  have under : x.id <+: f.origin := by
    have own := ((state h).get h.look).owner.under
    simpa only [Strand.origin, frames] using own
  -- Both levels execute the inner site in order.
  have inner : ∀ M, M ≤ L + 1 → ∀ s, ¬ (env.below M).overlap f.origin s = true := by
    intro M le s yes
    have yes : (env.overlap f.origin s && decide (f.origin.length < M)) = true := yes
    have short := of_decide_eq_true (Bool.and_eq_true_iff.mp yes).2
    obtain ⟨i, edge⟩ := h.waiter.members _ h.listed
    have long := Lineage.lengthLe under
    rw [edge, List.length_append, h.waiter.level, List.length_singleton] at long
    omega
  have rawN : stepStrand c (env.below (L + 1)) n x.id =
      .next (launched (rowMachine n x.id above evs) { x with steps := x.steps + 1 } f fs es next)
        (((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared) :=
    (stepStrand_row run.unended h.look h.live (room faithful run.pair.outside.reaches) empty mode).trans
      ((SerialLower.rowStep_launch (st := { x with steps := x.steps + 1 }) frames row).trans
        (FrameSites.inOrder_shape (inner _ (Nat.le_refl _) _)))
  obtain ⟨rfl, rfl⟩ := StrandStep.next.inj (rawN.symm.trans raw)
  obtain ⟨v, alone, below, evs', ctl', ⟨lookV, _⟩, rowV, _, rowM, sameKind, beside, sites, claims, twins⟩ :=
    row_lowers faithful run empty mode frames row raw ((held o run.listed).mono sub)
  obtain ⟨es', cells', next', rfl⟩ := launch_control sameKind
  obtain ⟨storeA, a₁, v₁, ra, rv, ea, ev, stepA, stepV, ctlA, doneA, ctlV, doneV, twin⟩ := twins
  obtain ⟨_, _, _, _, invV, _⟩ := twin_step h run.first stepA
  have idV : v.id = x.id := ReplaySteps.foundId lookV
  have idY : y.id = o.site.starter.id := ReplaySteps.foundId run.starter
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
    (stepStrand_row (run.pair.related.shared.ended.1.trans run.unended) run.starter liveY
      (room faithful run.pair.inside.reaches) (by rw [pendingY, empty]; rfl) (modeY.trans mode)).trans
      ((SerialLower.rowStep_launch (st := { y with steps := y.steps + 1 }) framesM rowM).trans
        (FrameSites.inOrder_shape (inner _ (Nat.le_succ _) _)))
  obtain ⟨_, same⟩ := memberEffect C P Q c env J T L m n _ x.id _ faithful run.pair member early rawN
  rw [SerialMemberClose.under_running faithful run] at same
  rw [(StrandStep.next.inj (rawM.symm.trans same)).2] at rawM
  -- The two runs alone take the same step, so the entries are as many.
  obtain rfl := launched_of (by exact fun _ => Bool.false_ne_true) ctlA
  obtain rfl := launched_of (by exact fun _ => Bool.false_ne_true) ctlV
  have doneV : v₁ = commit (launched (rowMachine o.varied v.id alone evs') { v with steps := v.steps + 1 } f fs es'
    next') ev := doneV
  have originsV : o.varied.counts f.origin = o.actual.counts f.origin := by
    unfold Machine.counts
    rw [h.twin.origins]
  have countsN : (rowMachine n x.id above evs).counts f.origin =
      (rowMachine o.actual v.id storeA evs).counts f.origin := by
    rw [ReplaySteps.rowMachine_counts, ReplaySteps.rowMachine_counts]
    exact h.position.counts _ under
  have countsM : (rowMachine m y.id below (evs'.map (RowEvent.onStack o.site x.id))).counts f.origin =
      (rowMachine o.varied v.id alone evs').counts f.origin := by
    rw [ReplaySteps.rowMachine_counts, ReplaySteps.rowMachine_counts, originsV]
    exact (run.pair.related.shared.counts _).trans (h.position.counts _ under)
  have selfN := launched_self (u := rowMachine n x.id above evs) (t := { x with steps := x.steps + 1 }) (f := f)
    (fs := fs) (es := es) (next := next) rfl
    ((ReplayControl.strand?_congr (ReplaySteps.rowMachine_strands n x.id above evs) x.id).trans h.look)
  have selfA := launched_self (u := rowMachine o.actual v.id storeA evs) (t := { v with steps := v.steps + 1 })
    (f := f) (fs := fs) (es := es) (next := next) (show v.id = x.id from idV)
    ((ReplayControl.strand?_congr (ReplaySteps.rowMachine_strands o.actual v.id storeA evs) x.id).trans
      (h.twin.strand.symm.trans lookV))
  have selfV := launched_self (u := rowMachine o.varied v.id alone evs') (t := { v with steps := v.steps + 1 })
    (f := f) (fs := fs) (es := es') (next := next') (show v.id = x.id from idV)
    ((ReplayControl.strand?_congr (ReplaySteps.rowMachine_strands o.varied v.id alone evs') x.id).trans lookV)
  have selfM := launched_self (u := rowMachine m y.id below (evs'.map (RowEvent.onStack o.site x.id)))
    (t := { y with steps := y.steps + 1 }) (f := f)
    (fs := fs ++ later.flatMap (·.frames) ++ (Strand.goto o.site.starter o.site.next).frames) (es := es')
    (next := next') (show y.id = o.site.starter.id from idY)
    ((ReplayControl.strand?_congr (ReplaySteps.rowMachine_strands m y.id below _) o.site.starter.id).trans
      run.starter)
  have pushed : Launch.column (Launch.childFrame f.origin) ((rowMachine n x.id above evs).counts f.origin).started es ++
        { f with point := next } :: fs =
      Launch.column (Launch.childFrame f.origin)
        ((rowMachine o.varied v.id alone evs').counts f.origin).started es' ++ { f with point := next' } :: fs := by
    have alike := twin.strand
    rw [doneA, doneV] at alike
    rw [countsN]
    exact (congrArg Strand.frames (Option.some.inj (selfV.symm.trans (alike.trans selfA)))).symm
  have size : es'.length = es.length := by
    have sizes := congrArg List.length pushed
    rw [List.length_append, List.length_append, Launch.columnSize, Launch.columnSize, List.length_cons,
      List.length_cons] at sizes
    omega
  have frees : ∀ r, ¬ n.Frees x r := by
    rintro r ⟨_, _, _, _, owes, _⟩
    rw [empty] at owes
    cases owes
  -- The stores are beside each other.
  have invM : FrameStep.Inv (rowMachine m y.id below (evs'.map (RowEvent.onStack o.site x.id))) :=
    by
      have inv := FrameStep.inv_reaches run.pair.inside.reaches (FrameStep.inv_start c)
      have rel := FrameStep.Rel.row (stamp := ⟨none, [], none⟩) (y := y.id) (FrameStep.Rel.refl (s := y.id) inv) rowM
      rw [WindowStamp.kinds_none] at rel
      exact rel.now
  have invR : FrameStep.Inv (rowMachine o.varied v.id alone evs') :=
    by
      have rel := FrameStep.Rel.row (stamp := ⟨none, [], none⟩) (y := v.id) (FrameStep.Rel.refl (s := v.id) invV) rowV
      rw [WindowStamp.kinds_none] at rel
      exact rel.now
  have placed := beside_order (site := ((rowMachine o.varied v.id alone evs').counts f.origin).sites) under es' 0
    (atSite (rowMachine m y.id below (evs'.map (RowEvent.onStack o.site x.id))) f.origin)
    (atSite (rowMachine o.varied v.id alone evs') f.origin) (· ∈ x.activations)
    (by simp only [atSite, StepWalk.counts_setCounts, countsM]) (near h) sites
    (fun j name le => by
      simp only [atSite, StepWalk.counts_setCounts] at le
      exact ⟨fresh_root invR (by rw [← countsM]; exact le) name, fresh_root invM le name⟩)
    (by
      show o.site.Beside o.parts x.id m.store _ _ _ (rowMachine m y.id below _).store
        (rowMachine o.varied v.id alone evs').store
      rw [ReplaySteps.rowMachine_store, ReplaySteps.rowMachine_store]
      exact beside)
  have stores : o.site.Beside o.parts x.id m.store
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
    rw [doneV]
    show o.site.Beside o.parts x.id m.store _ _ _ _ (launched (rowMachine o.varied v.id alone evs') _ f fs es' next').store
    rw [launched_store, launched_store, countsM]
    refine beside_iff (fun act => ?_) (fun r => ⟨False.elim, frees r⟩) placed
    rw [site_frames, countsM]
    exact pushed_activations (g := { f with point := next' }) (x' := { x with
      steps := x.steps + 1
      frames := Launch.column (Launch.childFrame f.origin)
        ((rowMachine n x.id above evs).counts f.origin).started es ++
          { f with point := next } :: fs }) frames pushed rfl rfl act
  have logs : ∀ a, a ∈ RowEvent.accesses evs' ↔ ∃ ev ∈ stepEvents o.varied v₁, ev.kind = .access a := by
    intro a
    rw [← mem_accesses, doneV, launched_accesses invV.record]
  -- What the machines share.
  obtain ⟨shared, members⟩ := like_launched (f := f) (next := next')
    (SerialMemberShared.row_shared h run.listed (SerialMemberClose.like_running faithful run) sites
      (claims fun _ eq => by cases eq) y.id x.id below above) size { y with steps := y.steps + 1 }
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
    rw [pushed, countsM]
    simp only [List.append_assoc, List.cons_append]
  refine SerialMemberClose.member_lowers faithful run early step rawN held sub rawM shared members selfN h.live
    (fun w how => ?_) (fun r owes => absurd owes (frees r)) selfM ⟨bare_of stacked pendingY, fun current prior => by
      refine ⟨prior.1, ?_⟩
      intro entry mem localKey
      have wait := prior.2 entry mem localKey
      rw [frames] at wait
      have resumed : ReplayPlaces.WaitingWindow entry.1 ({ f with point := next } :: fs) := by
        cases wait with
        | here same key => exact .here same key
        | under tail => exact .under tail
      exact resumed.prepend (Launch.column (Launch.childFrame f.origin)
        ((rowMachine n x.id above evs).counts f.origin).started es)⟩
    fun s ne => (launched_other (by rw [← idY] at ne; exact ne)).trans
      (ReplayControl.strand?_congr (ReplaySteps.rowMachine_strands m y.id below _) s)
  rcases how with ⟨⟨_, _, _, look, owes, _⟩, _⟩ | ⟨_, goes⟩
  · rw [Option.some.inj (h.look.symm.trans look), owes] at empty
    cases empty
  · obtain rfl : v₁ = w := Option.some.inj (stepV.symm.trans goes)
    exact ⟨_, logs, stores⟩

end member

end Kernel.SerialLaunchMember
