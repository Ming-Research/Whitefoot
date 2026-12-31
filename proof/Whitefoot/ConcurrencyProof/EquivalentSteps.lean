module

public import Whitefoot.ConcurrencyProof.AlikeProof
public import Whitefoot.ConcurrencyProof.DeterminismSteps
public import Whitefoot.ConcurrencyProof.DrainedExchange
public import Whitefoot.ConcurrencyProof.FrameRepeated

/-!
# Equivalent drained machines take the same steps

`drainedStepsRespect` proves `DrainedStepsRespect`. A drained machine `d` is
compared with the drained form `x` of a machine an execution reaches, whose
stepping strand owes no cleanup next (`DrainedExchange.ready`). The two list
the same roots, activations, objects and strands in some order (`like`), so a
source steps at both or at neither, with alike events, to machines that agree
as they did (`AlikeProof.Like.step`): under the environment with every order
open no step reads how many steps a strand took. The step of `x` leads to a
machine the cleanups can be done of (`CleanupThenStep.beside`), and so does
the step of `d` (`cleanable`), since what `Machine.Cleanable` asks is what the
two agree on; the drains of the two are then equivalent
(`Machine.SameButOwners.drained`). Two equivalent drained machines are both
compared with one `x`.

With this statement every part of `CleanupTransfers` is proved:
`drainedStepsExchange`, `drainedStepsPass` and `cleanupTransfers`.
-/

@[expose] public section


namespace Kernel
namespace EquivalentSteps

open AlikeProof StepCongr CleanupOrder CleanupReached CleanupsDone

variable {C P : Type} {a b d m x d₁ x₁ : Machine P} {ta tb : List Event} {ok : Nat → Nat → Prop}

/-! ## Events read apart -/

/-- Each event read stays a strand's own or has its kind among a cleanup's. -/
theorem split_mem (m : Machine P) : ∀ (es : List Event) (owed : Option (ObjId × Bool)), ∀ e ∈ es,
    e ∈ (m.splitCleanup owed es).1 ∨ e.kind ∈ (m.splitCleanup owed es).2
  | [], _, e, he => by cases he
  | e' :: es, owed, e, he => by
    rw [split_cons]
    cases nextOf m owed e'.kind with
    | none =>
      rcases List.mem_cons.mp he with rfl | he
      · exact .inl List.mem_cons_self
      · exact (split_mem m es none e he).imp (List.mem_cons_of_mem _) id
    | some σ =>
      rcases List.mem_cons.mp he with rfl | he
      · exact .inr List.mem_cons_self
      · exact (split_mem m es σ e he).imp id (List.mem_cons_of_mem _)

/-- What is read is among the events. -/
theorem split_from (m : Machine P) : ∀ (es : List Event) (owed : Option (ObjId × Bool)),
    (∀ e ∈ (m.splitCleanup owed es).1, e ∈ es) ∧
      ∀ k ∈ (m.splitCleanup owed es).2, ∃ e ∈ es, e.kind = k
  | [], _ => by
    simp only [Machine.splitCleanup]
    exact ⟨fun _ h => h, fun _ h => by cases h⟩
  | e' :: es, owed => by
    rw [split_cons]
    cases nextOf m owed e'.kind with
    | none =>
      obtain ⟨own, kinds⟩ := split_from m es none
      refine ⟨fun e he => ?_, fun k hk => ?_⟩
      · rcases List.mem_cons.mp he with rfl | he
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (own e he)
      · obtain ⟨e, he, kind⟩ := kinds k hk
        exact ⟨e, List.mem_cons_of_mem _ he, kind⟩
    | some σ =>
      obtain ⟨own, kinds⟩ := split_from m es σ
      refine ⟨fun e he => List.mem_cons_of_mem _ (own e he), fun k hk => ?_⟩
      rcases List.mem_cons.mp hk with rfl | hk
      · exact ⟨e', List.mem_cons_self, rfl⟩
      · obtain ⟨e, he, kind⟩ := kinds k hk
        exact ⟨e, List.mem_cons_of_mem _ he, kind⟩

/-- No strand's events name the end of life of an object that lives, as
`Machine.Cleanable` has it. -/
def Lives (m : Machine P) : Prop :=
  ∀ (s : StrandId), ∀ e ∈ strandEvents m.trace s, ∀ (o : ObjId) (toClose : Bool),
    e.kind = .endOfLife o toClose → ∃ ob, m.obj? o = some ob ∧ ob.live = false

/-- Whichever strand did a cleanup, the object it ended is dead at both. -/
theorem lives_alike (h : Machine.AlikeButCleanup d x) (lives : Lives x) : Lives d := by
  intro s e he o r kind
  rw [h.objects o]
  rcases split_mem d (strandEvents d.trace s) none e he with own | clean
  · obtain ⟨e', he', al⟩ := (h.events s).symm.mem (show e ∈ d.ownEvents s from own)
    exact lives s e' ((split_from x (strandEvents x.trace s) none).1 e' he') o r (al.kind kind (by simp))
  · have named : s ∈ (d.trace.toList.map (·.strand)).eraseDups := by
      obtain ⟨mem, src⟩ := List.mem_filter.mp he
      rw [List.mem_eraseDups]
      exact List.mem_map.mpr ⟨e, mem, source_strand (by simpa using src)⟩
    have mem : e.kind ∈ d.cleanupEvents := List.mem_flatMap.mpr ⟨s, named, clean⟩
    have pos : 0 < x.cleanupEvents.count e.kind := by
      rw [← h.cleanups]
      exact List.count_pos_iff.mpr mem
    obtain ⟨s', _, hk⟩ := List.mem_flatMap.mp (List.count_pos_iff.mp pos)
    obtain ⟨e', he', same⟩ := (split_from x (strandEvents x.trace s') none).2 _ hk
    exact lives s' e' he' o r (same.trans kind)

/-! ## The two machines -/

theorem lookup_untimed {u v : Option (Strand P)} (h : u.map Strand.untimed = v.map Strand.untimed) :
    StepCongr.Lookup (fun _ _ => True) u v := by
  cases u with
  | none =>
    cases v with
    | none => exact .absent
    | some _ => cases h
  | some s =>
    cases v with
    | none => cases h
    | some t =>
      have same : s = { t with steps := s.steps } := by
        have h := congrArg (fun u : Strand P => ({ u with steps := s.steps } : Strand P)) (Option.some.inj h)
        exact h
      rw [same]
      exact .found t s.steps trivial

/-- Two equivalent machines neither of which lists a name twice list the same
in some order. -/
theorem like (h : Machine.AlikeButCleanup a b) (da : a.Distinct) (db : b.Distinct) :
    Like (fun _ _ => True) a.trace.toList b.trace.toList a b where
  store := (like_of da db h.store h.acts h.objects).1
  bindingEnds := h.bindingEnds
  memberWindows := h.memberWindows
  objects := h.objects
  listed := (like_of da db h.store h.acts h.objects).2
  walks := h.walks
  counts := h.counts
  order := by
    refine perm_strands ?_ ?_ fun s => ?_
    · rw [List.map_map]
      exact da.strands
    · rw [List.map_map]
      exact db.strands
    · rw [List.find?_map, List.find?_map]
      exact h.strands s
  strands := fun s => lookup_untimed (h.strands s)
  members := h.members
  record := h.record
  ended := h.ended
  shared := h.shared
  hostDone := h.hostDone
  ends := h.ends
  trace := ⟨[], [], (List.append_nil _).symm, (List.append_nil _).symm, rfl⟩

/-- A strand of the one is one of the other but for its count of steps. -/
theorem mate (h : Like ok ta tb a b) {t : Strand P} (ht : t ∈ a.strands) :
    ∃ u ∈ b.strands, t = { u with steps := t.steps } := by
  obtain ⟨u, hu, same⟩ := List.mem_map.mp (h.order.mem_iff.mp (List.mem_map_of_mem ht))
  have eq := congrArg (fun u : Strand P => ({ u with steps := t.steps } : Strand P)) same.symm
  exact ⟨u, hu, eq⟩

theorem owed_same (h : Like ok ta tb a b) : (owedAll a).Perm (owedAll b) := by
  have p := h.order.flatMap_right (fun u : Strand P => u.pending)
  rw [List.flatMap_map, List.flatMap_map] at p
  exact p

theorem clear_same (h : Like ok ta tb a b) (c : Clear b) : Clear a := by
  intro t ht p hp
  obtain ⟨u, hu, same⟩ := mate h ht
  rw [entry_congr h.objects]
  rw [same] at hp
  exact c u hu p hp

theorem clear_next (c : Clear a) (s : StrandId) : a.cleansNext s = false := by
  unfold Machine.cleansNext
  cases look : a.strand? s with
  | none => rfl
  | some t =>
    cases owes : t.pending with
    | nil => simp [owes]
    | cons p ps =>
      have no := c t (List.mem_of_find?_eq_some look) p (by rw [owes]; exact List.mem_cons_self)
      simp [owes, no]

theorem clear_source (c : Clear a) (src : StepSource) : a.sourceCleans src = false := by
  cases src with
  | strand s => exact clear_next c s
  | host | terminate => rfl

/-- What a strand owes at the one is what it owes at the other. -/
theorem other_same (h : Like ok ta tb a b) (inv : OtherStep.Inv b) : OtherStep.Inv a := by
  have life : OtherStep.Life b a := fun o => by
    rw [h.objects o]
    exact .refl _
  refine ⟨fun o ob found dead => inv.dead o ob ((h.objects o).symm.trans found) dead, fun t ht q hq => ?_⟩
  obtain ⟨u, hu, same⟩ := mate h ht
  rw [same] at hq ⊢
  have owed := (inv.owes u hu q hq).life life
  cases q <;> exact owed

/-- What the cleanups rely on holds of the one where it does of the other,
which may differ in which strand owes an end of life, and which ended a
life. -/
theorem cleanable (h : Like ok ta tb a b) (g : b.Cleanable) (lives : Lives a)
    (none_ : ∀ (p : Place) (w : Owned → List ObjId) (o : ObjId), IsRoot p.root o →
      Pending.release p w ∉ owedAll a) : a.Cleanable where
  distinct := h.distinct g.distinct
  counted := fun o ob found live => by
    have most := g.counted o ob ((h.objects o).symm.trans found) live
    have same : (storeHandles a.store).count o = (storeHandles b.store).count o :=
      (h.store.roots.flatMap_right _).count_eq o
    rw [same]
    exact most
  noShared := fun r v found root => by
    have no := g.noShared r v ((h.store.root? r).symm.trans found) root
    unfold Machine.holdsShared at no ⊢
    simp only [h.objects]
    exact no
  owned := by
    have live : StoredHandlesLive a := fun y hy o ho => by
      rw [h.objects o]
      exact g.owned.live y (h.store.roots.mem_iff.mp hy) o ho
    refine ⟨live, fun o ob found kind alive => ?_, fun t ht p hp entry => ⟨live, ?_⟩⟩
    · rw [h.walks o, h.store.root? _]
      exact g.owned.objects o ob ((h.objects o).symm.trans found) kind alive
    · obtain ⟨u, hu, same⟩ := mate h ht
      rw [same] at hp
      rw [entry_congr h.objects] at entry
      have owned := (g.owned.queued u hu p hp entry).2
      cases p with
      | drop => trivial
      | endOfLife o r =>
        obtain ⟨none, ob, walk, found, alive, zero, walks, root⟩ := owned
        exact ⟨none, ob, walk, (h.objects o).trans found, alive, zero, (h.walks o).trans walks, by
          rw [h.store.root? _]
          exact root⟩
      | release q walk =>
        refine ⟨fun v get => owned.1 v ((h.store.get q).symm.trans get), fun o ob found dead root => ?_⟩
        rw [h.store.root? _]
        exact owned.2 o ob ((h.objects o).symm.trans found) dead root
  once := fun o un => by
    have un : b.unshared o = true := by
      unfold Machine.unshared at un ⊢
      rw [← h.objects o]
      exact un
    rw [cleans_congr h.objects]
    exact Nat.le_trans (Nat.le_of_eq ((owed_same h).countP_eq _)) (g.once o un)
  follows := fun t ht before after p walk o eq root =>
    absurd (mem_owedAll.mpr ⟨t, ht, by rw [eq]; exact List.mem_append_right _ List.mem_cons_self⟩)
      (none_ p walk o root)
  done := fun t ht completed => by
    obtain ⟨u, hu, same⟩ := mate h ht
    rw [same] at completed ⊢
    exact g.done u hu completed
  recorded := h.record.trans g.recorded
  lives := lives

/-! ## One step from both -/

/-- The events of a step, read by a strand, are alike where they all are. -/
theorem filter_alike {l l' : List Event} (h : l.map Event.shape = l'.map Event.shape) (s : StrandId) :
    EventsAlike (l.filter fun e => e.source == .strand s) (l'.filter fun e => e.source == .strand s) := by
  have hk : ∀ e : Event, (e.key.source == StepSource.strand s) = (e.source == .strand s) := fun e => by
    rw [Event.source_key]
  refine eventsAlike_iff.mpr ?_
  rw [shapes_filter (fun e => e.source == .strand s) hk l, shapes_filter (fun e => e.source == .strand s) hk l', h]

/-- Alike steps to machines with the same objects end the last handles of the
same shared objects. -/
theorem last_same (h : EventsAlike (stepEvents d d₁) (stepEvents x x₁)) (objects : ∀ o, d₁.obj? o = x₁.obj? o) :
    lastSharedEnds d d₁ = lastSharedEnds x x₁ := by
  unfold lastSharedEnds
  simp only [objects]
  generalize names : (fun e : Event => _) = f
  have key : ∀ e : Event, f e.key = f e := by
    intro e
    subst names
    obtain ⟨_, k, _, _⟩ := e
    cases k <;> rfl
  have through : ∀ l : List Event, l.filterMap f = (l.map Event.key).filterMap f := fun l => by
    rw [List.filterMap_map]
    exact congrArg (fun g => l.filterMap g) (funext fun e => (key e).symm)
  exact (through _).trans ((congrArg (List.filterMap f) h.1).trans (through _).symm)

section
variable [Code C P] {c : C} {env : Env} {src : StepSource}

/-- After a step that is no cleanup, from a machine that owes none, no
release of a frozen or one-word object's root is owed. -/
theorem none_released (inv : OtherStep.Inv a) (nd : a.Distinct) (clear : Clear a)
    (step : stepAt c env a src = some b) (open_ : src ≠ .terminate) (p : Place) (w : Owned → List ObjId) (o : ObjId)
    (root : IsRoot p.root o) : Pending.release p w ∉ owedAll b := by
  intro mem
  have old := StepQueue.brings step nd.strands open_ (clear_source clear src) root mem
  have entry := release_entry inv old root
  obtain ⟨t, ht, hp⟩ := mem_owedAll.mp old
  rw [clear t ht _ hp] at entry
  cases entry

/-- An object that is dead before a step is dead after it. -/
theorem dead_stays (life : OtherStep.Life a b) {o : ObjId} (h : ∃ ob, a.obj? o = some ob ∧ ob.live = false) :
    ∃ ob, b.obj? o = some ob ∧ ob.live = false := by
  obtain ⟨ob, found, dead⟩ := h
  have p := life o
  rw [found] at p
  cases there : b.obj? o with
  | none =>
    rw [there] at p
    exact p.elim
  | some ob' =>
    rw [there] at p
    have p : ob'.kind = ob.kind ∧ (ob.handles = 0 → ob'.handles = 0) ∧ (ob.live = false → ob'.live = false) ∧
      (ob'.live = false → ob.live = false ∨ ob.handles = 0) := p
    exact ⟨ob', rfl, p.2.2.1 dead⟩

/-- A source steps at a machine equivalent to the drained form of a reached
one as it does at that form, where it owes no cleanup next at the reached one. -/
theorem taken (premises : CleanupPremises c env) (reach : Reaches c env.unordered (Machine.start c) m)
    (own : m.sourceCleans src = false) (open_ : src ≠ .terminate) (nd : d.Distinct)
    (h : Machine.AlikeButCleanup d m.drain) :
    (stepAt c env.unordered d src = none ∧ stepAt c env.unordered m.drain src = none) ∨
      ∃ d₁ x₁, stepAt c env.unordered d src = some d₁ ∧ stepAt c env.unordered m.drain src = some x₁ ∧
        (drainedLabelOf d d₁ src).Alike (drainedLabelOf m.drain x₁ src) ∧ d₁.drain.Distinct ∧
        Machine.AlikeButCleanup d₁.drain x₁.drain := by
  have good := cleanable_of_reaches premises reach
  have drains := drain_drains good
  have start := like h nd drains.good.distinct
  rcases start.step counting_any c env.unordered (exhausted_unordered.trans exhausted_unordered.symm) src with
    none_ | ⟨d₁, x₁, after, stepD, stepX⟩
  · exact .inl none_
  refine .inr ⟨d₁, x₁, stepD, stepX, ?_⟩
  -- What the drained form of the reached machine keeps, and its step.
  obtain ⟨⟨_, total⟩, _⟩ := total_of (CleanedMachines.Sound.reached premises reach) good (E := m.unshared)
    (fun _ _ _ => rfl) (CleanupReached.inv_reaches reach).roots drains.path
  have invX := total.sound.other
  obtain ⟨there, back⟩ := CleanupThenStep.beside premises reach drains.path own open_
  obtain ⟨m', stepM⟩ := back x₁ stepX
  obtain ⟨x', stepX', _, _, goodX⟩ := there m' stepM
  obtain rfl : x₁ = x' := Option.some.inj (stepX.symm.trans stepX')
  -- The same of the other.
  have invD := other_same start invX
  have clearD := clear_same start drains.clear
  have livesD : Lives d := lives_alike h drains.good.lives
  obtain ⟨ea, eb, trD, trX, shapes⟩ := after.trace
  have livesD₁ : Lives d₁ := by
    intro s e he o r kind
    unfold strandEvents at he
    rw [trD, List.filter_append] at he
    rcases List.mem_append.mp he with old | new
    · exact dead_stays (invD.step stepD).life (livesD s e old o r kind)
    · obtain ⟨e', he', al⟩ := (filter_alike shapes s).symm.mem new
      rw [after.objects o]
      refine goodX.lives s e' ?_ o r (al.kind kind (by simp))
      unfold strandEvents
      rw [trX, List.filter_append]
      exact List.mem_append_right _ he'
  have goodD := cleanable after goodX livesD₁ (none_released invD nd clearD stepD open_)
  have readD := StepReadings.after_events (h.record.trans drains.good.recorded) invD livesD stepD open_
    (clear_source clearD src) trD
  have readX := StepReadings.after_events drains.good.recorded invX drains.good.lives stepX open_
    (clear_source drains.clear src) trX
  have same : Machine.AlikeButCleanup d₁ x₁ :=
    { store := after.store.root?, acts := after.store.acts, bindingEnds := after.bindingEnds, memberWindows := after.memberWindows,
      objects := after.objects, walks := after.walks,
      strands := fun s => by
        rcases (after.strands s).out with ⟨hd, hx⟩ | ⟨_, _, _, hd, hx⟩ <;> rw [hd, hx]
        rfl
      counts := after.counts, members := after.members, record := after.record, ended := after.ended,
      shared := after.shared, hostDone := after.hostDone, ends := after.ends,
      events := fun s => by
        rw [readD.1 s, readX.1 s]
        exact FrameReads.alike_append (h.events s) (filter_alike shapes s)
      cleanups := fun k => (readD.2 k).trans ((h.cleanups k).trans (readX.2 k).symm) }
  have events : EventsAlike (stepEvents d d₁) (stepEvents m.drain x₁) := by
    rw [StepCounts.stepEvents_append trD, StepCounts.stepEvents_append trX]
    exact eventsAlike_iff.mpr shapes
  refine ⟨⟨⟨rfl, events, ?_, start.stepActs after src.concerns⟩, last_same events after.objects⟩,
    (drain_distinct goodD.distinct).1, (owners_of_alike goodD goodX same).drained goodD goodX⟩
  cases src with
  | strand s => exact start.guardReads s
  | host | terminate => rfl

end
end EquivalentSteps

open EquivalentSteps in
/-- Equivalent drained machines take the same drained steps, to equivalent
machines. -/
theorem drainedStepsRespect : DrainedStepsRespect := by
  intro C P _ c env d e d' l premises good good' h step
  obtain ⟨open_, d₁, stepD, labelD, rfl⟩ := drainedStep_some.mp step
  obtain ⟨nd, m₀, reach₀, same₀⟩ := good
  have live₀ : m₀.ended = none :=
    ((DrainedExchange.drain_ended reach₀).symm.trans same₀.ended).trans (live_of_step stepD)
  obtain ⟨m, reach, same, own⟩ := DrainedExchange.ready premises reach₀ live₀ (· = l.source.concerns)
  have own := DrainedExchange.source_own (own _ rfl)
  have there := same₀.symm.trans same
  rcases taken premises reach own open_ nd there with ⟨none_, _⟩ | ⟨d₂, x₁, stepD', stepX, labelX, _, drainD⟩
  · cases stepD.symm.trans none_
  obtain rfl : d₁ = d₂ := Option.some.inj (stepD.symm.trans stepD')
  rcases taken premises reach own open_ good'.1 (h.symm.trans there) with
    ⟨_, none_⟩ | ⟨e₁, x₂, stepE, stepX', labelE, distinct, drainE⟩
  · cases stepX.symm.trans none_
  obtain rfl : x₁ = x₂ := Option.some.inj (stepX.symm.trans stepX')
  exact ⟨e₁.drain, drainedStep_some.mpr ⟨open_, e₁, stepE, labelE.trans (labelX.symm.trans labelD), rfl⟩, distinct,
    drainD.trans drainE.symm⟩

/-- A drained step of a machine's drained form is answered by the machine:
cleanups, then the step. -/
theorem cleanupExpands : CleanupExpands :=
  CleanupParts.expands cleanupsSettle stepBesideCleanup drainedStepsRespect

/-- Two adjacent drained steps whose labels allow it are taken in the other
order. -/
theorem drainedStepsExchange : DrainedStepsExchange :=
  drainedStepsExchange_of frameRepeatsRecounted eventsStayWithTheirStrand drainedStepsRespect

/-- A drained step that another may pass stays available before and after
it. -/
theorem drainedStepsPass : DrainedStepsPass :=
  drainedStepsPass_of frameRepeatsRecounted eventsStayWithTheirStrand drainedStepsRespect

/-- Where two strands' releases of handles of one frozen or one-word object
change places, the cleanup changes hands and the outcome stays the same. -/
theorem cleanupTransfers : CleanupTransfers :=
  cleanupTransfers_of cleanupsSettle stepBesideCleanup drainedStepsRespect drainedStepsExchange drainedStepsPass

end Kernel
