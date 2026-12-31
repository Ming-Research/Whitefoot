module

public import Whitefoot.ConcurrencyProof.SilentReplay
public import Whitefoot.ConcurrencyProof.SoloAgreement

/-!
# Two launches of one member agree for it (PAR-1, PAR-2)

Two runs may launch a member from machines that differ by steps of other
strands that record no events. The machines right after the two launches agree
for the member they start (`AccessComparison.Meet.births`): on its record, on
what the origins under it have counted, on every object, and on every
activation such a step did not change. No activation under the new member is
among those.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

@[expose] public section


namespace Kernel.SoloAgreement

open FrameStep StrandOrigins StepActs StepSquare IndependentReads Lineage

variable {C P : Type} [Code C P] {c : C} {env : Env} {m n p q r u v w : Machine P}
  {a b : StepSource} {y : StrandId}

/-- Two machines hold the same of an activation: that it exists, what its
bindings hold, and which of them are out of scope. -/
def Same (act : ActId) (u v : Machine P) : Prop :=
  (act ∈ v.store.acts ↔ act ∈ u.store.acts) ∧ ∀ name,
    v.store.root? (.binding act name) = u.store.root? (.binding act name) ∧
    (Root.binding act name ∈ v.endedBindings ↔ Root.binding act name ∈ u.endedBindings)

/-- Two machines agree on all that belongs to `y` and on all that belongs to no
activation. -/
structure Clear (y : StrandId) (u v : Machine P) : Prop where
  ended : v.ended = u.ended
  strand : v.strand? y = u.strand? y
  counts : ∀ o, y <+: o → v.counts o = u.counts o
  roots : ∀ r, (∀ act name, r ≠ .binding act name) → v.store.root? r = u.store.root? r
  under : ∀ act, y <+: act.1 → Same act u v
  objects : ∀ o, v.obj? o = u.obj? o
  walks : ∀ o, v.walk? o = u.walk? o

omit [Code C P] in
theorem Same.symm {act : ActId} (h : Same act u v) : Same act v u :=
  ⟨h.1.symm, fun name => ⟨(h.2 name).1.symm, (h.2 name).2.symm⟩⟩

omit [Code C P] in
theorem Same.trans {act : ActId} (h : Same act u v) (k : Same act v w) : Same act u w :=
  ⟨k.1.trans h.1, fun name => ⟨(k.2 name).1.trans (h.2 name).1, (k.2 name).2.trans (h.2 name).2⟩⟩

omit [Code C P] in
theorem Same.of_alike {act : ActId} (h : Machine.Alike u v) : Same act u v :=
  ⟨(h.acts act).symm, fun _ => ⟨(h.store _).symm, (h.bindingEnds _).symm⟩⟩

omit [Code C P] in
theorem Clear.symm (h : Clear y u v) : Clear y v u where
  ended := h.ended.symm
  strand := h.strand.symm
  counts o pre := (h.counts o pre).symm
  roots r no := (h.roots r no).symm
  under act pre := (h.under act pre).symm
  objects o := (h.objects o).symm
  walks o := (h.walks o).symm

omit [Code C P] in
theorem Clear.trans (h : Clear y u v) (k : Clear y v w) : Clear y u w where
  ended := k.ended.trans h.ended
  strand := k.strand.trans h.strand
  counts o pre := (k.counts o pre).trans (h.counts o pre)
  roots r no := (k.roots r no).trans (h.roots r no)
  under act pre := (h.under act pre).trans (k.under act pre)
  objects o := (k.objects o).trans (h.objects o)
  walks o := (k.walks o).trans (h.walks o)

omit [Code C P] in
theorem Clear.of_alike (h : Machine.Alike u v) : Clear y u v where
  ended := h.ended.symm
  strand := (h.strands y).symm
  counts o _ := (h.counts o).symm
  roots r _ := (h.store r).symm
  under _ _ := .of_alike h
  objects o := (h.objects o).symm
  walks o := (h.walks o).symm

omit [Code C P] in
/-- So they agree for `y` but in the activations in which they differ, and none
of those is under `y`. -/
theorem Clear.agree (h : Clear y u v) :
    Agree (fun act => ¬ Same act u v) y u v ∧ ∀ act, ¬ Same act u v → ¬ y <+: act.1 := by
  refine ⟨⟨h.ended, h.strand, h.counts, ?_, ?_, ?_, h.objects, h.walks⟩,
    fun act differ pre => differ (h.under act pre)⟩
  · intro r kept
    by_cases own : ∃ act name, r = .binding act name
    · obtain ⟨act, name, rfl⟩ := own
      exact ((Classical.not_not.mp (kept act name rfl)).2 name).1
    · exact h.roots r fun act name e => own ⟨act, name, e⟩
  · exact fun act kept => (Classical.not_not.mp kept).1
  · exact fun act name kept => ((Classical.not_not.mp kept).2 name).2

/-- A step that records no events changes no activation it does not compare. -/
theorem quiet_same (reach : AccessComparison.Reached c env m) (step : stepAt c env.unordered m b = some n)
    (quiet : stepEvents m n = []) {act : ActId} (spare : act ∉ m.stepActs n b.concerns) : Same act m n := by
  refine ⟨Classical.byContradiction fun change => spare (stepActs_of_changed fun e => change e.symm),
    fun name => ⟨?_, ?_⟩⟩
  · have same : m.store.root? (.binding act name) = n.store.root? (.binding act name) :=
      (AccessComparison.rootRead c env _).silent reach step quiet fun act' hit name' e => by
        cases e
        exact spare hit
    exact same.symm
  · have scopes := (Sound.reached reach).scopes step (name := name) spare
    rw [quiet] at scopes
    exact scopes

/-- A step of another strand that records no events changes nothing that
belongs to `y`. -/
theorem quiet_clear (reach : AccessComparison.Reached c env m) (step : stepAt c env.unordered m b = some n)
    (quiet : stepEvents m n = []) (ne : b.concerns ≠ y) (away : ¬ y <+: m.originOf b.concerns)
    (far : ∀ act ∈ m.stepActs n b.concerns, ¬ y <+: act.1) : Clear y m n := by
  have h := Sound.reached reach
  have rel := stepAt_rel h.inv step
  refine ⟨(AccessComparison.silent_running reach step quiet).trans (going step).symm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Classical.byContradiction
    intro change
    obtain ⟨_, e, he, _⟩ := rel.strands y ne.symm change
    simp [quiet] at he
  · exact fun o pre => rel.counts o fun e => away (e ▸ pre)
  · intro r no
    have same : m.store.root? r = n.store.root? r :=
      (AccessComparison.rootRead c env r).silent reach step quiet fun act _ name e => no act name e
    exact same.symm
  · exact fun act pre => quiet_same reach step quiet fun hit => far act hit pre
  · intro o
    apply Classical.byContradiction
    intro change
    obtain ⟨e, he, _⟩ := rel.objects o change
    simp [quiet] at he
  · intro o
    apply Classical.byContradiction
    intro change
    obtain ⟨e, he, _⟩ := ObjectBirths.created h.inv.record step (.inr change)
    simp [quiet] at he

end Kernel.SoloAgreement

namespace Kernel.AccessComparison

open FrameStep StrandOrigins IndependentReads Lineage SoloAgreement

variable {C P : Type} [Code C P] {c : C} {env : Env} {m n p q r : Machine P} {a b : StepSource} {j : Nat}

/-- No activation that exists at a machine, or that a step of another strand
from it compares, is under a strand the launcher has yet to start. -/
theorem Fork.away (F : Fork c env m p q a b) (new : (m.counts (m.originOf a.concerns)).started ≤ j) :
    b.concerns ≠ m.originOf a.concerns ++ [j] ∧
    ¬ m.originOf a.concerns ++ [j] <+: m.originOf b.concerns ∧
    ∀ act ∈ m.stepActs q b.concerns, ¬ m.originOf a.concerns ++ [j] <+: act.1 := by
  have inv := inv_reaches F.reach (inv_start c)
  have all := StrandOrigins.everyone F.reach
  obtain ⟨x, _, hx, _⟩ := (StrandOrigins.moved inv all F.right).resolve_left F.liveRight
  obtain ⟨z, _, hz, _⟩ := (StrandOrigins.moved inv all F.left).resolve_left F.live
  have fresh : ∀ {t}, Reserved m t → ¬ m.originOf a.concerns ++ [j] <+: t := by
    intro t used pre
    have := used _ _ pre
    omega
  have id : ∀ {t}, Present m t → Reserved m t := by
    rintro t ⟨st, ht⟩
    have used := inv.ids st (List.mem_of_find?_eq_some ht)
    rwa [foundId ht] at used
  have origin := inv.origin hx
  refine ⟨fun e => fresh (id ⟨x, hx⟩) ⟨[], (List.append_nil _).trans e.symm⟩, fresh origin, ?_⟩
  intro act hit
  rcases compares F.right hx hit with held | ⟨_, i, mem, rfl⟩ | ⟨e, _⟩ | ⟨i, _, _, rfl⟩
  · exact fresh ((all b.concerns x hx).owner act held).used
  · exact fresh (id ((all b.concerns x hx).kids i (List.mem_append_right _ mem)))
  · rw [e]
    exact fresh origin
  · intro pre
    rcases lastChild pre with above | e
    · exact fresh origin above
    · exact F.beside.1.ne (runningApart F.reach hz hx (List.append_inj' e rfl).1)

/-- A step that records no events leaves the contexts as they were. -/
theorem quiet_contexts (reach : Reached c env m) (step : stepAt c env.unordered m b = some n)
    (quiet : stepEvents m n = []) (live : b ≠ .terminate) (d : StrandId) : IsContext n d ↔ IsContext m d := by
  have keeps := MemberBeside.keepsStep reach step live
  constructor
  · rintro ⟨z, look, plain⟩
    cases there : m.strand? d with
    | some w =>
      obtain ⟨w', look', same, _⟩ := keeps.records d w there
      obtain rfl := Option.some.inj (look.symm.trans look')
      exact ⟨w, there, same.member.symm.trans plain⟩
    | none =>
      exfalso
      obtain ⟨x, _, hx, _⟩ := (StrandOrigins.moved (inv_reaches reach (inv_start c)) (StrandOrigins.everyone reach)
        step).resolve_left live
      have ne : d ≠ b.concerns := by
        rintro rfl
        rw [there] at hx
        cases hx
      obtain ⟨_, e, he, _⟩ := (stepAt_rel (inv_reaches reach (inv_start c)) step).strands d ne (by
        rw [look, there]
        exact Option.some_ne_none z)
      simp [quiet] at he
  · rintro ⟨w, look, plain⟩
    obtain ⟨w', look', same, _⟩ := keeps.records d w look
    exact ⟨w', look', same.member.trans plain⟩

theorem Silent.contexts (path : Silent c env m n) (reach : Reached c env m) (d : StrandId) :
    IsContext n d ↔ IsContext m d := by
  induction path with
  | nil => exact Iff.rfl
  | cons step quiet _ ih =>
    refine (ih (reach.tail step)).trans (quiet_contexts reach step quiet ?_ d)
    rintro rfl
    exact StepSquare.stops step (silent_running reach step quiet)

/-- Origin `o` lies at or above the origin strand `s` runs in, on its side of
each context. -/
def Near (m : Machine P) (s o : StrandId) : Prop :=
  o <+: m.originOf s ∧ ∀ d, d ≠ [] → IsContext m d → (d <+: s ↔ d <+: o)

/-- A launch beside steps that record no events starts a member that the
machine after them starts too, and the two births agree for it and on each
activation near the launcher. -/
theorem Silent.births (path : Silent c env m n) (I : Inputs c env) (reach : Reached c env m)
    (free : ¬ Race m.trace) (step : stepAt c env.unordered m a = some p) (live : a ≠ .terminate)
    (visible : stepEvents m p ≠ []) (running : p.ended = none)
    (new : (m.counts (m.originOf a.concerns)).started ≤ j) :
    ∃ q, stepAt c env.unordered n a = some q ∧ Clear (m.originOf a.concerns ++ [j]) p q ∧
      ∀ act : ActId, Near m a.concerns act.1 → Same act p q := by
  induction path generalizing p with
  | nil => exact ⟨p, step, .of_alike (.refl p), fun _ _ => .of_alike (.refl p)⟩
  | @cons x y z s next quiet rest ih =>
    have ne : a ≠ s := by
      rintro rfl
      obtain rfl := Option.some.inj (step.symm.trans next)
      exact visible quiet
    have F : Fork c env x p y a s := ⟨I, reach, free, step, next, live, ne, quiet⟩
    obtain ⟨off, away, far⟩ := F.away new
    obtain ⟨r, t, one, two, label, label', alike⟩ := F.exchange running
    have events : EventsAlike (stepEvents y t) (stepEvents x p) := label'.2.1
    have silent : stepEvents p r = [] := by
      have h : EventsAlike (stepEvents p r) (stepEvents x y) := label.2.1
      simpa [quiet] using h.1
    have beside := F.beside.1
    obtain ⟨w, side⟩ := F.replay
    obtain rfl := Option.some.inj (side.stepN.symm.trans two)
    have reachP : Reached c env p := reach.tail step
    have origin : p.originOf s.concerns = x.originOf s.concerns := by
      have same : p.strand? s.concerns = x.strand? s.concerns := by
        apply Classical.byContradiction
        intro change
        have rel := stepAt_rel (inv_reaches reach (inv_start c)) step
        obtain ⟨none_, _⟩ := rel.strands _ beside.ne.symm change
        obtain ⟨z, _, hz, _⟩ := (StrandOrigins.moved (inv_reaches reach (inv_start c))
          (StrandOrigins.everyone reach) next).resolve_left F.liveRight
        rw [none_] at hz
        cases hz
      unfold Machine.originOf
      rw [same]
    have acts : ∀ act ∈ p.stepActs r s.concerns, act ∈ x.stepActs y s.concerns :=
      fun act => (label.2.2.2 act).mp
    have first : Clear (x.originOf a.concerns ++ [j]) p r :=
      quiet_clear reachP one silent off (by rwa [origin]) fun act hit => far act (acts act hit)
    have vis : stepEvents y w ≠ [] := by
      intro empty
      exact visible (by simpa [empty] using events.symm.1)
    obtain ⟨q, last, more, near⟩ := ih (reach.tail next) (by rwa [quiet_trace reach next quiet]) two vis
      (side.ended.trans running) (by rw [beside.origin, beside.counts]; exact new)
    rw [beside.origin] at more
    refine ⟨q, last, (first.trans (.of_alike alike)).trans more, fun act close => ?_⟩
    have spare : act ∉ p.stepActs r s.concerns := fun hit => F.spared close.1 close.2 (acts act hit)
    refine ((quiet_same reachP one silent spare).trans (.of_alike alike)).trans
      (near act ⟨?_, fun d some_ ctx => ?_⟩)
    · rw [beside.origin]
      exact close.1
    · exact close.2 d some_ ((quiet_contexts reach next quiet F.liveRight d).mp ctx)

/-- The two launches of one member, from machines that steps recording no
events bring together, leave machines that agree for it and on each activation
near the launcher. -/
theorem Meet.births (h : Meet c env m n) (I : Inputs c env) (left : Reached c env m) (right : Reached c env n)
    (free : ¬ Race m.trace) (free' : ¬ Race n.trace) (x : stepAt c env.unordered m a = some p)
    (y : stepAt c env.unordered n a = some q) (live : a ≠ .terminate) (vx : stepEvents m p ≠ [])
    (vy : stepEvents n q ≠ []) (running : p.ended = none)
    (new : (m.counts (m.originOf a.concerns)).started ≤ j) :
    Clear (m.originOf a.concerns ++ [j]) p q ∧ ∀ act : ActId, Near m a.concerns act.1 → Same act p q := by
  obtain ⟨_, ends, actor, count, _, _⟩ := h.visible I left right free free' x y live vx vy
  have origin : n.originOf a.concerns = m.originOf a.concerns := by
    unfold Machine.originOf
    rw [actor]
  obtain ⟨u, v, l, r, same⟩ := h
  obtain ⟨w, sw, cw, nw⟩ := l.births I left free x live vx running new
  obtain ⟨d, sd, cd, nd⟩ := r.births I right free' y live vy (ends.symm.trans running) (j := j)
    (by rw [origin, ← count]; exact new)
  obtain ⟨d', sd', _, alike⟩ := alikeRespectsSteps C P c env u v w a (l.reached left) (r.reached right) same sw
  obtain rfl := Option.some.inj (sd.symm.trans sd')
  rw [origin] at cd
  refine ⟨(cw.trans (.of_alike alike)).trans cd.symm, fun act close => ?_⟩
  refine ((nw act close).trans (.of_alike alike)).trans (nd act ⟨?_, fun e some_ ctx => ?_⟩).symm
  · rw [origin]
    exact close.1
  · refine close.2 e some_ ((l.contexts left e).mp ?_)
    obtain ⟨z, look, plain⟩ := (r.contexts right e).mpr ctx
    exact ⟨z, (same.strands e).trans look, plain⟩

#print axioms Meet.births

end Kernel.AccessComparison
