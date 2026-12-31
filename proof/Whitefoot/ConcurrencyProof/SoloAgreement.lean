module

public import Whitefoot.ConcurrencyProof.FrameRepeated
public import Whitefoot.ConcurrencyProof.IndependentReads
public import Whitefoot.ConcurrencyProof.ObjectBirths

/-!
# One strand's steps from two machines that agree beside other strands (PAR-1, PAR-2)

Two machines that differ only in what other strands' activations hold, in the
records of those strands and in what other origins have counted agree for a
strand `y` (`Agree`). A step of `y` that names no binding of those activations
is taken alike from either, and leaves them agreeing (`Agree.step`), and so is
a run of such steps (`Agree.path`).

Neither machine need be one an execution reaches: a member that runs alone
runs the sites inside it in order, where the execution may take them. What is
asked of a machine is what every step keeps under any environment (`Sound`).
That the steps name no binding of the others is asked of the run at hand, at
the steps it takes (`Local`), and of no other run.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

@[expose] public section


namespace Kernel.SoloAgreement

open FrameStep StrandOrigins StepActs StepSquare IndependentReads Lineage

variable {C P : Type} [Code C P] {c : C} {env : Env} {m n u u' v v' w : Machine P}
  {y : StrandId} {gone : ActId → Prop}

/-! ## What every step keeps -/

/-- What a step of any source, under any environment, keeps of a machine. -/
structure Sound (m : Machine P) : Prop where
  safe : Reachability.Safe m
  inv : Inv m
  everyone : Everyone m
  placed : PlaceFrame.Valid m

theorem Sound.step (h : Sound m) {src : StepSource} (step : stepAt c env m src = some n) : Sound n where
  safe := ((Reachability.walk c env src.concerns).source (Reachability.host src.concerns)
    ⟨FrameStep.Rel.refl h.inv, h.safe⟩ step).2
  inv := (stepAt_rel h.inv step).now
  everyone := everyone_step h.inv h.everyone step
  placed := (PlaceFrame.step h.placed step).valid

theorem Sound.reached (path : Reaches c env (Machine.start c) m) : Sound m where
  safe := Reachability.reached path
  inv := inv_reaches path (inv_start c)
  everyone := StrandOrigins.everyone path
  placed := PlaceFrame.reached path

theorem Sound.alone {inside : Machine P → Prop} (h : Sound m) (path : StepsAlone c env y inside m n) : Sound n := by
  induction path with
  | refl => exact h
  | step _ _ _ _ first _ ih => exact ih (h.step (src := .strand y) first)

omit [Code C P] in
theorem Sound.framed (h : Sound m) : FrameSample.Framed m :=
  ⟨h.inv, h.safe.1.1, h.safe.1.2, h.safe.bound⟩

/-- What a step's events decide of the objects there were and of the bindings
out of scope. -/
theorem Sound.told (h : Sound m) {src : StepSource} (step : stepAt c env m src = some n) :
    FrameReads.Told src.concerns m n := by
  have numbered : ∀ o ob, m.obj? o = some ob → o.2 < (m.counts o.1).creations := by
    intro o ob ho
    unfold Machine.obj? at ho
    obtain ⟨z, hz, _⟩ := Option.map_eq_some_iff.mp ho
    have e : z.1 = o := by simpa using List.find?_some hz
    exact e ▸ h.safe.bound z.1 z.2 (List.mem_of_find?_eq_some hz)
  exact ((FrameReads.toldWalk c env src.concerns).source (FrameReads.toldHost src.concerns)
    ⟨FrameStep.Rel.refl h.inv, FrameReads.Told.refl h.inv.record numbered⟩ step).2

/-- The bindings out of scope after a step, by its events. -/
theorem Sound.scopes (h : Sound m) {src : StepSource} (step : stepAt c env m src = some n) {act : ActId}
    {name : String} (no : act ∉ m.stepActs n src.concerns) :
    Root.binding act name ∈ n.endedBindings ↔
      (stepEvents m n).foldl (outAfter (.binding act name)) (.binding act name ∈ m.endedBindings) :=
  ((h.told step).scopes _ fun act' name' e g => no (by
    cases e
    exact FrameReads.gone_acts h.inv g)).trans (noted_all _ _ _)

/-! ## Agreement beside other strands -/

/-- Two machines agree for strand `y`: on all they hold but the bindings of
the activations `gone`, on the record of `y`, and on what the origins at or
under `y` have counted. -/
structure Agree (gone : ActId → Prop) (y : StrandId) (u v : Machine P) : Prop where
  ended : v.ended = u.ended
  strand : v.strand? y = u.strand? y
  counts : ∀ o, y <+: o → v.counts o = u.counts o
  roots : ∀ r, (∀ act name, r = .binding act name → ¬ gone act) → v.store.root? r = u.store.root? r
  acts : ∀ act, ¬ gone act → (act ∈ v.store.acts ↔ act ∈ u.store.acts)
  scopes : ∀ act name, ¬ gone act → (Root.binding act name ∈ v.endedBindings ↔ Root.binding act name ∈ u.endedBindings)
  objects : ∀ o, v.obj? o = u.obj? o
  walks : ∀ o, v.walk? o = u.walk? o

omit [Code C P] in
theorem Agree.symm (A : Agree gone y u v) : Agree gone y v u where
  ended := A.ended.symm
  strand := A.strand.symm
  counts o h := (A.counts o h).symm
  roots r h := (A.roots r h).symm
  acts act h := (A.acts act h).symm
  scopes act name h := (A.scopes act name h).symm
  objects o := (A.objects o).symm
  walks o := (A.walks o).symm

omit [Code C P] in
theorem Agree.trans (A : Agree gone y u v) (B : Agree gone y v w) : Agree gone y u w where
  ended := B.ended.trans A.ended
  strand := B.strand.trans A.strand
  counts o h := (B.counts o h).trans (A.counts o h)
  roots r h := (B.roots r h).trans (A.roots r h)
  acts act h := (B.acts act h).trans (A.acts act h)
  scopes act name h := (B.scopes act name h).trans (A.scopes act name h)
  objects o := (B.objects o).trans (A.objects o)
  walks o := (B.walks o).trans (A.walks o)

omit [Code C P] in
theorem Agree.of_alike (h : Machine.Alike u v) : Agree gone y u v where
  ended := h.ended.symm
  strand := (h.strands y).symm
  counts o _ := (h.counts o).symm
  roots r _ := (h.store r).symm
  acts act _ := (h.acts act).symm
  scopes act name _ := (h.bindingEnds _).symm
  objects o := (h.objects o).symm
  walks o := (h.walks o).symm

omit [Code C P] in
/-- Two machines that agree but in fewer activations agree but in more. -/
theorem Agree.mono {more : ActId → Prop} (A : Agree gone y u v) (le : ∀ act, gone act → more act) :
    Agree more y u v where
  ended := A.ended
  strand := A.strand
  counts := A.counts
  roots r h := A.roots r fun act name e g => h act name e (le act g)
  acts act h := A.acts act fun g => h (le act g)
  scopes act name h := A.scopes act name fun g => h (le act g)
  objects := A.objects
  walks := A.walks

omit [Code C P] in
theorem Agree.reading (A : Agree gone y u v) {q : Place}
    (kept : ∀ act name, q.root = .binding act name → ¬ gone act) : FrameReads.Reads v.store u.store q := by
  refine FrameReads.reads_of_root (A.roots _ kept) ?_
  cases e : q.root with
  | binding act name =>
    apply Bool.eq_iff_iff.mpr
    simpa [Store.rootExists] using A.acts act (kept act name e)
  | _ => rfl

omit [Code C P] in
theorem Agree.origin (A : Agree gone y u v) : v.originOf y = u.originOf y := by
  unfold Machine.originOf
  rw [A.strand]

/-- What the agreement asks of a step of `y` from `u` to `u'`: its events name
no binding of the activations `gone`, and it neither has strands to join nor
tests a guard. -/
structure Local (gone : ActId → Prop) (y : StrandId) (u u' : Machine P) : Prop where
  names : ∀ e ∈ stepEvents u u', ∀ act name, e.names (.binding act name) → ¬ gone act
  alone : ∀ x, u.strand? y = some x → kidsOf x.frames x.mode = []
  unguarded : u.guardReads y = none

/-- An activation a step of `y` compares is of an origin at or under `y`. -/
theorem under (hu : Sound u) (step : stepAt c env u (.strand y) = some u')
    (alone : ∀ x, u.strand? y = some x → kidsOf x.frames x.mode = []) {act : ActId} (h : act ∈ u.stepActs u' y) :
    y <+: act.1 := by
  obtain ⟨x, _, hx, _⟩ := (StrandOrigins.moved hu.inv hu.everyone step).resolve_left (by simp)
  have hx : u.strand? y = some x := hx
  have own := ((hu.everyone y x hx).origin hu.inv hx).under
  rcases compares step hx h with held | ⟨_, i, mem, _⟩ | ⟨e, _⟩ | ⟨i, _, _, rfl⟩
  · exact ((hu.everyone y x hx).owner act held).under
  · have none_ : x.frames.flatMap Frame.children ++ joined x.mode = [] := alone x hx
    rw [(List.append_eq_nil_iff.mp none_).2] at mem
    cases mem
  · exact e ▸ own
  · exact own.trans (List.prefix_append _ _)

/-- The two machines agree on all that such a step reads. -/
theorem Agree.reads (A : Agree gone y u v) (hu : Sound u) (hv : Sound v)
    (far : ∀ act, gone act → ¬ y <+: act.1) (near : Local gone y u u') (free : env.inputs.termination = none)
    (step : stepAt c env.unordered u (.strand y) = some u') : ReadsAgree env.unordered u v u' y := by
  obtain ⟨x, _, hx, _⟩ := (StrandOrigins.moved hu.inv hu.everyone step).resolve_left (by simp)
  have hx : u.strand? y = some x := hx
  have own := ((hu.everyone y x hx).origin hu.inv hx).under
  have empty : x.frames.flatMap Frame.children ++ joined x.mode = [] := near.alone x hx
  have none_ := List.append_eq_nil_iff.mp empty
  have kept : ∀ act ∈ u.stepActs u' y, ¬ gone act := fun act h g => far act g (under hu step near.alone h)
  exact {
    ended := A.ended
    record := hv.inv.record.trans hu.inv.record.symm
    strand := A.strand
    counts := A.counts _ own
    joined := by
      intro st look t joins
      obtain rfl := Option.some.inj (hx.symm.trans look)
      have mem := joins_mem joins
      rw [none_.2] at mem
      cases mem
    children := by
      intro st look f hf t ht
      obtain rfl := Option.some.inj (hx.symm.trans look)
      have mem : t ∈ x.frames.flatMap Frame.children := List.mem_flatMap.mpr ⟨f, hf, ht⟩
      rw [none_.1] at mem
      cases mem
    places := by
      intro e he a kind
      have kept : ∀ act name, a.place.root = .binding act name → ¬ gone act := by
        intro act name root
        refine near.names e he act name ?_
        unfold Event.names
        rw [kind]
        exact root
      have here := A.reading kept
      refine ⟨here.exist, here.entry, fun q covers => ?_⟩
      have same : q.root = a.place.root := (ov_covers_iff.mp covers).1
      exact (A.reading (q := q) (by rw [same]; exact kept)).get
    activations := fun act h =>
      ⟨A.acts act (kept act h), fun name =>
        ⟨A.roots _ fun act' name' e => by
          cases e
          exact kept act h, A.scopes act name (kept act h)⟩⟩
    claims := by
      intro _ _ _ o _ _
      rw [A.objects o]
    added := by
      intro _ _ o _
      rw [A.objects o]
    used := by
      intro _ _ o _
      rw [A.objects o]
      exact ⟨rfl, A.walks o⟩
    guard := by
      intro g tests
      rw [near.unguarded] at tests
      cases tests
    terminates := by
      intro i _
      simp [terminatesBy, Env.unordered, free] }

/-- What two machines hold agrees after a step taken alike from both, but in
the activations in which it did not before. The step may be of any strand. -/
theorem Agree.after {src : StepSource} (A : Agree gone y u v) (hu : Sound u) (hv : Sound v)
    (step : stepAt c env u src = some u') (stepV : stepAt c env v src = some v')
    (events : EventsAlike (stepEvents v v') (stepEvents u u')) (ended : v'.ended = u'.ended)
    (acts : ∀ act ∈ v.stepActs v' src.concerns, act ∈ u.stepActs u' src.concerns)
    (written : ∀ q, Wrote (stepEvents u u') q → v'.store.get? q = u'.store.get? q)
    (compared : ∀ act ∈ u.stepActs u' src.concerns, (act ∈ v'.store.acts ↔ act ∈ u'.store.acts) ∧
      ∀ name, v'.store.root? (.binding act name) = u'.store.root? (.binding act name) ∧
        (Root.binding act name ∈ v'.endedBindings ↔ Root.binding act name ∈ u'.endedBindings))
    (created : ∀ e ∈ stepEvents u u', ∀ o, e.kind = .create o → v'.obj? o = u'.obj? o ∧ v'.walk? o = u'.walk? o)
    (strand : v'.strand? y = u'.strand? y) (counts : ∀ o, y <+: o → v'.counts o = u'.counts o) :
    Agree gone y u' v' := by
  have still : ∀ {a b : Machine P} {act : ActId}, act ∉ a.stepActs b src.concerns →
      (act ∈ a.store.acts ↔ act ∈ b.store.acts) :=
    fun no => Classical.byContradiction fun d => no (stepActs_of_changed d)
  have made : ∀ o, (∃ e ∈ stepEvents v v', e.kind = .create o) → ∃ e ∈ stepEvents u u', e.kind = .create o := by
    rintro o ⟨e, he, kind⟩
    obtain ⟨e', he', al⟩ := events.symm.mem he
    exact ⟨e', he', al.kind kind (by simp)⟩
  refine ⟨ended, strand, counts, ?_, ?_, ?_, ?_, ?_⟩
  · intro r kept
    by_cases own : ∃ act name, r = .binding act name ∧ act ∈ u.stepActs u' src.concerns
    · obtain ⟨act, name, rfl, h⟩ := own
      exact ((compared act h).2 name).1
    show v'.store.get? ⟨r, []⟩ = u'.store.get? ⟨r, []⟩
    refine PlaceFrame.lookup_of_shapes fun q hq => ?_
    have root : q.root = r := (ov_covers_iff.mp hq).1
    by_cases wrote : Wrote (stepEvents u u') q
    · rw [written q wrote]
    have left := (PlaceFrame.step hu.placed step).observes (p := q)
      (fun e he a kind writes => Bool.eq_false_iff.mpr fun covers => wrote ⟨e, he, a, kind, writes, covers⟩)
      (fun act name e => still fun h => own ⟨act, name, root.symm.trans e, h⟩)
    have right := (PlaceFrame.step hv.placed stepV).observes (p := q)
      (fun e he a kind writes => Bool.eq_false_iff.mpr fun covers =>
        wrote (Wrote.alike events.symm ⟨e, he, a, kind, writes, covers⟩))
      (fun act name e => still fun h => own ⟨act, name, root.symm.trans e, acts act h⟩)
    have before := (A.reading (q := q) (by rw [root]; exact kept)).get
    exact (congrArg Prod.snd right).symm.trans
      ((congrArg (Option.map Held.shape) before).trans (congrArg Prod.snd left))
  · intro act kept
    by_cases h : act ∈ u.stepActs u' src.concerns
    · exact (compared act h).1
    · exact (still fun h' => h (acts act h')).symm.trans ((A.acts act kept).trans (still h))
  · intro act name kept
    by_cases h : act ∈ u.stepActs u' src.concerns
    · exact ((compared act h).2 name).2
    · refine (hv.scopes stepV (name := name) fun h' => h (acts act h')).trans ?_
      rw [alike_fold (outAfter_alike (r := .binding act name)) events, propext (A.scopes act name kept)]
      exact (hu.scopes step (name := name) h).symm
  · intro o
    cases ho : u.obj? o with
    | some ob =>
      have hv₀ := (A.objects o).trans ho
      rw [((hv.told stepV).objects o ob hv₀).1, ((hu.told step).objects o ob ho).1]
      exact congrArg some (alike_fold after_alike events ob)
    | none =>
      have hv₀ := (A.objects o).trans ho
      by_cases new : ∃ e ∈ stepEvents u u', e.kind = .create o
      · obtain ⟨e, he, kind⟩ := new
        exact (created e he o kind).1
      · have left : u'.obj? o = none := Classical.byContradiction fun d =>
          new (ObjectBirths.created hu.inv.record step (.inl ⟨ho, d⟩))
        have right : v'.obj? o = none := Classical.byContradiction fun d =>
          new (made o (ObjectBirths.created hv.inv.record stepV (.inl ⟨hv₀, d⟩)))
        rw [left, right]
  · intro o
    by_cases new : ∃ e ∈ stepEvents u u', e.kind = .create o
    · obtain ⟨e, he, kind⟩ := new
      exact (created e he o kind).2
    · have left : u'.walk? o = u.walk? o := Classical.byContradiction fun d =>
        new (ObjectBirths.created hu.inv.record step (.inr d))
      have right : v'.walk? o = v.walk? o := Classical.byContradiction fun d =>
        new (made o (ObjectBirths.created hv.inv.record stepV (.inr d)))
      exact right.trans ((A.walks o).trans left.symm)

/-- A step of `y` that names nothing of the others is taken alike from a
machine that agrees for `y`, and leaves an agreeing one. -/
theorem Agree.step (A : Agree gone y u v) (hu : Sound u) (hv : Sound v)
    (far : ∀ act, gone act → ¬ y <+: act.1) (near : Local gone y u u') (free : env.inputs.termination = none)
    (step : stepAt c env.unordered u (.strand y) = some u') :
    ∃ v', stepAt c env.unordered v (.strand y) = some v' ∧ EventsAlike (stepEvents v v') (stepEvents u u') ∧
      Agree gone y u' v' := by
  have ag := A.reads hu hv far near free step
  obtain ⟨v', stepV, events, strand, counts, ended, written, compared, created, _, _⟩ :=
    FrameRepeated.repeats hu.framed hv.framed step ag
  have strand : v'.strand? y = u'.strand? y := strand
  have counts : v'.counts (u.originOf y) = u'.counts (u.originOf y) := counts
  have hv' := hv.step stepV
  have acts : ∀ act ∈ v.stepActs v' y, act ∈ u.stepActs u' y :=
    stepActs_among (src := .strand y) hu.inv
      (fun x hx g hg => (hv'.everyone y x hx).live g.act (List.mem_append_left _ (List.mem_map_of_mem hg)))
      step stepV A.strand ag.counts (congrArg (Option.map Strand.frames) strand) counts ended
  refine ⟨v', stepV, events, A.after hu hv step stepV events ended acts written compared created strand ?_⟩
  intro o pre
  by_cases here : o = u.originOf y
  · rw [here]
    exact counts
  · have left : u'.counts o = u.counts o := (stepAt_rel hu.inv step).counts o here
    have right : v'.counts o = v.counts o := (stepAt_rel hv.inv stepV).counts o fun e => here (e.trans A.origin)
    exact right.trans ((A.counts o pre).trans left.symm)

/-- A member that runs alone meets no termination of the host. -/
theorem Agree.solo (A : Agree gone y u v) (hu : Sound u) (hv : Sound v)
    (far : ∀ act, gone act → ¬ y <+: act.1) (near : Local gone y u u') (step : stepBy c env.solo u y = some u') :
    ∃ v', stepBy c env.solo v y = some v' ∧ EventsAlike (stepEvents v v') (stepEvents u u') ∧
      Agree gone y u' v' :=
  A.step (env := { env.inOrder with inputs := { env.inputs with termination := none } }) hu hv far near rfl step

/-- A run of `y` alone, each of whose steps names nothing of the others, is
taken from a machine that agrees with its first and ends in one that agrees
with its last. -/
theorem Agree.path (A : Agree gone y u v) (hu : Sound u) (hv : Sound v) (far : ∀ act, gone act → ¬ y <+: act.1)
    (path : StepsAlone c env.solo y (fun _ => True) u n)
    (near : ∀ a b, StepsAlone c env.solo y (fun _ => True) u a → stepBy c env.solo a y = some b →
      StepsAlone c env.solo y (fun _ => True) b n → Local gone y a b) :
    ∃ n', StepsAlone c env.solo y (fun _ => True) v n' ∧ Agree gone y n n' := by
  induction path generalizing v with
  | refl => exact ⟨v, .refl v, A⟩
  | step a b _ here first rest ih =>
    obtain ⟨v', stepV, _, B⟩ := A.solo hu hv far (near a b (.refl a) first rest) first
    obtain ⟨n', path, D⟩ := ih B (hu.step (src := .strand y) first) (hv.step (src := .strand y) stepV)
      fun a' b' pre => near a' b' (.step a b a' here first pre)
    exact ⟨n', .step v v' n' trivial stepV path, D⟩

#print axioms Agree.step
#print axioms Agree.path

end Kernel.SoloAgreement
