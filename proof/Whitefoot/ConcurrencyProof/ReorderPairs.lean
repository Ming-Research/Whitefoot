import Whitefoot.ConcurrencyProof.ReorderItems
import Whitefoot.ConcurrencyProof.ReorderTree

/-!
# The exchanges the rearrangement makes (#1870)

`Given` is what the rearrangement has of an execution up to a machine `b` that
has not ended. An item of a path of drained steps is taken in the execution
once its strand has done the cleanups it owes next (`expandItem`), so two items
next to each other are the two steps of a `MemberPair`: a late member's step
and then one that is not late (`lateFirst`), or a step and then one of an
earlier member the first is outside of (`earlyAfter`). `allowed` gives from
them each exchange the serial order makes. `goBack` takes a last step, which
may end the execution, to before the late steps, and `goOn` takes a step from
before the late steps to after them.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

namespace Kernel
namespace ReorderPairs

open ReorderItems ReorderTree SerialOrder StrandTrace LateSteps

/-- What the rearrangement has of an execution up to the machine `b`. -/
structure Given {C P Q : Type} [Code C P] (c : C) (env : Env) (J : Judges Q) (T : Place → Owned → Prop)
    (b : Machine P) : Prop where
  cleanup : CleanupTransfers
  apart : MemberStepsApart
  spare : MemberStepsSpare
  facts : ChoiceFaithful (P := P) c env J T
  handles : HandlesFaithful (P := P) c env
  premises : CleanupPremises (P := P) c env
  quiet : NoExhaustion env
  reach : Reaches c env.unordered (Machine.start c) b
  live : b.ended = none

variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {T : Place → Owned → Prop}
  {b m n q p₁ p₂ p₂' p₃ p₄ d d' d₁ : Machine P} {x y : DrainedLabel} {z s t : StrandId} {k : MemberKey}
  {i j : Item} {w : List Item}

theorem Given.all (G : Given c env J T b) : ChoiceFaithful (P := P) c env.unordered J T :=
  G.facts.within (Env.Within.unordered G.quiet)

theorem Given.tree (G : Given c env J T b) : SerialOrder.Tree (Sib b) (Open b) := ReorderTree.tree G.all G.reach G.live

/-! ## The members' names on machines that agree but for cleanups -/

theorem sib_bare (h : Bare m n) : Sib m = Sib n := by
  funext x y
  refine propext ⟨?_, ?_⟩
  · rintro ⟨k, k', hx, hy, rest⟩
    exact ⟨k, k', (h.members _).mp hx, (h.members _).mp hy, rest⟩
  · rintro ⟨k, k', hx, hy, rest⟩
    exact ⟨k, k', (h.members _).mpr hx, (h.members _).mpr hy, rest⟩

theorem open_of_bare (h : Bare m n) (g : Open m z) : Open n z := by
  obtain ⟨st, look, active⟩ := g
  obtain ⟨st', look', same⟩ := h.look look
  exact ⟨st', look', (congrArg Strand.completed (a₁ := bare st') (a₂ := bare st) same).trans active⟩

theorem open_bare (h : Bare m n) : Open m = Open n :=
  funext fun _ => propext ⟨open_of_bare h, open_of_bare h.symm⟩

theorem late_bare (h : Bare m n) : ReorderTree.Late m = ReorderTree.Late n := by
  unfold ReorderTree.Late
  rw [sib_bare h, open_bare h]

theorem outside_bare (h : Bare m n) {x y : StrandId} (g : OutsideMember m x y) : OutsideMember n x y := by
  obtain ⟨z, k, mem, rest⟩ := g
  exact ⟨z, k, (h.members _).mp mem, rest⟩

/-- A machine whose drained form is like that of the last one of a path is
like `b`, where the path ends like `b`. -/
theorem Given.bareEnd (G : Given c env J T b) (last : Machine.AlikeButCleanup b.drain n)
    (reach : Reaches c env.unordered (Machine.start c) q) (alike : Machine.AlikeButCleanup q.drain n) :
    Bare b q :=
  (bare_reached G.premises G.reach).trans ((bare_of_alike last).trans
    ((bare_of_alike alike).symm.trans (bare_reached G.premises reach).symm))

/-! ## A late member's step beside a step that is not late -/

/-- The late member a step is taken in, and the open one before it. -/
theorem Given.latePair (G : Given c env J T b) (reach : Reaches c env.unordered (Machine.start c) p₁)
    (first : TakesStep c env p₁ p₂ x) (path : Reaches c env.unordered p₁ q)
    (late : ReorderTree.Late q (p₁.originOf x.source.concerns)) :
    ∃ z k st y k', (z, k) ∈ p₁.members ∧ k.taken = true ∧ p₁.strand? z = some st ∧ st.completed = false ∧
      z <+: p₁.originOf x.source.concerns ∧ (y, k') ∈ p₁.members ∧ k'.taken = true ∧ k'.origin = k.origin ∧
      Open q y ∧ Sib q y z := by
  obtain ⟨y, z, sib, op, pre⟩ := late
  have ⟨k', k, hy, hz, taken', taken, origin, site, _⟩ := sib
  obtain ⟨r, _, mv⟩ := moves reach first.step first.strand
  have mem := listed reach path mv.before pre hz taken
  obtain ⟨st, look, active⟩ := openAt G.all reach first.step first.strand mem taken pre
  exact ⟨z, k, st, y, k', mem, taken, look, active, pre,
    siblingBack path reach mem hy taken taken' origin.symm site.symm, taken', origin, op, sib⟩

theorem present_of (reach : Reaches c env.unordered (Machine.start c) m) (mem : (z, k) ∈ m.members)
    (taken : k.taken = true) : ∃ st, m.strand? z = some st :=
  Birth.listed reach z k mem taken

/-- A late member's step and the step after it that is not late. -/
theorem Given.lateFirst (G : Given c env J T b) (reach : Reaches c env.unordered (Machine.start c) p₁)
    (first : TakesStep c env p₁ p₂ x) (clean : CleanupReaches c env (· = y.source.concerns) p₂ p₃)
    (second : TakesStep c env p₃ p₄ y) (path : Reaches c env.unordered p₂ q)
    (late : ReorderTree.Late q (p₁.originOf x.source.concerns))
    (early : ¬ ReorderTree.Late q (p₃.originOf y.source.concerns)) :
    MemberPair c env p₁ x y ∧
      OutsideMember q (p₁.originOf x.source.concerns) (p₃.originOf y.source.concerns) := by
  have path₁ : Reaches c env.unordered p₁ q := .step _ _ _ _ first.step path
  have reach₂ := reach.tail first.step
  have reach₃ := reaches_append reach₂ clean.reaches
  have same : Bare p₂ p₃ := (cleaned G.premises clean reach₂ (liveBefore clean (live_of_step second.step))).2.2
  obtain ⟨z, k, st, u, k', mem, taken, look, active, pre, mem', taken', origin, op, sib⟩ :=
    G.latePair reach first path₁ late
  obtain ⟨_, _, mv⟩ := moves reach first.step first.strand
  obtain ⟨_, _, mv'⟩ := moves reach₃ second.step second.strand
  have under := (MemberBeside.ownerOf reach₃ mv'.before).under
  have ne : y.source.concerns ≠ x.source.concerns := by
    intro eq
    have own : ReorderTree.Late q x.source.concerns := (lateOrigin reach path₁ mv.before).mp late
    rw [← eq] at own
    exact early (late_above own under)
  have same' : p₁.originOf y.source.concerns = p₃.originOf y.source.concerns := by
    cases here : p₁.strand? y.source.concerns with
    | some r => exact (originKept reach first.step first.strand ne here).2.symm.trans (same.origin _)
    | none =>
      obtain ⟨_, later, _⟩ := same.symm.look mv'.before
      obtain ⟨o, eq⟩ := StrandOrigins.started reach first.step first.strand ne here later
      exact absurd (late_above late (Lineage.chain (eq ▸ ⟨[o], rfl⟩) under)) early
  have outside : ¬ z <+: p₃.originOf y.source.concerns := fun h => early ⟨u, z, sib, op, h⟩
  have mem₂ := (keepsAny reach first.step).members _ mem'
  have open₂ := openBack (keepsPath path reach₂) (present_of reach₂ mem₂ taken') op
  have starter : p₃.originOf y.source.concerns ≠ k'.origin :=
    starterWaits G.all reach₃ second.step second.strand ((same.members _).mp mem₂) taken' (open_of_bare same open₂)
  rw [origin] at starter
  refine ⟨⟨reach, live_of_step first.step, ⟨z, k, st, mem, taken, look, active, pre, ?_, ?_⟩,
    .inr (.inl ⟨p₂, p₃, p₄, first, clean, second⟩)⟩, z, k, (keepsPath path₁ reach).members _ mem, taken, pre,
    outside, starter⟩
  · rw [same']
    exact outside
  · rw [same']
    exact starter

/-- A late member's step and a step of the same machine that is not late. -/
theorem Given.lateBeside (G : Given c env J T b) (reach : Reaches c env.unordered (Machine.start c) p₁)
    (first : TakesStep c env p₁ p₂ x) (second : TakesStep c env p₁ p₂' y) (path : Reaches c env.unordered p₁ q)
    (late : ReorderTree.Late q (p₁.originOf x.source.concerns))
    (early : ¬ ReorderTree.Late q (p₁.originOf y.source.concerns)) : MemberPair c env p₁ x y := by
  obtain ⟨z, k, st, u, k', mem, taken, look, active, pre, mem', taken', origin, op, sib⟩ :=
    G.latePair reach first path late
  have open₁ := openBack (keepsPath path reach) (present_of reach mem' taken') op
  have starter := starterWaits G.all reach second.step second.strand mem' taken' open₁
  rw [origin] at starter
  exact ⟨reach, live_of_step first.step, ⟨z, k, st, mem, taken, look, active, pre,
    fun h => early ⟨u, z, sib, op, h⟩, starter⟩, .inl ⟨p₂, p₂', first, second⟩⟩

/-- A step outside a listed member and the member's step after it. -/
theorem Given.earlyAfter (G : Given c env J T b) (reach : Reaches c env.unordered (Machine.start c) p₁)
    (first : TakesStep c env p₁ p₂ y) (clean : CleanupReaches c env (· = x.source.concerns) p₂ p₃)
    (second : TakesStep c env p₃ p₄ x) (mem : (z, k) ∈ p₁.members) (taken : k.taken = true)
    (inside : z <+: p₃.originOf x.source.concerns) (outside : ¬ z <+: p₁.originOf y.source.concerns) :
    MemberPair c env p₁ x y ∧ p₁.originOf y.source.concerns ≠ k.origin := by
  have reach₂ := reach.tail first.step
  have reach₃ := reaches_append reach₂ clean.reaches
  have same : Bare p₂ p₃ := (cleaned G.premises clean reach₂ (liveBefore clean (live_of_step second.step))).2.2
  have mem₃ := (same.members _).mp ((keepsAny reach first.step).members _ mem)
  have open₂ := open_of_bare same.symm (openAt G.all reach₃ second.step second.strand mem₃ taken inside)
  have open₁ := openBack (keepsAny reach first.step) (present_of reach mem taken) open₂
  have ⟨st, look, active⟩ := open₁
  obtain ⟨_, _, mv⟩ := moves reach first.step first.strand
  obtain ⟨_, _, mv'⟩ := moves reach₃ second.step second.strand
  have below := (MemberBeside.ownerOf reach₃ mv'.before).longest z (present_of reach₃ mem₃ taken) inside
  have ne : x.source.concerns ≠ y.source.concerns := by
    intro eq
    rw [eq] at below
    exact outside (Lineage.chain below (MemberBeside.ownerOf reach mv.before).under)
  have within : z <+: p₁.originOf x.source.concerns := by
    cases here : p₁.strand? x.source.concerns with
    | some r =>
      rw [← (originKept reach first.step first.strand ne here).2, same.origin]
      exact inside
    | none =>
      have own : p₁.originOf x.source.concerns = x.source.concerns := by simp only [Machine.originOf, here]
      rw [own]
      exact below
  have starter := starterWaits G.all reach first.step first.strand mem taken open₁
  exact ⟨⟨reach, live_of_step first.step, ⟨z, k, st, mem, taken, look, active, within, outside, starter⟩,
    .inr (.inr ⟨p₂, p₃, p₄, first, clean, second⟩)⟩, starter⟩

/-! ## Items taken by an execution -/

/-- An item from the drained form of a machine: the cleanups its strand owes
next, and then the step. -/
structure Expanded (c : C) (env : Env) (m m₁ m₂ : Machine P) (i : Item) (l : DrainedLabel) (d' : Machine P) :
    Prop where
  clean : CleanupReaches c env (· = l.source.concerns) m m₁
  takes : TakesStep c env m₁ m₂ l
  label : l.Alike i.label
  origin : m₁.originOf l.source.concerns = i.origin
  alike : Machine.AlikeButCleanup m₂.drain d'
  distinct : d'.Distinct
  reach₁ : Reaches c env.unordered (Machine.start c) m₁
  reach₂ : Reaches c env.unordered (Machine.start c) m₂
  same : Bare m m₁

theorem Given.expandItem (G : Given c env J T b) (reach : Reaches c env.unordered (Machine.start c) m)
    (distinct : d.Distinct) (alike : Machine.AlikeButCleanup m.drain d) (step : itemStep c env d i = some d') :
    ∃ m₁ m₂ l, Expanded c env m m₁ m₂ i l d' := by
  obtain ⟨origin, step⟩ := itemStep_some.mp step
  obtain ⟨distinct', m₁, m₂, l, clean, takes, label, alike'⟩ :=
    expand G.cleanup G.premises reach distinct alike step
  have source : l.source = i.label.source := label.1.1
  have reach₁ := reaches_append reach clean.reaches
  have same : Bare m m₁ := (cleaned G.premises clean reach (liveBefore clean (live_of_step takes.step))).2.2
  refine ⟨m₁, m₂, l, ⟨?_, takes, label, ?_, alike', distinct', reach₁, reach₁.tail takes.step, same⟩⟩
  · rw [source]
    exact clean
  · rw [source, ← same.origin, ((bare_reached G.premises reach).trans (bare_of_alike alike)).origin]
    exact origin

theorem Expanded.events {m₁ m₂ : Machine P} {l : DrainedLabel} (h : Expanded c env m m₁ m₂ i l d') :
    l.events = stepEvents m₁ m₂ := congrArg (fun y : DrainedLabel => y.events) h.takes.label

/-- A step after which the execution goes on is labeled with no end. -/
theorem Expanded.running {m₁ m₂ : Machine P} {l : DrainedLabel} (h : Expanded c env m m₁ m₂ i l d')
    (live : m₂.ended = none) : ∀ e ∈ l.events, e.ending = false := by
  rw [h.events]
  exact ReorderEvents.runningEvents h.reach₁ h.takes.step h.takes.strand live

/-- Each item an execution takes is a step of it. -/
theorem runs_ran (h : Runs c env m w n) : Reaches c env.unordered (Machine.start c) m →
    ∀ i ∈ w, ∃ u u' r, Reaches c env.unordered (Machine.start c) u ∧
      stepAt c env.unordered u i.label.source = some u' ∧ i.label.source ≠ .terminate ∧
      u.strand? i.strand = some r ∧ u.originOf i.strand = i.origin ∧ Reaches c env.unordered u n := by
  induction h with
  | nil m => exact fun _ _ h => by cases h
  | item m m₁ m₂ n x l w clean taken label origin rest ih =>
    intro reach i hi
    have reach₁ := reaches_append reach clean.reaches
    rcases List.mem_cons.mp hi with rfl | hi
    · have source : l.source = i.label.source := label.1.1
      obtain ⟨r, _, mv⟩ := moves reach₁ taken.step taken.strand
      have step := taken.step
      have look := mv.before
      have strand := taken.strand
      rw [source] at step look strand
      exact ⟨m₁, m₂, r, reach₁, step, strand, look, origin, .step _ _ _ _ step rest.reaches⟩
    · exact ih (reach₁.tail taken.step) i hi

/-! ## The exchanges of the serial order -/

/-- What an exchange of two items gives the orders of the execution. -/
abbrev Fine (b : Machine P) (i j : Item) : Prop :=
  i.label.MayExchange j.label ∧ Exchangeable b i.origin j.origin

theorem Given.pass (G : Given c env J T b) (pair : MemberPair c env m x y) :
    x.MayPass y ∧ ((∀ e ∈ y.events, e.ending = false) → y.MayPass x) :=
  pair.mayPass G.apart G.spare G.facts G.handles

/-- Each exchange that brings the execution's items into the serial order is
allowed where it is made. -/
theorem Given.allowed (G : Given c env J T b) (last : Machine.AlikeButCleanup b.drain d) :
    Allowed (Sib b) (Open b) Item.origin (itemStep c env) (Machine.AlikeButCleanup (P := P))
      (fun i j => i.label.MayExchange j.label) (fun i j => Exchangeable b i.origin j.origin)
      (Machine.start c : Machine P).drain d := by
  intro pre post g y n path same sorted moved
  obtain ⟨k, before, rest⟩ := Confluence.Path.split pre _ _ _ path
  obtain ⟨k₁, stepG, rest⟩ := rest.uncons
  obtain ⟨k₂, stepY, rest⟩ := rest.uncons
  obtain ⟨p, runs, alikeP, distinctP⟩ :=
    expandPath G.cleanup G.premises before (.refl _) (startDrained (env := env)).1 (.refl _)
  have reachP := runs.reaches
  obtain ⟨m₁, m₂, lg, eg⟩ := G.expandItem reachP distinctP alikeP stepG
  obtain ⟨m₃, m₄, ly, ey⟩ := G.expandItem eg.reach₂ eg.distinct eg.alike stepY
  obtain ⟨q, runsQ, alikeQ, _⟩ := expandPath G.cleanup G.premises rest ey.reach₂ ey.distinct ey.alike
  have reachQ := reaches_append ey.reach₂ runsQ.reaches
  have like : Bare b q := G.bareEnd (last.trans same) reachQ alikeQ
  have liveQ : q.ended = none := like.ended.symm.trans G.live
  have path₄ : Reaches c env.unordered m₄ q := runsQ.reaches
  have path₂ : Reaches c env.unordered m₂ q :=
    reaches_append ey.clean.reaches (.step _ _ _ _ ey.takes.step path₄)
  have path₁ : Reaches c env.unordered m₁ q := .step _ _ _ _ eg.takes.step path₂
  have endG := eg.running (Lineage.openOfReaches path₂ liveQ)
  have endY := ey.running (Lineage.openOfReaches path₄ liveQ)
  obtain ⟨_, _, beside⟩ := List.pairwise_append.mp sorted
  have notYet : ∀ f ∈ pre, ¬ Before (Sib b) (Open b) g.origin f.origin := fun f hf => beside f hf g (by simp)
  obtain ⟨f, hf, less⟩ := moved
  have which : f ∈ pre ∨ f = g := by simpa using hf
  suffices done : lg.MayExchange ly ∧ Exchangeable b g.origin y.origin from
    ⟨done.1.congr eg.label ey.label, done.2⟩
  rcases less with ⟨a, z, sib, under, other⟩ | ⟨lateF, earlyY⟩
  · have ⟨ka, kz, memA, memZ, takenA, takenZ, origin, site, _⟩ := sib
    have outside : ¬ a <+: g.origin := by
      intro bad
      rcases which with hf | rfl
      · exact notYet f hf (.inl ⟨a, z, sib, bad, other⟩)
      · exact G.tree.apart sib bad other
    have memA' := (like.members _).mp memA
    have memZ' := (like.members _).mp memZ
    have listedZ : (z, kz) ∈ m₁.members := by
      rcases which with hf | rfl
      · obtain ⟨u, u', r, reachU, _, _, look, runsIn, pathU⟩ := runs_ran runs (.refl _) f hf
        have toQ := reaches_append pathU (reaches_append eg.clean.reaches path₁)
        have here := listed reachU toQ look (by rw [runsIn]; exact other) memZ' takenZ
        exact (keepsPath (reaches_append pathU eg.clean.reaches) reachU).members _ here
      · obtain ⟨r, _, mv⟩ := moves eg.reach₁ eg.takes.step eg.takes.strand
        exact listed eg.reach₁ path₁ mv.before (by rw [eg.origin]; exact other) memZ' takenZ
    have listedA := siblingBack path₁ eg.reach₁ listedZ memA' takenZ takenA origin.symm site.symm
    obtain ⟨pair, starter⟩ := G.earlyAfter eg.reach₁ eg.takes ey.clean ey.takes listedA takenA
      (by rw [ey.origin]; exact under) (by rw [eg.origin]; exact outside)
    rw [eg.origin] at starter
    exact ⟨DrainedLabel.mayExchange_iff.mpr ⟨(G.pass pair).2 endG, endY⟩,
      .inr ⟨a, ka, memA, takenA, under, outside, starter⟩⟩
  · have lateG : ReorderTree.Late b g.origin := by
      rcases which with hf | rfl
      · exact Classical.byContradiction fun no => notYet f hf (.inr ⟨lateF, no⟩)
      · exact lateF
    have lateG' := lateG
    have earlyY' : ¬ ReorderTree.Late b y.origin := earlyY
    rw [late_bare like, ← eg.origin] at lateG'
    rw [late_bare like, ← ey.origin] at earlyY'
    obtain ⟨pair, outside⟩ := G.lateFirst eg.reach₁ eg.takes ey.clean ey.takes path₂ lateG' earlyY'
    rw [eg.origin, ey.origin] at outside
    exact ⟨DrainedLabel.mayExchange_iff.mpr ⟨(G.pass pair).1, endY⟩, .inl (outside_bare like.symm outside)⟩

/-! ## The last step, before the late steps -/

theorem Given.goBack (G : Given c env J T b) (path : Confluence.Path (itemStep c env) d w n) :
    ∀ {m f : Machine P}, Reaches c env.unordered (Machine.start c) m → d.Distinct →
      Machine.AlikeButCleanup m.drain d → Machine.AlikeButCleanup b.drain n →
      (∀ i ∈ w, ReorderTree.Late b i.origin) → ¬ ReorderTree.Late b j.origin → itemStep c env n j = some f →
      ∃ f', itemStep c env d j = some f' ∧ f'.ended = f.ended ∧ ∀ i ∈ w, Exchangeable b i.origin j.origin := by
  induction path with
  | nil d => exact fun {_ f} _ _ _ _ _ _ step => ⟨f, step, rfl, fun _ h => by cases h⟩
  | cons d d₁ n i w stepI rest ih =>
    intro m f reach distinct alike last late early step
    obtain ⟨m₁, m₂, li, ei⟩ := G.expandItem reach distinct alike stepI
    obtain ⟨f₁, step₁, ended, others⟩ :=
      ih ei.reach₂ ei.distinct ei.alike last (fun i hi => late i (List.mem_cons_of_mem _ hi)) early step
    obtain ⟨m₃, m₄, lj, ej⟩ := G.expandItem ei.reach₂ ei.distinct ei.alike step₁
    obtain ⟨q, runsQ, alikeQ, _⟩ := expandPath G.cleanup G.premises rest ei.reach₂ ei.distinct ei.alike
    have like : Bare b q := G.bareEnd last (reaches_append ei.reach₂ runsQ.reaches) alikeQ
    have lateI := late i List.mem_cons_self
    rw [late_bare like, ← ei.origin] at lateI
    have earlyJ := early
    rw [late_bare like, ← ej.origin] at earlyJ
    obtain ⟨pair, outside⟩ := G.lateFirst ei.reach₁ ei.takes ej.clean ej.takes runsQ.reaches lateI earlyJ
    rw [ei.origin, ej.origin] at outside
    have pass : i.label.MayPass j.label := (G.pass pair).1.congr ei.label ej.label
    obtain ⟨originJ, taken⟩ := itemStep_some.mp step₁
    obtain ⟨_, takenI⟩ := itemStep_some.mp stepI
    have good : Drained c env d := ⟨distinct, m, reach, alike⟩
    obtain ⟨e, before, same⟩ :=
      (G.cleanup.2.2.2.2.2 C P c env d d₁ i.label j.label G.premises good takenI pass).1 f₁ taken
    have ne : j.strand ≠ i.strand := Ne.symm pass.1.1
    refine ⟨e, itemStep_some.mpr ⟨?_, before⟩, same.trans ended, fun x hx => ?_⟩
    · rw [← drainedOrigin G.cleanup G.premises good takenI ne (present before)]
      exact originJ
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact .inl (outside_bare like.symm outside)
      · exact others x hx

/-! ## A step taken before the late steps, after them -/

theorem endsOf_alike (h : x.Alike y) (o : ObjId) : x.endsOf o = y.endsOf o := by
  have same := congrArg List.length (h.1.2.1.ordered (.handleEnd o))
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter] at same
  exact same

/-- How many host effects a label shows. -/
def hosts (x : DrainedLabel) : Nat := (x.events.filter Event.host).length

theorem hosts_alike (h : x.Alike y) : hosts x = hosts y := congrArg List.length (h.1.2.1.ordered .host)

/-- The turns of a step, by the kind of effect and its place among those of
its kind. -/
theorem nth {f : Effect} : ∀ {es : List Effect} {k : Nat}, k < es.count f →
    ∃ i, es[i]? = some f ∧ (es.take i).count f = k
  | [], _, h => by simp at h
  | a :: es, k, h => by
    by_cases eq : a = f
    · subst eq
      cases k with
      | zero => exact ⟨0, rfl, rfl⟩
      | succ k =>
        rw [List.count_cons_self] at h
        obtain ⟨i, at', count⟩ := nth (f := a) (es := es) (k := k) (by omega)
        exact ⟨i + 1, at', by rw [List.take_succ_cons, List.count_cons_self, count]⟩
    · rw [List.count_cons_of_ne eq] at h
      obtain ⟨i, at', count⟩ := nth (es := es) h
      exact ⟨i + 1, at', by rw [List.take_succ_cons, List.count_cons_of_ne eq, count]⟩

theorem turns {E : Env} {es : List Effect} : stepInTurn E m s es = true ↔
    ∀ f k, k < es.count f → inTurn E m s k f = true := by
  unfold stepInTurn
  rw [List.all_eq_true]
  constructor
  · intro all f k less
    obtain ⟨i, at', count⟩ := nth less
    have here := all i (List.mem_range.mpr (List.getElem?_eq_some_iff.mp at').1)
    simp only [at', count] at here
    exact here
  · intro each i _
    split
    · rename_i f at'
      exact each f _ (count_take_lt at')
    · rfl

/-- The host's termination has come at none of the places a step takes. -/
theorem Given.room (G : Given c env J T b) (reach : Reaches c env.unordered (Machine.start c) m)
    (distinct : d.Distinct) (alike : Machine.AlikeButCleanup m.drain d) (step : itemStep c env d i = some d') :
    ∀ k, k < hosts i.label → terminatesBy env (d.hostDone + k) = false := by
  obtain ⟨m₁, m₂, l, e⟩ := G.expandItem reach distinct alike step
  have counted := ReorderItems.counted e.reach₁
  obtain ⟨u, es, eq, tally, _, turn⟩ := StepOrders.stepTally counted.record e.takes.step e.takes.strand
  obtain ⟨new, tr, each⟩ := StepOrders.orderedEvents tally
  intro k less
  have count : hosts l = es.count .host := by
    unfold hosts
    rw [e.events, eq, StepCounts.stepEvents_append (n := commit u es) tr, ← List.countP_eq_length_filter]
    exact (each .host (by simp)).1
  have here := turns.mp turn .host k (by rw [← count, hosts_alike e.label]; exact less)
  have done : d.hostDone = m₁.hostDone :=
    ((bare_of_alike alike).symm.trans ((bare_reached G.premises reach).symm.trans e.same)).hostDone
  simp only [inTurn, Bool.and_eq_true, Bool.not_eq_true'] at here
  rw [done]
  exact here.2

/-- A late step and one that is not, of one drained machine. -/
theorem Given.together (G : Given c env J T b) (reach : Reaches c env.unordered (Machine.start c) m)
    (distinct : d.Distinct) (alike : Machine.AlikeButCleanup m.drain d) (stepI : itemStep c env d i = some d₁)
    (rest : Confluence.Path (itemStep c env) d₁ w n) (last : Machine.AlikeButCleanup b.drain n)
    (stepJ : itemStep c env d j = some d') (late : ReorderTree.Late b i.origin)
    (early : ¬ ReorderTree.Late b j.origin) : i.label.MayPass j.label ∧ d.LeavesShared i.label j.label := by
  have live : m.ended = none := by
    obtain ⟨_, _, taken, _⟩ := drainedStep_some.mp (itemStep_some.mp stepI).2
    exact ((bare_reached G.premises reach).trans (bare_of_alike alike)).ended.trans (live_of_step taken)
  obtain ⟨u, clean, own⟩ := (cleanupsSettle.2 C P c env m G.premises reach live).2
    fun s => s = i.strand ∨ s = j.strand
  obtain ⟨_, drained, same⟩ := cleaned G.premises clean reach live
  have reachU := reaches_append reach clean.reaches
  have alikeU := drained.symm.trans alike
  have likeD : Bare u d := (bare_reached G.premises reachU).trans (bare_of_alike alikeU)
  obtain ⟨originI, takenI⟩ := itemStep_some.mp stepI
  obtain ⟨originJ, takenJ⟩ := itemStep_some.mp stepJ
  obtain ⟨distinct₁, u₁, li, takesI, labelI, alike₁⟩ :=
    expandHere G.cleanup G.premises reachU distinct alikeU takenI (own _ (.inl rfl))
  obtain ⟨_, u₂, lj, takesJ, labelJ, _⟩ :=
    expandHere G.cleanup G.premises reachU distinct alikeU takenJ (own _ (.inr rfl))
  have reach₁ := reachU.tail takesI.step
  obtain ⟨q, runsQ, alikeQ, _⟩ := expandPath G.cleanup G.premises rest reach₁ distinct₁ alike₁
  have like : Bare b q := G.bareEnd last (reaches_append reach₁ runsQ.reaches) alikeQ
  have sourceI : li.source = i.label.source := labelI.1.1
  have sourceJ : lj.source = j.label.source := labelJ.1.1
  rw [late_bare like, ← originI, ← likeD.origin] at late
  rw [late_bare like, ← originJ, ← likeD.origin] at early
  change ReorderTree.Late q (u.originOf i.label.source.concerns) at late
  change ¬ ReorderTree.Late q (u.originOf j.label.source.concerns) at early
  rw [← sourceI] at late
  rw [← sourceJ] at early
  have pair := G.lateBeside reachU takesI takesJ (.step _ _ _ _ takesI.step runsQ.reaches) late early
  refine ⟨(G.pass pair).1.congr labelI labelJ, fun o ob found shared mine other => ?_⟩
  have leaves := (G.apart C P Q c env J T u li lj G.facts G.handles pair).2 ⟨u₁, u₂, takesI, takesJ⟩
  rw [← endsOf_alike labelI] at mine ⊢
  rw [← endsOf_alike labelJ] at other ⊢
  exact leaves o ob ((likeD.objects o ob shared).mpr found) shared mine other

theorem Given.goOn (G : Given c env J T b) (path : Confluence.Path (itemStep c env) d w n) :
    ∀ {m f : Machine P}, Reaches c env.unordered (Machine.start c) m → d.Distinct →
      Machine.AlikeButCleanup m.drain d → Machine.AlikeButCleanup b.drain n →
      (∀ i ∈ w, ReorderTree.Late b i.origin) → ¬ ReorderTree.Late b j.origin →
      (∀ i ∈ w, hosts i.label = 0 ∨ hosts j.label = 0) → itemStep c env d j = some f →
      ∃ f', itemStep c env n j = some f' := by
  induction path with
  | nil d => exact fun {_ f} _ _ _ _ _ _ _ step => ⟨f, step⟩
  | cons d d₁ n i w stepI rest ih =>
    intro m f reach distinct alike last late early alone step
    obtain ⟨pass, leaves⟩ :=
      G.together reach distinct alike stepI rest last step (late i List.mem_cons_self) early
    obtain ⟨originJ, taken⟩ := itemStep_some.mp step
    obtain ⟨_, takenI⟩ := itemStep_some.mp stepI
    have good : Drained c env d := ⟨distinct, m, reach, alike⟩
    have places : ∀ k, k < hosts i.label + hosts j.label → terminatesBy env (d.hostDone + k) = false := by
      intro k less
      rcases alone i List.mem_cons_self with none | none
      · exact G.room reach distinct alike step k (by omega)
      · exact G.room reach distinct alike stepI k (by omega)
    obtain ⟨f₁, after, _⟩ :=
      (G.cleanup.2.2.2.2.2 C P c env d d₁ i.label j.label G.premises good takenI pass).2 f taken places leaves
    have ne : j.strand ≠ i.strand := Ne.symm pass.1.1
    have step₁ : itemStep c env d₁ j = some f₁ := itemStep_some.mpr ⟨by
      rw [drainedOrigin G.cleanup G.premises good takenI ne (present taken)]
      exact originJ, after⟩
    obtain ⟨m₁, m₂, li, ei⟩ := G.expandItem reach distinct alike stepI
    exact ih ei.reach₂ ei.distinct ei.alike last (fun i hi => late i (List.mem_cons_of_mem _ hi)) early
      (fun i hi => alone i (List.mem_cons_of_mem _ hi)) step₁

end ReorderPairs
end Kernel
