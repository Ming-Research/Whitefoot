import Whitefoot.ConcurrencyProof.CleanupSettle
import Whitefoot.ConcurrencyProof.MemberSteps
import Whitefoot.ConcurrencyProof.MemberBeside
import Whitefoot.ConcurrencyProof.ReorderEvents
import Whitefoot.ConcurrencyProof.SerialOrder
import Whitefoot.Rearrange

/-!
# The steps of an execution as items to rearrange (#1870)

The rearrangement works on drained steps (`drainedStep`). An item is a drained
step's label with the origin its strand runs in (`Item`), which the serial
order reads, and `itemStep` takes it where its strand runs in that origin.
Drained steps' exchanges are the items' (`itemExchanges`).

Every execution with open orders that the host has not terminated is a path of
items from the drained start (`projected`), and every path of items is taken
by an execution (`Runs`, `expandPath`): each item's strand does the cleanups
it owes first, and then takes the step. The two machines a drained form
connects agree in all that the cleanups leave (`Bare`), and a trace's ordered
effects, but for ends of handles of frozen and one-word objects, are those of
its items (`projected`, `Runs.follows`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

namespace Kernel
namespace ReorderItems

open CleanupOrder StepCounts

/-! ## What the cleanups leave -/

section
variable {P : Type} {m n k : Machine P} {s : StrandId} {x : Strand P}

/-- A strand's record without its count of steps and its queue. -/
def bare (st : Strand P) : Strand P := { st with steps := 0, pending := [] }

/-- Two machines agree but for the cleanup of frozen and one-word objects, how
many steps each strand took and what each owes. -/
structure Bare (m n : Machine P) : Prop where
  strands : ∀ s, (m.strand? s).map bare = (n.strand? s).map bare
  members : ∀ x, x ∈ m.members ↔ x ∈ n.members
  ended : m.ended = n.ended
  shared : m.shared = n.shared
  hostDone : m.hostDone = n.hostDone
  ends : m.ends = n.ends
  states : ∀ i, m.store.root? (.state i) = n.store.root? (.state i)
  kinds : ∀ o, (m.obj? o).map Obj.kind = (n.obj? o).map Obj.kind
  objects : ∀ o ob, ob.kind = .shared → (m.obj? o = some ob ↔ n.obj? o = some ob)

theorem Bare.refl (m : Machine P) : Bare m m :=
  ⟨fun _ => rfl, fun _ => .rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => .rfl⟩

theorem Bare.symm (h : Bare m n) : Bare n m :=
  ⟨fun s => (h.strands s).symm, fun x => (h.members x).symm, h.ended.symm, h.shared.symm, h.hostDone.symm,
    h.ends.symm, fun i => (h.states i).symm, fun o => (h.kinds o).symm, fun o ob k => (h.objects o ob k).symm⟩

theorem Bare.trans (h : Bare m n) (g : Bare n k) : Bare m k :=
  ⟨fun s => (h.strands s).trans (g.strands s), fun x => (h.members x).trans (g.members x),
    h.ended.trans g.ended, h.shared.trans g.shared, h.hostDone.trans g.hostDone, h.ends.trans g.ends,
    fun i => (h.states i).trans (g.states i), fun o => (h.kinds o).trans (g.kinds o),
    fun o ob k => (h.objects o ob k).trans (g.objects o ob k)⟩

theorem Bare.look (h : Bare m n) (e : m.strand? s = some x) : ∃ y, n.strand? s = some y ∧ bare y = bare x := by
  have same := h.strands s
  rw [e, Option.map_some] at same
  exact Option.map_eq_some_iff.mp same.symm

theorem Bare.origin (h : Bare m n) (s : StrandId) : m.originOf s = n.originOf s := by
  cases e : m.strand? s with
  | none =>
    have same := h.strands s
    rw [e] at same
    have none : n.strand? s = none := by
      cases f : n.strand? s with
      | none => rfl
      | some y =>
        rw [f] at same
        cases same
    simp only [Machine.originOf, e, none]
  | some x =>
    obtain ⟨y, hy, eq⟩ := h.look e
    simp only [Machine.originOf, e, hy]
    exact congrArg Strand.origin (a₁ := bare x) (a₂ := bare y) eq.symm

theorem bare_of_alike (h : Machine.AlikeButCleanup m n) : Bare m n := by
  refine ⟨fun s => ?_, h.members, h.ended, h.shared, h.hostDone, h.ends, fun i => h.store (.state i),
    fun o => by rw [h.objects o], fun o ob _ => by rw [h.objects o]⟩
  have same := congrArg (Option.map bare) (h.strands s)
  rw [Option.map_map, Option.map_map] at same
  exact same

/-- What a step of the view of the cleanups leaves. -/
structure Leaves (w w' : CleanupOrder.View) : Prop where
  states : ∀ i, w'.root (.state i) = w.root (.state i)
  kinds : ∀ x, (w'.obj x).map Obj.kind = (w.obj x).map Obj.kind
  objects : ∀ x ob, ob.kind = .shared → (w'.obj x = some ob ↔ w.obj x = some ob)

theorem unsharedRoot {ob : Obj} (kind : ob.kind ≠ .shared) (o : ObjId) :
    ∃ i, ob.kind.root o = .frozen i ∨ ob.kind.root o = .word i := by
  cases k : ob.kind with
  | shared => exact absurd k kind
  | frozen => exact ⟨o, .inl rfl⟩
  | word => exact ⟨o, .inr rfl⟩

theorem viewLeaves {w w' : CleanupOrder.View} {o : ObjId} (g : w.Good) (e : w.step o = some w') : Leaves w w' := by
  rcases g.cases e with ⟨ob, walk, at', rfl⟩ | ⟨ob, walk, h, at', rfl⟩
  · refine ⟨fun _ => rfl, fun x => ?_, fun x ob' kind => ?_⟩
    · rw [View.afterEnd_obj]
      by_cases eq : x = o
      · subst eq
        rw [ite_eq_left rfl, at'.obj]
        rfl
      · rw [ite_eq_right eq]
    · rw [View.afterEnd_obj]
      by_cases eq : x = o
      · subst eq
        rw [ite_eq_left rfl, at'.obj]
        constructor
        · intro same
          cases same
          exact absurd kind at'.kind
        · intro same
          cases same
          exact absurd kind at'.kind
      · rw [ite_eq_right eq]
  · obtain ⟨i, root⟩ := unsharedRoot at'.kind o
    refine ⟨fun j => ?_, fun x => ?_, fun x ob' kind => ?_⟩
    · rw [View.afterRelease_root]
      refine ite_eq_right fun same => ?_
      have same' : Root.state j = ob.kind.root o := same
      rcases root with r | r <;> rw [r] at same' <;> cases same'
    · rw [View.afterRelease_obj, Option.map_map]
      cases w.obj x <;> rfl
    · rw [View.afterRelease_obj]
      cases found : w.obj x with
      | none => simp
      | some ob₀ =>
        by_cases shared : ob₀.kind = .shared
        · have out : x ∉ ReplayOwed.walked walk h := by
            intro mem
            obtain ⟨ob₁, found', other⟩ := g.inner _ h at'.root ⟨i, root⟩ x (at'.perm.mem_iff.mp mem)
            cases found.symm.trans found'
            exact other shared
          rw [List.count_eq_zero.mpr out, Option.map_some, less_zero]
        · constructor
          · intro same
            cases same
            exact absurd kind shared
          · intro same
            cases same
            exact absurd kind shared

theorem pathLeaves {w w' : CleanupOrder.View} {os : List ObjId} (path : Confluence.Path View.step w os w') :
    w.Good → Leaves w w' := by
  induction path with
  | nil w => exact fun _ => ⟨fun _ => rfl, fun _ => rfl, fun _ _ _ => .rfl⟩
  | cons w w₁ w₂ o os e _ ih =>
    intro g
    have one := viewLeaves g e
    have rest := ih (g.step e)
    exact ⟨fun i => (rest.states i).trans (one.states i), fun x => (rest.kinds x).trans (one.kinds x),
      fun x ob k => (rest.objects x ob k).trans (one.objects x ob k)⟩

theorem bare_drain (g : m.Cleanable) : Bare m m.drain := by
  have d := drain_drains g
  obtain ⟨os, path⟩ := d.steps
  have left := pathLeaves path (goodView g)
  refine ⟨fun s => ?_, d.same.members, d.same.ended, d.same.shared, d.same.hostDone, d.same.ends,
    fun i => (left.states i).symm, fun o => (left.kinds o).symm, fun o ob k => (left.objects o ob k).symm⟩
  have same := congrArg (Option.map bare) (d.same.strands s)
  rw [Option.map_map, Option.map_map] at same
  exact same

/-! ## The ordered effects a trace is compared by -/

/-- An effect every order of which the inputs bind: not the end of a handle of
a frozen or one-word object `m` has. -/
def Relevant (m : Machine P) (x : Effect) : Prop :=
  x ≠ .inner ∧ ∀ o, x = .handleEnd o → ∀ ob, m.obj? o = some ob → ob.kind = .shared

theorem Relevant.bare {f : Effect} (r : Relevant m f) (h : Bare m n) : Relevant n f := by
  refine ⟨r.1, fun o eq ob found => ?_⟩
  have kind := h.kinds o
  rw [found] at kind
  obtain ⟨ob', found', same⟩ := Option.map_eq_some_iff.mp kind
  exact same ▸ r.2 o eq ob' found'

theorem endedOf_bare {o : ObjId} (h : Bare m n) (r : Relevant n (.handleEnd o)) :
    endedOf n o = endedOf m o := by
  cases found : n.obj? o with
  | none =>
    have kind := h.kinds o
    rw [found] at kind
    have none : m.obj? o = none := by
      cases f : m.obj? o with
      | none => rfl
      | some ob =>
        rw [f] at kind
        cases kind
    unfold endedOf
    rw [found, none]
  | some ob =>
    rw [endedOf_of found, endedOf_of ((h.objects o ob (r.2 o rfl ob found)).mpr found)]

end

/-! ## Items -/

/-- A drained step's label and the origin its strand runs in. -/
structure Item where
  label : DrainedLabel
  origin : StrandId

/-- The strand an item's step concerns. -/
abbrev Item.strand (x : Item) : StrandId := x.label.source.concerns

section
variable {C P : Type} [Code C P] {c : C} {env : Env} {m n d d' : Machine P} {l : DrainedLabel} {x : Item}
  {w : List Item} {s t : StrandId} {f : Effect}

noncomputable def itemStep (c : C) (env : Env) (d : Machine P) (x : Item) : Option (Machine P) :=
  if d.originOf x.strand = x.origin then drainedStep c env d x.label else none

theorem itemStep_some : itemStep c env d x = some d' ↔
    d.originOf x.strand = x.origin ∧ drainedStep c env d x.label = some d' := by
  unfold itemStep
  split
  · rename_i h
    exact ⟨fun e => ⟨h, e⟩, fun e => e.2⟩
  · rename_i h
    exact ⟨fun e => (by cases e), fun e => absurd e.1 h⟩

theorem bare_reached (hp : CleanupPremises c env) (reach : Reaches c env.unordered (Machine.start c) m) :
    Bare m m.drain := bare_drain (cleanable_of_reaches hp reach)

theorem liveBefore {who : StrandId → Prop} (path : CleanupReaches c env who m n) (live : n.ended = none) :
    m.ended = none := by
  cases path with
  | refl => exact live
  | step _ _ _ _ _ _ step _ => exact live_of_step step

theorem cleaned (hp : CleanupPremises c env) {who : StrandId → Prop} (path : CleanupReaches c env who m n)
    (reach : Reaches c env.unordered (Machine.start c) m) (live : m.ended = none) :
    n.ended = none ∧ Machine.AlikeButCleanup m.drain n.drain ∧ Bare m n := by
  have k := CleanupParts.cleanupReaches_drain cleanupsSettle hp path reach live
  exact ⟨k.1, k.2.2, (bare_reached hp reach).trans ((bare_of_alike k.2.2).trans
    (bare_reached hp (reaches_append reach path.reaches)).symm)⟩

/-- A drained step from the drained form of a machine whose stepping strand
owes no cleanup next is a step of the machine. -/
theorem expandHere (hT : CleanupTransfers) (hp : CleanupPremises c env)
    (reach : Reaches c env.unordered (Machine.start c) m) (distinct : d.Distinct)
    (alike : Machine.AlikeButCleanup m.drain d) (step : drainedStep c env d l = some d')
    (own : m.cleansNext l.source.concerns = false) :
    d'.Distinct ∧ ∃ m₂ l', TakesStep c env m m₂ l' ∧ l'.Alike l ∧ Machine.AlikeButCleanup m₂.drain d' := by
  obtain ⟨distinct', m₁, m₂, path, _, taken, label, alike'⟩ :=
    hT.1 C P c env m d d' l hp reach distinct alike step
  have same : m₁ = m := by
    cases path with
    | refl => rfl
    | step _ _ _ s who cleans _ _ =>
      have who : s = l.source.concerns := who
      rw [who, own] at cleans
      cases cleans
  rw [same] at taken label
  refine ⟨distinct', m₂, drainedLabelOf m m₂ l.source, ⟨taken, rfl, ?_, (drainedStep_some.mp step).1⟩,
    label, alike'⟩
  show m.sourceCleans l.source = false
  cases src : l.source with
  | strand x =>
    rw [src] at own
    exact own
  | host _ => rfl
  | terminate => rfl

/-- A drained step from the drained form of a machine is, after the cleanups
its strand owes next, a step of the machine. -/
theorem expand (hT : CleanupTransfers) (hp : CleanupPremises c env)
    (reach : Reaches c env.unordered (Machine.start c) m) (distinct : d.Distinct)
    (alike : Machine.AlikeButCleanup m.drain d) (step : drainedStep c env d l = some d') :
    d'.Distinct ∧ ∃ m₁ m₂ l', CleanupReaches c env (· = l.source.concerns) m m₁ ∧ TakesStep c env m₁ m₂ l' ∧
      l'.Alike l ∧ Machine.AlikeButCleanup m₂.drain d' := by
  have live : m.ended = none := by
    obtain ⟨_, _, taken, _⟩ := drainedStep_some.mp step
    exact ((drain_distinct (distinct_of_reaches reach)).2.symm.trans alike.ended).trans (live_of_step taken)
  obtain ⟨m₁, path, own⟩ := (cleanupsSettle.2 C P c env m hp reach live).2 (· = l.source.concerns)
  have same := (cleaned hp path reach live).2.1
  obtain ⟨distinct', m₂, l', taken, label, alike'⟩ := expandHere hT hp (reaches_append reach path.reaches)
    distinct (same.symm.trans alike) step (own _ rfl)
  exact ⟨distinct', m₁, m₂, l', path, taken, label, alike'⟩

/-- A drained step leaves the origin of every other strand. -/
theorem drainedOrigin (hT : CleanupTransfers) (hp : CleanupPremises c env) (good : Drained c env d)
    (step : drainedStep c env d l = some d') (ne : t ≠ l.source.concerns)
    (here : ∃ y, d.strand? t = some y) : d'.originOf t = d.originOf t := by
  obtain ⟨distinct, m, reach, alike⟩ := good
  obtain ⟨_, m₁, m₂, l', path, taken, label, alike'⟩ := expand hT hp reach distinct alike step
  have before : Bare m d := (bare_reached hp reach).trans (bare_of_alike alike)
  have reach₁ := reaches_append reach path.reaches
  have between := (cleaned hp path reach (liveBefore path (live_of_step taken.step))).2.2
  have after : Bare m₂ d' := (bare_reached hp (reach₁.tail taken.step)).trans (bare_of_alike alike')
  obtain ⟨_, hy⟩ := here
  obtain ⟨y, look, _⟩ := (before.symm.trans between).look hy
  obtain ⟨_, _, mv⟩ := StrandTrace.moves reach₁ taken.step taken.strand
  have kept := mv.adds.kept t y (fun eq => ne (by rw [eq, label.1.1])) look
  have origin : m₂.originOf t = m₁.originOf t := by simp only [Machine.originOf, kept, look]
  rw [← after.origin, origin, ← between.origin, before.origin]

theorem present (step : drainedStep c env d l = some d') : ∃ y, d.strand? l.source.concerns = some y := by
  obtain ⟨no, u, taken, _⟩ := drainedStep_some.mp step
  cases src : l.source with
  | terminate => exact absurd src no
  | strand s =>
    rw [src] at taken
    obtain ⟨b, es, raw⟩ := stepBy_next (show stepBy c env.unordered d s = some u from taken)
    obtain ⟨_, ⟨y, look, _⟩, _⟩ := stepStrand_next_shape raw
    exact ⟨y, look⟩
  | host s =>
    rw [src] at taken
    simp only [stepAt] at taken
    split at taken
    · unfold produceStep at taken
      split at taken
      · cases taken
      · rename_i y look
        exact ⟨y, look⟩
    · cases taken

/-- `drainedExchanges_of` for items. -/
theorem itemExchanges (hT : CleanupTransfers) (hp : CleanupPremises c env) :
    Confluence.Exchanges (itemStep c env) (Machine.AlikeButCleanup (P := P)) (Drained c env)
      fun a b => a.label.MayExchange b.label := by
  have D := drainedExchanges_of (P := P) hT c env hp
  refine ⟨D.refl, D.trans, ?_, ?_, ?_⟩
  · intro d e d' x g g' he step
    obtain ⟨origin, step⟩ := itemStep_some.mp step
    obtain ⟨e', step', he'⟩ := D.bisim d e d' x.label g g' he step
    exact ⟨e', itemStep_some.mpr ⟨((bare_of_alike he).origin _).symm.trans origin, step'⟩, he'⟩
  · intro d d' x g step
    exact D.goodStep d d' x.label g (itemStep_some.mp step).2
  · intro d d₁ d₂ a b g indep first second
    obtain ⟨origin, first⟩ := itemStep_some.mp first
    obtain ⟨origin', second⟩ := itemStep_some.mp second
    obtain ⟨d₁', d₂', first', second', same⟩ := D.exchange d d₁ d₂ a.label b.label g indep first second
    have ne : a.strand ≠ b.strand := indep.1.1
    refine ⟨d₁', d₂', itemStep_some.mpr ⟨?_, first'⟩, itemStep_some.mpr ⟨?_, second'⟩, same⟩
    · rw [← drainedOrigin hT hp g first (Ne.symm ne) (present first')]
      exact origin'
    · rw [drainedOrigin hT hp g first' ne (present first)]
      exact origin

/-! ## Executions that take items -/

/-- An execution with every order open that takes the items in turn: each
item's strand does the cleanups it owes next, and then takes the item's
step. -/
inductive Runs (c : C) (env : Env) : Machine P → List Item → Machine P → Prop where
  | nil (m : Machine P) : Runs c env m [] m
  | item (m m₁ m₂ n : Machine P) (x : Item) (l : DrainedLabel) (w : List Item) :
      CleanupReaches c env (· = x.strand) m m₁ → TakesStep c env m₁ m₂ l → l.Alike x.label →
      m₁.originOf x.strand = x.origin → Runs c env m₂ w n → Runs c env m (x :: w) n

theorem Runs.reaches (h : Runs c env m w n) : Reaches c env.unordered m n := by
  induction h with
  | nil m => exact .refl m
  | item m m₁ m₂ n x l w path taken _ _ _ ih =>
    exact reaches_append path.reaches (.step m₁ m₂ n _ taken.step ih)

theorem Runs.append {k : Machine P} {w' : List Item} (h : Runs c env m w n) :
    Runs c env n w' k → Runs c env m (w ++ w') k := by
  induction h with
  | nil m => exact id
  | item m m₁ m₂ n x l w path taken label origin _ ih =>
    exact fun g => .item m m₁ m₂ k x l (w ++ w') path taken label origin (ih g)

theorem Runs.split : ∀ (w : List Item) {w' : List Item} {m n : Machine P}, Runs c env m (w ++ w') n →
    ∃ k, Runs c env m w k ∧ Runs c env k w' n
  | [], _, m, _, h => ⟨m, .nil m, h⟩
  | x :: w, w', m, n, h => by
    cases h with
    | item _ m₁ m₂ _ _ l _ path taken label origin rest =>
      obtain ⟨k, first, second⟩ := Runs.split w rest
      exact ⟨k, .item m m₁ m₂ k x l w path taken label origin first, second⟩

theorem expandPath (hT : CleanupTransfers) (hp : CleanupPremises c env)
    (path : Confluence.Path (itemStep c env) d w d') :
    ∀ {m : Machine P}, Reaches c env.unordered (Machine.start c) m → d.Distinct →
      Machine.AlikeButCleanup m.drain d →
      ∃ n, Runs c env m w n ∧ Machine.AlikeButCleanup n.drain d' ∧ d'.Distinct := by
  induction path with
  | nil d => exact fun {m} _ distinct alike => ⟨m, .nil m, alike, distinct⟩
  | cons d d₁ d₂ x w step _ ih =>
    intro m reach distinct alike
    obtain ⟨origin, step⟩ := itemStep_some.mp step
    obtain ⟨distinct', m₁, m₂, l, path, taken, label, alike'⟩ := expand hT hp reach distinct alike step
    have reach₁ := reaches_append reach path.reaches
    have between := (cleaned hp path reach (liveBefore path (live_of_step taken.step))).2.2
    obtain ⟨n, runs, final⟩ := ih (reach₁.tail taken.step) distinct' alike'
    refine ⟨n, .item m m₁ m₂ n x l w path taken label ?_ runs, final⟩
    rw [← between.origin, ((bare_reached hp reach).trans (bare_of_alike alike)).origin]
    exact origin

/-! ## The ordered effects of a trace are those of its items -/

theorem counted {E : Env} (reach : Reaches c E (Machine.start c) m) : StepOrders.Counted m :=
  reaches_invariant (fun m : Machine P => StepOrders.Counted m) (StepOrders.counted_start c)
    (fun _ _ _ _ h step => (h.step step).1) reach

theorem trace_step {E : Env} {src : StepSource} (reach : Reaches c E (Machine.start c) m)
    (step : stepAt c E m src = some n) : n.trace.toList = m.trace.toList ++ stepEvents m n := by
  obtain ⟨t, ht⟩ := LateSteps.prefixStep reach step
  rw [stepEvents_append ht.symm]
  exact ht.symm

theorem Relevant.back {E : Env} (reach : Reaches c E (Machine.start c) m) (path : Reaches c E m n)
    (r : Relevant n f) : Relevant m f := by
  refine ⟨r.1, fun o eq ob found => ?_⟩
  obtain ⟨ob', found', kind⟩ := LateSteps.kindKept reach path found
  exact kind ▸ r.2 o eq ob' found'

/-- Cleanups add no effect the comparison counts. -/
theorem cleanupQuiet (hp : CleanupPremises c env) {who : StrandId → Prop} (path : CleanupReaches c env who m n)
    (reach : Reaches c env.unordered (Machine.start c) m) (live : m.ended = none) (r : Relevant n f) :
    n.trace.toList.filter (ordered f) = m.trace.toList.filter (ordered f) := by
  obtain ⟨live', _, same⟩ := cleaned hp path reach live
  have old := counted reach
  have new := counted (reaches_append reach path.reaches)
  obtain ⟨t, ht⟩ := (MemberBeside.keepsCleanup path reach).trace
  have count : n.trace.toList.countP (ordered f) = m.trace.toList.countP (ordered f) := by
    cases f with
    | inner => exact absurd rfl r.1
    | shared => rw [← new.shared, ← old.shared, same.shared]
    | host => rw [← new.host, ← old.host, same.hostDone]
    | ending => rw [← new.ends live', ← old.ends live, same.ends]
    | handleEnd o => rw [← new.handles, ← old.handles, endedOf_bare same r]
  rw [← ht, List.countP_append] at count
  have none : t.filter (ordered f) = [] := by
    rw [List.filter_eq_nil_iff]
    exact List.countP_eq_zero.mp (by omega)
  rw [← ht, List.filter_append, none, List.append_nil]

theorem Runs.follows (hp : CleanupPremises c env) (h : Runs c env m w n) :
    Reaches c env.unordered (Machine.start c) m → Relevant n f →
      n.trace.toList.filter (ordered f) =
        m.trace.toList.filter (ordered f) ++ w.flatMap fun x => x.label.events.filter (ordered f) := by
  induction h with
  | nil m => exact fun _ _ => (List.append_nil _).symm
  | item m m₁ m₂ n x l w path taken label _ rest ih =>
    intro reach r
    have reach₁ := reaches_append reach path.reaches
    have reach₂ := reach₁.tail taken.step
    have r₂ := r.back reach₂ rest.reaches
    have r₁ := r₂.back reach₁ (.step _ _ _ _ taken.step (.refl _))
    have events : l.events = stepEvents m₁ m₂ := congrArg (fun y : DrainedLabel => y.events) taken.label
    rw [ih reach₂ r, trace_step reach₁ taken.step, List.filter_append,
      cleanupQuiet hp path reach (liveBefore path (live_of_step taken.step)) r₁, List.flatMap_cons,
      ← label.1.2.1.ordered f, events, List.append_assoc]

/-- What an item's label shows of its strand: its ordered effects have the
item's origin, and the accesses a host event lists are among its events. -/
structure Fit (x : Item) : Prop where
  origin : ∀ e ∈ x.label.events, ∀ f, f ≠ .inner → ordered f e = true → e.origin = x.origin
  hosts : ∀ e ∈ x.label.events, ∀ a ∈ e.kind.hostAccesses, ∃ e' ∈ x.label.events, e'.kind = .access a

theorem fit_of {src : StepSource} (reach : Reaches c env.unordered (Machine.start c) m)
    (step : stepAt c env.unordered m src = some n) (no : src ≠ .terminate) :
    Fit ⟨drainedLabelOf m n src, m.originOf src.concerns⟩ :=
  ⟨fun _ he _ hf q => (StepOrders.orderedOrigins reach step no he hf q).2, ReorderEvents.listed reach step no⟩

theorem startDrained : Drained c env (Machine.start c : Machine P).drain :=
  ⟨(drain_distinct (distinct_of_reaches (c := c) (env := env.unordered) (.refl _))).1, _, .refl _, .refl _⟩

/-- A step to a machine the host has not terminated is not its termination,
and is from one it has not terminated. -/
theorem notTermination {E : Env} {src : StepSource} (reach : Reaches c E (Machine.start c) m)
    (step : stepAt c E m src = some n) (going : ¬ HostTerminated n) : src ≠ .terminate ∧ ¬ HostTerminated m := by
  have trace := trace_step reach step
  refine ⟨?_, fun ⟨e, he, rest⟩ => going ⟨e, by rw [trace]; exact List.mem_append_left _ he, rest⟩⟩
  rintro rfl
  simp only [stepAt] at step
  split at step
  · obtain ⟨status, tr, _⟩ := terminated (counted reach).record step
    exact going ⟨_, by rw [tr]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl), status, rfl⟩
  · cases step

/-- An execution that the host has not terminated is a path of items. -/
theorem projected (hT : CleanupTransfers) (hp : CleanupPremises c env)
    (reach : Reaches c env.unordered (Machine.start c) m) : ¬ HostTerminated m →
    ∃ w d, Confluence.Path (itemStep c env) (Machine.start c : Machine P).drain w d ∧
      Machine.AlikeButCleanup m.drain d ∧ (∀ x ∈ w, Fit x) ∧
      ∀ f, Relevant m f →
        m.trace.toList.filter (ordered f) = w.flatMap fun x => x.label.events.filter (ordered f) := by
  refine reaches_invariant (fun m : Machine P => ¬ HostTerminated m →
    ∃ w d, Confluence.Path (itemStep c env) (Machine.start c : Machine P).drain w d ∧
      Machine.AlikeButCleanup m.drain d ∧ (∀ x ∈ w, Fit x) ∧
      ∀ f, Relevant m f →
        m.trace.toList.filter (ordered f) = w.flatMap fun x => x.label.events.filter (ordered f)) ?_ ?_ reach
  · exact fun _ => ⟨[], _, .nil _, .refl _, fun _ h => (by cases h), fun _ _ => rfl⟩
  · intro m n src reach ih step going
    have trace := trace_step reach step
    obtain ⟨no, before⟩ := notTermination reach step going
    obtain ⟨w, d, path, alike, fits, follows⟩ := ih before
    have live := live_of_step step
    have one : Reaches c env.unordered m n := .step _ _ _ _ step (.refl _)
    obtain ⟨cleans, steps⟩ := hT.2.2.1 C P c env m n src hp reach step
    cases kind : m.sourceCleans src with
    | true =>
      cases src with
      | terminate => cases kind
      | host s => cases kind
      | strand s =>
        have path' : CleanupReaches c env (fun _ => True) m n := .step _ _ _ s trivial kind step (.refl _)
        refine ⟨w, d, path, (cleans kind).symm.trans alike, fits, fun f r => ?_⟩
        rw [cleanupQuiet hp path' reach live r]
        exact follows f (r.back reach one)
    | false =>
      obtain ⟨d₁, taken, alike₁⟩ := steps kind no
      have E := itemExchanges (P := P) hT hp
      have good : Drained c env d := E.goodPath path startDrained
      have here : Drained c env m.drain := ⟨(drain_distinct (distinct_of_reaches reach)).1, m, reach, .refl _⟩
      obtain ⟨d₂, taken', alike₂⟩ := (drainedExchanges_of hT c env hp).bisim _ _ _ _ here good alike taken
      refine ⟨w ++ [⟨drainedLabelOf m n src, m.originOf src.concerns⟩], d₂,
        path.append (.cons _ _ _ _ _ (itemStep_some.mpr ⟨?_, taken'⟩) (.nil _)), alike₁.trans alike₂, ?_, ?_⟩
      · exact (((bare_reached hp reach).trans (bare_of_alike alike)).origin _).symm
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact fits x hx
        · obtain rfl := List.mem_singleton.mp hx
          exact fit_of reach step no
      · intro f r
        rw [trace, List.filter_append, List.flatMap_append, follows f (r.back reach one)]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rfl

end

end ReorderItems
end Kernel
