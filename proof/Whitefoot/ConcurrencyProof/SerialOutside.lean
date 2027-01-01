module

public import Whitefoot.ConcurrencyProof.SerialApart
public import Whitefoot.ConcurrencyProof.MemberOtherSteps
public import Whitefoot.ConcurrencyProof.JoinFrozen

/-!
# A step outside an open site

A strand that is neither an open site's starter nor under one of its members,
and that takes a serial step, is in another context than the starter
(`outside_apart`): were it above the starter it would wait for the starter,
and were it beside it one of the two would be late. So the step changes
nothing in the site's region (`Covers.kept`), above and below alike, and the
site stays open (`outsideKeepsOpen`).

The step may be the one that ends the execution. What it changes is then what
the last row of its strand changes (`Invariants.endKeeps`).
-/

@[expose] public section


namespace Kernel.SerialSites

section
variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {T : CellDomain}
  {u v n : Machine P} {o : LevelSite P} {st x y : Strand P} {src : StepSource}

/-- The strand of a step has not completed, and waits at no join of a strand
that has not. -/
theorem stepping (all : Everywhere (P := P) c env J T) (reach : Reaches c env (Machine.start c) u)
    (step : stepAt c env u src = some v) (host : src ≠ .terminate) :
    ∃ y, u.strand? src.concerns = some y ∧ y.completed = false ∧
      ∀ js cells next, y.mode = .joining js cells next → y.pending = [] → Lineage.Clear u js := by
  have live : u.ended = none := by
    cases was : u.ended with
    | none => rfl
    | some w =>
      rw [endedTakesNoStep C P c env u src (by rw [was]; rfl)] at step
      cases step
  cases ended : v.ended with
  | none =>
    have steps := all.preserves (reach.tail step) ended
    exact (steps u v src reach step (.refl _) (steps.state ⟨reach, .step _ _ _ src step (.refl _)⟩)).stepping
  | some w =>
    rcases endsOnlyByItsSource C P c env u v src step live (by rw [ended]; exact Option.some_ne_none w) with
      eq | ⟨s, fs, ctl, rfl, ⟨y, f, store, evs, look, _, mode, frames, _⟩, _⟩
    · exact absurd eq host
    · refine ⟨y, look, ?_, fun js cells next joining => by rw [mode] at joining; cases joining⟩
      cases done : y.completed with
      | false => rfl
      | true =>
        have none := ((all.state reach live).get look).finished done
        rw [frames] at none
        cases none

/-- A strand under which a live strand is, each context above the one above
the other, waits at a join for a strand that has not completed. -/
theorem waits_above (h : Lineage.State c env u u) (gy : u.strand? y.id = some y)
    (gx : u.strand? x.id = some x) (lx : x.completed = false) (pre : y.id <+: x.id) (ne : y.id ≠ x.id)
    (contexts : ∀ z, IsContext u z → z <+: x.id → z <+: y.id) :
    ∃ js cells next, y.mode = .joining js cells next ∧ y.pending = [] ∧ ¬ Lineage.Clear u js := by
  revert pre ne contexts
  refine h.climb (fun t => y.id <+: t.id → y.id ≠ t.id → (∀ z, IsContext u z → z <+: t.id → z <+: y.id) →
    ∃ js cells next, y.mode = .joining js cells next ∧ y.pending = [] ∧ ¬ Lineage.Clear u js) ?_ ?_ x gx lx
  · intro t ht _ ctx pre ne contexts
    have back := contexts t.id ⟨t, ht, ctx⟩ (Lineage.self _)
    exact absurd (Lineage.equal pre (Lineage.lengthLe back)) ne
  · intro t ht live _ b p js _ _ wait ih pre ne contexts
    have ok := h.get wait.lookup
    by_cases here : y.id = p.id
    · have hp := wait.atParent
      rw [← here, gy] at hp
      cases hp
      exact ⟨js, _, _, wait.mode, wait.pending, fun clear => clear t.id wait.listed ⟨t, ht, live⟩⟩
    · rcases (wait.edge ok).parent ok.owner ⟨y, gy⟩ pre with sub | eq
      · exact ih sub here fun z hz up => contexts z hz (Lineage.chain up (wait.above ok).1)
      · exact absurd eq ne

/-- A strand outside an open site that is not late and does not wait for a
live strand is in another context than the site's starter. -/
theorem outside_apart (all : Everywhere (P := P) c env J T) (path : SerialReaches c env (Machine.start c) u)
    (live : u.ended = none) {L : Nat} (w : Waiter L o u st) (gy : u.strand? y.id = some y)
    (ly : y.completed = false)
    (idle : ∀ js cells next, y.mode = .joining js cells next → y.pending = [] → Lineage.Clear u js)
    (other : y.id ≠ o.site.starter.id) (under : ∀ z ∈ o.ids, ¬ z <+: y.id)
    (early : ¬ AfterIncomplete u y.origin) : ∃ z, IsContext u z ∧ ¬ (z <+: st.id ↔ z <+: y.id) := by
  refine Classical.byContradiction fun no => ?_
  have same : Lineage.SameContext u st.id y.id := fun z hz =>
    Classical.byContradiction fun bad => no ⟨z, hz, bad⟩
  have h := all.state path.reaches live
  have ne : st.id ≠ y.id := fun eq => other (eq ▸ w.id)
  have left : ¬ st.id <+: y.id := by
    intro pre
    obtain ⟨z, hz, sub⟩ := h.below w.look w.mode gy ly pre ne fun z hz s => (same z hz).mpr s
    exact under z hz sub
  have right : ¬ y.id <+: st.id := by
    intro pre
    obtain ⟨js, cells, next, mode, pending, busy⟩ :=
      waits_above h gy w.look w.live pre (Ne.symm ne) fun z hz s => (same z hz).mp s
    exact busy (idle js cells next mode pending)
  rcases fork_late h w.look w.live gy ly
    (fork (all.preserves path.reaches live) h w.look w.live gy ly same left right) with late | late
  · obtain ⟨_, _, facts⟩ := all u path.reaches
    refine SerialJoins.joining_not_late facts live path st.id st _ _ _ w.look w.live w.mode ?_
    rw [show u.originOf st.id = st.origin by simp [Machine.originOf, w.look]]
    exact late
  · exact early late

/-- A live strand `st` of `u` that has the site's region on its side of each
context, and reaches the objects its cells are in. The starter does, waiting
above or running for a member below. -/
structure Covers (o : LevelSite P) (u : Machine P) (st : Strand P) : Prop where
  look : u.strand? st.id = some st
  live : st.completed = false
  acts : ∀ a, o.actRegion a → Ordinary.Same u st.id a.1
  roots : ∀ r, o.targets r →
    (∃ a name, r = .binding a name) ∨ ∃ i, r = .state i ∧ i ∈ st.reach.holding

theorem Waiter.covers (all : Everywhere (P := P) c env J T) (reach : Reaches c env (Machine.start c) u)
    (live : u.ended = none) {L : Nat} (w : Waiter L o u st) : Covers o u st := by
  refine ⟨w.look, w.live, fun a ha z ctx => w.side (all.state reach live) (all.ordinary reach live) ctx ha, ?_⟩
  rintro r ⟨cl, hc, rfl⟩
  exact w.cell_root cl hc

/-- Nothing another strand may write is in the region, where a context is
above one of the two and not above the other. -/
theorem Covers.unwritten (ord : Ordinary.State u u) (alive : HeldLive.All u) (counted : HandlesCountedIn u)
    (g : Covers o u st) (gy : u.strand? y.id = some y) (ly : y.completed = false)
    (apart : ¬ Ordinary.Same u st.id y.id) {p : Place} (issued : Ordinary.Issuable u u y p) :
    ¬ o.region p.root := by
  intro inside
  have inBinding : ∀ a name, p.root = .binding a name → Ordinary.Same u st.id a.1 := by
    intro a name root
    rw [root] at inside
    exact g.acts a inside
  have kind : (∃ a name, p.root = .binding a name) ∨ ∃ i, p.root = .state i ∧ i ∈ st.reach.holding := by
    cases root : p.root with
    | binding a name => exact .inl ⟨a, name, rfl⟩
    | state i => rw [root] at inside; exact g.roots _ inside
    | constant i => rw [root] at inside; exact g.roots _ inside
    | frozen i => rw [root] at inside; exact g.roots _ inside
    | word i => rw [root] at inside; exact g.roots _ inside
  refine apart (ord.write alive counted (List.mem_of_find?_eq_some gy) ly issued
    (List.mem_of_find?_eq_some g.look) g.live ?_ inBinding ?_)
  · rcases kind with ⟨a, name, root⟩ | ⟨i, root, _⟩ <;> rw [root] <;> trivial
  · intro i root
    rcases kind with ⟨a, name, eq⟩ | ⟨j, eq, held⟩
    · rw [root] at eq
      cases eq
    · rw [root] at eq
      cases eq
      exact held

/-- A step of an execution that goes on is a move of its strand. -/
theorem moves (all : Everywhere (P := P) c env J T) (reach : Reaches c env (Machine.start c) u)
    (step : stepAt c env u src = some v) (live : u.ended = none) (after : v.ended = none) :
    Ordinary.Move u u v src.concerns := by
  have reach' := reach.tail step
  obtain ⟨_, _, facts⟩ := all v reach'
  have adv := Ordinary.advances facts after
  have keeps := Ordinary.keepsAlong adv reach (.step _ _ _ src step (.refl _)) (.refl _)
  have idx := (Ordinary.stateAlong adv ⟨reach', .refl _⟩).index
  exact adv u u v src reach step (.refl _) (all.ordinary reach live) fun z k mem ctx =>
    idx.apart z k mem (keeps.contexts z ctx)

/-- No write of such a step is in the region. -/
theorem Covers.writes (all : Everywhere (P := P) c env J T) (reach : Reaches c env (Machine.start c) u)
    (g : Covers o u st) (step : stepAt c env u src = some v) (live : u.ended = none) (after : v.ended = none)
    (apart : ¬ Ordinary.Same u st.id src.concerns) {e : Event} (he : e ∈ stepEvents u v) {a : Access}
    (kind : e.kind = .access a) (writes : a.writes = true) : ¬ o.region a.place.root := by
  obtain ⟨_, _, facts⟩ := all u reach
  obtain ⟨y, look, ly, log⟩ := (moves all reach step live after).trace
  have id := Ordinary.idOf look
  have ok := (log.events he).2.2
  rw [kind] at ok
  exact g.unwritten (all.ordinary reach live) (HeldLive.All.passed facts.faithful.counted ⟨reach, .refl _⟩)
    (facts.faithful.counted u ⟨reach, .refl _⟩) (by rw [id]; exact look) ly (by rw [id]; exact apart)
    (Ordinary.Issued.issuable (ok.2 writes))

/-- A step of a strand a context tells apart from the region's own changes
nothing in the region. -/
theorem Covers.kept (all : Everywhere (P := P) c env J T) (reach : Reaches c env (Machine.start c) u)
    (g : Covers o u st) (step : stepAt c env u src = some v) (host : src ≠ .terminate)
    (apart : ¬ Ordinary.Same u st.id src.concerns) :
    (∀ r, o.region r → v.store.root? r = u.store.root? r) ∧
      ∀ a, o.actRegion a → (a ∈ v.store.acts ↔ a ∈ u.store.acts) := by
  have live : u.ended = none := by
    cases was : u.ended with
    | none => rfl
    | some w =>
      rw [endedTakesNoStep C P c env u src (by rw [was]; rfl)] at step
      cases step
  have ord := all.ordinary reach live
  obtain ⟨_, _, facts⟩ := all u reach
  have counted := facts.faithful.counted u ⟨reach, .refl _⟩
  have alive : HeldLive.All u := HeldLive.All.passed facts.faithful.counted ⟨reach, .refl _⟩
  obtain ⟨y, look, ly, _⟩ := stepping all reach step host
  have id := Ordinary.idOf look
  have gy : u.strand? y.id = some y := by rw [id]; exact look
  have apart' : ¬ Ordinary.Same u st.id y.id := by rw [id]; exact apart
  have free := fun p issued => g.unwritten ord alive counted gy ly apart' (p := p) issued
  cases ended : v.ended with
  | none =>
    have move := moves all reach step live ended
    have acts : ∀ a, o.actRegion a → (a ∈ v.store.acts ↔ a ∈ u.store.acts) := by
      intro a ha
      refine Classical.byContradiction fun ne => ?_
      have change := move.acts a fun same => ne same.symm
      have context := ord.changed (fun _ ctx => ctx) change (List.mem_of_find?_eq_some g.look) g.live
        (g.acts a ha)
      have origin := (ord.strands y (List.mem_of_find?_eq_some look)).sameOrigin
      rw [Machine.originOf, look] at context
      exact apart' (context.trans origin.symm)
    refine ⟨fun r hr => ?_, acts⟩
    refine Classical.byContradiction fun ne => ?_
    rcases frameWrites C P c env u v src ⟨r, []⟩ reach step ne with
      ⟨e, he, a, kind, writes, over⟩ | ⟨a, name, root, change⟩
    · refine g.writes all reach step live ended apart he kind writes ?_
      rw [JoinFrozen.overlaps_root over]
      exact hr
    · have root : r = .binding a name := root
      rw [root] at hr
      exact change (acts a hr).symm
  | some w =>
    rcases (Invariants.endKeeps step live (by rw [ended]; exact Option.some_ne_none w)).2 with
      same | ⟨y', f, fs, evs, ctl, eq, turn, look', pending, mode, frames, exec⟩
    · rw [same]
      exact ⟨fun _ _ => rfl, fun _ _ => Iff.rfl⟩
    · subst eq
      cases Option.some.inj (gy.symm.trans (by rw [id]; exact look'))
      have mem := List.mem_of_find?_eq_some look
      have ok := ord.strands y mem
      have frame := ok.frames f (by rw [frames]; exact List.mem_cons_self)
      obtain ⟨_, _, facts'⟩ := all v (reach.tail step)
      have sources := facts'.faithful.stayLocal.1 u y f fs v.store evs ctl
        ⟨reach, v, turn, .refl _⟩ mem mode pending frames exec
      have named := Ordinary.RowLocal.ofSources sources ord.refs (by rw [frame.act]; exact frame.same)
        ok.copies
      obtain ⟨_, acts, checks⟩ := named.run ord.refs exec
      obtain ⟨_, _, changed⟩ := FrameStep.execRow_frame _ _ _ _ _ _ exec
        (FrameStep.inv_reaches reach (FrameStep.inv_start c)).bound
      refine ⟨fun r hr => ?_, fun a _ => by rw [acts]⟩
      refine Classical.byContradiction fun ne => ?_
      obtain ⟨_, _, ⟨a, value, he, writes, rfl, _⟩, over⟩ := (changed r).changes (q := ⟨r, []⟩) rfl ne
      have ok : Ordinary.Local u y.id a.place ∧ (a.writes = true → Ordinary.Granted u u y a.place) :=
        checks _ (List.mem_map.mpr ⟨_, he, rfl⟩)
      refine free a.place (.inl (ok.2 writes).1) ?_
      rw [JoinFrozen.overlaps_root over]
      exact hr

/-- A step leaves the record of a strand it does not concern. -/
theorem record_kept (reach : Reaches c env (Machine.start c) u) (step : stepAt c env u src = some v)
    {s : StrandId} (look : u.strand? s = some x) (ne : s ≠ src.concerns) : v.strand? s = some x := by
  by_cases same : v.strand? s = u.strand? s
  · rw [same, look]
  · have none := ((frameRecords C P c env u v src reach step).1 s ne same).1
    rw [look] at none
    cases none

/-- The step of a strand a context tells apart from the starter of an open site
keeps the site, where the strand is neither the starter nor a member. -/
theorem apart_keeps (all : Everywhere (P := P) c env J T) (reach : Reaches c env (Machine.start c) n)
    {L : Nat} (site : o.Open c env T n) (w : Waiter L o n st) (host : src ≠ .terminate)
    (step : stepAt c env n src = some v) (apart : ¬ Ordinary.Same n st.id src.concerns)
    (other : src.concerns ≠ o.site.starter.id) (away : ∀ z ∈ o.ids, z ≠ src.concerns) :
    o.Open c env T v ∧ o.SameAt n v := by
  have live : n.ended = none := by
    cases was : n.ended with
    | none => rfl
    | some w =>
      rw [endedTakesNoStep C P c env n src (by rw [was]; rfl)] at step
      cases step
  obtain ⟨y, look, ly, _⟩ := stepping all reach step host
  have kept := (w.covers all reach live).kept all reach step host apart
  have starter : v.strand? o.site.starter.id = some st :=
    record_kept reach step (by rw [← w.id]; exact w.look) (Ne.symm other)
  have here : n.strand? o.site.starter.id = some st := by rw [← w.id]; exact w.look
  have members : ∀ z ∈ o.ids, v.strand? z = n.strand? z := by
    intro z hz
    obtain ⟨x, hx⟩ := site.ordered.2 z hz
    rw [hx]
    exact record_kept reach step hx (away z hz)
  have same : o.SameAt n v := ⟨kept.1, kept.2, starter.trans here.symm, members⟩
  refine ⟨?_, same⟩
  obtain ⟨st', look', idle', mode', frames'⟩ := site.waiting
  refine ⟨?_, ⟨st', same.starter.trans look', idle', mode', frames'⟩,
    fun t ht => site.reach t (same.starter.symm.trans ht), site.children,
    ⟨site.ordered.1, fun z hz => ?_⟩, site.used, site.whole, fun x hx => site.stored x ?_, fun x hx y hy out => ?_, ?_,
    fun t ht z later first => site.carried t (same.starter.symm.trans ht) z later
      (by rw [split_same members] at first; exact first)⟩
  · obtain ⟨a, b, c', d, e, f, g, h, rest⟩ := site.launch
    exact ⟨a, b, c', d, e, f, g, h, rest.tail step⟩
  · obtain ⟨x, hx⟩ := site.ordered.2 z hz
    exact ⟨x, (members z hz).trans hx⟩
  · have hx' : x ∈ joinedParts v.store (ended o v) 0 o.site.cells := hx
    rw [stored_same same] at hx'
    exact hx'
  · have out : x ∉ joinedParts v.store (ended o v) 0 o.site.cells := out
    rw [stored_same same] at out
    rw [split_same members] at hy
    have listed := (split_mem (o := o) (n := n) (x := y) (.inl hy)).1
    exact (FrameStep.get?_of_root (q := x.copy (y.id, 0))
      (same.roots _ (region_member listed (List.prefix_refl _) _))).trans (site.idle x hx y hy out)
  · intro z later first
    rw [split_same members] at first
    obtain ⟨rest, ⟨k, starts, pos⟩, copies, r, cs, red, hold, alone, record, trace, fits⟩ := site.running z later first
    obtain ⟨mem, hz⟩ := split_mem (o := o) (n := n) (x := z) (.inr (by rw [first]; exact List.mem_cons_self))
    have recorded := (all.preserves reach live).recorded site.launch site.launch.2.2.2.2.2.2.2.2 (.refl _) starts
    obtain ⟨_, _, facts⟩ := all n reach
    obtain ⟨_, known⟩ := known all reach site
    obtain ⟨r', red', keep, _⟩ := known.reduced_same same red
    refine ⟨rest, ⟨k, starts, ?_⟩, copies, r', cs, red', fun X hX => ?_, alone, record, trace,
      fun X hX => ?_⟩
    · exact (memberKept reach (facts.faithful.counted n ⟨reach, .refl _⟩) (all.state reach live) step
        look ly recorded starts.2.2.1 (Ne.symm (away z.id mem)) hz).resolve_right
          (fun gone => by rw [members z.id mem, hz] at gone; cases gone.2.1) |>.2 _ _ pos
    · rw [hold X hX]
      exact (keep.get? _ (region_targets ⟨X, hX, rfl⟩)).symm
    · obtain ⟨s, put⟩ := Option.isSome_iff_exists.mp (fits X hX)
      obtain ⟨_, _, put'⟩ := SerialJoins.put_like
        (keep.root _ (region_targets ⟨X, hX, rfl⟩)) put
      rw [put']
      rfl

/-- The step keeps each open site it is outside of, as `OutsideKeepsOpen`
says. -/
theorem outside_keeps (all : Everywhere (P := P) c env J T) (path : SerialReaches c env (Machine.start c) n)
    {L : Nat} (level : o.site.frame.origin.length = L) (site : o.Open c env T n) (host : src ≠ .terminate)
    (out : o.Outside src) (early : ¬ AfterIncomplete n (n.originOf src.concerns))
    (step : stepAt c env n src = some v) : o.Open c env T v ∧ o.SameAt n v := by
  have reach := path.reaches
  have live : n.ended = none := by
    cases was : n.ended with
    | none => rfl
    | some w =>
      rw [endedTakesNoStep C P c env n src (by rw [was]; rfl)] at step
      cases step
  obtain ⟨st, w⟩ := waiter all reach live (.refl n) level site
  obtain ⟨y, look, ly, idle⟩ := stepping all reach step host
  have id := Ordinary.idOf look
  have gy : n.strand? y.id = some y := by rw [id]; exact look
  obtain ⟨z, ctx, apart⟩ := outside_apart all path live w gy ly idle (by rw [id]; exact out.1)
    (by rw [id]; exact out.2) (by rwa [Machine.originOf, look] at early)
  exact apart_keeps all reach site w host step (fun same => apart (by rw [id]; exact same z ctx)) out.1
    fun z hz eq => out.2 z hz (by rw [eq]; exact Lineage.self _)

end

end Kernel.SerialSites

namespace Kernel

open SerialSites in
theorem outsideKeepsOpen : OutsideKeepsOpen := by
  intro C P Q _ c env J T L n n' o s above site host out early step
  obtain ⟨isOpen, same⟩ := outside_keeps (everywhere above.faithful (L + 1)) above.outside site.level site.isOpen
    host out early step
  exact ⟨⟨site.level, isOpen⟩, same, fun r low =>
    (lowerLocal C P Q c env J T L n o above site r low).2.2.2.2 n' same⟩

end Kernel
