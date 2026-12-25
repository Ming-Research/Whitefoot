import Whitefoot.ConcurrencyProof.SerialOutside
import Whitefoot.ConcurrencyProof.MemberPending

/-!
# The strands of two adjacent levels

`Between` puts a machine `m` of the level below beside one of the level above,
whose strands are read at `u`, a machine that has not ended. A strand of `u`
that is no member of an open site has a strand of `m` with the same id, which
agrees with it but for its steps, and for its frames, mode and queue where it
is an open site's starter (`Between.record`, `Between.back`). So the contexts
are the same (`Between.context`), and a strand is late in one machine where it
is late in the other, but under a member of an open site (`Between.late_above`,
`Between.late_below`).

The member of an open site that is not late is the first one that has not
completed (`Between.first`), since a starter waits for its members in the order
it started them. It gives `serialTurnKept`, and `outsideKeepsBelow` follows
from `Covers.kept` at the starter's strand of `m`.
-/

namespace Kernel.SerialSites

/-! ## What a site put back keeps of its starter's record -/

section records
variable {P : Type} {o : LevelSite P} {st x y z : Strand P} {l : List (Strand P)}

/-- What strands that stand for each other in the two machines share. -/
structure Agree (y x : Strand P) : Prop where
  completed : y.completed = x.completed
  member : y.member = x.member
  redirect : y.redirect = x.redirect
  reach : y.reach = x.reach

theorem Agree.ofBare (h : y.bare = x.bare) : Agree y x :=
  ⟨(congrArg Strand.completed h :), (congrArg Strand.member h :), (congrArg Strand.redirect h :),
    (congrArg Strand.reach h :)⟩

theorem Agree.trans (h : Agree z y) (g : Agree y x) : Agree z x :=
  ⟨h.completed.trans g.completed, h.member.trans g.member, h.redirect.trans g.redirect,
    h.reach.trans g.reach⟩

theorem goto_agree (st : Strand P) (p : P) : Agree (st.goto p) st := by
  unfold Strand.goto
  split <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem goto_origin (st : Strand P) (p : P) : (st.goto p).origin = st.origin := by
  cases st with
  | mk id frames => cases frames <;> rfl

theorem stacked_agree (o : LevelSite P) (st : Strand P) (hold : ∀ z ∈ l, z.holding = []) :
    Agree (stacked o st l) st := by
  have after := goto_agree { st with mode := .run } o.site.next
  cases l with
  | nil => exact ⟨after.completed, after.member, after.redirect, after.reach⟩
  | cons z later =>
    refine ⟨after.completed, after.member, after.redirect, ?_⟩
    refine Eq.trans ?_ after.reach
    have none := hold z List.mem_cons_self
    have held : (Strand.goto { st with mode := .run } o.site.next).holding = st.holding :=
      StepWalk.goto_holding _ _
    have only : (Strand.goto { st with mode := .run } o.site.next).readOnly = st.readOnly := by
      unfold Strand.goto
      split <;> rfl
    unfold stacked
    dsimp only
    generalize Strand.goto { st with mode := .run } o.site.next = w at held only ⊢
    by_cases h : st.holding = [] <;> simp [Strand.reach, none, held, only, h]

theorem kept_drop {α : Type} {p : α → Bool} {a : α} : ∀ {l : List α}, a ∈ l → p a = false → a ∈ l.dropWhile p
  | [], h, _ => by cases h
  | b :: l, h, no => by
    rw [List.dropWhile_cons]
    split
    · rename_i yes
      rcases List.mem_cons.mp h with rfl | h
      · rw [no] at yes
        cases yes
      · exact kept_drop h no
    · exact h

theorem first_drop {α : Type} {p : α → Bool} {a : α} {t : List α} :
    ∀ {l : List α}, l.dropWhile p = a :: t → p a = false
  | [], h => by cases h
  | b :: l, h => by
    rw [List.dropWhile_cons] at h
    split at h
    · exact first_drop h
    · rename_i no
      cases h
      exact Bool.eq_false_iff.mpr no

end records

section
variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {T : Place → Owned → Prop}
  {a m n u : Machine P} {o : LevelSite P} {os : List (LevelSite P)} {L : Nat} {st x y parent : Strand P}
  {s z : StrandId} {k : MemberKey} {ids : List StrandId} {cells : List Cell} {next : P}

/-! ## Taken members and their launches -/

/-- Each taken record is of a member of a launch on the way. -/
theorem launched (all : Everywhere (P := P) c env J T) (reach : Reaches c env (Machine.start c) u)
    (live : u.ended = none) :
    ∀ z k, Lineage.Taken u z k → ∃ b : MemberSite P, b.Occurs c env u ∧ b.Starts z k := by
  have steps := all.preserves reach live
  refine SerialJoins.along (last := u)
    (I := fun w => ∀ z k, Lineage.Taken w z k → ∃ b : MemberSite P, b.Occurs c env u ∧ b.Starts z k)
    ?_ reach (.refl _) ?_ (.refl _)
  · intro a b src before step after old z k taken
    by_cases was : (z, k) ∈ a.members
    · exact old z k ⟨was, taken.2⟩
    · obtain ⟨site, occ, _, starts⟩ :=
        (steps a b src before step after (steps.state ⟨before, .step _ _ _ src step after⟩)).born z k taken was
      exact ⟨site, occ, starts⟩
  · intro z k taken
    exact False.elim (List.not_mem_nil taken.1)

theorem key_child (all : Everywhere (P := P) c env J T) (reach : Reaches c env (Machine.start c) u)
    (live : u.ended = none) (taken : Lineage.Taken u z k) : ∃ i, z = k.origin ++ [i] := by
  obtain ⟨_, _, starts⟩ := launched all reach live z k taken
  exact ⟨_, starts.2.2.2.2.1⟩

theorem level_member : u.levelMember L z = true ↔ ∃ k, Lineage.Taken u z k ∧ k.origin.length = L := by
  unfold Machine.levelMember
  rw [List.any_eq_true]
  constructor
  · rintro ⟨⟨y, k⟩, mem, test⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at test
    obtain ⟨⟨rfl, taken⟩, level⟩ := test
    exact ⟨k, ⟨mem, taken⟩, level⟩
  · rintro ⟨k, ⟨mem, taken⟩, level⟩
    exact ⟨(z, k), mem, by simp [taken, level]⟩

theorem level_key (all : Everywhere (P := P) c env J T) (reach : Reaches c env (Machine.start c) u)
    (live : u.ended = none) (taken : Lineage.Taken u z k) :
    u.levelMember L z = true ↔ k.origin.length = L := by
  refine ⟨fun h => ?_, fun level => level_member.mpr ⟨k, taken, level⟩⟩
  obtain ⟨l, taken', level⟩ := level_member.mp h
  obtain ⟨i, e⟩ := key_child all reach live taken
  obtain ⟨j, e'⟩ := key_child all reach live taken'
  rw [(Lineage.sameEdge (e.symm.trans e')).1]
  exact level

/-- The starter of a member that has not completed waits for the members in
the order it started them. -/
theorem ids_ascend (all : Everywhere (P := P) c env J T) (reach : Reaches c env (Machine.start c) u)
    (live : u.ended = none) (gy : u.strand? y.id = some y) (ly : y.completed = false)
    (taken : Lineage.Taken u y.id k) (gp : u.strand? y.starter = some parent)
    (mode : parent.mode = .joining ids cells next) : SerialJoins.Ascending ids := by
  have steps := all.preserves reach live
  obtain ⟨b, occ, starts, path, _, _, wait⟩ := (all.state reach live).launch y gy ly k taken
  obtain ⟨before, look, _, idle, ⟨fs, frames⟩, ⟨evs, row⟩, _, step, _⟩ := occ
  have begun : Reaches c env (Machine.start c) b.start := before.tail (s := .strand b.starter.id) step
  have first := steps.state ⟨begun, path⟩
  obtain ⟨_, span⟩ := steps.interval begun first path (.refl _)
  have here : Lineage.Taken b.start y.id k := ⟨starts.2.2.2.2.2.2, starts.2.2.1⟩
  obtain ⟨y₀, hy₀, member⟩ := first.taken y.id k here
  have id₀ : y₀.id = y.id := Machine.strand?_id hy₀
  have self := Lineage.lookupSelf hy₀
  obtain ⟨v, hv, keep⟩ := span.strand _ _ hy₀
  obtain rfl : y = v := Option.some.inj (gy.symm.trans hv)
  obtain ⟨b', _, _, _, parent', ids', wait'⟩ :=
    first.launch y₀ self (keep.completed ly) k (by rw [id₀]; exact here)
  have now := span.waiting y₀ parent' ids' b' self member wait' y (by rw [id₀]; exact gy) ly
  have look' := now.lookup
  rw [← now.starter, gp] at look'
  have lists := (Mode.joining.inj (mode.symm.trans ((congrArg Strand.mode (Option.some.inj look')).trans now.mode))).1
  have same : b'.starter.id = b.starter.id := now.starter.symm.trans wait.starter
  rcases (SerialJoins.own (FrameStep.inv_reaches before (FrameStep.inv_start c)) step look
      (by rw [← same]; exact wait'.lookup)).2 _ _ _ wait'.mode with
    ⟨owes, _⟩ | ⟨_, _, _, _, f, fs', store, evs', ctl, frames', row', how⟩
  · exact absurd idle owes
  · obtain ⟨rfl, rfl⟩ := List.cons.inj (frames.symm.trans frames')
    rw [row] at row'
    cases row'
    rcases how with ⟨_, waits, _⟩ | ⟨_, _, _, _, _, up, _⟩
    · cases waits
    · rw [lists]
      exact up

/-! ## The two machines -/

theorem Stands.taken (h : Stands u n) : Lineage.Taken u z k ↔ Lineage.Taken n z k :=
  ⟨fun t => ⟨(h.members z k t.2).mp t.1, t.2⟩, fun t => ⟨(h.members z k t.2).mpr t.1, t.2⟩⟩

theorem Stands.late (h : Stands u n) : AfterIncomplete u s ↔ AfterIncomplete n s := by
  constructor
  · rintro ⟨k, ⟨y, pre, mem⟩, taken, z, k', st, mem', taken', origin, site, index, look, un⟩
    exact ⟨k, ⟨y, pre, (h.members y k taken).mp mem⟩, taken, z, k', st, (h.members z k' taken').mp mem',
      taken', origin, site, index, (h.look z).symm.trans look, un⟩
  · rintro ⟨k, ⟨y, pre, mem⟩, taken, z, k', st, mem', taken', origin, site, index, look, un⟩
    exact ⟨k, ⟨y, pre, (h.members y k taken).mpr mem⟩, taken, z, k', st, (h.members z k' taken').mpr mem',
      taken', origin, site, index, (h.look z).trans look, un⟩

/-- `m` is `n` with the open sites `os` put back, and `u` has the strands of `n`
and has not ended. -/
structure Between (c : C) (env : Env) (J : Judges Q) (T : Place → Owned → Prop) (L : Nat) (m n u : Machine P)
    (os : List (LevelSite P)) : Prop where
  all : Everywhere (P := P) c (env.below (L + 1)) J T
  path : SerialReaches c (env.below (L + 1)) (Machine.start c) u
  live : u.ended = none
  stands : Stands u n
  reach : Reaches c (env.below (L + 1)) (Machine.start c) n
  sites : n.LevelSites c env T L os
  holds : m.LevelAt L n os

theorem between (faithful : ChoiceFaithful (P := P) c env J T)
    (path : SerialReaches c (env.below (L + 1)) (Machine.start c) n) (sites : n.LevelSites c env T L os)
    (holds : m.LevelAt L n os) : ∃ u, Between c env J T L m n u os := by
  obtain ⟨u, path', live, stands⟩ := serial_before_end path
  exact ⟨u, everywhere faithful _, path', live, stands, path.reaches, sites, holds⟩

namespace Between
variable (h : Between c env J T L m n u os)
include h

theorem state : Lineage.State c (env.below (L + 1)) u u := h.all.state h.path.reaches h.live

theorem ordinary : Ordinary.State u u := h.all.ordinary h.path.reaches h.live

theorem waiter (ho : o ∈ os) : ∃ st, Waiter L o u st ∧ Known o n st := by
  have site := h.sites.sites o ho
  obtain ⟨st, w⟩ := SerialSites.waiter h.all h.path.reaches h.live h.stands site.level site.isOpen
  obtain ⟨st', k⟩ := known h.all h.reach site.isOpen
  have look := w.look
  rw [h.stands.look, w.id, k.look] at look
  obtain rfl : st' = st := Option.some.inj look
  exact ⟨st', w, k⟩

/-- The members of an open site hold no object: their starter does. -/
theorem rest_holding (w : Waiter L o u st) : ∀ z ∈ (o.split n).2, z.holding = [] := by
  intro z hz
  obtain ⟨mem, look⟩ := split_mem (.inr hz)
  obtain ⟨z', look', member⟩ := w.present z.id mem
  have here := (h.stands.look z.id).trans look
  obtain rfl : z' = z := Option.some.inj (look'.symm.trans here)
  exact (h.state.get here).empty member

theorem starter (ho : o ∈ os) (w : Waiter L o u st) (k : Known o n st) :
    ∃ y, m.strand? st.id = some y ∧ y.bare = (stacked o st (o.split n).2).bare ∧ Agree y st := by
  obtain ⟨r, low, _, _, same⟩ := h.holds.sites o ho
  rw [k.lower_starter low, ← w.id] at same
  cases look : m.strand? st.id with
  | none =>
    rw [look] at same
    cases same
  | some y =>
    rw [look] at same
    have eq : y.bare = (stacked o st (o.split n).2).bare := Option.some.inj same
    exact ⟨y, rfl, eq, (Agree.ofBare eq).trans (stacked_agree o st (h.rest_holding w))⟩

/-- A strand that is neither a member of an open site nor its starter has the
same record in both machines but for its steps. -/
theorem plain (none : u.levelMember L s = false) (other : ∀ o ∈ os, o.site.starter.id ≠ s) :
    (m.strand? s).map Strand.bare = (u.strand? s).map Strand.bare := by
  rw [h.stands.level] at none
  rw [h.holds.strands s none other, h.stands.look]

theorem record (none : u.levelMember L s = false) (look : u.strand? s = some x) :
    ∃ y, m.strand? s = some y ∧ Agree y x := by
  by_cases here : ∃ o ∈ os, o.site.starter.id = s
  · obtain ⟨o, ho, id⟩ := here
    obtain ⟨st, w, k⟩ := h.waiter ho
    obtain ⟨y, hy, _, agree⟩ := h.starter ho w k
    have look' := w.look
    rw [w.id, id, look] at look'
    obtain rfl : x = st := Option.some.inj look'
    exact ⟨y, by rw [← id, ← w.id]; exact hy, agree⟩
  · have same := h.plain none fun o ho e => here ⟨o, ho, e⟩
    rw [look] at same
    cases found : m.strand? s with
    | none =>
      rw [found] at same
      cases same
    | some y =>
      rw [found] at same
      exact ⟨y, rfl, Agree.ofBare (Option.some.inj same)⟩

theorem back (look : m.strand? s = some y) :
    u.levelMember L s = false ∧ ∃ x, u.strand? s = some x ∧ Agree y x := by
  have none : u.levelMember L s = false := by
    cases l : u.levelMember L s with
    | false => rfl
    | true =>
      rw [h.holds.gone s ((h.stands.level L s).symm.trans l)] at look
      cases look
  refine ⟨none, ?_⟩
  cases found : u.strand? s with
  | some x =>
    obtain ⟨y', hy, agree⟩ := h.record none found
    obtain rfl : y = y' := Option.some.inj (look.symm.trans hy)
    exact ⟨x, rfl, agree⟩
  | none =>
    exfalso
    by_cases here : ∃ o ∈ os, o.site.starter.id = s
    · obtain ⟨o, ho, id⟩ := here
      obtain ⟨st, w, _⟩ := h.waiter ho
      have look' := w.look
      rw [w.id, id, found] at look'
      cases look'
    · have same := h.plain none fun o ho e => here ⟨o, ho, e⟩
      rw [look, found] at same
      cases same

theorem context : IsContext m s ↔ IsContext u s := by
  constructor
  · rintro ⟨y, look, free⟩
    obtain ⟨_, x, hx, agree⟩ := h.back look
    exact ⟨x, hx, agree.member.symm.trans free⟩
  · rintro ⟨x, look, free⟩
    have none : u.levelMember L s = false := by
      cases l : u.levelMember L s with
      | false => rfl
      | true =>
        obtain ⟨k, taken, _⟩ := level_member.mp l
        rw [h.state.member look taken] at free
        cases free
    obtain ⟨y, hy, agree⟩ := h.record none look
    exact ⟨y, hy, agree.member.trans free⟩

theorem taken : Lineage.Taken m z k ↔ Lineage.Taken u z k ∧ k.origin.length ≠ L := by
  rw [h.stands.taken]
  constructor
  · rintro ⟨mem, taken⟩
    obtain ⟨⟨y, l⟩, hl, eq⟩ := List.mem_map.mp ((h.holds.members _).mp mem)
    have eq : (y, ({ l with taken := l.taken && l.origin.length != L } : MemberKey)) = (z, k) := eq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    have both : (l.taken && l.origin.length != L) = true := taken
    have parts := both
    simp only [Bool.and_eq_true, bne_iff_ne] at parts
    have same : ({ l with taken := l.taken && l.origin.length != L } : MemberKey) = l := by
      rw [both, ← parts.1]
    rw [same]
    exact ⟨⟨hl, parts.1⟩, parts.2⟩
  · rintro ⟨⟨mem, taken⟩, level⟩
    refine ⟨(h.holds.members _).mpr (List.mem_map.mpr ⟨(z, k), mem, ?_⟩), taken⟩
    show (z, ({ k with taken := k.taken && k.origin.length != L } : MemberKey)) = (z, k)
    rw [show (k.taken && k.origin.length != L) = k.taken by simp [taken, level]]

theorem late_above (late : AfterIncomplete m s) : AfterIncomplete u s := by
  obtain ⟨k, ⟨y, pre, mem⟩, taken, z, k', t, mem', taken', origin, site, index, look, un⟩ := late
  obtain ⟨x, hx, agree⟩ := (h.back look).2
  exact ⟨k, ⟨y, pre, (h.taken.mp ⟨mem, taken⟩).1.1⟩, taken, z, k', x, (h.taken.mp ⟨mem', taken'⟩).1.1, taken',
    origin, site, index, hx, agree.completed.symm.trans un⟩

theorem late_below (late : AfterIncomplete u s)
    (away : ∀ z k, Lineage.Taken u z k → k.origin.length = L → ¬ z <+: s) : AfterIncomplete m s := by
  obtain ⟨k, ⟨y, pre, mem⟩, taken, z, k', t, mem', taken', origin, site, index, look, un⟩ := late
  have ne : k.origin.length ≠ L := fun e => away y k ⟨mem, taken⟩ e pre
  have ne' : k'.origin.length ≠ L := by rw [origin]; exact ne
  have none : u.levelMember L z = false :=
    Bool.eq_false_iff.mpr fun l => ne' ((level_key h.all h.path.reaches h.live ⟨mem', taken'⟩).mp l)
  obtain ⟨w, hw, agree⟩ := h.record none look
  exact ⟨k, ⟨y, pre, (h.taken.mpr ⟨⟨mem, taken⟩, ne⟩).1⟩, taken, z, k', w,
    (h.taken.mpr ⟨⟨mem', taken'⟩, ne'⟩).1, taken', origin, site, index, hw, agree.completed.trans un⟩

/-- A live strand whose origin is under a member of a site that differs is
under a member of an open one. -/
theorem under (gx : u.strand? x.id = some x) (lx : x.completed = false) (taken : Lineage.Taken u z k)
    (level : k.origin.length = L) (pre : z <+: x.origin) :
    ∃ o ∈ os, z ∈ o.ids ∧ z <+: x.id ∧
      ∃ t, u.strand? z = some t ∧ t.completed = false ∧ t.starter = o.site.starter.id := by
  have state := h.state
  obtain ⟨w, hw, _⟩ := state.taken z k taken
  have sub := (state.get gx).owner.longest z ⟨w, hw⟩ pre
  obtain ⟨t, b, parent, ids, ht, un, _, _, _, wait, _⟩ := state.ancestor gx lx taken sub
  have par := wait.atParent
  have listed : z ∈ ids := by
    rw [← Machine.strand?_id ht]
    exact wait.listed
  have joins : parent.mode.joins z = true := by
    rw [wait.mode]
    exact List.contains_iff_mem.mpr listed
  obtain ⟨o, ho, id⟩ := h.sites.covers parent (by rw [← h.stands.strands]; exact List.mem_of_find?_eq_some par)
    z ((h.stands.level L z).symm.trans (level_member.mpr ⟨k, taken, level⟩)) joins
  obtain ⟨st, w, _⟩ := h.waiter ho
  have look := w.look
  rw [w.id, id, par] at look
  obtain rfl : parent = st := Option.some.inj look
  refine ⟨o, ho, ?_, sub, t, ht, un, ?_⟩
  · rw [← (Mode.joining.inj (wait.mode.symm.trans w.mode)).1]
    exact listed
  · rw [wait.starter, ← Machine.strand?_id wait.lookup]
    exact w.id

/-- The member of an open site that has not completed and is not late is the
first that has not completed, and has a frame. -/
theorem first (ho : o ∈ os) (listed : x.id ∈ o.ids) (gx : u.strand? x.id = some x) (lx : x.completed = false)
    (early : ¬ AfterIncomplete u x.origin) : ∃ later, (o.split n).2 = x :: later ∧ x.frames ≠ [] := by
  have site := (h.sites.sites o ho).isOpen
  have gn := (h.stands.look x.id).symm.trans gx
  have inside : x ∈ (o.split n).2 := by
    rw [split_eq]
    exact kept_drop (List.mem_filterMap.mpr ⟨x.id, listed, gn⟩) lx
  cases rest : (o.split n).2 with
  | nil =>
    rw [rest] at inside
    cases inside
  | cons y later =>
    obtain ⟨memY, lookY⟩ := split_mem (o := o) (n := n) (x := y) (.inr (by rw [rest]; exact List.mem_cons_self))
    have eqs := rest
    rw [split_eq] at eqs
    have ly : y.completed = false := first_drop eqs
    have gy := (h.stands.look y.id).trans lookY
    have starts := fun w hw => (site.children w).mp hw
    have recorded : ∀ {w k}, o.site.Starts w k → Lineage.Taken u w k := by
      intro w k s
      refine h.stands.taken.mpr ⟨?_, s.2.2.1⟩
      have occ := site.launch
      exact JoinProtection.membersKept (occ.1.tail (s := .strand o.site.starter.id) occ.2.2.2.2.2.2.2.1)
        occ.2.2.2.2.2.2.2.2 _ s.2.2.2.2.2.2
    rw [rest] at inside
    rcases List.mem_cons.mp inside with rfl | after
    · refine ⟨later, rfl, ?_⟩
      obtain ⟨_, ⟨k, _, pos⟩, _⟩ := site.running x later rest
      obtain ⟨t, look, control, _⟩ := pos.control
      rw [control.1]
      exact (PendingStep.soloRecord pos.birth pos.alone look).frames (control.2.1.symm.trans lx)
    · exfalso
      obtain ⟨ky, sy⟩ := starts _ memY
      obtain ⟨kx, sx⟩ := starts _ listed
      obtain ⟨st, w, _⟩ := h.waiter ho
      have parent : u.strand? y.starter = some st := by
        obtain ⟨b, _, _, _, parent, ids, wait⟩ := h.state.launch y gy ly ky (recorded sy)
        obtain ⟨i, e⟩ := w.members _ memY
        obtain ⟨_, j, e'⟩ := wait.edge (h.state.get wait.lookup)
        have origins := (Lineage.sameEdge (e.symm.trans e')).1
        have own := (h.state.get wait.atParent).owner
        rw [← origins] at own
        have ids := own.unique (h.state.get w.look).owner ⟨_, wait.atParent⟩ ⟨_, w.look⟩
        rw [wait.starter, ← Machine.strand?_id wait.lookup, ids]
        exact w.look
      have up := ids_ascend h.all h.path.reaches h.live gy ly (recorded sy) parent w.mode
      have ordered : (o.ids.filterMap n.strand?).Pairwise
          fun a b => ∃ o i j, i < j ∧ a.id = o ++ [i] ∧ b.id = o ++ [j] := by
        refine List.Pairwise.filterMap n.strand? (fun a b r v hv w hw => ?_) up
        obtain ⟨o, i, j, lt, ea, eb⟩ := r
        exact ⟨o, i, j, lt, (Machine.strand?_id hv).trans ea, (Machine.strand?_id hw).trans eb⟩
      have dropped := ordered.sublist (List.dropWhile_sublist (·.completed))
      have cut : (o.ids.filterMap n.strand?).dropWhile (·.completed) = y :: later := eqs
      rw [cut] at dropped
      obtain ⟨b, i, j, lt, ey, ex⟩ := (List.pairwise_cons.mp dropped).1 x after
      have ey' := Lineage.sameEdge (ey.symm.trans sy.2.2.2.2.1)
      have ex' := Lineage.sameEdge (ex.symm.trans sx.2.2.2.2.1)
      have origin : ky.origin = kx.origin := sy.1.trans sx.1.symm
      have number : ky.index < kx.index := by
        have a := ey'.2
        have b := ex'.2
        rw [origin] at a
        omega
      exact early ⟨kx, ⟨x.id, (h.state.get gx).owner.under, (recorded sx).1⟩, sx.2.2.1, y.id, ky, y,
        (recorded sy).1, sy.2.2.1, origin, by rw [sy.2.1, sx.2.1, origin], number, gy, ly⟩

/-- A strand that is no member of an open site and waits for no live strand
runs the same origin in both machines. -/
theorem plain_origin (none : u.levelMember L x.id = false) (gx : u.strand? x.id = some x)
    (idle : ∀ ids cells next, x.mode = .joining ids cells next → x.pending = [] → Lineage.Clear u ids) :
    m.originOf x.id = x.origin := by
  have found : ∃ y, m.strand? x.id = some y ∧ y.origin = x.origin := by
    by_cases here : ∃ o ∈ os, o.site.starter.id = x.id
    · obtain ⟨o, ho, id⟩ := here
      obtain ⟨st, w, k⟩ := h.waiter ho
      have look := w.look
      rw [w.id, id, gx] at look
      obtain rfl : x = st := Option.some.inj look
      obtain ⟨y, hy, bare, _⟩ := h.starter ho w k
      refine ⟨y, hy, (congrArg Strand.origin bare :).trans ?_⟩
      cases rest : (o.split n).2 with
      | nil => exact goto_origin _ _
      | cons z later =>
        exfalso
        obtain ⟨mem, look⟩ := split_mem (o := o) (n := n) (x := z)
          (.inr (by rw [rest]; exact List.mem_cons_self))
        rw [split_eq] at rest
        exact idle _ _ _ w.mode w.idle z.id mem ⟨z, (h.stands.look z.id).trans look, first_drop rest⟩
    · have same := h.plain none fun o ho e => here ⟨o, ho, e⟩
      rw [gx] at same
      cases look : m.strand? x.id with
      | none =>
        rw [look] at same
        cases same
      | some y =>
        rw [look] at same
        exact ⟨y, rfl, (congrArg Strand.origin (Option.some.inj same) :)⟩
  obtain ⟨y, hy, origin⟩ := found
  rw [Machine.originOf, hy]
  exact origin

end Between

/-- No machine reached under the choices of a level is out of a resource. -/
theorem unexhausted (faithful : ChoiceFaithful (P := P) c env J T) {l : Nat}
    (reach : Reaches c (env.below l) (Machine.start c) m) : m.exhausted (env.below l) = false := by
  obtain ⟨_, _, facts⟩ := everywhere (P := P) faithful l m reach
  simp only [Machine.exhausted, List.any_eq_false]
  intro t _
  simp [facts.inexhaustible t.id t.steps]

end

end Kernel.SerialSites

namespace Kernel

open SerialSites in
theorem outsideKeepsBelow : OutsideKeepsBelow := by
  intro C P Q _ c env J T L m n m' os s faithful pair sites holds host out early step o ho
  have below : Everywhere (P := P) c (env.below L) J T := everywhere faithful L
  have reach := pair.inside.reaches
  have live : m.ended = none := by
    cases was : m.ended with
    | none => rfl
    | some w =>
      rw [endedTakesNoStep C P c (env.below L) m s (by rw [was]; rfl)] at step
      cases step
  have b : Between c env J T L m n n os :=
    ⟨everywhere faithful _, pair.outside, pair.related.1.ended.1.symm.trans live, .refl n, pair.outside.reaches,
      sites, holds⟩
  obtain ⟨y, look, ly, idle⟩ := stepping below reach step host
  obtain ⟨none, x, hx, _⟩ := b.back look
  have free : ∀ o ∈ os, o.site.starter.id ≠ s.concerns := fun o ho e => (out o ho).1 e.symm
  have same := b.plain none free
  rw [look, hx] at same
  have same : y.bare = x.bare := Option.some.inj same
  have idx : x.id = s.concerns := Machine.strand?_id hx
  have gx := Lineage.lookupSelf hx
  have lx : x.completed = false := (congrArg Strand.completed same :).symm.trans ly
  have idle' : ∀ js cells next, x.mode = .joining js cells next → x.pending = [] → Lineage.Clear n js := by
    rintro js cells next mode pending j hj ⟨t, ht, lt⟩
    have clear := idle js cells next ((congrArg Strand.mode same :).trans mode)
      ((congrArg Strand.pending same :).trans pending) j hj
    cases l : n.levelMember L j with
    | true =>
      obtain ⟨o', ho', id⟩ := sites.covers x (List.mem_of_find?_eq_some hx) j l (by
        rw [mode]
        exact List.contains_iff_mem.mpr hj)
      exact free o' ho' (id.trans idx)
    | false =>
      obtain ⟨y', hy', agree⟩ := b.record l ht
      exact clear ⟨y', hy', agree.completed.trans lt⟩
  have early' : ¬ AfterIncomplete n x.origin := by
    intro late
    refine early ?_
    rw [show m.originOf s.concerns = x.origin by
      rw [Machine.originOf, look]
      exact (congrArg Strand.origin same :)]
    refine b.late_below late fun z k taken level pre => ?_
    obtain ⟨o', ho', listed, sub, _⟩ := b.under gx lx taken level pre
    exact (out o' ho').2 z listed (by rw [← idx]; exact sub)
  obtain ⟨st, w, k⟩ := b.waiter ho
  obtain ⟨z, ctx, apart⟩ := outside_apart b.all b.path b.live w gx lx idle' (by rw [idx]; exact (out o ho).1)
    (by rw [idx]; exact (out o ho).2) early'
  obtain ⟨y₀, look₀, _, agree⟩ := b.starter ho w k
  have id₀ : y₀.id = st.id := Machine.strand?_id look₀
  have covers : SerialSites.Covers o m y₀ := by
    refine ⟨by rw [id₀]; exact look₀, agree.completed.trans w.live, fun a ha z ctx => ?_, fun r hr => ?_⟩
    · rw [id₀]
      exact w.side b.state b.ordinary (b.context.mp ctx) ha
    · rcases (w.covers b.all b.path.reaches b.live).roots r hr with binding | ⟨i, eq, held⟩
      · exact .inl binding
      · exact .inr ⟨i, eq, by rw [agree.reach]; exact held⟩
  have kept := covers.kept below reach step host fun side => apart (by
    have at_ := side z (b.context.mpr ctx)
    rw [id₀, ← idx] at at_
    exact at_)
  refine ⟨kept.1, kept.2, ?_⟩
  rw [← w.id, look₀]
  exact StrandSteps.otherKeeps reach step look₀ (by rw [w.id]; exact free o ho)

open SerialSites in
theorem serialTurnKept : SerialTurnKept := by
  intro C P Q _ c env J T L m n s faithful pair own moves early
  obtain ⟨shared, os, distinct, opens, cover, defined, together⟩ := pair.related
  have sites : n.LevelSites c env T L os := ⟨distinct, fun o ho => ⟨(opens o ho).1, (opens o ho).2⟩, cover⟩
  have holds : m.LevelAt L n os :=
    (relatedByRegion C P Q c env J T L m n os ⟨faithful, pair.outside⟩ sites).mp ⟨defined, together⟩
  obtain ⟨u, b⟩ := between faithful pair.outside sites holds
  obtain ⟨x, hx, lx, idle⟩ := moves
  have idx : x.id = s.concerns := Machine.strand?_id hx
  have gx : u.strand? x.id = some x := by rw [idx]; exact (b.stands.look _).trans hx
  have above : n.originOf s.concerns = x.origin := by rw [Machine.originOf, hx]
  have first : ¬ AfterIncomplete u x.origin := fun late => early (by rw [above]; exact b.stands.late.mp late)
  have clear : ∀ ids cells next, x.mode = .joining ids cells next → x.pending = [] → Lineage.Clear u ids := by
    rintro ids cells next mode pending j hj ⟨t, ht, lt⟩
    exact Lineage.clear (idle ids cells next mode pending) j hj ⟨t, (b.stands.look j).symm.trans ht, lt⟩
  have origin : m.originOf (s.under L n).concerns = n.originOf s.concerns := by
    rw [above]
    cases member : u.levelMember L x.id with
    | false =>
      have stays : (s.under L n).concerns = s.concerns := by
        cases s with
        | strand z =>
          have z_ : n.levelMember L z = false := by
            rw [← b.stands.level, ← show x.id = z from idx]
            exact member
          simp [StepSource.under, z_]
        | host z => rfl
        | terminate => rfl
      rw [stays, ← idx]
      exact b.plain_origin member gx clear
    | true =>
      obtain ⟨k, taken, level⟩ := level_member.mp member
      cases s with
      | host z =>
        have no := own z rfl
        rw [← b.stands.level, ← show x.id = z from idx, member] at no
        cases no
      | terminate =>
        obtain ⟨i, e⟩ := key_child b.all b.path.reaches b.live taken
        rw [show x.id = [] from idx] at e
        exact absurd e (by simp)
      | strand z =>
        have idz : x.id = z := idx
        obtain ⟨o, ho, listed, _, t, ht, _, starter⟩ :=
          b.under gx lx taken level (b.state.get gx).owner.under
        obtain rfl : x = t := Option.some.inj (gx.symm.trans ht)
        obtain ⟨later, rest, frames⟩ := b.first ho listed gx lx first
        obtain ⟨st, w, known⟩ := b.waiter ho
        obtain ⟨y, hy, bare, _⟩ := b.starter ho w known
        have here : n.strand? z = some x := hx
        have goes : ((StepSource.strand z).under L n).concerns = st.id := by
          have z_ : n.levelMember L z = true := by
            rw [← b.stands.level, ← idz]
            exact member
          simp [StepSource.under, z_, here, StepSource.concerns, starter, w.id]
        rw [goes, Machine.originOf, hy]
        refine (congrArg Strand.origin bare :).trans ?_
        rw [rest]
        cases stack : x.frames with
        | nil => exact absurd stack frames
        | cons f fs => simp [Strand.bare, stacked, Strand.origin, stack]
  have turn : ∀ k e, inTurn (env.below L) m (s.under L n).concerns k e =
      inTurn (env.below (L + 1)) n s.concerns k e := by
    intro k e
    cases e with
    | inner => rfl
    | shared =>
      show namesNext (m.originOf _) (env.inputs.sharedOrder[m.shared + k]?) =
        namesNext (n.originOf _) (env.inputs.sharedOrder[n.shared + k]?)
      rw [origin, shared.taken.1]
    | host =>
      show (namesNext (m.originOf _) (env.inputs.hostOrder[m.hostDone + k]?) &&
          !terminatesBy env (m.hostDone + k)) =
        (namesNext (n.originOf _) (env.inputs.hostOrder[n.hostDone + k]?) && !terminatesBy env (n.hostDone + k))
      rw [origin, shared.taken.2.1]
    | handleEnd o =>
      simp only [inTurn, origin, shared.objects]
      rfl
    | ending =>
      show namesNext (m.originOf _) (env.inputs.firstEnd[m.ends + k]?) =
        namesNext (n.originOf _) (env.inputs.firstEnd[n.ends + k]?)
      rw [origin, shared.taken.2.2]
  refine ⟨origin, ?_, ⟨unexhausted faithful pair.outside.reaches, unexhausted faithful pair.inside.reaches⟩,
    fun e => by simp only [stepInTurn, turn]⟩
  rw [origin]
  exact fun late => early (b.stands.late.mp (b.late_above late))

end Kernel

/-! ## Old names

These names moved to the declarations below when their repeats were merged
(#1917). They are kept only so that work begun before the merge still builds.
#1951 deletes this section. Use the new names in new proofs. -/

theorem Kernel.SerialSites.members_kept :
    type_of% @Kernel.JoinProtection.membersKept := @Kernel.JoinProtection.membersKept
