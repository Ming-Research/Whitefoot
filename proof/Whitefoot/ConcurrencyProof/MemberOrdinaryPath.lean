import Whitefoot.ConcurrencyProof.MemberOrdinaryData

/-! # Context boundaries on a path

A child identifier extends the running origin by exactly one component.
A member is recorded at that edge, whereas a starting call puts a new
context there. To compare a saved selection with a later write, use the
context boundaries at the endpoint for both. The first induction below
establishes persistence of the records independently of this choice.
-/

namespace Kernel.Ordinary

variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q}
  {V : Views Q} {den : Denotes Q} {T : Place → Owned → Prop}
  {m u v t : Machine P} {s x y z : StrandId} {st : Strand P} {o : ObjId}

theorem idOf {s : StrandId} (look : u.strand? s = some st) : st.id = s := by
  simpa using List.find?_some look

theorem prefixSelf (y : StrandId) : y <+: y := ⟨[], List.append_nil _⟩

private theorem prefixEq (h : x <+: y) (len : y.length ≤ x.length) : x = y := by
  rw [List.prefix_iff_eq_take.mp h, List.take_of_length_le len]

theorem prefixChild {i : Nat} (h : x <+: y ++ [i]) : x <+: y ∨ x = y ++ [i] := by
  rcases ov_prefix_total _ _ _ h (show y <+: y ++ [i] from ⟨_, rfl⟩) with pre | rev
  · exact .inl pre
  · by_cases len : x.length ≤ y.length
    · rw [prefixEq rev len]
      exact .inl (prefixSelf _)
    · exact .inr (prefixEq h (by simp; omega))

theorem Same.child {i : Nat} (notContext : ¬ IsContext m (y ++ [i])) :
    Same m y (y ++ [i]) := by
  intro x ctx
  constructor
  · exact fun h => ov_prefix_trans h ⟨_, rfl⟩
  · intro pre
    rcases prefixChild pre with h | rfl
    · exact h
    · exact (notContext ctx).elim

/-- Every edge on an existing origin's path has already been counted. -/
def Known (u : Machine P) (y : StrandId) : Prop :=
  ∀ x i, x ++ [i] <+: y → i < (u.counts x).started

def Active (u : Machine P) (y : StrandId) : Prop :=
  ∃ t, u.strand? y = some t ∧ t.completed = false

def Compatible (m u : Machine P) : Prop :=
  ∀ y k, (y, k) ∈ u.members → ¬ IsContext m y

/-- The running origin is also the origin whose children a join awaits. -/
structure FrameOK (m : Machine P) (s : StrandId) (f : Frame P) : Prop where
  act : f.act.1 = f.origin
  above : s <+: f.origin
  same : Same m s f.origin
  dests : ∀ p ∈ f.dests, Local m s p
  children : ∀ y ∈ f.children, ∃ i, y = f.origin ++ [i]

/-- A waiting host call keeps the places its row selected: the outcome's
destination and those the host writes through the arguments. A produced
outcome is a value [HOST-3]. -/
structure StrandOK (m : Machine P) (st : Strand P) : Prop where
  frames : ∀ f ∈ st.frames, FrameOK m st.id f
  copies : Copies m st.id st.reach
  host : ∀ k p ws next produced, st.mode = .host k p ws next produced →
    Local m st.id p ∧ (∀ w ∈ ws, Local m st.id w) ∧ ∀ val, produced = some val → val.targets = none
  joining : ∀ ids cells next, st.mode = .joining ids cells next →
    (∀ y ∈ ids, ∃ i, y = st.origin ++ [i]) ∧ (∀ cl ∈ cells, Local m st.id cl.cell)
  resultTo : ∀ x i, st.id = x ++ [i] → ∀ p, st.resultTo = some p → Local m x p
  result : ∀ val, st.result = some val → val.targets = none

theorem StrandOK.sameOrigin (ok : StrandOK m st) : Same m st.id st.origin := by
  unfold Strand.origin
  split
  · rename_i f _ frames
    exact (ok.frames f (by rw [frames]; exact List.mem_cons_self)).same
  · exact .refl

/-- An unfinished member keeps its starter at the corresponding join.
This is needed even when no member ever contributes to a cell. -/
structure Parent (m : Machine P) (child parent : Strand P) : Prop where
  shorter : parent.id.length < child.id.length
  same : Same m child.id parent.id
  waiting : ∃ ids cs next, parent.mode = .joining ids cs next ∧ child.id ∈ ids
  pending : parent.pending = []
  inherited : child.within = parent.reach.holding
  active : parent.completed = false

structure Index (u : Machine P) : Prop where
  lookup : ∀ st ∈ u.strands, u.strand? st.id = some st
  ids : ∀ st ∈ u.strands, Known u st.id
  frames : ∀ st ∈ u.strands, ∀ f ∈ st.frames, Known u f.origin
  members : ∀ y k, (y, k) ∈ u.members → Known u y
  apart : Compatible u u
  objects : ∀ o, u.obj? o ≠ none → o.2 < (u.counts o.1).creations

structure State (m u : Machine P) : Prop where
  index : Index u
  refs : Refs m u.store
  strands : ∀ st ∈ u.strands, StrandOK m st
  pending : ∀ st ∈ u.strands, ∀ p ∈ st.pending, Owed m u st p
  parent : ∀ st ∈ u.strands, st.completed = false → st.member = true →
    ∃ par ∈ u.strands, Parent m st par
  within : ∀ st ∈ u.strands, st.member = false → st.within = []
  live : ∀ st ∈ u.strands, ∀ o, o ∈ st.holding ∨ st.mode.begun o = true → Live u o
  exclusive : ∀ a ∈ u.strands, ∀ b ∈ u.strands, ∀ o, o ∈ a.holding → o ∈ b.holding → a.id = b.id

theorem State.initial (m : Machine P) (c : C) : State m (Machine.start c) := by
  have empty : Known (Machine.start c) [] := by
    intro x i h
    have := h.length_le
    simp at this
  have idx : Index (Machine.start c) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Machine.start, Machine.startAt, Machine.strand?]
    · simpa [Machine.start, Machine.startAt] using empty
    · simpa [Machine.start, Machine.startAt] using empty
    · simp [Machine.start, Machine.startAt]
    · simp [Compatible, Machine.start, Machine.startAt]
    · exact fun o h => Nat.lt_of_not_le fun le => h (Machine.start_obj?_none.mpr le)
  refine ⟨idx, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r h mem
    intro p hp
    obtain ⟨x, e, _, adm⟩ := Machine.start_selects mem hp
    refine ⟨_, x, e, fun a n root => ?_⟩
    obtain ⟨rfl, _⟩ := EntryStart.admits_binding adm root
    exact .refl
  · intro a ha
    cases List.mem_singleton.mp ha
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro f hf
      cases List.mem_singleton.mp hf
      exact ⟨rfl, prefixSelf _, .refl, by simp, by simp⟩
    · simp [Copies, Strand.reach]
    all_goals simp
  · simp [Machine.start, Machine.startAt]
  · simp [Machine.start, Machine.startAt]
  · simp [Machine.start, Machine.startAt]
  · simp [Machine.start, Machine.startAt, Mode.begun]
  · simp [Machine.start, Machine.startAt]

/-- The same induction finds the context and the actual holder behind
arbitrarily many inherited reaches. -/
theorem State.support (h : State m u) (a : Strand P) (mem : a ∈ u.strands)
    (active : a.completed = false) :
    (∃ r ∈ u.strands, r.member = false ∧ r.completed = false ∧ Same m a.id r.id) ∧
    (∀ o ∈ a.reach.holding, ∃ r ∈ u.strands, Same m a.id r.id ∧ o ∈ r.holding) := by
  suffices ∀ n, ∀ b ∈ u.strands, b.completed = false → b.id.length < n →
      (∃ r ∈ u.strands, r.member = false ∧ r.completed = false ∧ Same m b.id r.id) ∧
      (∀ o ∈ b.reach.holding, ∃ r ∈ u.strands, Same m b.id r.id ∧ o ∈ r.holding) from
    this _ a mem active (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro _ _ _ lt; omega
  | succ n ih =>
    intro b hb unfinished lt
    have own (o : ObjId) (held : o ∈ b.reach.holding) :
        o ∈ b.holding ∨ o ∈ b.within := by
      unfold Strand.reach at held
      split at held
      · exact .inr held
      · exact .inl held
    cases isMember : b.member with
    | false =>
      refine ⟨⟨b, hb, isMember, unfinished, .refl⟩, ?_⟩
      intro o held
      refine ⟨b, hb, .refl, ?_⟩
      rcases own o held with ours | inherited
      · exact ours
      · rw [h.within b hb isMember] at inherited
        cases inherited
    | true =>
      obtain ⟨p, hp, par⟩ := h.parent b hb unfinished isMember
      have earlier := par.shorter
      obtain ⟨⟨r, hr, ctx, alive, same⟩, heldBy⟩ := ih p hp par.active (by omega)
      refine ⟨⟨r, hr, ctx, alive, par.same.trans same⟩, ?_⟩
      intro o held
      rcases own o held with ours | inherited
      · exact ⟨b, hb, .refl, ours⟩
      · rw [par.inherited] at inherited
        obtain ⟨d, hd, rel, has⟩ := heldBy o inherited
        exact ⟨d, hd, par.same.trans rel, has⟩

theorem State.positive (h : State m u) (counted : HandlesCountedIn u)
    (mem : st ∈ u.strands) (held : o ∈ st.holding ∨ st.mode.begun o = true) : ¬ Zero u o := by
  obtain ⟨ob, found, live⟩ := h.live st mem o held
  rintro ⟨b, look, empty⟩
  cases Option.some.inj (found.symm.trans look)
  have n := counted o _ found live
  have present : st ∈ u.strands.filter (fun a => a.holding.contains o || a.mode.begun o) :=
    List.mem_filter.mpr ⟨mem, by simpa using held⟩
  have positive := List.length_pos_of_mem present
  unfold handlesHeld at n
  omega

theorem State.point (h : State m u) (ctx : ∀ x, IsContext u x → IsContext m x) :
    AtPoint m u := by
  refine ⟨?_, ?_, ?_, ?_, ctx, ?_, ?_⟩
  · intro a ha f hf
    have ok := (h.strands _ ha).frames _ hf
    exact ⟨ok.act, ok.above⟩
  · exact fun a ha e he => ((h.strands a ha).copies e he).2
  · intro a ha f hf p loc
    have frame := (h.strands a ha).frames f hf
    exact h.refs.selected (by rw [frame.act]; exact frame.same) (h.strands _ ha).copies loc
  · exact fun a ha _ loc => (h.strands _ ha).copies.redirect loc
  · intro a ha active o held
    obtain ⟨r, hr, _, own⟩ := (h.support a ha active).2 o held
    exact h.live r hr o (.inl own)
  · intro a ha active o held
    obtain ⟨r, hr, _, own⟩ := (h.support a ha active).2 o held
    exact ⟨r, hr, own⟩

/-- Calls and returns change an activation of the running origin.
A start or join changes a child's initial activation. At that instant
there cannot be an unfinished strand at the child's identity. -/
def Changes (u : Machine P) (origin : StrandId) (act : ActId) : Prop :=
  act.1 = origin ∨ (∃ i, act.1 = origin ++ [i]) ∧ ¬ Active u act.1

theorem Changes.above {act : ActId} (h : Changes u s act) : s <+: act.1 := by
  rcases h with eq | ⟨⟨i, eq⟩, _⟩ <;> rw [eq]
  · exact prefixSelf _
  · exact ⟨_, rfl⟩

theorem State.changed (h : State m u) (ctx : ∀ x, IsContext u x → IsContext m x)
    {act : ActId} (change : Changes u s act) (mem : st ∈ u.strands)
    (active : st.completed = false) (same : Same m st.id act.1) : Same m st.id s := by
  apply same.trans
  rcases change with eq | ⟨⟨i, eq⟩, inactive⟩
  · rw [eq]
    exact .refl
  · rw [eq]
    apply Same.symm
    apply Same.child
    rw [← eq]
    intro child
    obtain ⟨r, hr, plain, alive, related⟩ := (h.support _ mem active).1
    have link := related.symm.trans same
    have root := ctx r.id ⟨r, h.index.lookup _ hr, plain⟩
    have pre := (link _ root).mp (prefixSelf _)
    have rev := (link _ child).mpr (prefixSelf _)
    have id := prefixEq pre rev.length_le
    exact inactive ⟨r, by rw [← id]; exact h.index.lookup r hr, alive⟩

theorem State.write (h : State m u) (counted : HandlesCountedIn u)
    {a : Strand P} (ha : a ∈ u.strands) (active : a.completed = false)
    {p : Place} (issued : Issued m u a p)
    (mem : st ∈ u.strands) (live : st.completed = false) (ord : OrdinaryRoot p.root)
    (loc : Local m st.id p) (held : ∀ o, p.root = .state o → o ∈ st.reach.holding) :
    Same m st.id a.id := by
  cases root : p.root with
  | word | frozen => rw [root] at ord; cases ord
  | constant n =>
    rcases issued with permit | ⟨k, q, eq, _⟩
    · exact (permit.mutableRoot n root).elim
    · rw [root] at eq
      cases k <;> cases eq
  | binding act n =>
    rcases issued with permit | ⟨k, q, eq, _⟩
    · exact (loc _ _ root).trans (permit.loc _ _ root).symm
    · rw [root] at eq
      cases k <;> cases eq
  | state obj =>
    obtain ⟨r, hr, sr, owns⟩ := (h.support st mem live).2 obj (held obj root)
    rcases issued with permit | ⟨k, q, eq, absent⟩
    · rcases permit.held obj root with reach | zero
      · obtain ⟨d, hd, ad, owns'⟩ := (h.support a ha active).2 obj reach
        have eq := h.exclusive r hr d hd obj owns owns'
        rw [eq] at sr
        exact sr.trans ad.symm
      · exact (h.positive counted hr (.inl owns) zero).elim
    · rw [root] at eq
      cases k <;> cases eq
      obtain ⟨_, look, _⟩ := h.live r hr _ (.inl owns)
      simp [absent] at look

/-- Only these facts of an individual successful transition are used by
the induction. The two paths in the place comparison need not coincide. -/
structure Move (m u v : Machine P) (s : StrandId) : Prop where
  state : State m v
  members : ∀ x ∈ u.members, x ∈ v.members
  contexts : ∀ x, IsContext u x → IsContext v x
  trace : ∃ a, u.strand? s = some a ∧ a.completed = false ∧
    Emits (u.originOf s) (Issued m u a) u.trace v.trace
  acts : ∀ act, ¬ (act ∈ u.store.acts ↔ act ∈ v.store.acts) → Changes u (u.originOf s) act

structure Keeps (u v : Machine P) : Prop where
  members : ∀ x ∈ u.members, x ∈ v.members
  contexts : ∀ x, IsContext u x → IsContext v x
  events : ∀ e ∈ u.trace.toList, e ∈ v.trace.toList

theorem Keeps.refl : Keeps u u := ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩

theorem Keeps.trans (p : Keeps u v) (q : Keeps v t) : Keeps u t :=
  ⟨fun x h => q.members x (p.members x h), fun x h => q.contexts x (p.contexts x h),
    fun e h => q.events e (p.events e h)⟩

theorem Move.keeps (h : Move m u v s) : Keeps u v := by
  obtain ⟨_, _, _, log⟩ := h.trace
  exact ⟨h.members, h.contexts, log.keeps⟩

theorem Move.during (h : Move m u v s) (prior : State m u) (counted : HandlesCountedIn u)
    (rest : Keeps v m) : During m u v s := by
  obtain ⟨a, look, active, log⟩ := h.trace
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    have mem := rest.events e (List.mem_of_mem_drop he)
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp mem
    exact ⟨(log.events he).1, i, by simpa only [Array.getElem?_toList] using hi⟩
  · intro act changed
    have change := h.acts act changed
    refine ⟨change.above, ?_⟩
    intro b hb unfinished same
    have context := prior.changed (h.keeps.trans rest).contexts change hb unfinished same
    have origin := (prior.strands _ (List.mem_of_find?_eq_some look)).sameOrigin
    rw [Machine.originOf, look] at context
    rw [← idOf look]
    exact context.trans origin.symm
  · intro e he d kind write b hb unfinished ord loc held
    have ok := (log.events he).2
    rw [kind] at ok
    rw [← idOf look]
    exact prior.write counted (List.mem_of_find?_eq_some look) active (ok write)
      hb unfinished ord loc held

/-- A step of a strand, or the host's production of a waiting strand's
outcome, concerns that strand. The host's termination ends the execution,
so it lies on no path to an unended endpoint. -/
def Advances (c : C) (env : Env) (m : Machine P) : Prop :=
  ∀ (r u v : Machine P) src, Reaches c env (Machine.start c) u → stepAt c env u src = some v →
    Reaches c env v m → State r u → Compatible r v → Move r u v src.concerns

private theorem along (adv : Advances c env m) (r : Machine P)
    (compat : ∀ t, PassesThrough c env m t → Compatible r t)
    (pre : Reaches c env (Machine.start c) u) (path : Reaches c env u v)
    (post : Reaches c env v m) (start : State r u) : State r v ∧ Keeps u v := by
  induction path with
  | refl => exact ⟨start, .refl⟩
  | step a b d src step tail ih =>
    have reach := pre.tail step
    have suffix := appendPath tail post
    have one := adv r a b src pre step suffix start (compat b ⟨reach, suffix⟩)
    obtain ⟨last, keep⟩ := ih reach post one.state
    exact ⟨last, one.keeps.trans keep⟩

theorem onPath (facts : MemberFacts c env J V den T m) (adv : Advances c env m) :
    OnPath c env m := by
  have empty : ∀ t, PassesThrough c env m t → Compatible ({} : Machine P) t := by
    rintro t _ x k _ ⟨a, lookup, _⟩
    cases lookup
  have index (u : Machine P) (p : Reaches c env (Machine.start c) u) (q : Reaches c env u m) :=
    (along adv {} empty (.refl _) p q (.initial _ _)).1
  have keep (a b : Machine P) (p : Reaches c env (Machine.start c) a)
      (q : Reaches c env a b) (r : Reaches c env b m) : Keeps a b :=
    (along adv {} empty p q r (index a p (appendPath q r))).2
  have compat : ∀ t, PassesThrough c env m t → Compatible m t := by
    rintro t ⟨pre, post⟩ x k listed
    exact (index m facts.reached (.refl _)).index.apart x k
      ((keep t m pre post (.refl _)).members _ listed)
  have prior (u : Machine P) (p : Reaches c env (Machine.start c) u) (q : Reaches c env u m) :=
    (along adv m compat (.refl _) p q (.initial _ _)).1
  refine ⟨?_, ?_, fun a b p q r => (keep a b p q r).members⟩
  · rintro a ⟨pre, post⟩
    exact (prior a pre post).point (keep a m pre post (.refl _)).contexts
  · intro a b src pre step post
    have suffix := Reaches.step _ _ _ _ step post
    have state := prior a pre suffix
    have one := adv m a b src pre step post state (compat b ⟨pre.tail step, post⟩)
    exact one.during state (facts.faithful.counted a ⟨pre, suffix⟩)
      (keep b m (pre.tail step) post (.refl _))

end Kernel.Ordinary
