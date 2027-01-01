module

public import Whitefoot.ConcurrencyProof.MemberLineage.Origins

/-! # Local invariants at an execution prefix

An unfinished member has one suspended starter. Keep the launch of
the whole batch at this edge. There is no history indexed by a pair
of strands. A context has only contexts above it.
-/

@[expose] public section


namespace Kernel.Lineage

variable {C P : Type} [Code C P] {c : C} {env : Env} {last m n u : Machine P}
  {x y s : StrandId} {k : MemberKey} {st t parent : Strand P}
  {ids : List StrandId} {b : MemberSite P}

theorem append (h : Reaches c env m n) (j : Reaches c env n u) : Reaches c env m u := by
  induction h with
  | refl => exact j
  | step _ _ _ _ first _ ih => exact .step _ _ _ _ first (ih j)

def Taken (m : Machine P) (x : StrandId) (k : MemberKey) : Prop :=
  (x, k) ∈ m.members ∧ k.taken = true

/-- The obligations of a strand that do not mention any earlier state. -/
structure Sound (m : Machine P) (st : Strand P) : Prop where
  used : Reserved m st.id
  /-- A pending change is addressed to an activation owned by this
  strand. A different live strand cannot own a prefix of that origin. -/
  windowOwners : ∀ e ∈ st.windows, Owner m st.id e.1.1
  result : Result st.id st
  redirects : Redirects st.id st.redirect
  /-- A context reaches what it holds itself, through no copies. -/
  within : st.member = false → st.within = [] ∧ st.redirect = []
  empty : st.member = true → st.holding = []
  stack : Stack m st.id st.frames
  /-- An unfinished strand without a frame still owes its final activation drop. -/
  draining : st.completed = false → st.frames = [] →
    ∃ ps act, st.pending = ps ++ [.drop act]
  finished : st.completed = true → st.frames = []
  pending : Queue st.origin (st.frames.map Frame.act) st.pending
  /-- A strand waiting at a host call is a context: no member submits one. -/
  host : ∀ k d writes next produced, st.mode = .host k d writes next produced →
    Local st.origin d ∧ (∀ p ∈ writes, Local st.origin p) ∧
    (∀ v, produced = some v → v.targets = none) ∧ st.member = false
  atomic : ∀ o h seen next, st.mode = .atomic o h seen next →
    st.member = false ∧ seen.length ≤ h.words.length
  joining : ∀ js cells next, st.mode = .joining js cells next →
    (∀ j ∈ js, Child m st.origin j) ∧ (∀ cl ∈ cells, Local st.origin cl.cell)

theorem Sound.owner (h : Sound m st) : Owner m st.id st.origin := by
  unfold Strand.origin
  split
  · rename_i f fs eq
    exact (h.stack.frame f (by rw [eq]; exact List.mem_cons_self)).owner
  · exact ⟨h.used, self _, fun _ _ pre => pre⟩

theorem Sound.running (h : Sound m st) (live : st.completed = false) (ready : st.pending = []) :
    ∃ f fs, st.frames = f :: fs := by
  cases frames : st.frames with
  | cons f fs => exact ⟨f, fs, rfl⟩
  | nil =>
    obtain ⟨ps, act, eq⟩ := h.draining live frames
    simp [ready] at eq

theorem Sound.pendingTail (h : Sound m st) {p : Pending} {ps : List Pending}
    (work : st.pending = p :: ps) (live : st.completed = false) (frames : st.frames = []) :
    (∃ qs act, ps = qs ++ [.drop act]) ∨ ∃ act, p = .drop act ∧ ps = [] := by
  obtain ⟨qs, act, eq⟩ := h.draining live frames
  rw [work] at eq
  cases qs with
  | nil => exact .inr ⟨act, List.cons.inj eq⟩
  | cons q qs => exact .inl ⟨qs, act, (List.cons.inj eq).2⟩

theorem reachRedirect (st : Strand P) : st.reach.redirect = st.redirect := by
  unfold Strand.reach
  split <;> rfl

theorem Sound.safe (h : Sound m st) : Redirects st.origin st.reach.redirect := by
  rw [reachRedirect]
  exact h.redirects.extend h.owner.under

/-- The parent is exactly the suspended strand, up to its step count.
Every identity that the parent is waiting for is from this launch. -/
structure Waiting (b : MemberSite P) (m : Machine P) (st parent : Strand P)
    (ids : List StrandId) : Prop where
  starter : st.starter = b.starter.id
  lookup : m.strand? b.starter.id = some parent
  active : parent.completed = false
  pending : parent.pending = []
  mode : parent.mode = .joining ids b.cells b.next
  listed : st.id ∈ ids
  siblings : ∀ w ∈ ids, ∃ l, b.Starts w l
  /-- Even completed siblings remain listed until the waiting parent
  can join. Their keys belong to this same launch. -/
  batch : ∀ w ∈ ids, ∀ l, b.Starts w l → (w, l) ∈ m.members
  frames : parent.frames = b.starter.frames
  reach : parent.reach = b.starter.reach
  holding : st.reach.holding = parent.reach.holding
  readOnly : st.reach.readOnly = parent.reach.readOnly
  inherited : parent.reach.redirect <:+ st.redirect
  copies : ∀ i cl, b.cells[i]? = some cl → (cl.places, copyPlace (st.id, 0) i) ∈ st.redirect
  /-- The launch put this member's copies before the parent's redirects. -/
  exact : st.redirect = (((List.range b.cells.length).zip b.cells).map fun (i, cl) =>
    (cl.places, copyPlace (st.id, 0) i)) ++ parent.reach.redirect

theorem Waiting.atParent (h : Waiting b m st parent ids) : m.strand? parent.id = some parent :=
  by rw [foundId h.lookup]; exact h.lookup

theorem Waiting.edge (h : Waiting b m st parent ids) (ok : Sound m parent) :
    Child m parent.origin st.id :=
  (ok.joining _ _ _ h.mode).1 _ h.listed

theorem Waiting.above (h : Waiting b m st parent ids) (ok : Sound m parent) :
    parent.id <+: st.id ∧ parent.id.length < st.id.length := by
  obtain ⟨_, i, eq⟩ := h.edge ok
  rw [eq]
  have le := lengthLe ok.owner.under
  exact ⟨chain ok.owner.under ⟨[i], rfl⟩, by simp; omega⟩

structure State (c : C) (env : Env) (last m : Machine P) : Prop where
  roots : Roots m.store
  positive : ∀ o, 0 < (m.counts o).acts
  sound : ∀ t : Strand P, m.strand? t.id = some t → Sound m t
  records : ∀ x k, (x, k) ∈ m.members → Reserved m x
  taken : ∀ x k, Taken m x k → ∃ t, m.strand? x = some t ∧ t.member = true
  marked : ∀ t : Strand P, m.strand? t.id = some t → t.member = true → ∃ k, Taken m t.id k
  contexts : ∀ t : Strand P, m.strand? t.id = some t → t.member = false →
    ∀ x, Present m x → x <+: t.id → IsContext m x
  launch : ∀ t : Strand P, m.strand? t.id = some t → t.completed = false →
    ∀ k, Taken m t.id k → ∃ b : MemberSite P, b.Occurs c env last ∧ b.Starts t.id k ∧
      Reaches c env b.start m ∧ ∃ parent ids, Waiting b m t parent ids

theorem lookupSelf (h : m.strand? x = some st) : m.strand? st.id = some st := by
  rw [foundId h]
  exact h

theorem State.get (h : State c env last m) (get : m.strand? x = some st) : Sound m st :=
  h.sound st (lookupSelf get)

theorem State.member (h : State c env last m) (get : m.strand? x = some st)
    (tk : Taken m x k) : st.member = true := by
  obtain ⟨u, hu, trueMem⟩ := h.taken x k tk
  cases Option.some.inj (get.symm.trans hu)
  exact trueMem

theorem State.used (h : State c env last m) (present : Present m x) : Reserved m x := by
  obtain ⟨t, ht⟩ := present
  exact (foundId ht) ▸ (h.get ht).used

/-- Induction along the waiting chain of one unfinished strand. -/
theorem State.climb (h : State c env last m) (R : Strand P → Prop)
    (root : ∀ t : Strand P, m.strand? t.id = some t → t.completed = false → t.member = false → R t)
    (up : ∀ t : Strand P, m.strand? t.id = some t → t.completed = false → t.member = true →
      ∀ (b : MemberSite P) parent ids, b.Occurs c env last → Reaches c env b.start m →
        Waiting b m t parent ids → R parent → R t)
    (t : Strand P) (get : m.strand? t.id = some t) (live : t.completed = false) : R t := by
  cases mem : t.member with
  | false => exact root t get live mem
  | true =>
    obtain ⟨key, tk⟩ := h.marked t get mem
    obtain ⟨site, occ, _, before, par, js, wait⟩ := h.launch t get live key tk
    have shorter := (wait.above (h.get wait.lookup)).2
    exact up t get live mem site par js occ before wait
      (State.climb h R root up par wait.atParent wait.active)
termination_by t.id.length

/-- The parts of an old strand needed for transport along an interval. -/
structure Continues (st t : Strand P) : Prop where
  id : t.id = st.id
  member : t.member = st.member
  completed : t.completed = false → st.completed = false
  inheritReach : st.member = true → t.reach = st.reach
  starter : t.starter = st.starter

theorem Continues.refl (st : Strand P) : Continues st st :=
  ⟨rfl, rfl, fun a => a, fun _ => rfl, rfl⟩

theorem Continues.trans {v : Strand P} (h : Continues st t) (j : Continues t v) :
    Continues st v :=
  ⟨j.id.trans h.id, j.member.trans h.member, fun a => h.completed (j.completed a),
    fun mem => (j.inheritReach (h.member.trans mem)).trans (h.inheritReach mem),
    j.starter.trans h.starter⟩

structure Progress (m n : Machine P) : Prop where
  strand : ∀ x t, m.strand? x = some t → ∃ v, n.strand? x = some v ∧ Continues t v
  records : ∀ d ∈ m.members, d ∈ n.members
  blocked : ∀ p : Strand P, m.strand? p.id = some p → p.pending = [] →
    ∀ js cells next, p.mode = .joining js cells next →
      ∀ x ∈ js, Active m x → n.strand? p.id = some p

/-- Transport the suspended parent and its batch of keys. No keys
from other batches are needed. -/
theorem Waiting.ofLookup (h : Waiting b m st parent ids)
    (holds : n.strand? b.starter.id = some parent)
    (keys : ∀ w ∈ ids, ∀ l, (w, l) ∈ m.members → (w, l) ∈ n.members)
    (mem : st.member = true) (same : Continues st t) :
    Waiting b n t parent ids := by
  have reach := same.inheritReach mem
  have redirect : t.redirect = st.redirect := by rw [← reachRedirect t, reach, reachRedirect]
  refine ⟨same.starter.trans h.starter, holds, h.active, h.pending, h.mode, ?_, h.siblings,
    fun w hw l starts => keys w hw l (h.batch w hw l starts),
    h.frames, h.reach, ?_, ?_, ?_, ?_, ?_⟩
  · rw [same.id]; exact h.listed
  · rw [reach]; exact h.holding
  · rw [reach]; exact h.readOnly
  · rw [redirect]; exact h.inherited
  · rw [redirect, same.id]; exact h.copies
  · rw [redirect, same.id]; exact h.exact

theorem Waiting.move (h : Waiting b m st parent ids) (g : Progress m n)
    (get : m.strand? st.id = some st) (live : st.completed = false)
    (mem : st.member = true) (same : Continues st t) :
    Waiting b n t parent ids := by
  have holds := g.blocked _ h.atParent h.pending _ _ _ h.mode _ h.listed ⟨_, get, live⟩
  rw [foundId h.lookup] at holds
  exact h.ofLookup holds (fun _ _ _ => g.records _) mem same

/-- The conclusions needed from inversion of a single actual step. -/
structure Advance (c : C) (env : Env) (last m n : Machine P) (s : StrandId)
    : Prop extends Progress m n where
  growth : Growth m n
  state : State c env last n
  born : ∀ x k, Taken n x k → (x, k) ∉ m.members →
    ∃ b : MemberSite P, b.Occurs c env last ∧ b.start = n ∧ b.Starts x k
  stepping : ∃ t, m.strand? s = some t ∧ t.completed = false ∧
    ∀ js cells next, t.mode = .joining js cells next → t.pending = [] → Clear m js
  protect : ∀ x, Active m x → ¬ x <+: m.originOf s → Protected m n x
  /-- The places of the step's accesses and the activations it begins or ends. -/
  locality : ∃ ids : List StrandId, Trace Any (m.originOf s) ids m n ∧
    (∀ a : ActId, (a ∈ m.store.acts ↔ a ∈ n.store.acts) ∨ a.1 = m.originOf s ∨ a.1 ∈ ids ∨
      ∃ len, Fresh (m.originOf s) (m.counts (m.originOf s)).started len a.1) ∧
    (∀ x ∈ ids, Child m (m.originOf s) x) ∧ Clear m ids

def Preserves (c : C) (env : Env) (last : Machine P) : Prop :=
  ∀ m n src, Reaches c env (Machine.start c) m → stepAt c env m src = some n →
    Reaches c env n last → State c env last m → Advance c env last m n src.concerns

end Kernel.Lineage
