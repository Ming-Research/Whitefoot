import Whitefoot.ConcurrencyProof.MemberOtherStepsObjects

/-! # Origins of strands between launches and joins

An in-order frame has its own origin but runs on its starter. Only a
taken launch can cross into the subtree of a taken member. At such a
launch each new strand has a waiting parent until it finishes.
-/

namespace Kernel.OtherStep

variable {P Q : Type} {J : Judges Q} {V : Views Q} {m n u : Machine P}
  {x t : Strand P} {s o y : StrandId}

theorem lookup_id (h : m.strand? s = some x) : x.id = s := by
  have e := List.find?_some (show m.strands.find? (·.id == s) = some x from h)
  exact eq_of_beq e

theorem lookup_mem (h : m.strand? s = some x) : x ∈ m.strands :=
  List.mem_of_find?_eq_some h

theorem snoc {i : Nat} (h : y <+: o ++ [i]) : y <+: o ∨ y = o ++ [i] := by
  induction o generalizing y with
  | nil =>
    cases y with
    | nil => exact .inl ⟨[], rfl⟩
    | cons a l =>
      obtain ⟨r, e⟩ := h
      simp at e
      simp [e]
  | cons a l ih =>
    cases y with
    | nil => exact .inl ⟨_, rfl⟩
    | cons b ys =>
      obtain ⟨r, e⟩ := h
      obtain ⟨rfl, tail⟩ := List.cons.inj e
      rcases ih (y := ys) ⟨r, tail⟩ with ⟨v, hv⟩ | he
      · exact .inl ⟨v, congrArg (List.cons _) hv⟩
      · exact .inr (congrArg (List.cons _) he)

theorem snoc_eq {a b : StrandId} {i j : Nat} (e : a ++ [i] = b ++ [j]) :
    a = b ∧ i = j := by
  have h := congrArg List.reverse e
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at h
  exact ⟨by simpa using congrArg List.reverse h.2, h.1⟩

def Issued (m : Machine P) (x : StrandId) : Prop :=
  ∀ a i, a ++ [i] <+: x → i < (m.counts a).started

theorem Issued.pre (h : Issued m o) (p : y <+: o) : Issued m y :=
  fun a i e => h a i (e.trans p)

theorem fresh (m : Machine P) (o : StrandId) :
    ¬ Issued m (o ++ [(m.counts o).started]) :=
  fun h => (Nat.lt_irrefl _) (h o _ ⟨[], List.append_nil _⟩)

def Taken (m : Machine P) (y : StrandId) : Prop :=
  ∃ k, (y, k) ∈ m.members ∧ k.taken = true

structure Route (m : Machine P) (s o : StrandId) : Prop where
  issued : Issued m o
  above : s <+: o
  below : ∀ y, Taken m y → y <+: o → y <+: s

def Frames (m : Machine P) (s : StrandId) (fs : List (Frame P)) : Prop :=
  ∀ f ∈ fs, Route m s f.origin

/-- A root or started context has no inherited holding and no proper
taken ancestor. For a member, follow its waiting starter one level up. -/
def Linked (m : Machine P) (s : StrandId) (within : List ObjId) : Prop :=
  (within = [] ∧ ∀ y, Taken m y → y <+: s → y = s) ∨
    ∃ p : Strand P, m.strand? p.id = some p ∧ p.completed = false ∧ p.pending = [] ∧
      p.mode.joins s = true ∧ within = p.reach.holding ∧ p.id.length < s.length ∧
      ∀ y, Taken m y → y <+: s → y ≠ s → y <+: p.id

structure Local (m : Machine P) (x : Strand P) : Prop where
  issued : Issued m x.id
  frames : Frames m x.id x.frames
  linked : x.completed = false → Linked m x.id x.within
  queue : Queue m x.writes x.pending
  done : x.completed = true → x.pending = []

structure Valid (J : Judges Q) (V : Views Q) (m : Machine P) : Prop where
  strand : ∀ x : Strand P, m.strand? x.id = some x → Local m x
  views : ∀ y k, (y, k) ∈ m.members → k.taken = true →
    Issued m y ∧ ((V k.origin k.site).member k.index).mayWait = false
  dead : DeadZero m

theorem Valid.initial {C : Type} [Code C P] (c : C) : Valid J V (Machine.start c) := by
  constructor
  · intro x h
    simp [Machine.start, Machine.strand?, List.find?_cons] at h
    split at h <;> try contradiction
    cases h
    have init : Issued (Machine.start c) [] := by
      intro a i he
      have := he.length_le
      simp at this
    refine ⟨init, ?_, fun _ => .inl ⟨rfl, ?_⟩, ?_, fun _ => rfl⟩
    · intro f hf
      simp only [List.mem_singleton] at hf
      subst f
      exact ⟨init, ⟨[], rfl⟩, fun _ _ p => p⟩
    · rintro y ⟨k, hk, _⟩; contradiction
    · intro _ hp; contradiction
  · intro _ _ h; contradiction
  · intro _ _ h; contradiction

theorem Valid.route (v : Valid J V m) (h : m.strand? x.id = some x) :
    Route m x.id x.origin := by
  have a := v.strand _ h
  unfold Strand.origin
  cases e : x.frames with
  | nil => exact ⟨a.issued, ⟨[], List.append_nil _⟩, fun _ _ p => p⟩
  | cons f fs => exact a.frames f (by simp [e])

/-- A proper taken ancestor is waiting. This also covers origins
belonging to a frame executed in order by a different strand. -/
theorem Valid.outside (v : Valid J V m) (ty : Taken m y) (hy : m.strand? y = some t)
    (run : t.mode = .run) (h : m.strand? x.id = some x) (inc : x.completed = false)
    (ne : y ≠ x.id) : ¬ y <+: x.origin := by
  intro inside
  have sub := (v.route h).below y ty inside
  suffices ∀ k : Nat, ∀ a : Strand P, a.id.length < k → m.strand? a.id = some a →
      a.completed = false → y <+: a.id → y ≠ a.id → False from
    this _ x (Nat.lt_succ_self _) h inc sub ne
  intro k
  induction k with
  | zero => intro a lt; omega
  | succ k ih =>
    intro a lt ha active pre diff
    rcases (v.strand _ ha).linked active with free | ⟨p, hp, pc, _, joining, _, shorter, up⟩
    · exact diff (free.2 y ty pre)
    by_cases e : y = p.id
    · rw [← e, hy] at hp
      cases hp
      simp [run, Mode.joins] at joining
    · exact ih p (by omega) hp pc (up y ty pre diff) e

theorem Valid.holder (v : Valid J V m) (h : m.strand? x.id = some x)
    (inc : x.completed = false) {i : ObjId} (hi : i ∈ x.reach.holding) :
    ∃ p ∈ m.strands, i ∈ p.holding := by
  suffices ∀ k : Nat, ∀ a : Strand P, a.id.length < k → m.strand? a.id = some a →
      a.completed = false → i ∈ a.reach.holding → ∃ p ∈ m.strands, i ∈ p.holding from
    this _ x (Nat.lt_succ_self _) h inc hi
  intro k
  induction k with
  | zero => intro a lt; omega
  | succ k ih =>
    intro a lt ha active held
    unfold Strand.reach at held
    split at held
    · change i ∈ a.within at held
      rcases (v.strand _ ha).linked active with free | ⟨p, hp, pc, _, _, eq, shorter, _⟩
      · simp [free.1] at held
      · exact ih p (by omega) hp pc (eq ▸ held)
    · exact ⟨a, lookup_mem ha, held⟩

theorem Valid.filter (v : Valid J V m) (h : m.strand? x.id = some x)
    (counted : HandlesCountedIn m) (life : Life m n) :
    x.pending.filter (Pending.programPlace n) = x.pending.filter (Pending.programPlace m) := by
  have a := v.strand _ h
  cases done : x.completed with
  | true => rw [a.done done]; rfl
  | false =>
    refine life.filter v.dead ?_ a.queue
    intro i hi b hb live zero
    have held : i ∈ x.reach.holding := by
      unfold Strand.writes StrandReach.writeHolding at hi
      split at hi <;> first | contradiction | assumption
    obtain ⟨p, hp, pi⟩ := v.holder h done held
    have mem : p ∈ m.strands.filter (fun st => st.holding.contains i || st.mode.begun i) :=
      List.mem_filter.mpr ⟨hp, by simp [pi]⟩
    have lt := List.length_pos_of_mem mem
    have e := counted i b hb live
    unfold handlesHeld at e
    omega

/-- A launch uses fresh indices. Other count updates do not change
which indices have been issued. -/
structure Growth (J : Judges Q) (V : Views Q) (m n : Machine P) (o : StrandId) : Prop where
  same : ∀ a, a ≠ o → n.counts a = m.counts a
  more : ∀ a, (m.counts a).started ≤ (n.counts a).started
  keys : ∀ y k, (y, k) ∈ n.members → k.taken = true →
    (y, k) ∈ m.members ∨
      (¬ Issued m y ∧ Issued n y ∧ ((V k.origin k.site).member k.index).mayWait = false)

theorem Growth.issued (g : Growth J V m n o) {a : StrandId} (h : Issued m a) : Issued n a :=
  fun p i e => Nat.lt_of_lt_of_le (h p i e) (g.more p)

theorem Growth.old (g : Growth J V m n o) {a : StrandId} (h : Issued m a)
    (t : Taken n a) : Taken m a := by
  obtain ⟨k, hk, tk⟩ := t
  exact ⟨k, (g.keys a k hk tk).resolve_right (fun e => e.1 h), tk⟩

theorem Growth.route (g : Growth J V m n o) {a : StrandId} (h : Route m s a) :
    Route n s a :=
  ⟨g.issued h.issued, h.above, fun y t p => h.below y (g.old (h.issued.pre p) t) p⟩

theorem Growth.frames (g : Growth J V m n o) {fs : List (Frame P)} (h : Frames m s fs) :
    Frames n s fs := fun f hf => g.route (h f hf)

theorem Growth.trans (g : Growth J V m n o) (f : Growth J V n u o) :
    Growth J V m u o := by
  refine ⟨fun a e => (f.same a e).trans (g.same a e),
    fun a => Nat.le_trans (g.more a) (f.more a), ?_⟩
  intro y k h t
  rcases f.keys y k h t with old | new
  · exact (g.keys y k old t).imp_right fun e => ⟨e.1, f.issued e.2.1, e.2.2⟩
  · exact .inr ⟨fun a => new.1 (g.issued a), new.2⟩

theorem Growth.sameLists (ho : n.origins = m.origins) (hm : n.members = m.members) :
    Growth J V m n o := by
  have eq : ∀ i, n.counts i = m.counts i := by intro i; simp only [Machine.counts, ho]
  exact ⟨fun i _ => eq i, fun i => by simp only [eq, Nat.le_refl], fun _ _ h _ => .inl (hm ▸ h)⟩

def Kept (m n : Machine P) (s : StrandId) : Prop :=
  ∀ a, a ≠ s → ∀ t, m.strand? a = some t → n.strand? a = some t

/-- A step cannot run a starter that still owes a join with an
incomplete child. -/
def Ready (m : Machine P) (x : Strand P) : Prop :=
  x.pending = [] → ∀ i, x.mode.joins i = true → ∀ a, m.strand? i = some a → a.completed = false → False

theorem Local.link (v : Local m t) (ht : m.strand? t.id = some t) (inc : t.completed = false)
    (hx : m.strand? x.id = some x) (ready : Ready m x)
    (k : Kept m n x.id) (g : Growth J V m n x.origin) : Linked n t.id t.within := by
  rcases v.linked inc with ⟨empty, top⟩ | ⟨p, hp, pc, pq, join, reach, lt, up⟩
  · exact .inl ⟨empty, fun y ty pre => top y (g.old (v.issued.pre pre) ty) pre⟩
  · have ne : p.id ≠ x.id := by
      intro e
      rw [e, hx] at hp
      cases hp
      exact ready pq _ join t ht inc
    exact .inr ⟨p, k _ ne _ hp, pc, pq, join, reach, lt,
      fun y ty pre => up y (g.old (v.issued.pre pre) ty) pre⟩

structure Result (J : Judges Q) (V : Views Q) (m n : Machine P) (x : Strand P) : Prop where
  valid : Valid J V n
  kept : Kept m n x.id
  same : ∀ a, a ≠ x.origin → n.counts a = m.counts a
  life : Life m n

/-- The running strand keeps its identity and inherited holding.
Its frames, pending work and completion can change. -/
structure Update (n : Machine P) (x t : Strand P) : Prop where
  id : t.id = x.id
  within : t.within = x.within
  frames : Frames n x.id t.frames
  queue : Queue n t.writes t.pending
  done : t.completed = true → t.pending = []

theorem finish (v : Valid J V m) (hx : m.strand? x.id = some x) (inc : x.completed = false)
    (ready : Ready m x) (g : Growth J V m n x.origin) (k : Kept m n x.id) (life : Life m n)
    (classify : ∀ a : Strand P, n.strand? a.id = some a →
      (m.strand? a.id = some a ∧ a.id ≠ x.id) ∨ Update n x a ∨ Local n a) :
    Result J V m n x := by
  refine ⟨⟨?_, ?_, fun i b h d => (life.dead v.dead h d).1⟩, k, g.same, life⟩
  · intro a ha
    rcases classify a ha with ⟨old, _⟩ | upd | new
    · have l := v.strand _ old
      exact ⟨g.issued l.issued, g.frames l.frames,
        fun active => l.link old active hx ready k g, life.queue l.queue, l.done⟩
    · have l := v.strand _ hx
      refine ⟨upd.id.symm ▸ g.issued l.issued, ?_, ?_, upd.queue, upd.done⟩
      · rw [upd.id]; exact upd.frames
      · rw [upd.id, upd.within]; exact fun _ => l.link hx inc hx ready k g
    · exact new
  · intro y key h t
    rcases g.keys y key h t with old | new
    · have e := v.views y key old t
      exact ⟨g.issued e.1, e.2⟩
    · exact new.2

end Kernel.OtherStep
