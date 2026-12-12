import Whitefoot.ConcurrencyLemmas

/-! # Other strands preserve a taken member's comparison

The lookup survives even while the starter waits for children. For a
running or completed position the step must also be outside the member's
subtree. Apply the successor's protection to that step and restrict it
to the old prefix. The isolated run stays at the same position.
-/

namespace Kernel
namespace OtherStep

/-! ## Object lifetime while a member has pending work

A release of a program place is admitted when queued. A release queued
at the end of life already has a dead, zero-handle object. Only the
former could change classification, and only at an end of life.
-/

section
variable {P : Type} {m n u : Machine P} {o : ObjId} {b : Obj} {s : StrandId}

/-- The parts of an object record needed at a pending step. -/
private def Progress : Option Obj → Option Obj → Prop
  | none, none => True
  | none, some y => y.live = true
  | some _, none => False
  | some x, some y =>
    y.kind = x.kind ∧ (x.handles = 0 → y.handles = 0) ∧
    (x.live = false → y.live = false) ∧
    (y.live = false → x.live = false ∨ x.handles = 0)

private theorem Progress.refl (x : Option Obj) : Progress x x := by
  cases x <;> simp [Progress]
  exact Or.inl

private def NoEnd (x y : Option Obj) : Prop :=
  ∀ b, y = some b → b.live = false → ∃ a, x = some a ∧ a.live = false

private theorem Progress.trans {x y z : Option Obj} (h : Progress x y) (g : Progress y z)
    (live : NoEnd y z) :
    Progress x z := by
  cases x <;> cases y <;> cases z <;> simp [Progress, NoEnd] at * <;> try contradiction
  · exact live
  · simp_all
  · obtain ⟨hk, hz, hd, he⟩ := h
    obtain ⟨gk, gz, gd, _⟩ := g
    exact ⟨gk.trans hk, gz ∘ hz, gd ∘ hd, he ∘ live⟩


private def Life (m n : Machine P) : Prop := ∀ o, Progress (m.obj? o) (n.obj? o)

private def DeadZero (m : Machine P) : Prop :=
  ∀ o b, m.obj? o = some b → b.live = false → b.handles = 0

private def Zero (m : Machine P) (o : ObjId) : Prop :=
  ∃ b, m.obj? o = some b ∧ b.handles = 0

private def Clean (m : Machine P) (p : Place) : Prop :=
  ∃ o b, m.obj? o = some b ∧ b.live = false ∧ b.handles = 0 ∧ p = ⟨b.kind.root o, []⟩

private def Owed (m : Machine P) (w : List ObjId) : Pending → Prop
  | .release p _ => ({ kind := .consume, place := p } : Access).admitted w = true ∨ Clean m p
  | .endOfLife i _ => Zero m i

private def Queue (m : Machine P) (w : List ObjId) (ps : List Pending) : Prop :=
  ∀ p ∈ ps, Owed m w p

private theorem Life.refl (m : Machine P) : Life m m := fun _ => .refl _

private theorem Life.zero (h : Life m n) (z : Zero m o) : Zero n o := by
  obtain ⟨a, ha, za⟩ := z
  have g := h o
  rw [ha] at g
  cases hb : n.obj? o with
  | none => rw [hb] at g; contradiction
  | some b => rw [hb] at g; exact ⟨b, hb, g.2.1 za⟩

private theorem Life.dead (h : Life m n) (d : DeadZero m) (ho : n.obj? o = some b) (hb : b.live = false) :
    b.handles = 0 ∧ ∃ a, m.obj? o = some a ∧ a.handles = 0 ∧ b.kind = a.kind := by
  have g := h o
  rw [ho] at g
  cases ha : m.obj? o with
  | none => simp [ha, Progress, hb] at g
  | some a =>
    rw [ha] at g
    have z := (g.2.2.2 hb).elim (d o a ha) id
    exact ⟨g.2.1 z, a, rfl, z, g.1⟩

private theorem Life.clean (h : Life m n) {p : Place} (hp : Clean m p) : Clean n p := by
  obtain ⟨i, a, ha, da, za, rfl⟩ := hp
  have g := h i
  rw [ha] at g
  cases hb : n.obj? i with
  | none => rw [hb] at g; contradiction
  | some b =>
    rw [hb] at g
    exact ⟨i, b, hb, g.2.2.1 da, g.2.1 za, by rw [g.1]⟩

private theorem Life.queue (h : Life m n) {w : List ObjId} {ps : List Pending}
    (q : Queue m w ps) : Queue n w ps := by
  intro p hp
  cases p with
  | release p walk => exact Or.imp_right h.clean (q _ hp)
  | endOfLife i r => exact h.zero (q _ hp)

private theorem cleanup_iff (p : Place) : (m.cleanupObject? p).isNone = false ↔ Clean m p := by
  constructor
  · intro h
    unfold Machine.cleanupObject? at h
    split at h <;> try contradiction
    all_goals
      rename_i i _
      split at h <;> try contradiction
      rename_i ok
      cases e : m.obj? i with
      | none => simp [e] at ok
      | some a =>
        simp [e] at ok
        exact ⟨i, a, e, ok.1.1, ok.1.2, ok.2⟩
  · rintro ⟨i, a, ha, da, za, rfl⟩
    cases hk : a.kind <;> simp [Machine.cleanupObject?, ObjKind.root, ha, da, za, hk]

/-- An admitted release can become cleanup only at a live object's
last step. Its atomic holder still contributes a handle there. -/
private theorem Life.filter (h : Life m n) (d : DeadZero m) {w : List ObjId}
    (held : ∀ i ∈ w, ∀ a, m.obj? i = some a → a.live = true → a.handles ≠ 0)
    {ps : List Pending} (q : Queue m w ps) :
    ps.filter (Pending.programPlace n) = ps.filter (Pending.programPlace m) := by
  apply List.filter_congr
  intro p hp
  have owed := q p hp
  cases p with
  | endOfLife => rfl
  | release p walk =>
    have back : Clean n p → Clean m p := by
      rcases owed with adm | already
      · rintro ⟨i, b, hb, db, _, rfl⟩
        obtain ⟨_, a, ha, za, hk⟩ := h.dead d hb db
        cases da : a.live with
        | false => exact ⟨i, a, ha, da, za, by rw [hk]⟩
        | true =>
          cases e : b.kind <;> simp [Access.admitted, ObjKind.root, e] at adm
          exact absurd za (held i adm a ha da)
      · exact fun _ => already
    have iff := (cleanup_iff (m := n) p).trans ((Iff.intro back h.clean).trans
      (cleanup_iff (m := m) p).symm)
    change (n.cleanupObject? p).isNone = (m.cleanupObject? p).isNone
    cases hn : (n.cleanupObject? p).isNone <;> cases hm : (m.cleanupObject? p).isNone <;>
      simp [hn, hm] at iff ⊢

/-- Inside a step, outside its change to the running strand, a start,
an origin count update or an end of life. -/
private structure Quiet (m n : Machine P) : Prop where
  strands : n.strands = m.strands
  origins : n.origins = m.origins
  members : n.members = m.members
  life : Life m n
  live : ∀ i, NoEnd (m.obj? i) (n.obj? i)

private theorem Quiet.same (hs : n.strands = m.strands) (ho : n.origins = m.origins)
    (hm : n.members = m.members) (hb : n.objects = m.objects) : Quiet m n := by
  have e : ∀ i, n.obj? i = m.obj? i := by intro i; simp only [Machine.obj?, hb]
  exact ⟨hs, ho, hm, fun i => by rw [e]; exact .refl _,
    fun i b h d => ⟨b, (e i).symm.trans h, d⟩⟩

private theorem Quiet.refl (m : Machine P) : Quiet m m := .same rfl rfl rfl rfl

private theorem Quiet.trans (f : Quiet m n) (g : Quiet n u) : Quiet m u := by
  refine ⟨g.strands.trans f.strands, g.origins.trans f.origins, g.members.trans f.members,
    fun i => (f.life i).trans (g.life i) (g.live i), ?_⟩
  intro i b h d
  obtain ⟨a, ha, da⟩ := g.live i b h d
  exact f.live i a ha da

private theorem quiet_emit (m : Machine P) (s : StrandId) (ks : List EvKind) :
    Quiet m (m.emit s ks) := by unfold Machine.emit; split <;> exact .same rfl rfl rfl rfl

private theorem read_set (m : Machine P) (o i : ObjId) (b : Obj) :
    (m.setObj o b).obj? i = (m.obj? i).map (fun a => if i == o then b else a) := by
  simp only [Machine.obj?, Machine.setObj]
  induction m.objects with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨j, a⟩ := v
    by_cases e : j = i
    · subst j; by_cases h : i = o <;> simp [h]
    · have ne : (j == i) = false := by simp [e]
      by_cases h : (j == o) = true <;>
        simp only [List.map_cons, List.find?_cons, h, ite_true, Bool.false_eq_true, ite_false, ne] <;> exact ih

private theorem quiet_set (atObj : m.obj? o = some b) (b' : Obj)
    (k : b'.kind = b.kind) (z : b.handles = 0 → b'.handles = 0)
    (l : b'.live = b.live) : Quiet m (m.setObj o b') := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · intro i
    rw [read_set]
    by_cases e : i = o
    · subst i
      rw [atObj]
      simpa only [Option.map_some, beq_self_eq_true, ite_true, Progress, l] using
        (show b'.kind = b.kind ∧ (b.handles = 0 → b'.handles = 0) ∧
          (b.live = false → b.live = false) ∧
          (b.live = false → b.live = false ∨ b.handles = 0) from ⟨k, z, id, Or.inl⟩)
    · cases h : m.obj? i <;> simp [Progress, e]
      exact Or.inl
  · intro i a h d
    rw [read_set] at h
    by_cases e : i = o
    · subst i; simp [atObj] at h; subst a; exact ⟨b, atObj, l.symm.trans d⟩
    · exact ⟨a, by simpa [e] using h, d⟩

private theorem quiet_claims (m : Machine P) (xs : List Access) : Quiet m (m.noteClaims xs) := by
  induction xs generalizing m with
  | nil => exact .refl _
  | cons a xs ih =>
    unfold Machine.noteClaims
    rw [List.foldl_cons]
    apply Quiet.trans _ (ih _)
    split
    · split
      · rename_i b h
        exact quiet_set h _ rfl id rfl
      · exact .refl _
    · exact .refl _

private theorem quiet_write {w : List ObjId} {p : Place} {v : Held}
    (h : lifecycleWrite m s w p v = .ok n) : Quiet m n := by
  simp only [lifecycleWrite] at h
  split at h <;> try contradiction
  cases h
  apply Quiet.trans _ (quiet_emit _ _ _)
  exact .same rfl rfl rfl rfl

private theorem quiet_create {w : List ObjId} {p : Place} {v : Owned} {k : ObjKind}
    {walk : Owned → List ObjId} (h : create m s w o k walk v p = .ok n) : Quiet m n := by
  unfold create at h
  refine Quiet.trans ?_ ((quiet_emit _ _ _).trans (quiet_write h))
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · intro i
    simp only [Machine.obj?, List.find?_append]
    cases e : m.objects.find? (·.1 == i) with
    | some a => exact .refl _
    | none => by_cases eq : o = i <;> simp [eq, Progress]
  · intro i a h d
    simp only [Machine.obj?, List.find?_append] at *
    cases e : m.objects.find? (·.1 == i) with
    | some x => exact ⟨a, by simpa [e] using h, d⟩
    | none => by_cases eq : o = i <;> simp [e, eq] at h <;> subst a <;> contradiction

private theorem quiet_share {w : List ObjId} {p : Place}
    (h : share m s w o p = .ok n) : Quiet m n := by
  unfold share at h
  split at h <;> try contradiction
  rename_i b hb
  split at h <;> try contradiction
  rename_i nz
  exact (quiet_set hb { b with handles := b.handles + 1 } rfl (by simp_all) rfl).trans
    ((quiet_emit _ _ _).trans (quiet_write h))

private theorem quiet_begin (h : beginStatement m s o = .ok n) : Quiet m n := by
  unfold beginStatement at h
  split at h <;> try contradiction
  rename_i b hb
  split at h <;> try contradiction
  cases h
  exact (quiet_set hb { b with handles := b.handles + 1 } rfl (by simp_all) rfl).trans (quiet_emit _ _ _)


variable {ps : List Pending} {w : List ObjId} {r : Option Place}

private def Ends (m : Machine P) (ps : List Pending) : Prop :=
  ∀ w, Queue m w ps

private theorem Ends.nil (m : Machine P) : Ends m [] := by intro _ _ h; contradiction

private theorem Ends.append {qs : List Pending} (old : Ends m ps) (h : Quiet m n)
    (new : Ends n qs) : Ends n (ps ++ qs) := by
  intro w p hp
  exact (List.mem_append.mp hp).elim (h.life.queue (old w) p) (new w p)

private theorem handle_end (h : endHandle m s o r = .ok (n, ps)) :
    Quiet m n ∧ Ends n ps := by
  unfold endHandle at h
  split at h <;> try contradiction
  rename_i a ha
  split at h <;> try contradiction
  let a' := { a with handles := a.handles - 1, ended := a.ended + 1 }
  have q := quiet_set ha a' rfl (by simp [a']; omega) rfl
  have g := quiet_emit (m.setObj o a') s [.handleEnd o]
  simp only at h
  split at h
  · rename_i hz
    cases h
    refine ⟨q.trans g, ?_⟩
    intro w p hp
    simp only [List.mem_singleton] at hp
    subst p
    apply g.life.zero
    exact ⟨a', by simp [read_set, ha], eq_of_beq hz⟩
  · cases h; exact ⟨q.trans g, .nil _⟩

private theorem handles_end {os : List ObjId} (h : endHandles m s os = .ok (n, ps)) :
    Quiet m n ∧ Ends n ps := by
  induction os generalizing m ps with
  | nil => simp [endHandles] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨.refl _, .nil _⟩
  | cons i is ih =>
    rw [endHandles] at h
    split at h <;> try contradiction
    rename_i a pp e
    split at h <;> try contradiction
    rename_i b qq f
    cases h
    obtain ⟨q, p⟩ := handle_end e
    obtain ⟨g, r⟩ := ih f
    exact ⟨q.trans g, p.append g r⟩

private theorem quiet_complete {os : List ObjId}
    (h : completeStatement m s os = .ok (n, ps)) : Quiet m n ∧ Ends n ps := by
  induction os generalizing m ps with
  | nil => simp [completeStatement] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨.refl _, .nil _⟩
  | cons i is ih =>
    rw [completeStatement] at h
    split at h <;> try contradiction
    rename_i a pp e
    split at h <;> try contradiction
    rename_i b qq f
    cases h
    obtain ⟨q, p⟩ := handle_end e
    obtain ⟨g, r⟩ := ih f
    exact ⟨(quiet_emit _ _ _).trans (q.trans g), p.append g r⟩

private theorem quiet_close {p d : Place} (h : close m s w p d = .ok (n, ps)) :
    Quiet m n ∧ Ends n ps := by
  simp only [close] at h
  split at h <;> try contradiction
  obtain ⟨q, e⟩ := handle_end h
  refine ⟨Quiet.trans ?_ ((quiet_emit _ _ _).trans q), e⟩
  exact .same rfl rfl rfl rfl

private theorem quiet_release {walk : Owned → List ObjId} {p : Place}
    (h : release walk m s p = .ok (n, ps)) : Quiet m n ∧ Ends n ps := by
  unfold release at h
  split at h <;> try contradiction
  split at h
  · cases h
    refine ⟨Quiet.trans ?_ (quiet_emit _ _ _), .nil _⟩
    exact .same rfl rfl rfl rfl
  · cases h
    refine ⟨Quiet.trans ?_ (quiet_emit _ _ _), .nil _⟩
    exact .same rfl rfl rfl rfl
  · obtain ⟨q, e⟩ := handles_end h
    refine ⟨Quiet.trans ?_ q, e⟩
    split
    · apply Quiet.trans _ (quiet_emit _ _ _)
      exact .same rfl rfl rfl rfl
    · apply Quiet.trans _ (quiet_emit _ _ _)
      apply Quiet.trans _ (quiet_emit _ _ _)
      exact .same rfl rfl rfl rfl

private theorem end_life (z : Zero m o) (h : endOfLife m s o r = .ok (n, ps)) :
    n.strands = m.strands ∧ n.origins = m.origins ∧ n.members = m.members ∧
      Life m n ∧ Ends n ps := by
  obtain ⟨a, ha, za⟩ := z
  let b := { a with live := false }
  have g : Life m (m.setObj o b) := by
    intro i
    rw [read_set]
    by_cases e : i = o
    · subst i; simp [ha, b, Progress, za]
    · cases h : m.obj? i <;> simp [Progress, e]
      exact Or.inl
  have finish : ∀ (t : Machine P) (es : List EvKind), Quiet (m.setObj o b) t →
      let u := t.emit s es
      u.strands = m.strands ∧ u.origins = m.origins ∧ u.members = m.members ∧ Life m u := by
    intro t es qt
    have q := qt.trans (quiet_emit t s es)
    exact ⟨q.strands, q.origins, q.members, fun i => (g i).trans (q.life i) (q.live i)⟩
  unfold endOfLife at h
  rw [ha] at h
  simp only at h
  split at h <;> try contradiction
  cases r with
  | none =>
    simp only at h
    split at h <;> try contradiction
    cases h
    obtain ⟨hs, ho, hm, l⟩ := finish _ [.endOfLife o false] (.refl _)
    refine ⟨hs, ho, hm, l, ?_⟩
    intro w p hp
    simp only [List.mem_singleton] at hp
    subst p
    exact Or.inr ((quiet_emit (m.setObj o b) s [.endOfLife o false]).life.clean
      ⟨o, b, by simp [read_set, ha], rfl, za, rfl⟩)
  | some dest =>
    simp only at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    cases h
    have qt := quiet_emit (m.setObj o b) s [.endOfLife o true]
    suffices ∀ (store : Store) (es : List EvKind),
        let t := ({ (m.setObj o b).emit s [.endOfLife o true] with store } : Machine P).emit s es
        t.strands = m.strands ∧ t.origins = m.origins ∧ t.members = m.members ∧
          Life m t ∧ Ends t [] from this _ _
    intro store es
    have q := qt.trans (Quiet.same (n :=
      { (m.setObj o b).emit s [.endOfLife o true] with store }) rfl rfl rfl rfl)
    obtain ⟨hs, ho, hm, l⟩ := finish _ es q
    exact ⟨hs, ho, hm, l, .nil _⟩

end

/-! ## Origins of strands between launches and joins

An in-order frame has its own origin but runs on its starter. Only a
taken launch can cross into the subtree of a taken member. At such a
launch each new strand has a waiting parent until it finishes.
-/

section
variable {P Q : Type} {J : Judges Q} {V : Views Q} {m n u : Machine P}
  {x t : Strand P} {s o y : StrandId}

private theorem lookup_id (h : m.strand? s = some x) : x.id = s := by
  have e := List.find?_some (show m.strands.find? (·.id == s) = some x from h)
  exact eq_of_beq e

private theorem lookup_mem (h : m.strand? s = some x) : x ∈ m.strands :=
  List.mem_of_find?_eq_some h

private theorem snoc {i : Nat} (h : y <+: o ++ [i]) : y <+: o ∨ y = o ++ [i] := by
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

private theorem snoc_eq {a b : StrandId} {i j : Nat} (e : a ++ [i] = b ++ [j]) :
    a = b ∧ i = j := by
  have h := congrArg List.reverse e
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at h
  exact ⟨by simpa using congrArg List.reverse h.2, h.1⟩

private def Issued (m : Machine P) (x : StrandId) : Prop :=
  ∀ a i, a ++ [i] <+: x → i < (m.counts a).started

private theorem Issued.pre (h : Issued m o) (p : y <+: o) : Issued m y :=
  fun a i e => h a i (e.trans p)

private theorem fresh (m : Machine P) (o : StrandId) :
    ¬ Issued m (o ++ [(m.counts o).started]) :=
  fun h => (Nat.lt_irrefl _) (h o _ ⟨[], List.append_nil _⟩)

private def Taken (m : Machine P) (y : StrandId) : Prop :=
  ∃ k, (y, k) ∈ m.members ∧ k.taken = true

private structure Route (m : Machine P) (s o : StrandId) : Prop where
  issued : Issued m o
  above : s <+: o
  below : ∀ y, Taken m y → y <+: o → y <+: s

private def Frames (m : Machine P) (s : StrandId) (fs : List (Frame P)) : Prop :=
  ∀ f ∈ fs, Route m s f.origin

/-- A root or started context has no inherited holding and no proper
taken ancestor. For a member, follow its waiting starter one level up. -/
private def Linked (m : Machine P) (s : StrandId) (within : List ObjId) : Prop :=
  (within = [] ∧ ∀ y, Taken m y → y <+: s → y = s) ∨
    ∃ p : Strand P, m.strand? p.id = some p ∧ p.completed = false ∧ p.pending = [] ∧
      p.mode.joins s = true ∧ within = p.reach.holding ∧ p.id.length < s.length ∧
      ∀ y, Taken m y → y <+: s → y ≠ s → y <+: p.id

private structure Local (m : Machine P) (x : Strand P) : Prop where
  issued : Issued m x.id
  frames : Frames m x.id x.frames
  linked : x.completed = false → Linked m x.id x.within
  queue : Queue m x.writes x.pending
  done : x.completed = true → x.pending = []

private structure Valid (J : Judges Q) (V : Views Q) (m : Machine P) : Prop where
  strand : ∀ x : Strand P, m.strand? x.id = some x → Local m x
  views : ∀ y k, (y, k) ∈ m.members → k.taken = true →
    Issued m y ∧ ((V k.origin k.site).member k.index).mayWait = false
  dead : DeadZero m

private theorem Valid.initial {C : Type} [Code C P] (c : C) : Valid J V (Machine.start c) := by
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

private theorem Valid.route (v : Valid J V m) (h : m.strand? x.id = some x) :
    Route m x.id x.origin := by
  have a := v.strand _ h
  unfold Strand.origin
  cases e : x.frames with
  | nil => exact ⟨a.issued, ⟨[], List.append_nil _⟩, fun _ _ p => p⟩
  | cons f fs => exact a.frames f (by simp [e])

/-- A proper taken ancestor is waiting. This also covers origins
belonging to a frame executed in order by a different strand. -/
private theorem Valid.outside (v : Valid J V m) (ty : Taken m y) (hy : m.strand? y = some t)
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

private theorem Valid.holder (v : Valid J V m) (h : m.strand? x.id = some x)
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

private theorem Valid.filter (v : Valid J V m) (h : m.strand? x.id = some x)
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
private structure Growth (J : Judges Q) (V : Views Q) (m n : Machine P) (o : StrandId) : Prop where
  same : ∀ a, a ≠ o → n.counts a = m.counts a
  more : ∀ a, (m.counts a).started ≤ (n.counts a).started
  keys : ∀ y k, (y, k) ∈ n.members → k.taken = true →
    (y, k) ∈ m.members ∨
      (¬ Issued m y ∧ Issued n y ∧ ((V k.origin k.site).member k.index).mayWait = false)

private theorem Growth.issued (g : Growth J V m n o) {a : StrandId} (h : Issued m a) : Issued n a :=
  fun p i e => Nat.lt_of_lt_of_le (h p i e) (g.more p)

private theorem Growth.old (g : Growth J V m n o) {a : StrandId} (h : Issued m a)
    (t : Taken n a) : Taken m a := by
  obtain ⟨k, hk, tk⟩ := t
  exact ⟨k, (g.keys a k hk tk).resolve_right (fun e => e.1 h), tk⟩

private theorem Growth.route (g : Growth J V m n o) {a : StrandId} (h : Route m s a) :
    Route n s a :=
  ⟨g.issued h.issued, h.above, fun y t p => h.below y (g.old (h.issued.pre p) t) p⟩

private theorem Growth.frames (g : Growth J V m n o) {fs : List (Frame P)} (h : Frames m s fs) :
    Frames n s fs := fun f hf => g.route (h f hf)

private theorem Growth.trans (g : Growth J V m n o) (f : Growth J V n u o) :
    Growth J V m u o := by
  refine ⟨fun a e => (f.same a e).trans (g.same a e),
    fun a => Nat.le_trans (g.more a) (f.more a), ?_⟩
  intro y k h t
  rcases f.keys y k h t with old | new
  · exact (g.keys y k old t).imp_right fun e => ⟨e.1, f.issued e.2.1, e.2.2⟩
  · exact .inr ⟨fun a => new.1 (g.issued a), new.2⟩

private theorem Growth.sameLists (ho : n.origins = m.origins) (hm : n.members = m.members) :
    Growth J V m n o := by
  have eq : ∀ i, n.counts i = m.counts i := by intro i; simp only [Machine.counts, ho]
  exact ⟨fun i _ => eq i, fun i => by simp only [eq, Nat.le_refl], fun _ _ h _ => .inl (hm ▸ h)⟩

private def Kept (m n : Machine P) (s : StrandId) : Prop :=
  ∀ a, a ≠ s → ∀ t, m.strand? a = some t → n.strand? a = some t

/-- A step cannot run a starter that still owes a join with an
incomplete child. -/
private def Ready (m : Machine P) (x : Strand P) : Prop :=
  x.pending = [] → ∀ i, x.mode.joins i = true → ∀ a, m.strand? i = some a → a.completed = false → False

private theorem Local.link (v : Local m t) (ht : m.strand? t.id = some t) (inc : t.completed = false)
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

private structure Result (J : Judges Q) (V : Views Q) (m n : Machine P) (x : Strand P) : Prop where
  valid : Valid J V n
  kept : Kept m n x.id
  same : ∀ a, a ≠ x.origin → n.counts a = m.counts a
  life : Life m n

/-- The running strand keeps its identity and inherited holding.
Its frames, pending work and completion can change. -/
private structure Update (n : Machine P) (x t : Strand P) : Prop where
  id : t.id = x.id
  within : t.within = x.within
  frames : Frames n x.id t.frames
  queue : Queue n t.writes t.pending
  done : t.completed = true → t.pending = []

private theorem finish (v : Valid J V m) (hx : m.strand? x.id = some x) (inc : x.completed = false)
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

end

/-! ## Fresh indices at an overlap site

Both implementations issue the same indices. Only the taken case
installs strands, and only the in-order case adds frames to the starter.
-/

section
variable {P Q : Type} {J : Judges Q} {V : Views Q} {m n : Machine P}
  {s o : StrandId} {r : StrandReach} {site k : Nat} {cs : List Cell}
  {xs : List (P × List (String × Held))}

private theorem find_counts (l : List (StrandId × Counts)) {a : StrandId} (ne : a ≠ o) :
    (l.filter (·.1 != o)).find? (·.1 == a) = l.find? (·.1 == a) := by
  induction l with
  | nil => rfl
  | cons h l ih =>
    by_cases e : h.1 = o
    · simp [e, Ne.symm ne, ih]
    · simp only [List.filter_cons, bne_iff_ne, ite_eq_left e, List.find?_cons, ih]

private theorem set_same (m : Machine P) (c : Counts) {a : StrandId} (ne : a ≠ o) :
    (m.setCounts o c).counts a = m.counts a := by
  simp only [Machine.setCounts, Machine.counts, List.find?_cons, find_counts _ ne,
    show (o == a) = false by simp [Ne.symm ne]]

private theorem set_self (m : Machine P) (o : StrandId) (c : Counts) :
    (m.setCounts o c).counts o = c := by simp [Machine.setCounts, Machine.counts]

private theorem count_growth {c : Counts} (eq : n.origins = (m.setCounts o c).origins)
    (le : (m.counts o).started ≤ c.started) (same : n.members = m.members) :
    Growth J V m n o := by
  have g : Growth J V m (m.setCounts o c) o := by
    refine ⟨fun _ h => set_same _ _ h, ?_, fun _ _ h _ => .inl h⟩
    intro a
    by_cases h : a = o
    · subst a; rw [set_self]; exact le
    · rw [set_same _ _ h]; exact Nat.le_refl _
  exact g.trans (.sameLists eq same)

private theorem issue (io : Issued m o)
    (eq : n.origins = (m.setCounts o { m.counts o with started := (m.counts o).started + 1 }).origins)
    (keys : ∀ y k, (y, k) ∈ n.members → k.taken = true → (y, k) ∈ m.members ∨
      y = o ++ [(m.counts o).started] ∧ ((V k.origin k.site).member k.index).mayWait = false) :
    Growth J V m n o ∧ Issued n (o ++ [(m.counts o).started]) := by
  let t := { n with members := m.members }
  have g : Growth J V m t o := count_growth eq (Nat.le_succ _) rfl
  have h : Issued n (o ++ [(m.counts o).started]) := by
    intro a i p
    rcases snoc p with pre | e
    · exact g.issued io a i pre
    obtain ⟨rfl, rfl⟩ := snoc_eq e
    change _ < (t.counts a).started
    have ec : t.counts a = (m.setCounts a { m.counts a with started := (m.counts a).started + 1 }).counts a :=
      congrArg (fun l => ((l.find? (fun z : StrandId × Counts => z.1 == a)).map Prod.snd).getD ({} : Counts)) eq
    rw [ec, set_self]
    exact Nat.lt_succ_self _
  refine ⟨⟨g.same, g.more, ?_⟩, h⟩
  intro y key hk tk
  rcases keys y key hk tk with old | ⟨rfl, good⟩
  · exact .inl old
  · exact .inr ⟨fresh _ _, h, good⟩

private def Spawned (n : Machine P) (o : StrandId) (r : StrandReach) (ids : List StrandId)
    (a : Strand P) : Prop :=
  a.id ∈ ids ∧ (∃ i, a.id = o ++ [i]) ∧ Issued n a.id ∧
  (∀ f ∈ a.frames, f.origin = a.id) ∧ a.within = r.holding ∧ a.pending = []

private structure Batch (J : Judges Q) (V : Views Q) (m n : Machine P) (o : StrandId)
    (r : StrandReach) (ids : List StrandId) : Prop where
  growth : Growth J V m n o
  objects : n.objects = m.objects
  strands : ∃ added, n.strands = m.strands ++ added ∧ ∀ a ∈ added, Spawned n o r ids a

private theorem start_batch {ids : List StrandId} (io : Issued m o)
    (ok : ∀ i, i < xs.length → ((V o site).member (k+i)).mayWait = false)
    (h : startMembers m s o site cs r k xs = (n, ids)) : Batch J V m n o r ids := by
  induction xs generalizing m k ids with
  | nil =>
    simp [startMembers] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨.sameLists rfl rfl, rfl, [], by simp⟩
  | cons x xs ih =>
    obtain ⟨pt, args⟩ := x
    let c := m.counts o
    let child := o ++ [c.started]
    let act : ActId := (child, 0)
    let numbered := (List.range cs.length).zip cs
    let initial : List (String × Held) := numbered.filterMap fun (i, cl) =>
      cl.family.initialCopy.map fun h => (copyName i, h)
    let a : Strand P :=
      { id := child, frames := [{ point := pt, act, origin := child }], member := true,
        starter := s, redirect := (numbered.map fun (i, cl) => (cl.cell, copyPlace act i)) ++ r.redirect,
        within := r.holding, withinReadOnly := r.readOnly }
    let t : Machine P :=
      { m with store := bindArgs m.store act (args ++ initial), strands := m.strands ++ [a],
               members := m.members ++ [(child, { origin := o, site, index := k, taken := true })] }
    let base := t.setCounts o { c with started := c.started + 1 }
    let es := EvKind.start child :: bindEvents act args
    let u := base.emit s es
    have q := quiet_emit base s es
    have add : Growth J V m u o ∧ Issued u child := by
      refine issue io q.origins ?_
      intro y key mem taken
      rw [show u.members = _ from q.members] at mem
      change (y, key) ∈ m.members ++ [_] at mem
      rcases List.mem_append.mp mem with old | one
      · exact .inl old
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp one)
        exact .inr ⟨rfl, by simpa using ok 0 (by simp)⟩
    rw [startMembers] at h
    change (let p := startMembers u s o site cs r (k+1) xs
            (p.1, child :: p.2)) = (n, ids) at h
    cases e : startMembers u s o site cs r (k+1) xs with
    | mk last rest =>
      rw [e] at h
      cases h
      have tail := ih (k := k+1) (add.1.issued io) (fun i hi => by
        rw [show k + 1 + i = k + (i+1) by omega]
        exact ok _ (by simp; omega)) e
      obtain ⟨more, hs, formed⟩ := tail.strands
      refine ⟨add.1.trans tail.growth, tail.objects.trans ?_, a :: more, ?_, ?_⟩
      · change (base.emit s es).objects = m.objects
        unfold Machine.emit; split <;> rfl
      · rw [hs, show u.strands = m.strands ++ [a] from q.strands]
        simp
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | old
        · exact ⟨List.mem_cons_self, ⟨_, rfl⟩, tail.growth.issued add.2,
            by simp [a], rfl, rfl⟩
        · obtain ⟨hm, rest⟩ := formed b old
          exact ⟨List.mem_cons_of_mem _ hm, rest⟩

private theorem order_batch {fs : List (Frame P)} (io : Issued m o)
    (seen : ∀ y, Taken m y → Issued m y)
    (h : inOrderMembers m o site k xs = (n, fs)) :
    Growth J V m n o ∧ n.strands = m.strands ∧ n.objects = m.objects ∧
      ∀ f ∈ fs, Issued n f.origin ∧ (∃ i, f.origin = o ++ [i]) ∧ ¬ Taken n f.origin := by
  induction xs generalizing m k fs with
  | nil =>
    simp [inOrderMembers] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨.sameLists rfl rfl, rfl, rfl, by simp⟩
  | cons x xs ih =>
    obtain ⟨pt, args⟩ := x
    let c := m.counts o
    let child := o ++ [c.started]
    let act : ActId := (child, 0)
    let u :=
      ({ m with store := bindArgs m.store act args,
                members := m.members ++ [(child, { origin := o, site, index := k, taken := false })] } :
        Machine P).setCounts o { c with started := c.started + 1 }
    have add : Growth J V m u o ∧ Issued u child := by
      refine issue io rfl ?_
      intro y key mem taken
      simp [u, Machine.setCounts] at mem
      rcases mem with old | ⟨_, rfl⟩
      · exact .inl old
      · contradiction
    rw [inOrderMembers] at h
    change (let p := inOrderMembers u o site (k+1) xs
            (p.1, { point := pt, act, origin := child } :: p.2)) = (n, fs) at h
    cases e : inOrderMembers u o site (k+1) xs with
    | mk last rest =>
      rw [e] at h
      cases h
      have issued : ∀ y, Taken u y → Issued u y := by
        rintro y ⟨key, mem, taken⟩
        rcases add.1.keys y key mem taken with old | more
        · exact add.1.issued (seen y ⟨key, old, taken⟩)
        · exact more.2.1
      obtain ⟨g, hs, ho, hfs⟩ := ih (add.1.issued io) issued e
      refine ⟨add.1.trans g, hs, ho, ?_⟩
      intro f hf
      rcases List.mem_cons.mp hf with rfl | mem
      · refine ⟨g.issued add.2, ⟨_, rfl⟩, fun new => ?_⟩
        obtain ⟨key, mem, taken⟩ := g.old add.2 new
        simp [u, Machine.setCounts] at mem
        rcases mem with old | rfl
        · exact fresh m o (seen _ ⟨key, old, taken⟩)
        · contradiction
      · exact hfs _ mem

end

/-! ## Replacing the running strand after a step -/

section
variable {P Q : Type} {J : Judges Q} {V : Views Q} {m n u : Machine P}
  {x t : Strand P} {s o : StrandId}

private structure Turn (J : Judges Q) (V : Views Q) (m : Machine P) (x : Strand P) : Prop where
  valid : Valid J V m
  here : m.strand? x.id = some x
  active : x.completed = false
  ready : Ready m x

private theorem Turn.loc (a : Turn J V m x) : Local m x := a.valid.strand _ a.here

private theorem Turn.route (a : Turn J V m x) : Route m x.id x.origin := a.valid.route a.here

private theorem Turn.seen (a : Turn J V m x) : ∀ y, Taken m y → Issued m y := by
  rintro y ⟨k, hk, tk⟩
  exact (a.valid.views y k hk tk).1

private theorem set_other (n : Machine P) (t : Strand P) (ne : s ≠ t.id) :
    (n.setStrand t).strand? s = n.strand? s := by
  simp only [Machine.setStrand, Machine.strand?]
  induction n.strands with
  | nil => rfl
  | cons b bs ih =>
    by_cases e : b.id = t.id
    · have d : (t.id == s) = false := by simp [Ne.symm ne]
      simp only [List.map_cons, List.find?_cons, e, beq_self_eq_true, ite_true, d, ih]
    · have d : (b.id == t.id) = false := by simp [e]
      simp only [List.map_cons, List.find?_cons, d, Bool.false_eq_true, ite_false, ih]

private theorem set_self_lookup (h : n.strand? t.id = some x) :
    (n.setStrand t).strand? t.id = some t := by
  simp only [Machine.setStrand, Machine.strand?] at *
  revert h
  induction n.strands with
  | nil => intro h; contradiction
  | cons b bs ih =>
    intro h
    cases e : b.id == t.id with
    | true => simp only [List.map_cons, e, ite_true, List.find?_cons, beq_self_eq_true]
    | false =>
      simp only [List.map_cons, List.find?_cons, e, Bool.false_eq_true, ite_false] at h ⊢
      exact ih h

private theorem extended {added : List (Strand P)} (hs : n.strands = m.strands ++ added)
    (h : m.strand? s = some x) : n.strand? s = some x := by
  simp only [Machine.strand?] at *
  simp [hs, List.find?_append, h]

private theorem Turn.install (a : Turn J V m x) {added : List (Strand P)}
    (g : Growth J V m n x.origin) (life : Life m n)
    (hs : n.strands = m.strands ++ added) (upd : Update n x t)
    (new : (n.setStrand t).strand? t.id = some t →
      ∀ b ∈ added, Local (n.setStrand t) b) :
    Result J V m (n.setStrand t) x := by
  have self := set_self_lookup (t := t) (extended hs (upd.id.symm ▸ a.here))
  have grow : Growth J V m (n.setStrand t) x.origin := g.trans (.sameLists rfl rfl)
  refine finish a.valid a.here a.active a.ready grow ?_ life ?_
  · intro i ne b h
    rw [set_other _ _ (by rw [upd.id]; exact ne)]
    exact extended hs h
  · intro b hb
    by_cases e : b.id = t.id
    · rw [e, self] at hb
      cases hb
      exact .inr (.inl ⟨upd.id, upd.within, (Growth.sameLists (J := J) (V := V)
        (o := x.origin) (m := n) (n := n.setStrand t) rfl rfl).frames upd.frames,
        upd.queue, upd.done⟩)
    · rw [set_other _ _ e] at hb
      cases old : m.strand? b.id with
      | none =>
        simp only [Machine.strand?] at hb old
        rw [hs, List.find?_append, old] at hb
        exact .inr (.inr (new self b (List.mem_of_find?_eq_some hb)))
      | some r =>
        have hr := extended hs old
        rw [hr] at hb
        cases hb
        exact .inl ⟨rfl, fun eq => e (eq.trans upd.id.symm)⟩

private theorem Turn.put (a : Turn J V m x) (g : Growth J V m n x.origin)
    (life : Life m n) (hs : n.strands = m.strands)
    (same : t.id = x.id) (within : t.within = x.within)
    (frames : Frames m x.id t.frames) (queue : Queue n t.writes t.pending)
    (done : t.completed = true → t.pending = []) : Result J V m (n.setStrand t) x :=
  a.install (added := []) g life (by simpa using hs)
    ⟨same, within, g.frames frames, queue, done⟩ (by simp)

private theorem Turn.quiet (a : Turn J V m x) (q : Quiet m n)
    (same : t.id = x.id) (within : t.within = x.within)
    (frames : Frames m x.id t.frames) (empty : t.pending = []) :
    Result J V m (n.setStrand t) x :=
  a.put (.sameLists q.origins q.members) q.life q.strands same within frames
    (by rw [empty]; intro _ h; contradiction) (fun _ => empty)

private theorem Turn.count (a : Turn J V m x) (q : Quiet m n) {c : Counts}
    (le : (m.counts x.origin).started ≤ c.started)
    (same : t.id = x.id) (within : t.within = x.within)
    (frames : Frames m x.id t.frames) (empty : t.pending = []) :
    Result J V m ((n.setCounts x.origin c).setStrand t) x := by
  refine a.put (count_growth ?_ le q.members) q.life q.strands same within frames
    (by rw [empty]; intro _ h; contradiction) (fun _ => empty)
  simp only [Machine.setCounts, q.origins]

private theorem Turn.go (a : Turn J V m x) (q : Quiet m n) {pt : P}
    (same : t.id = x.id) (within : t.within = x.within)
    (fs : t.frames = x.frames) (empty : t.pending = []) :
    Result J V m (n.setStrand (t.goto pt)) x := by
  unfold Strand.goto
  split
  · rename_i f rest e
    refine a.quiet (t := { t with frames := { f with point := pt } :: rest })
      q same within ?_ empty
    intro g hg
    have frames := a.loc.frames
    rw [← fs, e] at frames
    rcases List.mem_cons.mp hg with rfl | mem
    · exact frames f List.mem_cons_self
    · exact frames _ (List.mem_cons_of_mem _ mem)
  · exact a.quiet q same within (fs.symm ▸ a.loc.frames) empty

private theorem Result.commit (res : Result J V m n x) (e : List Effect) :
    Result J V m (Kernel.commit n e) x := by
  refine ⟨⟨?_, res.valid.views, res.valid.dead⟩, res.kept, res.same, res.life⟩
  intro b hb
  have l := res.valid.strand b hb
  have g : Growth J V n (Kernel.commit n e) x.origin := .sameLists rfl rfl
  exact ⟨l.issued, g.frames l.frames, l.linked, l.queue, l.done⟩

end

/-! ## Installing contexts, taken members and in-order frames -/

section
variable {P Q : Type} {J : Judges Q} {V : Views Q} {m n u : Machine P}
  {x t : Strand P} {o : StrandId}

private theorem Quiet.counts (q : Quiet m n) (i : StrandId) : n.counts i = m.counts i := by
  simp only [Machine.counts, q.origins]

private theorem Turn.context (a : Turn J V m x) (q : Quiet m n)
    (noWait : ∀ y, Taken m y → ¬ y <+: x.origin)
    (child : Strand P) (cid : child.id = x.origin ++ [(n.counts x.origin).started])
    (cf : ∀ f ∈ child.frames, f.origin = child.id) (cw : child.within = [])
    (cp : child.pending = [])
    (same : t.id = x.id) (within : t.within = x.within)
    (fs : Frames m x.id t.frames) (empty : t.pending = [])
    (hs : u.strands = n.strands ++ [child]) (members : u.members = n.members)
    (counts : u.origins = (n.setCounts x.origin
      { n.counts x.origin with started := (n.counts x.origin).started + 1 }).origins)
    (objs : u.objects = n.objects) : Result J V m (u.setStrand t) x := by
  have before : Growth J V m n x.origin := .sameLists q.origins q.members
  have add : Growth J V n u x.origin ∧ Issued u child.id := by
    rw [cid]
    exact issue (before.issued a.route.issued) counts (fun _ _ h _ => .inl (members ▸ h))
  have g := before.trans add.1
  have life : Life m u := by
    intro i
    have e : u.obj? i = n.obj? i := by simp only [Machine.obj?, objs]
    rw [e]; exact q.life _
  refine a.install g life (hs.trans (by rw [q.strands]))
    ⟨same, within, g.frames fs, by rw [empty]; intro _ h; contradiction, fun _ => empty⟩ ?_
  intro _ b hb
  obtain rfl := List.mem_singleton.mp hb
  have after : Growth J V m (u.setStrand t) x.origin := g.trans (.sameLists rfl rfl)
  refine ⟨add.2, ?_, fun _ => .inl ⟨cw, ?_⟩, ?_, fun _ => cp⟩
  · intro f hf
    rw [cf _ hf]
    exact ⟨add.2, ⟨[], List.append_nil _⟩, fun _ _ p => p⟩
  · intro y ty pre
    rw [cid] at pre ⊢
    rcases snoc pre with inside | eq
    · exact absurd inside (noWait _ (after.old (a.route.issued.pre inside) ty))
    · exact eq
  · rw [cp]; intro _ h; contradiction

private theorem Turn.launch (a : Turn J V m x) (q : Quiet m n) {ids : List StrandId}
    (batch : Batch J V n u x.origin x.reach ids)
    (same : t.id = x.id) (within : t.within = x.within)
    (fs : Frames m x.id t.frames) (empty : t.pending = [])
    (active : t.completed = false) (holds : t.reach.holding = x.reach.holding)
    (joined : ∀ i ∈ ids, t.mode.joins i = true) : Result J V m (u.setStrand t) x := by
  have before : Growth J V m n x.origin := .sameLists q.origins q.members
  have g := before.trans batch.growth
  obtain ⟨added, hs, good⟩ := batch.strands
  have life : Life m u := by
    intro i
    have e : u.obj? i = n.obj? i := by simp only [Machine.obj?, batch.objects]
    rw [e]; exact q.life _
  refine a.install g life (hs.trans (by rw [q.strands]))
    ⟨same, within, g.frames fs, by rw [empty]; intro _ h; contradiction, fun _ => empty⟩ ?_
  intro self b hb
  obtain ⟨mem, ⟨i, eq⟩, ib, frames, inherited, pending⟩ := good b hb
  refine ⟨ib, ?_, fun _ => .inr ⟨t, self, active, empty, joined _ mem,
    inherited.trans holds.symm, ?_, ?_⟩, ?_, fun _ => pending⟩
  · intro f hf
    rw [frames _ hf]
    exact ⟨ib, ⟨[], List.append_nil _⟩, fun _ _ p => p⟩
  · rw [same, eq, List.length_append]
    have := a.route.above.length_le
    simp only [List.length_cons, List.length_nil]
    omega
  · intro y ty pre ne
    rw [eq] at pre ne
    rw [same]
    have sub := (snoc pre).resolve_right ne
    have after : Growth J V m (u.setStrand t) x.origin := g.trans (.sameLists rfl rfl)
    exact (after.route a.route).below y ty sub
  · rw [pending]; intro _ h; contradiction

private theorem Turn.ordered (a : Turn J V m x) (q : Quiet m n)
    (g : Growth J V n u x.origin) (hs : u.strands = n.strands) (ho : u.objects = n.objects)
    {fs rest : List (Frame P)}
    (order : ∀ f ∈ fs, Issued u f.origin ∧ (∃ i, f.origin = x.origin ++ [i]) ∧ ¬ Taken u f.origin)
    (caller : Frames m x.id rest)
    (same : t.id = x.id) (within : t.within = x.within)
    (stack : t.frames = fs ++ rest) (empty : t.pending = []) : Result J V m (u.setStrand t) x := by
  have before : Growth J V m n x.origin := .sameLists q.origins q.members
  have grow := before.trans g
  have life : Life m u := by
    intro i
    have e : u.obj? i = n.obj? i := by simp only [Machine.obj?, ho]
    rw [e]; exact q.life _
  refine a.install (added := []) grow life (by simp [hs, q.strands])
    ⟨same, within, ?_, by rw [empty]; intro _ h; contradiction, fun _ => empty⟩ (by simp)
  rw [stack]
  intro f hf
  rcases List.mem_append.mp hf with mem | mem
  · obtain ⟨issued, ⟨i, e⟩, untaken⟩ := order f mem
    refine ⟨issued, a.route.above.trans ⟨[i], e.symm⟩, ?_⟩
    intro y ty pre
    rw [e] at pre
    apply (grow.route a.route).below y ty
    exact (snoc pre).resolve_right fun eq => untaken ((eq.trans e.symm) ▸ ty)
  · exact grow.frames caller _ mem

end

/-! ## Preservation across a successful row -/

section
variable {P Q : Type} {J : Judges Q} {V : Views Q} {m n u : Machine P}
  {x : Strand P} {env : Env} {f : Frame P} {fs : List (Frame P)} {eff : List Effect}

private def tick (x : Strand P) := { x with steps := x.steps + 1 }

private theorem Turn.unchanged (a : Turn J V m x) (q : Quiet m n) : Result J V m n x := by
  have g : Growth J V m n x.origin := .sameLists q.origins q.members
  have eq : ∀ i, n.strand? i = m.strand? i := by intro i; simp only [Machine.strand?, q.strands]
  refine finish a.valid a.here a.active a.ready g (fun i _ _ h => (eq i).trans h) q.life ?_
  intro b hb
  rw [eq] at hb
  by_cases e : b.id = x.id
  · rw [e, a.here] at hb
    cases hb
    exact .inr (.inl ⟨rfl, rfl, g.frames a.loc.frames, q.life.queue a.loc.queue, a.loc.done⟩)
  · exact .inl ⟨hb, e⟩

private theorem site (a : Turn J V m x) (q : Quiet m n) (empty : x.pending = [])
    (stack : x.frames = f :: fs) {xs : List (P × List (String × Held))} {cs : List Cell}
    {pt : P} {accs : List Access} {es : List Effect}
    (allowed : env.overlap f.origin (m.counts f.origin).sites = true →
      ∀ i, i < xs.length → ((V f.origin (m.counts f.origin).sites).member i).mayWait = false)
    (h : applyControl env n (tick x) f fs (.overlap xs cs pt) accs es = .next u eff) :
    Result J V m u x := by
  have eo : f.origin = x.origin := by simp [Strand.origin, stack]
  let c := n.counts x.origin
  let base := n.setCounts x.origin { c with sites := c.sites + 1 }
  have g : Growth J V n base x.origin := count_growth (c := { c with sites := c.sites + 1 })
    rfl (Nat.le_refl _) rfl
  have pre : Growth J V m base x.origin :=
    (Growth.sameLists q.origins q.members).trans g
  have issued := pre.issued a.route.issued
  simp only [applyControl, eo] at h
  rw [eo, ← q.counts] at allowed
  by_cases take : env.overlap x.origin c.sites = true
  · obtain ⟨v, ids, e⟩ : ∃ v ids,
        startMembers base x.id x.origin c.sites cs x.reach 0 xs = (v, ids) :=
      ⟨_, _, rfl⟩
    have batch : Batch J V base v x.origin x.reach ids :=
      start_batch issued (by simpa using allowed take) e
    have full : Batch J V n v x.origin x.reach ids :=
      ⟨g.trans batch.growth, batch.objects, batch.strands⟩
    change (if env.overlap x.origin c.sites then
      let p := startMembers base x.id x.origin c.sites cs x.reach 0 xs
      StrandStep.next (p.1.setStrand { tick x with mode := .joining p.2 cs pt }) es
      else _) = _ at h
    rw [ite_eq_left take, e] at h
    cases h
    refine a.launch q full rfl rfl a.loc.frames empty a.active rfl ?_
    intro i hi
    simpa [Mode.joins] using hi
  · obtain ⟨v, frames, e⟩ : ∃ v frames, inOrderMembers base x.origin c.sites 0 xs = (v, frames) :=
      ⟨_, _, rfl⟩
    have seen : ∀ y, Taken base y → Issued base y := by
      intro y ty
      have old : Taken m y := by
        obtain ⟨k, mem, tk⟩ := ty
        exact ⟨k, q.members ▸ (show (y,k) ∈ n.members from mem), tk⟩
      exact pre.issued (a.seen y old)
    obtain ⟨grow, hs, ho, order⟩ := order_batch (J := J) (V := V) issued seen e
    let events := (frames.zip xs).flatMap fun (b, (_, args)) => bindEvents b.act args
    have qe := quiet_emit v x.id events
    have finish : Growth J V n (v.emit x.id events) x.origin :=
      (g.trans grow).trans (.sameLists qe.origins qe.members)
    have objects : (v.emit x.id events).objects = n.objects := by
      unfold Machine.emit; split <;> exact ho
    have caller : Frames m x.id ({ f with point := pt, origin := x.origin } :: fs) := by
      have all := a.loc.frames
      rw [stack] at all
      intro b hb
      rcases List.mem_cons.mp hb with rfl | mem
      · exact a.route
      · exact all b (List.mem_cons_of_mem _ mem)
    rw [ite_eq_right take] at h
    change (let p := inOrderMembers base x.origin c.sites 0 xs
            StrandStep.next ((p.1.emit x.id ((p.2.zip xs).flatMap fun (b, (_, args)) =>
              bindEvents b.act args)).setStrand
                { tick x with frames := p.2 ++ { f with point := pt, origin := x.origin } :: fs }) es) = _ at h
    rw [e] at h
    cases h
    refine a.ordered q finish (qe.strands.trans hs) objects (fs := frames) ?_ caller rfl rfl rfl empty
    intro b hb
    obtain ⟨ib, eq, no⟩ := order b hb
    have eh : Growth J V v (v.emit x.id events) x.origin := .sameLists qe.origins qe.members
    exact ⟨eh.issued ib, eq, fun taken => no (eh.old ib taken)⟩

private theorem spawn (a : Turn J V m x) (q : Quiet m n) (empty : x.pending = [])
    (stack : x.frames = f :: fs) {args : List (String × Held)} {dest : Option Place}
    {entry pt : P} {accs : List Access} {es : List Effect}
    (noWait : ∀ y, Taken m y → ¬ y <+: f.origin)
    (h : applyControl env n (tick x) f fs (.start entry args dest pt) accs es = .next u eff) :
    Result J V m u x := by
  have eo : f.origin = x.origin := by simp [Strand.origin, stack]
  rw [eo] at noWait
  let c := n.counts x.origin
  let child := x.origin ++ [c.started]
  let act : ActId := (child, 0)
  let b : Strand P :=
    { id := child, frames := [{ point := entry, act, origin := child }], resultTo := dest }
  let v := ({ n with store := bindArgs n.store act args, strands := n.strands ++ [b] } :
    Machine P).setCounts x.origin { c with started := c.started + 1 }
  let es' := EvKind.start child :: bindEvents act args
  have qe := quiet_emit v x.id es'
  simp only [applyControl, eo] at h
  cases h
  refine a.context (u := v.emit x.id es') q noWait b rfl (by simp [b]) rfl rfl rfl rfl ?_
    empty qe.strands qe.members qe.origins ?_
  · have all := a.loc.frames
    rw [stack] at all
    intro g hg
    rcases List.mem_cons.mp hg with rfl | mem
    · exact a.route
    · exact all g (List.mem_cons_of_mem _ mem)
  · unfold Machine.emit; split <;> rfl


private theorem row_control (a : Turn J V m x) (q : Quiet m n) (empty : x.pending = [])
    (stack : x.frames = f :: fs) {ctl : Control P} {accs : List Access} {es : List Effect}
    (noWait : ctl.waits = true → ∀ y, Taken m y → ¬ y <+: f.origin)
    (allowed : ∀ xs cs pt, ctl = .overlap xs cs pt →
      env.overlap f.origin (m.counts f.origin).sites = true →
      ∀ i, i < xs.length → ((V f.origin (m.counts f.origin).sites).member i).mayWait = false)
    (h : applyControl env n (tick x) f fs ctl accs es = .next u eff) : Result J V m u x := by
  have eo : f.origin = x.origin := by simp [Strand.origin, stack]
  have all := a.loc.frames
  rw [stack] at all
  have tail : Frames m x.id fs := fun g hg => all g (List.mem_cons_of_mem _ hg)
  have here : ∀ b : Frame P, b.origin = f.origin → Frames m x.id (b :: fs) := by
    intro b eq g hg
    rcases List.mem_cons.mp hg with rfl | mem
    · rw [eq]; exact all _ List.mem_cons_self
    · exact tail _ mem
  have bound : (m.counts x.origin).started ≤ (n.counts x.origin).started := by
    rw [q.counts]; exact Nat.le_refl _
  cases ctl with
  | start => exact spawn a q empty stack (noWait rfl) h
  | overlap => exact site a q empty stack (allowed _ _ _ rfl) h
  | goto => cases h; exact a.quiet q rfl rfl (here _ rfl) empty
  | join => cases h; exact a.quiet q rfl rfl (here _ rfl) empty
  | joinOne =>
    simp only [applyControl] at h
    split at h <;> try contradiction
    cases h
    exact a.quiet q rfl rfl (here _ rfl) empty
  | call =>
    simp only [applyControl, eo] at h
    cases h
    refine a.count ?_ ?_ rfl rfl ?_ empty
    · apply Quiet.trans _ (quiet_emit _ _ _)
      exact q.trans (.same rfl rfl rfl rfl)
    · exact bound
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | mem
      · exact a.route
      · rcases List.mem_cons.mp mem with rfl | rest
        · exact a.route
        · exact tail _ rest
  | ret =>
    simp only [applyControl] at h
    split at h <;> try contradiction
    split at h
    · cases h
      apply a.unchanged
      apply Quiet.trans _ (quiet_emit _ _ _)
      exact q.trans (.same rfl rfl rfl rfl)
    · split at h <;> try contradiction
      split at h <;> try contradiction
      cases fs with
      | nil =>
        simp only at h
        cases h
        exact a.quiet q rfl rfl (by intro _ mem; contradiction) empty
      | cons g gs =>
        simp only at h
        have qe := q.trans (quiet_emit n x.id (activationEnd n.store f.act))
        split at h
        · split at h <;> try contradiction
          rename_i v hv
          cases h
          refine a.quiet (Quiet.trans ?_ (quiet_write hv)) rfl rfl tail empty
          exact qe.trans (.same rfl rfl rfl rfl)
        · cases h
          exact a.quiet (qe.trans (.same rfl rfl rfl rfl)) rfl rfl tail empty
  | create =>
    simp only [applyControl, eo] at h
    split at h <;> try contradiction
    rename_i v hv
    cases h
    exact a.count (q.trans (quiet_create hv)) bound rfl rfl (here _ eo.symm) empty
  | share =>
    simp only [applyControl] at h
    split at h <;> try contradiction
    rename_i v hv
    cases h
    exact a.quiet (q.trans (quiet_share hv)) rfl rfl (here _ rfl) empty
  | close =>
    unfold applyControl at h
    simp only at h
    split at h <;> try contradiction
    rename_i v ps hv
    cases h
    obtain ⟨g, ends⟩ := quiet_close hv
    have l := q.trans g
    refine a.put (.sameLists l.origins l.members) l.life l.strands rfl rfl (here _ rfl) ?_ ?_
    · simp only [tick, empty, List.append_nil]; exact ends _
    · exact fun e => absurd e (by change x.completed ≠ true; simp [a.active])
  | scopeExit ends rel pt =>
    simp only [applyControl] at h
    split at h <;> try contradiction
    rename_i adm
    cases h
    have g : Quiet m (if ends.isEmpty then n else n.emit x.id [.scopeEnd ends]) := by
      split
      · exact q
      · exact q.trans (quiet_emit _ _ _)
    refine a.put (.sameLists g.origins g.members) g.life g.strands rfl rfl (here _ rfl) ?_ ?_
    · intro p hp
      simp only [tick, empty, List.nil_append] at hp
      obtain ⟨⟨place, walk⟩, mem, rfl⟩ := List.mem_map.mp hp
      exact Or.inl (List.all_eq_true.mp adm _ mem)
    · exact fun e => absurd e (by change x.completed ≠ true; simp [a.active])
  | atomicBegin =>
    simp only [applyControl] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i v hv
    cases h
    exact a.quiet (q.trans (quiet_begin hv)) rfl rfl a.loc.frames empty
  | atomicEnd =>
    simp only [applyControl] at h
    split at h <;> try contradiction
    rename_i v ps hv
    cases h
    obtain ⟨g, ends⟩ := quiet_complete hv
    have l := q.trans g
    refine a.put (.sameLists l.origins l.members) l.life l.strands rfl rfl (here _ rfl) ?_ ?_
    · simp only [tick, empty, List.append_nil]; exact ends _
    · exact fun e => absurd e (by change x.completed ≠ true; simp [a.active])
  | host =>
    simp only [applyControl, eo] at h
    split at h <;> try contradiction
    cases h
    exact a.count (q.trans (quiet_emit _ _ _)) bound rfl rfl a.loc.frames empty
  | hostNow =>
    simp only [applyControl, eo] at h
    split at h <;> try contradiction
    rename_i v hv
    cases h
    exact a.count ((q.trans (quiet_emit _ _ _)).trans (quiet_write hv)) bound rfl rfl
      (here _ eo.symm) empty
  | input =>
    simp only [applyControl, eo] at h
    split at h <;> try contradiction
    rename_i v hv
    cases h
    exact a.count (q.trans (quiet_write hv)) bound rfl rfl (here _ eo.symm) empty
  | endExecution =>
    cases h
    apply a.unchanged
    apply Quiet.trans _ (quiet_emit _ _ _)
    exact q.trans (.same rfl rfl rfl rfl)

end

/-! ## The invariant along the actual execution

For a step of a prefix use the site's facts at that prefix. Only the
committed step extends the path. No definedness premise is needed.
-/

section
variable {C P Q : Type} [Code C P] {J : Judges Q} {V : Views Q} {den : Denotes Q}
  {c : C} {env : Env} {m n last : Machine P} {s : StrandId} {x : Strand P}
  {eff : List Effect} {r : StrandReach} {acts : List ActId}

private theorem reduction {i : Nat} {cl : Cell}
    (h : reduceCell m s r acts i cl = .ok n) : Quiet m n := by
  simp only [reduceCell] at h
  split at h
  · split at h <;> try contradiction
    split at h <;> try contradiction
    exact (quiet_emit _ _ _).trans (quiet_write h)
  · split at h
    · exact (quiet_emit _ _ _).trans (quiet_write h)
    · cases h; exact quiet_emit _ _ _

private theorem reductions {i : Nat} {cs : List Cell}
    (h : reduceCells m s r acts i cs = .ok n) : Quiet m n := by
  induction cs generalizing m i with
  | nil => simp [reduceCells] at h; subst n; exact .refl _
  | cons cl cs ih =>
    rw [reduceCells] at h
    split at h <;> try contradiction
    rename_i u hu
    exact (reduction hu).trans (ih h)

private theorem join_results {ids : List StrandId}
    (h : joinResults m s r ids = .ok n) : Quiet m n := by
  induction ids generalizing m with
  | nil => simp [joinResults] at h; subst n; exact .refl _
  | cons i ids ih =>
    rw [joinResults] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    · split at h <;> try contradiction
      rename_i u hu
      exact (quiet_write hu).trans (ih h)
    · exact ih h
    · exact ih h

private theorem atomic_step (a : Turn J V m x) (empty : x.pending = []) {o : ObjId}
    {hd : Atomic} {seen : List (Held × Nat)} {pt : P}
    (h : atomicStep m (tick x) o hd seen pt = .next n eff) : Result J V m n x := by
  simp only [atomicStep] at h
  split at h
  · split at h <;> try contradiction
    cases h
    exact a.quiet (quiet_emit _ _ _) rfl rfl a.loc.frames empty
  · split at h <;> try contradiction
    split at h <;> try contradiction
    · cases h
      exact a.go (quiet_emit _ _ _) rfl rfl rfl empty
    · split at h <;> try contradiction
      cases h
      exact a.quiet (.refl _) rfl rfl a.loc.frames empty

private theorem pending_step (a : Turn J V m x) {p : Pending} {rest : List Pending}
    (queue : x.pending = p :: rest)
    (h : pendingStep m { tick x with pending := rest } p = .next n eff) : Result J V m n x := by
  have before := a.loc.queue
  rw [queue] at before
  have tail : Queue m x.writes rest := fun _ mem => before _ (List.mem_cons_of_mem _ mem)
  have finishPending : ∀ u : Machine P, ∀ ps, u.strands = m.strands → u.origins = m.origins →
      u.members = m.members → Life m u → Ends u ps →
      Result J V m (u.setStrand { tick x with pending := ps ++ rest }) x := by
    intro u ps hs ho hm l ends
    refine a.put (.sameLists ho hm) l hs rfl rfl a.loc.frames ?_ ?_
    · intro entry mem
      exact (List.mem_append.mp mem).elim (ends _ entry) (l.queue tail entry)
    · intro e
      exact absurd e (by change x.completed ≠ true; simp [a.active])
  cases p with
  | release place walk =>
    simp only [pendingStep] at h
    split at h <;> try contradiction
    rename_i u ps hu
    cases h
    obtain ⟨q, e⟩ := quiet_release hu
    exact finishPending u ps q.strands q.origins q.members q.life e
  | endOfLife i dest =>
    simp only [pendingStep] at h
    split at h <;> try contradiction
    rename_i u ps hu
    cases h
    obtain ⟨hs, ho, hm, l, e⟩ := end_life (before _ List.mem_cons_self) hu
    exact finishPending u ps hs ho hm l e

private theorem row_step (a : Turn J V m x)
    (sites : SitesFaithfulIn c J V den env last) (permitted : PermittedChoice J V env)
    (past : PassesThrough c env last m) (run : x.mode = .run) (empty : x.pending = [])
    (h : rowStep c env m (tick x) = .next n eff) : Result J V m n x := by
  unfold rowStep at h
  cases stack : x.frames with
  | nil => simp [tick, stack] at h
  | cons f fs =>
    simp only [show (tick x).frames = f :: fs from stack] at h
    split at h <;> try contradiction
    rename_i store evs ctl row
    have row' : execRow x.reach (Code.rowAt c f.point f.act) m.store [] = .ok store evs ctl := row
    have mem := lookup_mem a.here
    refine row_control a ?_ empty stack ?_ ?_ h
    · refine Quiet.trans ?_ (quiet_claims _ _)
      apply Quiet.trans _ (quiet_emit _ _ _)
      exact .same rfl rfl rfl rfl
    · rintro wait y ⟨k, hk, tk⟩ pre
      have forbidden := sites.2.1 m x f fs store evs ctl y k past mem run empty stack row' wait hk pre
      exact Bool.noConfusion (((a.valid.views y k hk tk).2).symm.trans forbidden)
    · intro xs cs pt eq take i hi
      subst ctl
      have fits := (sites.1 m x f fs store evs xs cs pt past mem run empty stack row').1
      rw [take] at fits
      have good := SiteView.unbarred _ J fits (permitted _ _ take) hi
      simp [Member.barred] at good
      exact good.1.1.1

private theorem raw (v : Valid J V m) (sites : SitesFaithfulIn c J V den env last)
    (permitted : PermittedChoice J V env) (past : PassesThrough c env last m)
    (hx : m.strand? x.id = some x) (inc : x.completed = false)
    (h : stepStrand c env m x.id = .next n eff) : Result J V m n x := by
  obtain ⟨alive, _, active⟩ := stepStrand_next_shape h
  simp only [stepStrand, alive, hx, ite_eq_right (show ¬x.completed = true by simp [inc]),
    active, Bool.false_eq_true, ite_false] at h
  split at h
  · rename_i p rest queue
    have a : Turn J V m x := ⟨v, hx, inc, by simp [Ready, queue]⟩
    exact pending_step a queue h
  · rename_i queue
    split at h
    · rename_i mode
      have a : Turn J V m x := ⟨v, hx, inc, by simp [Ready, mode, Mode.joins]⟩
      exact row_step a sites permitted past mode queue h
    · rename_i ids cells pt mode
      split at h <;> try contradiction
      rename_i can
      have a : Turn J V m x := by
        refine ⟨v, hx, inc, ?_⟩
        intro _ i j b hb live
        have mem : i ∈ ids := by simpa [mode, Mode.joins] using j
        unfold waitingAtJoin at can
        have e := List.find?_eq_none.mp can i mem
        simp [hb, live] at e
      split at h <;> try contradiction
      rename_i u hu
      split at h <;> try contradiction
      rename_i z hz
      cases h
      have q := ((quiet_emit _ _ _).trans (reductions hu)).trans (join_results hz)
      refine a.go ?_ rfl rfl rfl queue
      have qe := q.trans (quiet_emit z x.id ((ids.map fun i => (i, 0)).flatMap (activationEnd z.store)))
      exact qe.trans (.same rfl rfl rfl rfl)
    · rename_i mode
      have a : Turn J V m x := ⟨v, hx, inc, by simp [Ready, mode, Mode.joins]⟩
      split at h <;> try contradiction
      rename_i u hu
      cases h
      exact a.go ((quiet_emit _ _ _).trans (quiet_write hu)) rfl rfl rfl queue
    · rename_i mode
      have a : Turn J V m x := ⟨v, hx, inc, by simp [Ready, mode, Mode.joins]⟩
      exact atomic_step a queue h

private theorem step (v : Valid J V m) (sites : SitesFaithfulIn c J V den env last)
    (permitted : PermittedChoice J V env) (past : PassesThrough c env last m)
    (h : stepBy c env m s = some n) :
    ∃ x, m.strand? s = some x ∧ x.completed = false ∧ Result J V m n x := by
  obtain ⟨u, e, hu⟩ := stepBy_next h
  obtain ⟨_, ⟨x, hx, inc⟩, _⟩ := stepStrand_next_shape hu
  obtain rfl := lookup_id hx
  unfold stepBy at h
  rw [hu] at h
  simp only at h
  split at h <;> try contradiction
  cases h
  exact ⟨x, hx, inc, (raw v sites permitted past hx inc hu).commit _⟩

private theorem chain (left : Reaches c env m n) (right : Reaches c env n last) :
    Reaches c env m last := by
  induction left with
  | refl => exact right
  | step _ _ _ i h _ ih => exact .step _ _ _ i h (ih right)

private theorem along (sites : SitesFaithfulIn c J V den env last)
    (permitted : PermittedChoice J V env) (path : Reaches c env m n)
    (before : Reaches c env (Machine.start c) m) (after : Reaches c env n last)
    (v : Valid J V m) : Valid J V n := by
  induction path with
  | refl => exact v
  | step u t w i h rest ih =>
    have reach : Reaches c env u last := .step _ _ _ i h (chain rest after)
    obtain ⟨_, _, _, g⟩ := step v sites permitted ⟨before, reach⟩ h
    exact ih (before.tail h) after g.valid

private theorem valid {T : Place → Owned → Prop} (facts : MemberFacts c env J V den T m) :
    Valid J V m :=
  along facts.faithful.sites facts.permitted facts.reached (.refl _) (.refl _) (.initial _)

end

end OtherStep

open OtherStep

theorem memberOtherSteps : MemberOtherSteps := by
  intro C P Q code c env J V den T m next s before after _ _ h y k st mem taken ne current
  have inv := OtherStep.valid before
  obtain ⟨x, hx, active, change⟩ := OtherStep.step inv after.faithful.sites after.permitted
    ⟨before.reached, .step _ _ _ s h (.refl _)⟩ h
  have id := lookup_id hx
  have diff : y ≠ x.id := by rw [id]; exact ne
  have kept := change.kept y diff st current
  refine ⟨kept, ?_⟩
  intro start n pos
  obtain ⟨b, a, past, launch, path, fresh, member, chosen⟩ := pos.birth
  obtain ⟨t, solo, ctrl, agree⟩ := pos.control
  obtain ⟨frames, done, reach, pending, head, run, rest⟩ := ctrl
  have outside := inv.outside ⟨k, mem, taken⟩ current run
    (show m.strand? x.id = some x by rw [id]; exact hx) active diff
  have origin : ¬ y <+: m.originOf s := by simpa [Machine.originOf, hx] using outside
  refine ⟨⟨b, a, past, launch, path.tail h, fresh, member, chosen⟩, pos.alone, kept, pos.id,
    ?_, t, solo, ⟨frames, done, reach, ?_, head, run, rest⟩, ?_⟩
  · intro o pre
    exact (change.same o (fun e => outside (e ▸ pre))).trans (pos.counts o pre)
  · have counted := before.faithful.counted m ⟨before.reached, .refl _⟩
    exact (inv.filter (x := st) (by rw [pos.id]; exact current) counted change.life).trans pending
  · intro p store stable
    have last := stable m next s path h (.refl _) origin
    have old := agree p store (fun u v i first step suffix =>
      stable u v i first step (suffix.tail h))
    exact ⟨last.1.symm.trans old.1, fun q cover =>
      (last.2 q cover).symm.trans (old.2 q cover)⟩

end Kernel
