import Whitefoot.ConcurrencyLemmas

/-! # Object lifetime while a member has pending work

A release of a program place is admitted when queued. A release queued
at the end of life already has a dead, zero-handle object. Only the
former could change classification, and only at an end of life.
-/

namespace Kernel.OtherStep

variable {P : Type} {m n u : Machine P} {o : ObjId} {b : Obj} {s : StrandId}

/-- The parts of an object record needed at a pending step. -/
def Progress : Option Obj → Option Obj → Prop
  | none, none => True
  | none, some y => y.live = true
  | some _, none => False
  | some x, some y =>
    y.kind = x.kind ∧ (x.handles = 0 → y.handles = 0) ∧
    (x.live = false → y.live = false) ∧
    (y.live = false → x.live = false ∨ x.handles = 0)

theorem Progress.refl (x : Option Obj) : Progress x x := by
  cases x <;> simp [Progress]
  exact Or.inl

def NoEnd (x y : Option Obj) : Prop :=
  ∀ b, y = some b → b.live = false → ∃ a, x = some a ∧ a.live = false

theorem Progress.trans {x y z : Option Obj} (h : Progress x y) (g : Progress y z)
    (live : NoEnd y z) :
    Progress x z := by
  cases x <;> cases y <;> cases z <;> simp [Progress, NoEnd] at * <;> try contradiction
  · exact live
  · simp_all
  · obtain ⟨hk, hz, hd, he⟩ := h
    obtain ⟨gk, gz, gd, _⟩ := g
    exact ⟨gk.trans hk, gz ∘ hz, gd ∘ hd, he ∘ live⟩


def Life (m n : Machine P) : Prop := ∀ o, Progress (m.obj? o) (n.obj? o)

def DeadZero (m : Machine P) : Prop :=
  ∀ o b, m.obj? o = some b → b.live = false → b.handles = 0

def Zero (m : Machine P) (o : ObjId) : Prop :=
  ∃ b, m.obj? o = some b ∧ b.handles = 0

def Clean (m : Machine P) (p : Place) : Prop :=
  ∃ o b, m.obj? o = some b ∧ b.live = false ∧ b.handles = 0 ∧ p = ⟨b.kind.root o, []⟩

def Owed (m : Machine P) (w : List ObjId) : Pending → Prop
  | .release p _ => ({ kind := .consume, place := p } : Access).admitted w = true ∨ Clean m p
  | .endOfLife i _ => Zero m i

def Queue (m : Machine P) (w : List ObjId) (ps : List Pending) : Prop :=
  ∀ p ∈ ps, Owed m w p

theorem Life.refl (m : Machine P) : Life m m := fun _ => .refl _

theorem Life.zero (h : Life m n) (z : Zero m o) : Zero n o := by
  obtain ⟨a, ha, za⟩ := z
  have g := h o
  rw [ha] at g
  cases hb : n.obj? o with
  | none => rw [hb] at g; contradiction
  | some b => rw [hb] at g; exact ⟨b, hb, g.2.1 za⟩

theorem Life.dead (h : Life m n) (d : DeadZero m) (ho : n.obj? o = some b) (hb : b.live = false) :
    b.handles = 0 ∧ ∃ a, m.obj? o = some a ∧ a.handles = 0 ∧ b.kind = a.kind := by
  have g := h o
  rw [ho] at g
  cases ha : m.obj? o with
  | none => simp [ha, Progress, hb] at g
  | some a =>
    rw [ha] at g
    have z := (g.2.2.2 hb).elim (d o a ha) id
    exact ⟨g.2.1 z, a, rfl, z, g.1⟩

theorem Life.clean (h : Life m n) {p : Place} (hp : Clean m p) : Clean n p := by
  obtain ⟨i, a, ha, da, za, rfl⟩ := hp
  have g := h i
  rw [ha] at g
  cases hb : n.obj? i with
  | none => rw [hb] at g; contradiction
  | some b =>
    rw [hb] at g
    exact ⟨i, b, hb, g.2.2.1 da, g.2.1 za, by rw [g.1]⟩

theorem Life.queue (h : Life m n) {w : List ObjId} {ps : List Pending}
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
theorem Life.filter (h : Life m n) (d : DeadZero m) {w : List ObjId}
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
structure Quiet (m n : Machine P) : Prop where
  strands : n.strands = m.strands
  origins : n.origins = m.origins
  members : n.members = m.members
  life : Life m n
  live : ∀ i, NoEnd (m.obj? i) (n.obj? i)

theorem Quiet.same (hs : n.strands = m.strands) (ho : n.origins = m.origins)
    (hm : n.members = m.members) (hb : n.objects = m.objects) : Quiet m n := by
  have e : ∀ i, n.obj? i = m.obj? i := by intro i; simp only [Machine.obj?, hb]
  exact ⟨hs, ho, hm, fun i => by rw [e]; exact .refl _,
    fun i b h d => ⟨b, (e i).symm.trans h, d⟩⟩

theorem Quiet.refl (m : Machine P) : Quiet m m := .same rfl rfl rfl rfl

theorem Quiet.trans (f : Quiet m n) (g : Quiet n u) : Quiet m u := by
  refine ⟨g.strands.trans f.strands, g.origins.trans f.origins, g.members.trans f.members,
    fun i => (f.life i).trans (g.life i) (g.live i), ?_⟩
  intro i b h d
  obtain ⟨a, ha, da⟩ := g.live i b h d
  exact f.live i a ha da

theorem quiet_emit (m : Machine P) (s : StrandId) (ks : List EvKind) :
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

theorem quiet_claims (m : Machine P) (xs : List Access) : Quiet m (m.noteClaims xs) := by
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

theorem quiet_write {w : List ObjId} {p : Place} {v : Held}
    (h : lifecycleWrite m s w p v = .ok n) : Quiet m n := by
  simp only [lifecycleWrite] at h
  split at h <;> try contradiction
  cases h
  apply Quiet.trans _ (quiet_emit _ _ _)
  exact .same rfl rfl rfl rfl

theorem quiet_create {w : List ObjId} {p : Place} {v : Owned} {k : ObjKind}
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

theorem quiet_share {w : List ObjId} {p : Place}
    (h : share m s w o p = .ok n) : Quiet m n := by
  unfold share at h
  split at h <;> try contradiction
  rename_i b hb
  split at h <;> try contradiction
  rename_i nz
  exact (quiet_set hb { b with handles := b.handles + 1 } rfl (by simp_all) rfl).trans
    ((quiet_emit _ _ _).trans (quiet_write h))

theorem quiet_begin (h : beginStatement m s o = .ok n) : Quiet m n := by
  unfold beginStatement at h
  split at h <;> try contradiction
  rename_i b hb
  split at h <;> try contradiction
  cases h
  exact (quiet_set hb { b with handles := b.handles + 1 } rfl (by simp_all) rfl).trans (quiet_emit _ _ _)


variable {ps : List Pending} {w : List ObjId} {r : Option Place}

def Ends (m : Machine P) (ps : List Pending) : Prop :=
  ∀ w, Queue m w ps

theorem Ends.nil (m : Machine P) : Ends m [] := by intro _ _ h; contradiction

theorem Ends.append {qs : List Pending} (old : Ends m ps) (h : Quiet m n)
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

theorem quiet_complete {os : List ObjId}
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

theorem quiet_close {p d : Place} (h : close m s w p d = .ok (n, ps)) :
    Quiet m n ∧ Ends n ps := by
  simp only [close] at h
  split at h <;> try contradiction
  obtain ⟨q, e⟩ := handle_end h
  refine ⟨Quiet.trans ?_ ((quiet_emit _ _ _).trans q), e⟩
  exact .same rfl rfl rfl rfl

theorem quiet_release {walk : Owned → List ObjId} {p : Place}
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

theorem end_life (z : Zero m o) (h : endOfLife m s o r = .ok (n, ps)) :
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

end Kernel.OtherStep
