module

public import Whitefoot.ConcurrencyProof.MemberLineage
public import Whitefoot.ConcurrencyProof.FrameStep
public import Whitefoot.ConcurrencyProof.OwnStep

/-! # Steps other than a taken member's own keep its comparison

A step of another strand, a host production or the host's termination
keeps the member record or retires a completed private member (`frameRecords`). A taken member never
waits at a host call (`Lineage.Sound.host`), so no production concerns it,
and the termination ends the execution. For a running or completed position
the step must also be outside the member's subtree: an unfinished strand
below a taken member reaches it only through waiting starters
(`Lineage.State.climb`), and the member runs. Apply the successor's
protection to that step and restrict it to the old prefix. The isolated run
stays at the same position.

The member's owed releases are compared after leading object cleanup, which
reads the object records. Each release a strand owes is of the root an end
of life left, or one its own writes admit while it runs. Such a root can
become cleanup only at an end of life of an object with no handle, while an
atomic holder up the member's starters still counts one.
-/

@[expose] public section


namespace Kernel
namespace OtherStep

/-! ## Object lifetime -/

section
variable {P : Type} {a m n u : Machine P} {o : ObjId} {b : Obj} {s : StrandId}

/-- The parts of an object record a step keeps. -/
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

/-- No object's life ends. -/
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

/-- Every object record progresses from `m` to `n`. -/
def Life (m n : Machine P) : Prop := ∀ o, Progress (m.obj? o) (n.obj? o)

/-- A dead object has no handle. -/
def DeadZero (m : Machine P) : Prop :=
  ∀ o b, m.obj? o = some b → b.live = false → b.handles = 0

/-- Object `o` exists and has no handle. -/
def Zero (m : Machine P) (o : ObjId) : Prop :=
  ∃ b, m.obj? o = some b ∧ b.handles = 0

/-- Place `p` is the root of a dead object with no handle. -/
def Clean (m : Machine P) (p : Place) : Prop :=
  ∃ o b, m.obj? o = some b ∧ b.live = false ∧ b.handles = 0 ∧ p = ⟨b.kind.root o, []⟩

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

/-- An object whose life has not ended keeps it. -/
theorem Life.alive (h : Life m n) (later : (n.obj? o).all Obj.live = true) :
    (m.obj? o).all Obj.live = true := by
  have g := h o
  cases hm : m.obj? o with
  | none => rfl
  | some x =>
    rw [hm] at g
    cases hn : n.obj? o with
    | none => rw [hn] at g; contradiction
    | some y =>
      rw [hn] at g later
      cases hx : x.live with
      | true => simp [hx]
      | false => simp [g.2.2.1 hx] at later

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

/-! ## What a strand owes -/

/-- What strand `t` owes keeps at `m`: a release is of the root an end of
life left, or one the strand's own writes admit while it runs; an end of life
is of an object with no handle left. -/
def Owed (m : Machine P) (t : Strand P) : Pending → Prop
  | .release p _ => Clean m p ∨
      (t.completed = false ∧ ({ kind := .consume, place := p } : Access).admitted t.writes = true)
  | .endOfLife i _ => Zero m i
  | .drop _ => True

/-- Every step strand `t` owes is one `Owed` admits. -/
def Owes (m : Machine P) (t : Strand P) : Prop := ∀ q ∈ t.pending, Owed m t q

theorem Owed.life {t : Strand P} {q : Pending} (h : Owed m t q) (l : Life m n) : Owed n t q := by
  cases q with
  | release p w =>
    rcases h with clean | running
    · exact Or.inl (l.clean clean)
    · exact Or.inr running
  | endOfLife i r => exact l.zero h
  | drop act => trivial

theorem Owed.to {t t' : Strand P} {q : Pending} (h : Owed m t q)
    (hc : t.completed = false → t'.completed = false) (hw : t'.writes = t.writes) : Owed m t' q := by
  cases q with
  | release p w =>
    rcases h with clean | ⟨running, adm⟩
    · exact Or.inl clean
    · exact Or.inr ⟨hc running, by rw [hw]; exact adm⟩
  | endOfLife i r => exact h
  | drop act => trivial

/-- Owed steps a step adds for any strand: ends of life of objects with no
handle, and releases of the roots ends of life left. -/
def Ends (m : Machine P) (ps : List Pending) : Prop :=
  ∀ (t : Strand P), ∀ q ∈ ps, Owed m t q

theorem Ends.nil (m : Machine P) : Ends m [] := by intro _ _ h; contradiction

/-! ## Operations that end no object's life -/

/-- An operation that changes no strand and ends no object's life. -/
structure Calm (m n : Machine P) : Prop where
  strands : n.strands = m.strands
  life : Life m n
  live : ∀ i, NoEnd (m.obj? i) (n.obj? i)

theorem Calm.same (hs : n.strands = m.strands) (hb : n.objects = m.objects) : Calm m n := by
  have e : ∀ i, n.obj? i = m.obj? i := by intro i; simp only [Machine.obj?, hb]
  exact ⟨hs, fun i => by rw [e]; exact .refl _, fun i b h d => ⟨b, (e i).symm.trans h, d⟩⟩

theorem Calm.refl (m : Machine P) : Calm m m := .same rfl rfl

theorem Calm.trans (f : Calm m n) (g : Calm n u) : Calm m u := by
  refine ⟨g.strands.trans f.strands, fun i => (f.life i).trans (g.life i) (g.live i), ?_⟩
  intro i b h d
  obtain ⟨a, ha, da⟩ := g.live i b h d
  exact f.live i a ha da

theorem Ends.append {ps qs : List Pending} (old : Ends m ps) (h : Calm m n)
    (new : Ends n qs) : Ends n (ps ++ qs) := by
  intro t q hq
  exact (List.mem_append.mp hq).elim (fun hp => (old t q hp).life h.life) (new t q)

private theorem calm_emit (m : Machine P) (s : StrandId) (ks : List EvKind) :
    Calm m (m.emit s ks) := by unfold Machine.emit; split <;> exact .same rfl rfl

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

private theorem calm_set (atObj : m.obj? o = some b) (b' : Obj)
    (k : b'.kind = b.kind) (z : b.handles = 0 → b'.handles = 0)
    (l : b'.live = b.live) : Calm m (m.setObj o b') := by
  refine ⟨rfl, ?_, ?_⟩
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

private theorem calm_claims (m : Machine P) (xs : List Access) : Calm m (m.noteClaims xs) := by
  induction xs generalizing m with
  | nil => exact .refl _
  | cons a xs ih =>
    unfold Machine.noteClaims
    rw [List.foldl_cons]
    apply Calm.trans _ (ih _)
    split
    · split
      · rename_i b h
        exact calm_set h _ rfl id rfl
      · exact .refl _
    · exact .refl _

private theorem calm_write {w : List ObjId} {p : Place} {v : Held}
    (h : lifecycleWrite m s w p v = .ok n) : Calm m n := by
  simp only [lifecycleWrite] at h
  split at h <;> try contradiction
  cases h
  apply Calm.trans _ (calm_emit _ _ _)
  exact .same rfl rfl

private theorem calm_create {w : List ObjId} {p : Place} {v : Owned} {k : ObjKind}
    {walk : Owned → List ObjId} (h : create m s w o k walk v p = .ok n) : Calm m n := by
  unfold create at h
  refine Calm.trans ?_ ((calm_emit _ _ _).trans (calm_write h))
  refine ⟨rfl, ?_, ?_⟩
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

private theorem calm_share {w : List ObjId} {p : Place}
    (h : share m s w o p = .ok n) : Calm m n := by
  unfold share at h
  split at h <;> try contradiction
  rename_i b hb
  split at h <;> try contradiction
  exact (calm_set hb { b with handles := b.handles + 1 } rfl (by simp_all) rfl).trans
    ((calm_emit _ _ _).trans (calm_write h))

private theorem calm_begin (h : beginStatement m s o = .ok n) : Calm m n := by
  unfold beginStatement at h
  split at h <;> try contradiction
  rename_i b hb
  split at h <;> try contradiction
  cases h
  exact (calm_set hb { b with handles := b.handles + 1 } rfl (by simp_all) rfl).trans (calm_emit _ _ _)

private theorem calm_reduce {r : StrandReach} {acts : List ActId} {cl : CellPart}
    (h : reduceCell m s r acts cl = .ok n) : Calm m n := by
  simp only [reduceCell] at h
  split at h
  · split at h
    · split at h
      · cases h
      · exact (calm_emit _ _ _).trans (calm_write h)
    · cases h
  · split at h
    · exact (calm_emit _ _ _).trans (calm_write h)
    · cases h
      exact calm_emit _ _ _

private theorem calm_reduces {r : StrandReach} {acts : List ActId} {i : Nat} {cs : List Cell}
    (h : reduceCells m s r acts i cs = .ok n) : Calm m n :=
  reduceCells_keeps (R := Calm m) h (fun _ _ => calm_emit _ _ _)
    (fun _ _ _ _ g first => g.trans (calm_reduce first))

private theorem calm_results {r : StrandReach} {ids : List StrandId}
    (h : joinResults m s r ids = .ok n) : Calm m n := by
  induction ids generalizing m with
  | nil => cases h; exact .refl _
  | cons id ids ih =>
    rw [joinResults] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | exact ih h
      | (rename_i _ hw; exact (calm_write hw).trans (ih h))

variable {ps : List Pending} {r : Option Place}

private theorem handle_end (h : endHandle m s o r = .ok (n, ps)) :
    Calm m n ∧ Ends n ps := by
  unfold endHandle at h
  split at h <;> try contradiction
  rename_i a ha
  split at h <;> try contradiction
  let a' := { a with handles := a.handles - 1, ended := a.ended + 1 }
  have q := calm_set ha a' rfl (by simp [a']; omega) rfl
  have g := calm_emit (m.setObj o a') s [.handleEnd o]
  simp only at h
  split at h
  · rename_i hz
    cases h
    refine ⟨q.trans g, ?_⟩
    intro t p hp
    simp only [List.mem_singleton] at hp
    subst p
    apply g.life.zero
    exact ⟨a', by simp [read_set, ha], eq_of_beq hz⟩
  · cases h; exact ⟨q.trans g, .nil _⟩

private theorem handles_end {os : List ObjId} (h : endHandles m s os = .ok (n, ps)) :
    Calm m n ∧ Ends n ps := by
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

private theorem calm_complete {os : List ObjId}
    (h : completeStatement m s os = .ok (n, ps)) : Calm m n ∧ Ends n ps := by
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
    exact ⟨(calm_emit _ _ _).trans (q.trans g), p.append g r⟩

private theorem calm_close {w : List ObjId} {p d : Place} (h : close m s w p d = .ok (n, ps)) :
    Calm m n ∧ Ends n ps := by
  simp only [close] at h
  split at h <;> try contradiction
  obtain ⟨q, e⟩ := handle_end h
  refine ⟨Calm.trans ?_ ((calm_emit _ _ _).trans q), e⟩
  exact .same rfl rfl

private theorem calm_release {walk : Owned → List ObjId} {p : Place}
    (h : release walk m s p = .ok (n, ps)) : Calm m n ∧ Ends n ps := by
  unfold release at h
  split at h <;> try contradiction
  split at h
  · cases h
    refine ⟨Calm.trans ?_ (calm_emit _ _ _), .nil _⟩
    exact .same rfl rfl
  · cases h
    refine ⟨Calm.trans ?_ (calm_emit _ _ _), .nil _⟩
    exact .same rfl rfl
  · obtain ⟨q, e⟩ := handles_end h
    refine ⟨Calm.trans ?_ q, e⟩
    split
    · apply Calm.trans _ (calm_emit _ _ _)
      exact .same rfl rfl
    · apply Calm.trans _ (calm_emit _ _ _)
      apply Calm.trans _ (calm_emit _ _ _)
      exact .same rfl rfl

/-- The one operation that ends an object's life, of an object with no
handle left. -/
private theorem end_life (z : Zero m o) (h : endOfLife m s o r = .ok (n, ps)) :
    n.strands = m.strands ∧ Life m n ∧ Ends n ps := by
  obtain ⟨a, ha, za⟩ := z
  let b := { a with live := false }
  have g : Life m (m.setObj o b) := by
    intro i
    rw [read_set]
    by_cases e : i = o
    · subst i; simp [ha, b, Progress, za]
    · cases h : m.obj? i <;> simp [Progress, e]
      exact Or.inl
  have finish : ∀ (t : Machine P) (es : List EvKind), Calm (m.setObj o b) t →
      let u := t.emit s es
      u.strands = m.strands ∧ Life m u := by
    intro t es qt
    have q := qt.trans (calm_emit t s es)
    exact ⟨q.strands, fun i => (g i).trans (q.life i) (q.live i)⟩
  unfold endOfLife at h
  rw [ha] at h
  simp only at h
  split at h <;> try contradiction
  cases r with
  | none =>
    simp only at h
    split at h <;> try contradiction
    cases h
    obtain ⟨hs, l⟩ := finish _ [.endOfLife o false] (.refl _)
    refine ⟨hs, l, ?_⟩
    intro t p hp
    simp only [List.mem_singleton] at hp
    subst p
    exact Or.inl ((calm_emit (m.setObj o b) s [.endOfLife o false]).life.clean
      ⟨o, b, by simp [read_set, ha], rfl, za, rfl⟩)
  | some dest =>
    simp only at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    cases h
    have qt := calm_emit (m.setObj o b) s [.endOfLife o true]
    suffices ∀ (store : Store) (es : List EvKind),
        let t := ({ (m.setObj o b).emit s [.endOfLife o true] with store } : Machine P).emit s es
        t.strands = m.strands ∧ Life m t ∧ Ends t [] from this _ _
    intro store es
    have q := qt.trans (Calm.same (n :=
      { (m.setObj o b).emit s [.endOfLife o true] with store }) rfl rfl)
    obtain ⟨hs, l⟩ := finish _ es q
    exact ⟨hs, l, .nil _⟩

/-! ## The relation a step keeps -/

/-- What a step from `a` keeps in the machine `m` it has built so far:
dead objects at `a` have no handle; the objects progress; and each strand
owes only what `Owed` admits. -/
structure Rel (a m : Machine P) : Prop where
  dead : DeadZero a
  life : Life a m
  owes : ∀ t ∈ m.strands, Owes m t

theorem Rel.calm (h : Rel a m) (q : Calm m n) : Rel a n where
  dead := h.dead
  life := fun i => (h.life i).trans (q.life i) (q.live i)
  owes := by
    intro t ht x hx
    rw [q.strands] at ht
    exact (h.owes t ht x hx).life q.life

theorem Rel.same (h : Rel a m) (hs : n.strands = m.strands) (hb : n.objects = m.objects) :
    Rel a n :=
  h.calm (.same hs hb)

theorem Rel.store (h : Rel a m) (t : Store) : Rel a { m with store := t } :=
  h.same rfl rfl

theorem Rel.counts (h : Rel a m) (y : StrandId) (k : Counts) : Rel a (m.setCounts y k) :=
  h.same rfl rfl

theorem Rel.member (h : Rel a m) (pair : StrandId × MemberKey) :
    Rel a { m with members := m.members ++ [pair] } :=
  h.same rfl rfl

theorem Rel.emit (h : Rel a m) (y : StrandId) (ks : List EvKind) : Rel a (m.emit y ks) :=
  h.calm (calm_emit _ _ _)

/-- A change of strands that keeps every object record, where each strand
owes what `Owed` admits. -/
theorem Rel.objects (h : Rel a m) (hb : n.objects = m.objects)
    (owes : ∀ t ∈ n.strands, Owes m t) : Rel a n := by
  have e : ∀ i, n.obj? i = m.obj? i := by intro i; simp only [Machine.obj?, hb]
  have l : Life m n := fun i => by rw [e]; exact .refl _
  refine ⟨h.dead, fun i => (h.life i).trans (l i) (fun b hb' d => ⟨b, (e i).symm.trans hb', d⟩), ?_⟩
  intro t ht q hq
  exact (owes t ht q hq).life l

theorem Rel.more (h : Rel a m) {z : Strand P} (hp : z.pending = []) :
    Rel a { m with strands := m.strands ++ [z] } := by
  refine h.objects rfl ?_
  intro t ht
  rcases List.mem_append.mp ht with old | new
  · exact h.owes t old
  · obtain rfl := List.mem_singleton.mp new
    intro q hq
    simp [hp] at hq

theorem Rel.install (h : Rel a m) {st : Strand P} (owes : Owes m st) :
    Rel a (m.setStrand st) := by
  refine h.objects rfl ?_
  intro t ht
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ht
  split
  · exact owes
  · exact h.owes y hy

theorem Rel.launch (h : Rel a m) (s y : StrandId) (site : Nat)
    (cells : List Cell) (reach : StrandReach) (i : Nat) (entries : List (P × List (String × Held))) :
    Rel a (startMembers m s y site cells reach i entries).1 := by
  induction entries generalizing m i with
  | nil => exact h
  | cons e es ih =>
    obtain ⟨pt, args⟩ := e
    rw [startMembers]
    apply ih
    apply Rel.emit
    apply Rel.counts
    refine ((h.store _).more ?_).member _
    rfl

theorem Rel.inOrder (h : Rel a m) (y : StrandId) (site i : Nat)
    (entries : List (P × List (String × Held))) :
    Rel a (inOrderMembers m y site i entries).1 := by
  induction entries generalizing m i with
  | nil => exact h
  | cons e es ih =>
    obtain ⟨pt, args⟩ := e
    rw [inOrderMembers]
    apply ih
    apply Rel.counts
    exact (h.store _).member _

/-- A strand's owed tail, given to a record of the same writes that has
not completed. -/
theorem Owes.tail {a k : Machine P} {x t : Strand P} {p : Pending} {rest : List Pending}
    (owed : Owes a x) (hp : x.pending = p :: rest) (l : Life a k) (hc : t.completed = false)
    (hw : t.writes = x.writes) : ∀ q ∈ rest, Owed k t q := by
  intro q hq
  exact ((owed q (by rw [hp]; exact List.mem_cons_of_mem _ hq)).life l).to (fun _ => hc) hw

variable {C : Type} [Code C P]

/-- `Rel` is closed under every operation a step composes. -/
private theorem relWalk (c : C) (env : Env) (s : StrandId) : StepWalk c env s (Rel (P := P)) where
  pending := by
    intro a n x st p es h hs ok _ hp _ _ _ record
    have owed : Owes a x := h.owes x (List.mem_of_find?_eq_some hs)
    have writes : st.writes = x.writes := by
      unfold Strand.writes
      rw [record.reach]
    cases p with
    | release q w =>
      cases hr : Kernel.release w a st.id q with
      | error _ => simp [pendingStep, hr] at ok
      | ok res =>
        obtain ⟨b, more⟩ := res
        simp only [pendingStep, hr] at ok
        cases ok
        obtain ⟨calm, ends⟩ := calm_release hr
        refine (h.calm calm).install ?_
        intro q' hq'
        rcases List.mem_append.mp hq' with new | old
        · exact ends _ q' new
        · exact owed.tail hp calm.life record.completed writes q' old
    | endOfLife o rcv =>
      cases hr : endOfLife a st.id o rcv with
      | error _ => simp [pendingStep, hr] at ok
      | ok res =>
        obtain ⟨b, more⟩ := res
        simp only [pendingStep, hr] at ok
        cases ok
        have zero : Zero a o := owed (.endOfLife o rcv) (by rw [hp]; exact List.mem_cons_self)
        obtain ⟨hs', life, ends⟩ := end_life zero hr
        have base : Rel a b := by
          refine ⟨h.dead, life, ?_⟩
          intro t ht q' hq'
          rw [hs'] at ht
          exact (h.owes t ht q' hq').life life
        refine base.install ?_
        intro q' hq'
        rcases List.mem_append.mp hq' with new | old
        · exact ends _ q' new
        · exact owed.tail hp life record.completed writes q' old
    | drop act =>
      simp only [pendingStep] at ok
      split at ok
      · cases ok
      · cases ok
        have base := (h.emit st.id (activationEnd a act)).same (n :=
          (a.emit st.id (activationEnd a act)).dropActivation act) rfl rfl
        refine base.install ?_
        intro q' hq'
        have nonempty : st.pending.isEmpty = false := by
          cases e : st.pending with
          | nil => exact absurd e (List.ne_nil_of_mem hq')
          | cons => rfl
        refine owed.tail hp base.life ?_ ?_ q' hq'
        · simp [record.completed, nonempty]
        · exact writes
  row := by
    intro a r code t evs ctl y stamp h _ _
    exact ((h.store t).emit _ _).calm (calm_claims _ _)
  set := by
    intro a m x st h _ _ owes _ admitted _ _ _
    refine h.install ?_
    intro q hq
    cases q with
    | release p w => exact Or.inr (admitted p w hq)
    | endOfLife o r => exact absurd hq (owes o r)
    | drop act => trivial
  emit := fun h _ _ => h.emit _ _
  ended := fun h => h.same rfl rfl
  drop := fun h _ _ => h.same rfl rfl
  write := fun h ok _ => h.calm (calm_write ok)
  guardReturn := by
    intro a m n x st g f eff es h _ _ _ _ _ empty _ _ _ _ _ _ _ ok
    refine h.objects (StepWalk.finish_tables ok).1 ?_
    intro t ht
    rcases StepWalk.finish_pending empty ok t ht with old | none_
    · exact h.owes t old
    · intro q hq
      rw [none_] at hq
      cases hq
  counts := fun h _ _ _ _ => h.counts _ _
  call := fun h _ _ => ((h.store _).emit _ _).counts _ _
  start := by
    intro a m y o entry args dest walk h _ _ _
    apply Rel.emit
    apply Rel.counts
    apply (h.store _).more
    rfl
  launch := fun h _ _ => h.launch _ _ _ _ _ _ _
  inOrder := fun h _ _ => h.inOrder _ _ _ _
  create := fun h _ ok _ _ _ => (h.calm (calm_create ok)).counts _ _
  share := fun h ok _ _ => h.calm (calm_share ok)
  close := by
    intro a m n y hs h d pend x st hm ok _ _ hp _ _ _ _ _ _ _
    obtain ⟨calm, ends⟩ := calm_close ok
    refine (hm.calm calm).install ?_
    intro q hq
    rw [hp] at hq
    exact ends st q hq
  begin := fun h ok _ => h.calm (calm_begin ok)
  complete := by
    intro a m n y os pend x st hm ok _ _ hp _ _ _ _ _
    obtain ⟨calm, ends⟩ := calm_complete ok
    refine (hm.calm calm).install ?_
    intro q hq
    rw [hp] at hq
    exact ends st q hq
  reduce := fun h ok _ => h.calm (calm_reduces ok)
  results := fun h ok _ => h.calm (calm_results ok)
  commit := fun h => h.same rfl rfl
  note := fun h => h.same rfl rfl

/-- `Rel` is closed under what the host's steps compose. -/
private theorem relHost (s : StrandId) : HostWalk s (Rel (P := P)) where
  mark := fun h => h.same rfl rfl
  produced := by
    intro a m x md here h hs _ _
    refine h.install ?_
    intro q hq
    exact ((here.owes x (List.mem_of_find?_eq_some hs) q hq).life h.life).to id rfl
  hostEnded := fun h => h.same rfl rfl

/-! ## Where an owed step comes from -/

/-- A step strand `t` owes that it did not owe at `a`: a release its own
writes admit while it runs, the release of the root of the object whose end of
life it owed first at `a`, or the end of life of an object that had a handle
at `a`. -/
def Added (a : Machine P) (t : Strand P) : Pending → Prop
  | .release p _ => (t.completed = false ∧ ({ kind := .consume, place := p } : Access).admitted t.writes = true) ∨
      ∃ t₀ ∈ a.strands, t₀.id = t.id ∧ ∃ (o : ObjId) (r : Option Place) (rest : List Pending) (ob : Obj),
        t₀.pending = .endOfLife o r :: rest ∧ a.obj? o = some ob ∧ p = ⟨ob.kind.root o, []⟩
  | .endOfLife o _ => ¬ Zero a o
  | .drop _ => True

/-- Each step strand `t` owes it owed at `a`, or `Added` admits it. -/
def Queued (a : Machine P) (t : Strand P) : Prop :=
  ∀ q ∈ t.pending, (∃ t₀ ∈ a.strands, t₀.id = t.id ∧ q ∈ t₀.pending) ∨ Added a t q

/-- `Rel`, with every strand's owed steps `Queued`. -/
structure Traced (a m : Machine P) : Prop where
  rel : Rel a m
  queued : ∀ t ∈ m.strands, Queued a t

theorem Traced.of (h : Traced a m) (g : Rel a n) (hs : n.strands = m.strands) : Traced a n :=
  ⟨g, by rw [hs]; exact h.queued⟩

theorem Traced.calm (h : Traced a m) (q : Calm m n) : Traced a n := h.of (h.rel.calm q) q.strands

theorem Traced.install (h : Traced a m) {st : Strand P} (g : Rel a (m.setStrand st))
    (own : Queued a st) : Traced a (m.setStrand st) := by
  refine ⟨g, fun t ht => ?_⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ht
  split
  · exact own
  · exact h.queued y hy

theorem Traced.more (h : Traced a m) (g : Rel a n) {z : Strand P}
    (hs : n.strands = m.strands ++ [z]) (none_ : z.pending = []) : Traced a n := by
  refine ⟨g, fun t ht => ?_⟩
  rw [hs] at ht
  rcases List.mem_append.mp ht with old | new
  · exact h.queued t old
  · obtain rfl := List.mem_singleton.mp new
    intro q hq
    rw [none_] at hq
    cases hq

theorem Traced.launch (h : Traced a m) (s y : StrandId) (site : Nat)
    (cells : List Cell) (reach : StrandReach) (i : Nat) (entries : List (P × List (String × Held))) :
    Traced a (startMembers m s y site cells reach i entries).1 := by
  induction entries generalizing m i with
  | nil => exact h
  | cons e es ih =>
    obtain ⟨pt, args⟩ := e
    rw [startMembers_cons]
    obtain ⟨z, strands, none_⟩ : ∃ z : Strand P,
        (startNext m s y site cells reach i pt args).strands = m.strands ++ [z] ∧ z.pending = [] := by
      refine ⟨{ id := y ++ [(m.counts y).started],
                frames := [{ point := pt, act := (y ++ [(m.counts y).started], 0),
                             origin := y ++ [(m.counts y).started] }],
                member := true, starter := s,
                redirect := (((List.range cells.length).zip cells).map fun (i, cl) =>
                  (cl.places, copyPlace (y ++ [(m.counts y).started], 0) i)) ++ reach.redirect,
                within := reach.holding, withinReadOnly := reach.readOnly }, ?_, rfl⟩
      unfold startNext
      rw [Machine.emit_strands]
      rfl
    exact ih (h.more (h.rel.launch s y site cells reach i [(pt, args)]) strands none_) _

/-- Ends of life of objects that had a handle. -/
def News (m : Machine P) (ps : List Pending) : Prop :=
  ∀ q ∈ ps, ∃ o r, q = .endOfLife o r ∧ ¬ Zero m o

theorem News.nil (m : Machine P) : News m [] := by intro _ h; cases h

theorem News.before {ps : List Pending} (h : News n ps) (l : Life m n) : News m ps := by
  intro q hq
  obtain ⟨o, r, e, some_⟩ := h q hq
  exact ⟨o, r, e, fun z => some_ (l.zero z)⟩

theorem News.append {ps qs : List Pending} (h : News m ps) (g : News m qs) : News m (ps ++ qs) :=
  fun q hq => (List.mem_append.mp hq).elim (h q) (g q)

theorem News.queued {ps : List Pending} (h : News m ps) (l : Life a m) {t : Strand P}
    (hp : t.pending = ps) : Queued a t := by
  intro q hq
  rw [hp] at hq
  obtain ⟨o, r, rfl, some_⟩ := h q hq
  exact .inr fun z => some_ (l.zero z)

private theorem handle_news {r : Option Place} {ps : List Pending} (h : endHandle m s o r = .ok (n, ps)) :
    News m ps := by
  unfold endHandle at h
  split at h <;> try contradiction
  rename_i a ha
  split at h <;> try contradiction
  rename_i some_
  simp only at h
  split at h
  · cases h
    intro q hq
    refine ⟨o, _, List.mem_singleton.mp hq, ?_⟩
    rintro ⟨b, hb, zero⟩
    cases ha.symm.trans hb
    simp [zero] at some_
  · cases h
    exact .nil _

private theorem handles_news {os : List ObjId} {ps : List Pending} (h : endHandles m s os = .ok (n, ps)) :
    News m ps := by
  induction os generalizing m ps with
  | nil =>
    simp only [endHandles, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.2]
    exact .nil _
  | cons i is ih =>
    rw [endHandles] at h
    split at h <;> try contradiction
    rename_i b pp e
    split at h <;> try contradiction
    rename_i d qq f
    cases h
    exact (handle_news e).append ((ih f).before (handle_end e).1.life)

private theorem complete_news {os : List ObjId} {ps : List Pending}
    (h : completeStatement m s os = .ok (n, ps)) : News m ps := by
  induction os generalizing m ps with
  | nil =>
    simp only [completeStatement, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.2]
    exact .nil _
  | cons i is ih =>
    rw [completeStatement] at h
    split at h <;> try contradiction
    rename_i b pp e
    split at h <;> try contradiction
    rename_i d qq f
    cases h
    have first := calm_emit m s [.atomicEnd i]
    exact ((handle_news e).before first.life).append
      ((ih f).before (first.trans (handle_end e).1).life)

private theorem close_news {w : List ObjId} {p d : Place} {ps : List Pending}
    (h : close m s w p d = .ok (n, ps)) : News m ps := by
  simp only [close] at h
  split at h <;> try contradiction
  refine (handle_news h).before (Calm.trans ?_ (calm_emit _ _ _)).life
  exact .same rfl rfl

private theorem release_news {walk : Owned → List ObjId} {p : Place} {ps : List Pending}
    (h : release walk m s p = .ok (n, ps)) : News m ps := by
  unfold release at h
  split at h <;> try contradiction
  rename_i t _ _
  have first : Calm m { m with store := t } := .same rfl rfl
  split at h
  · cases h
    exact .nil _
  · cases h
    exact .nil _
  · refine (handles_news h).before (first.trans ?_).life
    split
    · exact calm_emit _ _ _
    · exact (calm_emit _ _ _).trans (calm_emit _ _ _)

/-- What an owed end of life queues is the release of that object's root. -/
private theorem life_adds {r : Option Place} {ps : List Pending} (h : endOfLife m s o r = .ok (n, ps)) :
    ∀ q ∈ ps, ∃ (ob : Obj) (w : Owned → List ObjId), m.obj? o = some ob ∧
      q = .release ⟨ob.kind.root o, []⟩ w := by
  simp only [endOfLife] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; intro q hq; exact ⟨_, _, by assumption, List.mem_singleton.mp hq⟩)
    | (cases h; intro q hq; cases hq)

private theorem tracedWalk (c : C) (env : Env) (s : StrandId) :
    StepWalk c env s (Traced (P := P)) where
  pending := by
    intro a n x st p es h hs ok hid hp hf hc hm record
    have g := (relWalk c env s).pending h.rel hs ok hid hp hf hc hm record
    have mem := List.mem_of_find?_eq_some hs
    have xid : x.id = st.id := (StepWalk.found_id hs).trans hid.symm
    have old : ∀ q ∈ st.pending, ∃ t₀ ∈ a.strands, t₀.id = st.id ∧ q ∈ t₀.pending :=
      fun q hq => ⟨x, mem, xid, by rw [hp]; exact List.mem_cons_of_mem _ hq⟩
    cases p with
    | release q w =>
      cases hr : Kernel.release w a st.id q with
      | error _ => simp [pendingStep, hr] at ok
      | ok res =>
        obtain ⟨b, more⟩ := res
        simp only [pendingStep, hr] at ok
        cases ok
        refine (h.calm (calm_release hr).1).install g ?_
        intro q' hq'
        rcases List.mem_append.mp hq' with new | was
        · obtain ⟨o, r, rfl, some_⟩ := release_news hr q' new
          exact .inr some_
        · exact .inl (old q' was)
    | endOfLife o rcv =>
      cases hr : endOfLife a st.id o rcv with
      | error _ => simp [pendingStep, hr] at ok
      | ok res =>
        obtain ⟨b, more⟩ := res
        simp only [pendingStep, hr] at ok
        cases ok
        have zero : Zero a o := h.rel.owes x mem (.endOfLife o rcv) (by rw [hp]; exact List.mem_cons_self)
        have strands := (end_life zero hr).1
        refine ⟨g, fun t ht => ?_⟩
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ht
        split
        · intro q' hq'
          rcases List.mem_append.mp hq' with new | was
          · obtain ⟨ob, w, found, rfl⟩ := life_adds hr q' new
            exact .inr (.inr ⟨x, mem, xid, o, rcv, st.pending, ob, hp, found, rfl⟩)
          · exact .inl (old q' was)
        · rw [strands] at hy
          exact h.queued y hy
    | drop act =>
      simp only [pendingStep] at ok
      split at ok
      · cases ok
      · cases ok
        refine (h.of ((h.rel.emit st.id (activationEnd a act)).same (n :=
          (a.emit st.id (activationEnd a act)).dropActivation act) rfl rfl)
          (Machine.emit_strands _ _ _)).install g ?_
        exact fun q hq => .inl (old q hq)
  row := fun h ok own => h.of ((relWalk c env s).row h.rel ok own)
    ((calm_claims _ _).strands.trans (Machine.emit_strands _ _ _))
  set := by
    intro a m x st h hs hid owes frames admitted adv funs take
    refine h.install ((relWalk c env s).set h.rel hs hid owes frames admitted adv funs take) ?_
    intro q hq
    cases q with
    | release p w => exact .inr (.inl (admitted p w hq))
    | endOfLife o r => exact absurd hq (owes o r)
    | drop act => exact .inr trivial
  emit := fun h _ _ => h.calm (calm_emit _ _ _)
  ended := fun h => h.of (h.rel.same rfl rfl) rfl
  drop := fun h _ _ => h.of (h.rel.same rfl rfl) rfl
  write := fun h ok _ => h.calm (calm_write ok)
  guardReturn := by
    intro a m n x st g f eff es h hs hid cur att frames empty steps mode rel hold ctx origins dest ok
    refine ⟨(relWalk c env s).guardReturn h.rel hs hid cur att frames empty steps mode rel hold
      ctx origins dest ok, ?_⟩
    intro t ht
    rcases StepWalk.finish_pending empty ok t ht with old | none_
    · exact h.queued t old
    · intro q hq
      rw [none_] at hq
      cases hq
  counts := fun h _ _ _ _ => h.of (h.rel.counts _ _) rfl
  call := fun h ho hx => h.of ((relWalk c env s).call h.rel ho hx) (Machine.emit_strands _ _ _)
  start := by
    intro a m y o entry args dest walk h ho hx src
    exact h.more ((relWalk c env s).start h.rel ho hx src) (Machine.emit_strands _ _ _) rfl
  launch := fun h _ _ => h.launch _ _ _ _ _ _ _
  inOrder := fun h ho hx => h.of ((relWalk c env s).inOrder h.rel ho hx)
    (OwnStep.inOrderMembers_strands _ _ _ _ _)
  create := fun h _ ok _ _ _ => (h.calm (calm_create ok)).of ((h.rel.calm (calm_create ok)).counts _ _) rfl
  share := fun h ok _ _ => h.calm (calm_share ok)
  close := by
    intro a m n y hs p d pend x st h ok look hid hp fr adv mode same own reach take
    exact (h.calm (calm_close ok).1).install
      ((relWalk c env s).close h.rel ok look hid hp fr adv mode same own reach take) ((close_news ok).queued h.rel.life hp)
  begin := fun h ok _ => h.calm (calm_begin ok)
  complete := by
    intro a m n y os pend x st h ok look hid hp fr adv mode same take
    exact (h.calm (calm_complete ok).1).install
      ((relWalk c env s).complete h.rel ok look hid hp fr adv mode same take)
      ((complete_news ok).queued h.rel.life hp)
  reduce := fun h ok _ => h.calm (calm_reduces ok)
  results := fun h ok _ => h.calm (calm_results ok)
  commit := fun h => h.of (h.rel.same rfl rfl) rfl
  note := fun h => h.of (h.rel.same rfl rfl) rfl

private theorem tracedHost (s : StrandId) : HostWalk s (Traced (P := P)) where
  mark := fun h => h.of (h.rel.same rfl rfl) rfl
  produced := by
    intro a m x md here h hs strands md'
    refine h.install ((relHost s).produced here.rel h.rel hs strands md') ?_
    exact fun q hq => .inl ⟨x, List.mem_of_find?_eq_some hs, rfl, hq⟩
  hostEnded := fun h => h.of (h.rel.same rfl rfl) rfl

/-- What every machine an execution reaches keeps. -/
structure Inv (m : Machine P) : Prop where
  dead : DeadZero m
  owes : ∀ t ∈ m.strands, Owes m t

theorem Inv.rel (h : Inv m) : Rel m m := ⟨h.dead, .refl _, h.owes⟩

theorem Rel.next (h : Rel a n) : Inv n :=
  ⟨fun _ _ hb db => (h.life.dead h.dead hb db).1, h.owes⟩

theorem Inv.start (c : C) : Inv (Machine.start c : Machine P) := by
  refine ⟨?_, ?_⟩
  · intro o b hb dead
    rw [(Machine.start_obj?_live hb).1] at dead
    cases dead
  · intro t ht q hq
    simp only [Machine.start, Machine.startAt, List.mem_singleton] at ht
    subst ht
    simp at hq

theorem Inv.step {c : C} {env : Env} {src : StepSource} (h : Inv m)
    (step : stepAt c env m src = some n) : Rel m n :=
  (relWalk c env src.concerns).source (relHost src.concerns) h.rel step

/-- Each step a strand owes after a step it owed before, or `Added` admits
it. -/
theorem Inv.queued {c : C} {env : Env} {src : StepSource} (h : Inv m)
    (step : stepAt c env m src = some n) : ∀ t ∈ n.strands, Queued m t :=
  ((tracedWalk c env src.concerns).source (tracedHost src.concerns)
    ⟨h.rel, fun t ht _ hq => .inl ⟨t, ht, rfl, hq⟩⟩ step).queued

theorem Inv.path {c : C} {env : Env} (path : Reaches c env m n) (h : Inv m) : Inv n := by
  induction path with
  | refl => exact h
  | step _ _ _ _ first _ ih => exact ih (Inv.step h first).next

/-- A step of a run leaves the lives of objects and the steps strands owe as a
step of the machine does. -/
theorem Inv.goes {Ty : Type} {R : SeqRun C P Ty} {src : StepSource} (h : Inv m) (step : R.Steps m src n) : Rel m n :=
  StepWalk.goes (relWalk R.code R.env src.concerns) (relHost src.concerns) h.rel rfl rfl step
    (fun _ _ k => k.same rfl rfl) fun _ _ _ _ _ _ => h.rel.install fun _ mem => by cases mem

/-- Leading object cleanup is read from the object records. An owed
release keeps its classification when the strand's write holdings have a
handle counted while it runs. -/
theorem filter_kept (life : Life m u) (dead : DeadZero m) {t : Strand P} (owes : Owes m t)
    (held : t.completed = false → ∀ i ∈ t.writes, ∀ a, m.obj? i = some a → a.live = true → a.handles ≠ 0) :
    t.pending.filter (Pending.programPlace u) = t.pending.filter (Pending.programPlace m) := by
  apply List.filter_congr
  intro q hq
  have owed := owes q hq
  cases q with
  | endOfLife => rfl
  | drop => rfl
  | release p walk =>
    have back : Clean u p → Clean m p := by
      rcases owed with already | ⟨running, adm⟩
      · exact fun _ => already
      · rintro ⟨i, b, hb, db, _, rfl⟩
        obtain ⟨_, a, ha, za, hk⟩ := life.dead dead hb db
        cases da : a.live with
        | false => exact ⟨i, a, ha, da, za, by rw [hk]⟩
        | true =>
          cases e : b.kind <;> simp [Access.admitted, ObjKind.root, e] at adm
          exact absurd za (held running i adm a ha da)
    have iff := (cleanup_iff (m := u) p).trans ((Iff.intro back life.clean).trans
      (cleanup_iff (m := m) p).symm)
    change (u.cleanupObject? p).isNone = (m.cleanupObject? p).isNone
    cases hn : (u.cleanupObject? p).isNone <;> cases hm : (m.cleanupObject? p).isNone <;>
      simp [hn, hm] at iff ⊢

/-- A frozen value or word whose object's life has not ended keeps that fact
at the earlier machine. Other places are compared on the isolated side. -/
private theorem retained_back (life : Life m u) {k : Machine P} {t : Strand P} {p : Place}
    (h : MemberRetained u k t p) : MemberRetained m k t p := by
  cases hr : p.root with
  | frozen o =>
    simp only [MemberRetained, hr] at h ⊢
    obtain ⟨now, solo⟩ := h
    exact ⟨life.alive now, solo⟩
  | word o =>
    simp only [MemberRetained, hr] at h ⊢
    obtain ⟨now, solo⟩ := h
    exact ⟨life.alive now, solo⟩
  | binding act name => simpa only [MemberRetained, hr] using h
  | state o => simpa only [MemberRetained, hr] using h
  | constant name => simpa only [MemberRetained, hr] using h

end

/-! ## The step and the member -/

section
variable {C P : Type} [Code C P] {c : C} {env : Env} {last m next : Machine P}
  {src : StepSource} {y : StrandId} {k : MemberKey} {st : Strand P}

/-- A taken member waits at no host call, so no production concerns it, and
the host's termination ends the execution. -/
private theorem concerns_ne (state : Lineage.State c env last m) (h : stepAt c env m src = some next)
    (still : next.ended = none) (mem : (y, k) ∈ m.members) (taken : k.taken = true)
    (ne : StepSource.strand y ≠ src) : src.concerns ≠ y := by
  cases src with
  | strand s =>
    intro e
    exact ne (by rw [show s = y from e])
  | host s =>
    intro e
    have e' : s = y := e
    rw [e'] at h
    simp only [stepAt] at h
    split at h <;> try contradiction
    unfold produceStep at h
    split at h <;> try contradiction
    rename_i t get
    split at h <;> try contradiction
    rename_i _ _ _ _ mode
    have context := ((state.get get).host _ _ _ _ _ mode).2.2.2
    have marked := state.member get ⟨mem, taken⟩
    rw [context] at marked
    cases marked
  | terminate =>
    exfalso
    simp only [stepAt] at h
    split at h <;> try contradiction
    unfold terminateStep at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    cases h
    simp [commit] at still

/-- An unfinished strand below a taken member reaches it only through
waiting starters, also when it runs a frame of a member executed in order.
A running member is no such starter. -/
private theorem origin_outside (state : Lineage.State c env last m) {s : StrandId} {x : Strand P}
    (mem : (y, k) ∈ m.members) (taken : k.taken = true) (current : m.strand? y = some st)
    (run : st.mode = .run) (hx : m.strand? s = some x) (active : x.completed = false) (ne : s ≠ y) :
    ¬ y <+: m.originOf s := by
  intro inside
  have origin : m.originOf s = x.origin := by simp only [Machine.originOf, hx]
  rw [origin] at inside
  have present : Lineage.Present m y := ⟨st, current⟩
  have member := state.member current ⟨mem, taken⟩
  have key : ∀ v : Strand P, m.strand? v.id = some v → v.completed = false →
      y <+: v.id → y ≠ v.id → False := by
    intro v hv live
    refine state.climb (fun v => y <+: v.id → y ≠ v.id → False) ?_ ?_ v hv live
    · intro w hw _ ctx pre _
      obtain ⟨z, hz, zm⟩ := state.contexts w hw ctx y present pre
      rw [current] at hz
      cases hz
      rw [member] at zm
      cases zm
    · intro w _ _ _ b parent ids _ _ wait above pre diff
      have ok := state.get wait.atParent
      rcases (wait.edge ok).parent ok.owner present pre with sub | same
      · by_cases e : y = parent.id
        · have hp := wait.atParent
          rw [← e, current] at hp
          cases hp
          rw [wait.mode] at run
          cases run
        · exact above sub e
      · exact diff same
  exact key x (Lineage.lookupSelf hx) active (((state.get hx).owner).longest y present inside)
    (by rw [Lineage.foundId hx]; exact Ne.symm ne)

end

/-! ## What the queues of other proofs read

An end of life makes the release of the object's root, and a release made
at a scope exit or a transfer names a binding. So a release of an object's
root in any queue is of an object whose life has ended. These facts give
that proof the objects a step leaves and the entries it queues. -/

section Export
variable {C P : Type} [Code C P] {c : C} {env : Env} {m n : Machine P} {s : StrandId}

/-- A release of the root of an object whose life has ended at `u`; any
other entry says nothing. -/
def EndedEntry (u : Machine P) : Pending → Prop
  | .release p _ => ∃ (o : ObjId) (b : Obj), u.obj? o = some b ∧ b.live = false ∧ p = ⟨b.kind.root o, []⟩
  | _ => True

/-- An object whose life has ended at `m` is still there with its life ended
at `n`. -/
def DeadStays (m n : Machine P) : Prop :=
  ∀ o b, m.obj? o = some b → b.live = false → ∃ b', n.obj? o = some b' ∧ b'.live = false

theorem Life.deadStays (l : Life m n) : DeadStays m n := by
  intro o b hb d
  have g := l o
  rw [hb] at g
  cases hn : n.obj? o with
  | none => rw [hn] at g; exact False.elim g
  | some y => rw [hn] at g; exact ⟨y, rfl, g.2.2.1 d⟩

theorem Ends.ended {qs : List Pending} (h : Ends n qs) : ∀ q ∈ qs, EndedEntry n q := by
  intro q hq
  have owed := h ({ id := [], frames := [], completed := true } : Strand P) q hq
  cases q with
  | release p w =>
    rcases owed with ⟨o, b, hb, d, _, e⟩ | ⟨done, _⟩
    · exact ⟨o, b, hb, d, e⟩
    · simp at done
  | endOfLife i r => trivial
  | drop act => trivial

/-- No step of an execution brings back an object whose life has ended. -/
theorem deadStays_step {src : StepSource} (path : Reaches c env (Machine.start c) m)
    (step : stepAt c env m src = some n) : DeadStays m n :=
  ((Inv.path path (Inv.start c)).step step).life.deadStays

/-- The entries a release queues name only objects whose life has ended. -/
theorem release_ended {walk : Owned → List ObjId} {p : Place} {qs : List Pending}
    (h : Kernel.release walk m s p = .ok (n, qs)) :
    DeadStays m n ∧ ∀ e ∈ qs, EndedEntry n e := by
  obtain ⟨calm, ends⟩ := calm_release h
  exact ⟨calm.life.deadStays, ends.ended⟩

/-- The entries the completion of an atomic statement queues name only
objects whose life has ended. -/
theorem complete_ended {os : List ObjId} {qs : List Pending}
    (h : completeStatement m s os = .ok (n, qs)) :
    DeadStays m n ∧ ∀ e ∈ qs, EndedEntry n e := by
  obtain ⟨calm, ends⟩ := calm_complete h
  exact ⟨calm.life.deadStays, ends.ended⟩

/-- The entries a close queues name only objects whose life has ended. -/
theorem close_ended {w : List ObjId} {p d : Place} {qs : List Pending}
    (h : close m s w p d = .ok (n, qs)) :
    DeadStays m n ∧ ∀ e ∈ qs, EndedEntry n e := by
  obtain ⟨calm, ends⟩ := calm_close h
  exact ⟨calm.life.deadStays, ends.ended⟩

/-- The entries an end of life that a strand owes queues name only objects
whose life has ended. -/
theorem endOfLife_ended (inv : Inv m) {x : Strand P}
    (hx : x ∈ m.strands) {o : ObjId} {r : Option Place} {rest : List Pending}
    (hp : x.pending = Pending.endOfLife o r :: rest) {qs : List Pending}
    (h : Kernel.endOfLife m s o r = .ok (n, qs)) :
    DeadStays m n ∧ ∀ e ∈ qs, EndedEntry n e := by
  have zero : Zero m o :=
    inv.owes x hx (.endOfLife o r) (by rw [hp]; exact List.mem_cons_self)
  obtain ⟨_, life, ends⟩ := end_life zero h
  exact ⟨life.deadStays, ends.ended⟩

/-! ### The entries a step queues -/

/-- What an entry that strand `t` owes comes from, where `t` did not owe it at
the machine `a` the step is taken from: an end of life, of an object that had
a handle at `a` or no record; a release, of a place the strand's own writes
admit while it runs, or of the root of an object whose end of life the strand owed. -/
def NewEntry (a : Machine P) (t : Strand P) : Pending → Prop
  | .endOfLife i _ => ¬ Zero a i
  | .release p _ => (t.completed = false ∧ ({ kind := .consume, place := p } : Access).admitted t.writes = true) ∨
      ∃ x ∈ a.strands, x.id = t.id ∧ ∃ i r, Pending.endOfLife i r ∈ x.pending ∧
        ∃ kind : ObjKind, p.root = kind.root i
  | .drop _ => True

/-- Each entry a strand owes after a step it owed before, or is new
(`NewEntry`). -/
theorem newEntries {src : StepSource} (path : Reaches c env (Machine.start c) m)
    (step : stepAt c env m src = some n) :
    ∀ t ∈ n.strands, ∀ q ∈ t.pending, (∃ x ∈ m.strands, x.id = t.id ∧ q ∈ x.pending) ∨ NewEntry m t q := by
  intro t ht q hq
  refine ((Inv.path path (Inv.start c)).queued step t ht q hq).imp_right fun new => ?_
  cases q with
  | release p w =>
    rcases new with own | ⟨x, mem, same, o, r, rest, ob, owes, _, rfl⟩
    · exact .inl own
    · exact .inr ⟨x, mem, same, o, r, by rw [owes]; exact List.mem_cons_self, ob.kind, rfl⟩
  | endOfLife o r => exact new
  | drop act => exact trivial

end Export

end OtherStep

open OtherStep

/-- A surviving strand outside the stepping origin retains its entire
subtree of counters. A retry resets only the saved origin and children
above the saved starting ordinal. -/
private theorem countsBelow {C P : Type} [Code C P] {c : C} {env : Env}
    {last m n : Machine P} {src : StepSource} {y : StrandId} {st : Strand P}
    (reached : Reaches c env (Machine.start c) m) (state : Lineage.State c env last m)
    (step : stepAt c env m src = some n) (current : m.strand? y = some st)
    (kept : n.strand? y = some st) (outside : ¬ y <+: m.originOf src.concerns)
    (o : StrandId) (pre : y <+: o) : n.counts o = m.counts o := by
  have ne : o ≠ m.originOf src.concerns := fun eq => outside (eq ▸ pre)
  cases FrameStep.stepAt_rel (FrameStep.inv_reaches reached (FrameStep.inv_start c)) step with
  | ordinary rel => exact rel.counts o ne
  | @retry u x t g rel found attempt id _ _ _ _ ready origins =>
    obtain ⟨_, saved⟩ := reached.savedCaller x (List.mem_of_find?_eq_some found) g attempt
    obtain ⟨f, fs, stack, _, origin⟩ := saved.head
    have mem : g.origin ∈ x.frames.tail.map Frame.origin := by
      rw [← origins, stack, origin]
      exact List.mem_cons_self
    obtain ⟨p, hp, eq⟩ := List.mem_map.mp mem
    have owner := ((state.get found).stack.frame p (List.mem_of_mem_tail hp)).owner
    rw [eq] at owner
    have away : ¬ y <+: g.origin := by
      intro under
      exact outside (Lineage.chain (owner.longest y ⟨_, current⟩ under) (by
        unfold Machine.originOf
        rw [found]
        exact (state.get found).owner.under))
    have diff : y ≠ t.id := fun e => away (by
      rw [e, id]
      have sub := owner.under
      rw [StepWalk.found_id found] at sub
      exact sub)
    have safe : g.child y ≠ true := by
      intro hit
      rw [FrameStep.strand?_setStrand_other _ diff, StepWalk.strand_retire, ite_eq_left hit] at kept
      cases kept
    have untouched : g.child o ≠ true := by
      intro hit
      obtain ⟨i, bound, sub⟩ := (StepWalk.child_iff g o).mp hit
      by_cases le : y.length ≤ g.origin.length
      · exact away (Lineage.shorter pre ((List.prefix_append _ [i]).trans sub) le)
      · exact safe ((StepWalk.child_iff g y).mpr ⟨i, bound,
          Lineage.shorter sub pre (by simp; omega)⟩)
    change (g.retire u).counts o = _
    rw [StepWalk.counts_retire, ite_eq_right untouched, ite_eq_right (show o ≠ g.origin from
      fun e => away (e ▸ pre)), rel.counts o ne]

/-- A step that is not of a taken member, by a strand that has not completed,
keeps its positions or removes a completed member with no pending work. -/
theorem memberKept {C P : Type} [Code C P] {c : C} {env : Env} {last m next : Machine P} {src : StepSource}
    {y : StrandId} {k : MemberKey} {st x : Strand P} (reached : Reaches c env (Machine.start c) m)
    (counted : HandlesCountedIn m) (state : Lineage.State c env last m) (h : stepAt c env m src = some next)
    (hx : m.strand? src.concerns = some x) (active : x.completed = false) (mem : (y, k) ∈ m.members)
    (taken : k.taken = true) (notY : src.concerns ≠ y) (current : m.strand? y = some st) :
    (next.strand? y = some st ∧
      ∀ start n, MemberPosition c env m y k st start n → MemberPosition c env next y k st start n) ∨
    ((y, k) ∉ next.members ∧ next.strand? y = none ∧ st.completed = true ∧ st.pending = []) := by
  have records := frameRecords C P c env m next src reached h
  by_cases same : next.strand? y = m.strand? y
  case neg =>
    rcases records.other (Ne.symm notY) same with ⟨missing, _⟩ | ⟨gone, z, old, _, done_, empty⟩
    · rw [current] at missing
      cases missing
    · cases Option.some.inj (old.symm.trans current)
      refine .inr ⟨?_, gone, done_, empty⟩
      rcases records with rel | ⟨u, x, t, g, rel, _, _, _, id, _, _, _, _, rfl⟩
      · exact absurd (rel.1 y (Ne.symm notY) same).1 (by rw [current]; simp)
      intro present
      have outside := (List.mem_filter.mp (show (y, k) ∈ u.members.filter
        (fun e => !g.child e.1) from present)).2
      have free : g.child y = false := by simpa using outside
      have diff : y ≠ t.id := by rw [id]; exact Ne.symm notY
      rw [FrameStep.strand?_setStrand_other _ diff, StepWalk.strand_retire, free, ite_eq_right (by decide : ¬ false = true)] at gone
      have changed : u.strand? y ≠ m.strand? y := by rw [gone, current]; simp
      rw [(rel.1 y (Ne.symm notY) changed).1] at current
      cases current
  have kept := same.trans current
  refine .inl ⟨kept, ?_⟩
  intro start n pos
  obtain ⟨b, a, past, launch, path, fresh, member, chosen⟩ := pos.birth
  obtain ⟨t, solo, ctrl, agree⟩ := pos.control
  obtain ⟨frames, done, reach, pending, head, run, rest⟩ := ctrl
  have outside := origin_outside state mem taken current run hx active notY
  have inv := Inv.path reached (Inv.start c)
  have rel := inv.step h
  have held : st.completed = false → ∀ i ∈ st.writes, ∀ a, m.obj? i = some a →
      a.live = true → a.handles ≠ 0 := by
    intro running i hi a ha alive zero
    have holding : i ∈ st.reach.holding := by
      unfold Strand.writes StrandReach.writeHolding at hi
      split at hi <;> first | contradiction | exact List.mem_of_mem_take hi
    obtain ⟨z, hz, _, holds⟩ := state.holder (Lineage.lookupSelf current) running i holding
    have counted := counted i a ha alive
    have inFilter : z ∈ m.strands.filter (fun st => st.holding.contains i || st.mode.begun i) :=
      List.mem_filter.mpr ⟨hz, by simp [holds]⟩
    have positive := List.length_pos_of_mem inFilter
    unfold handlesHeld at counted
    omega
  refine ⟨⟨b, a, past, launch, path.tail h, fresh, member, chosen⟩, pos.alone, kept, pos.id,
    ?_, ?_, t, solo, ⟨frames, done, reach, ?_, head, run, rest⟩, ?_⟩
  · intro o pre
    exact (countsBelow reached state h current kept outside o pre).trans (pos.counts o pre)
  · apply Classical.byContradiction
    intro gone
    have absent := (records.retiredKey mem gone).2
    rw [kept] at absent
    contradiction
  · exact (filter_kept rel.life inv.dead (inv.owes st (List.mem_of_find?_eq_some current)) held).trans
      pending
  · intro p retained stable
    have last := stable m next src path h (.refl _) outside
    have old := agree p (retained_back rel.life retained) (fun u v i first step suffix =>
      stable u v i first step (suffix.tail h))
    exact ⟨last.1.symm.trans old.1, fun q cover =>
      (last.2 q cover).symm.trans (old.2 q cover)⟩

/-- The other-step law with explicit evidence of retirement. A waiting
starter or any other unfinished member must take the first branch. -/
def MemberOtherStepCases : Prop :=
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (T : CellDomain) (m next : Machine P) (src : StepSource),
    MemberFacts c env J V den T m → MemberFacts c env J V den T next →
    m.ended = none → next.ended = none → stepAt c env m src = some next →
    ∀ y k st, (y, k) ∈ m.members → k.taken = true →
      StepSource.strand y ≠ src → m.strand? y = some st →
      (next.strand? y = some st ∧
      ∀ start n, MemberPosition c env m y k st start n → MemberPosition c env next y k st start n) ∨
      ((y, k) ∉ next.members ∧ next.strand? y = none ∧ st.completed = true ∧ st.pending = [])

theorem memberOtherSteps : MemberOtherStepCases := by
  intro C P Q code c env J V den T m next src before after live still h y k st mem taken ne current
  have state := (Lineage.trackedPrefix (n := m) after.faithful.stayLocal after.faithful.sites
    after.permitted still ⟨before.reached, .step _ _ _ src h (.refl _)⟩).state
  have source : Lineage.Active m src.concerns := by
    cases src with
    | strand s =>
      obtain ⟨t, rfl, turn⟩ := Lineage.turnOfStep (s := s) state before.reached h (.refl _)
      exact ⟨t, turn.get, turn.live⟩
    | host s =>
      obtain ⟨t, get, ready, _⟩ := (Lineage.production (s := s) after.faithful.stayLocal
        state before.reached h (.refl _)).stepping
      exact ⟨t, get, ready⟩
    | terminate =>
      simp only [stepAt] at h
      split at h <;> try contradiction
      unfold terminateStep at h
      split at h <;> try contradiction
      split at h <;> try contradiction
      cases h
      cases still
  obtain ⟨x, hx, active⟩ := source
  exact memberKept before.reached (before.faithful.counted m ⟨before.reached, .refl _⟩) state h hx active mem
    taken (concerns_ne state h still mem taken ne) current

/-! ## At a machine of a run -/

section
variable {C P Ty : Type} [Code C P] {R : SeqRun C P Ty} {m m' : Machine P}

theorem SeqRun.At.owes (h : R.At m) : OtherStep.Inv m :=
  h.invariant OtherStep.Inv (OtherStep.Inv.start R.code) fun _ _ _ here old goes => (old.goes (here.steps goes)).next

theorem SeqRun.At.deadStays {src : StepSource} (h : R.At m) (goes : R.Goes m src m') : OtherStep.DeadStays m m' :=
  (h.owes.goes (h.steps goes)).life.deadStays

end

end Kernel
