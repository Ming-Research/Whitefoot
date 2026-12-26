import Whitefoot.ConcurrencyProof.ObjectRoots
import Whitefoot.ConcurrencyProof.ReplayOwed
import Whitefoot.OwnProofs.HandleCount

/-! # What the machine's part of a step does to an object's frozen root and word

After a step's row, or where it has none, the rest of the step writes no
frozen root and no word but at a creation, which gives the object its kind,
its walk and its value together, and queues no release of such a root. `Keeps`
says so of one operation and `Follow` of the operations a step has composed so
far; `control` and `idle` give `Follow` of a whole step from the machine its
row leaves. A step a strand owes is not covered: an end of life queues the
release of the root and that release empties it (`CleanupOwned.lean`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine for part L12's premises on handles.
-/

namespace Kernel
namespace RootChanges

open ObjectPlaces (Target)

variable {C P : Type} {o : ObjId} {a m n u : Machine P} {y : StrandId} {hs : List ObjId}
  {ps qs : List Pending} {Made : ObjKind → (Owned → List ObjId) → Owned → Prop}

/-- The machine records object `x` with kind `k`. -/
def KindIs (m : Machine P) (x : ObjId) (k : ObjKind) : Prop := ∃ ob, m.obj? x = some ob ∧ ob.kind = k

theorem target_root {k : ObjKind} (ne : k ≠ .shared) : Target o (k.root o) := by
  cases k
  · exact absurd rfl ne
  · exact .inl rfl
  · exact .inr rfl

/-- Steps owed that release neither root of `o`, and whose ends of life give a
state to a close only for a shared object. -/
structure Fair (o : ObjId) (m : Machine P) (ps : List Pending) : Prop where
  other : ∀ p w, Pending.release p w ∈ ps → ¬ Target o p.root
  close : ∀ x d, Pending.endOfLife x (some d) ∈ ps → KindIs m x .shared

theorem Fair.nil (m : Machine P) : Fair o m [] :=
  ⟨fun _ _ mem => absurd mem List.not_mem_nil, fun _ _ mem => absurd mem List.not_mem_nil⟩

theorem Fair.append (h : Fair o m ps) (g : Fair o m qs) : Fair o m (ps ++ qs) :=
  ⟨fun p w mem => (List.mem_append.mp mem).elim (h.other p w) (g.other p w),
    fun x d mem => (List.mem_append.mp mem).elim (h.close x d) (g.close x d)⟩

/-- What every operation but a step owed keeps: each object's kind, the count
of creations, and each strand's owed steps, where a new queue is fair. -/
structure Base (o : ObjId) (m n : Machine P) : Prop where
  kinds : ∀ x k, KindIs m x k → KindIs n x k
  count : (m.counts o.1).creations ≤ (n.counts o.1).creations
  queue : ∀ t ∈ n.strands, (∃ t₀ ∈ m.strands, t₀.id = t.id ∧ t₀.pending = t.pending) ∨ Fair o n t.pending

theorem Fair.later (h : Fair o m ps) (g : Base o m n) : Fair o n ps :=
  ⟨h.other, fun x d mem => g.kinds x _ (h.close x d mem)⟩

theorem Base.trans (h : Base o a m) (g : Base o m n) : Base o a n := by
  refine ⟨fun x k q => g.kinds x k (h.kinds x k q), Nat.le_trans h.count g.count, fun t ht => ?_⟩
  rcases g.queue t ht with ⟨t₁, mem, id, owed⟩ | fair
  · rcases h.queue t₁ mem with ⟨t₀, mem₀, id₀, owed₀⟩ | fair
    · exact .inl ⟨t₀, mem₀, id₀.trans id, owed₀.trans owed⟩
    · rw [← owed]
      exact .inr (fair.later g)
  · exact .inr fair

/-- An operation that leaves the frozen root, the word and the walk of `o`
and creates no object `o`. -/
structure Keeps (o : ObjId) (m n : Machine P) : Prop extends Base o m n where
  root : ∀ r, Target o r → n.store.root? r = m.store.root? r
  walk : n.walk? o = m.walk? o
  absent : m.obj? o = none → n.obj? o = none

theorem Keeps.trans (h : Keeps o a m) (g : Keeps o m n) : Keeps o a n :=
  ⟨h.toBase.trans g.toBase, fun r t => (g.root r t).trans (h.root r t), g.walk.trans h.walk,
    fun e => g.absent (h.absent e)⟩

/-- An operation on the parts of the machine other than objects and walks. -/
theorem Keeps.of (root : ∀ r, Target o r → n.store.root? r = m.store.root? r) (walks : n.walks = m.walks)
    (objects : n.objects = m.objects) (count : (m.counts o.1).creations ≤ (n.counts o.1).creations)
    (strands : ∀ t ∈ n.strands, t ∈ m.strands ∨ t.pending = []) : Keeps o m n := by
  have look : ∀ x, n.obj? x = m.obj? x := fun x => by
    unfold Machine.obj?
    rw [objects]
  refine ⟨⟨?_, count, fun t ht => ?_⟩, root, ?_, fun h => (look o).trans h⟩
  · rintro x k ⟨ob, h, e⟩
    exact ⟨ob, (look x).trans h, e⟩
  · rcases strands t ht with old | new
    · exact .inl ⟨t, old, rfl, rfl⟩
    · rw [new]
      exact .inr (.nil _)
  · unfold Machine.walk?
    rw [walks]

theorem Keeps.refl (m : Machine P) : Keeps o m m :=
  .of (fun _ _ => rfl) rfl rfl (Nat.le_refl _) fun _ h => .inl h

theorem Keeps.emit (m : Machine P) (y : StrandId) (ks : List EvKind) : Keeps o m (m.emit y ks) := by
  refine .of (fun _ _ => by rw [Machine.emit_store]) (ReplayOwed.emit_walks _ _ _)
    (ReplayOwed.emit_objects _ _ _) ?_ fun t ht => ?_
  · rw [StepWalk.counts_emit]
    exact Nat.le_refl _
  · rw [Machine.emit_strands] at ht
    exact .inl ht

theorem Keeps.emitted (h : Keeps o m n) (y : StrandId) (ks : List EvKind) : Keeps o m (n.emit y ks) :=
  h.trans (.emit n y ks)

theorem Keeps.store {t : Store} (root : ∀ r, Target o r → t.root? r = m.store.root? r) :
    Keeps o m { m with store := t } :=
  .of root rfl rfl (Nat.le_refl _) fun _ h => .inl h

theorem root_put {s t : Store} {p : Place} {w : Option Held} {r : Root} (put : s.put p w = some t)
    (ne : r ≠ p.root) : t.root? r = s.root? r := by
  obtain ⟨v, eq, _⟩ := HandleCount.put_root_value put
  rw [eq]
  exact Store.root?_setRoot_other _ _ ne

theorem Keeps.write {p : Place} {v : Held} (ok : lifecycleWrite m y hs p v = .ok n) : Keeps o m n := by
  simp only [lifecycleWrite] at ok
  split at ok <;> try contradiction
  rename_i store adm put
  cases ok
  exact (Keeps.store fun r target => root_put put
    (target.other (Bool.and_eq_true_iff.mp adm).2 (by simp) rfl)).trans (.emit _ _ _)

theorem Keeps.pairs {ws : List (Place × Held)} (ok : writePairs m y hs ws = .ok n) : Keeps o m n := by
  induction ws generalizing m with
  | nil =>
    simp only [writePairs] at ok
    cases ok
    exact .refl _
  | cons pair ws ih =>
    obtain ⟨p, v⟩ := pair
    simp only [writePairs] at ok
    split at ok <;> try contradiction
    rename_i first
    exact (Keeps.write first).trans (ih ok)

theorem Keeps.object {x : ObjId} {ob v : Obj} (found : m.obj? x = some ob) (kind : v.kind = ob.kind) :
    Keeps o m (m.setObj x v) := by
  refine ⟨⟨?_, Nat.le_refl _, fun t h => .inl ⟨t, h, rfl, rfl⟩⟩, fun _ _ => rfl, rfl, fun h => ?_⟩
  · rintro z k ⟨b, h, e⟩
    by_cases eq : z = x
    · subst eq
      rw [found] at h
      cases h
      exact ⟨v, by rw [ReplayOwed.obj_set, found]; simp, kind.trans e⟩
    · exact ⟨b, by rw [ReplayOwed.obj_set, h]; simp [eq], e⟩
  · rw [ReplayOwed.obj_set, h]
    rfl

theorem Keeps.claims : ∀ (accs : List Access) (m : Machine P), Keeps o m (m.noteClaims accs)
  | [], m => .refl m
  | a :: as, m => by
    have rest := Keeps.claims as
    unfold Machine.noteClaims at rest ⊢
    rw [List.foldl_cons]
    refine Keeps.trans ?_ (rest _)
    split
    · split
      · rename_i found
        exact .object found (by rfl)
      · exact .refl _
    · exact .refl _

theorem Keeps.handle {x : ObjId} {d : Option Place} (ok : endHandle m y x d = .ok (n, ps)) :
    Keeps o m n ∧ Fair o n ps := by
  simp only [endHandle] at ok
  split at ok <;> try contradiction
  rename_i ob found
  split at ok <;> try contradiction
  have keep : Keeps o m ((m.setObj x { ob with handles := ob.handles - 1, ended := ob.ended + 1 }).emit y
      [.handleEnd x]) := Keeps.emitted
        (Keeps.object found (v := { ob with handles := ob.handles - 1, ended := ob.ended + 1 }) rfl) _ _
  split at ok
  · cases ok
    refine ⟨keep, fun p w mem => ?_, fun z e mem => ?_⟩
    · cases List.mem_singleton.mp mem
    · have eq := List.mem_singleton.mp mem
      injection eq with same dest
      subst same
      split at dest
      · rename_i shared
        exact keep.kinds _ _ ⟨ob, found, beq_iff_eq.mp shared⟩
      · cases dest
  · cases ok
    exact ⟨keep, .nil _⟩

theorem Keeps.handles : ∀ {os : List ObjId} {m n : Machine P} {ps : List Pending},
    endHandles m y os = .ok (n, ps) → Keeps o m n ∧ Fair o n ps
  | [], _, _, _, ok => by
    cases ok
    exact ⟨.refl _, .nil _⟩
  | x :: os, m, n, ps, ok => by
    rw [endHandles] at ok
    split at ok
    · cases ok
    · rename_i m₁ p₁ first
      split at ok
      · cases ok
      · rename_i m₂ p₂ rest
        cases ok
        obtain ⟨k₁, f₁⟩ := Keeps.handle (o := o) first
        obtain ⟨k₂, f₂⟩ := Keeps.handles rest
        exact ⟨k₁.trans k₂, (f₁.later k₂.toBase).append f₂⟩

theorem Keeps.complete : ∀ {os : List ObjId} {m n : Machine P} {ps : List Pending},
    completeStatement m y os = .ok (n, ps) → Keeps o m n ∧ Fair o n ps
  | [], _, _, _, ok => by
    cases ok
    exact ⟨.refl _, .nil _⟩
  | x :: os, m, n, ps, ok => by
    rw [completeStatement] at ok
    split at ok
    · cases ok
    · rename_i m₁ p₁ first
      split at ok
      · cases ok
      · rename_i m₂ p₂ rest
        cases ok
        obtain ⟨k₁, f₁⟩ := Keeps.handle (o := o) first
        obtain ⟨k₂, f₂⟩ := Keeps.complete rest
        exact ⟨((Keeps.emit _ _ _).trans k₁).trans k₂, (f₁.later k₂.toBase).append f₂⟩

theorem Keeps.begin {x : ObjId} (ok : beginStatement m y x = .ok n) : Keeps o m n := by
  unfold beginStatement at ok
  split at ok <;> try contradiction
  rename_i ob found
  split at ok <;> try contradiction
  cases ok
  exact Keeps.emitted (Keeps.object found (v := { ob with handles := ob.handles + 1 }) rfl) _ _

theorem Keeps.share {x : ObjId} {p : Place} (ok : Kernel.share m y hs x p = .ok n) : Keeps o m n := by
  unfold Kernel.share at ok
  split at ok <;> try contradiction
  rename_i ob found
  split at ok <;> try contradiction
  exact ((Keeps.object found (v := { ob with handles := ob.handles + 1 }) rfl).trans (.emit _ _ _)).trans
    (.write ok)

theorem Keeps.close {h d : Place} (ok : Kernel.close m y hs h d = .ok (n, ps)) :
    Keeps o m n ∧ Fair o n ps := by
  simp only [Kernel.close] at ok
  split at ok <;> try contradiction
  rename_i x store adm _ _ put
  have first : Keeps o m { m with store } := .store fun r target => root_put put
    (target.other (Bool.and_eq_true_iff.mp adm).2 (by simp) rfl)
  obtain ⟨keep, fair⟩ := Keeps.handle (o := o) ok
  exact ⟨(first.trans (.emit _ _ _)).trans keep, fair⟩

theorem Keeps.reduce {r : StrandReach} {acts : List ActId} {i : Nat} {cells : List Cell}
    (ok : reduceCells m y r acts i cells = .ok n) : Keeps o m n := by
  induction cells generalizing m i with
  | nil =>
    simp only [reduceCells] at ok
    cases ok
    exact .refl _
  | cons cl cells ih =>
    rw [reduceCells] at ok
    split at ok <;> try contradiction
    rename_i first
    refine Keeps.trans ?_ (ih ok)
    simp only [reduceCell] at first
    split at first
    · split at first <;> try contradiction
      split at first <;> try contradiction
      exact (Keeps.emit _ _ _).trans (.write first)
    · split at first
      · exact (Keeps.emit _ _ _).trans (.write first)
      · cases first
        exact .emit _ _ _

theorem Keeps.results {r : StrandReach} {ids : List StrandId} (ok : joinResults m y r ids = .ok n) :
    Keeps o m n := by
  induction ids generalizing m with
  | nil =>
    simp only [joinResults] at ok
    cases ok
    exact .refl _
  | cons id rest ih =>
    rw [joinResults] at ok
    split at ok <;> try exact ih ok
    split at ok <;> try contradiction
    · split at ok <;> try contradiction
      rename_i first
      exact (Keeps.write first).trans (ih ok)
    · exact ih ok

theorem Keeps.counts {x : StrandId} {k : Counts} (le : (m.counts x).creations ≤ k.creations) :
    Keeps o m (m.setCounts x k) := by
  refine .of (fun _ _ => rfl) rfl rfl ?_ fun _ h => .inl h
  by_cases eq : o.1 = x
  · rw [eq, StepWalk.counts_setCounts]
    exact le
  · rw [StepWalk.counts_setCounts_other m k eq]
    exact Nat.le_refl _

theorem Keeps.counted (h : Keeps o m n) {x : StrandId} {k : Counts} (le : (n.counts x).creations ≤ k.creations) :
    Keeps o m (n.setCounts x k) :=
  h.trans (.counts le)

theorem root_bind {r : Root} (target : Target o r) (s : Store) (act : ActId) (args : List (String × Held)) :
    (bindArgs s act args).root? r = s.root? r :=
  ObjectPlaces.bindRoot (.inl target) s act args

theorem Keeps.launch (y z : StrandId) (site : Nat) (cells : List Cell) (r : StrandReach) :
    ∀ (entries : List (P × List (String × Held))) (m : Machine P) (i : Nat),
      Keeps o m (startMembers m y z site cells r i entries).1
  | [], m, _ => .refl m
  | (entry, args) :: rest, m, i => by
    rw [startMembers_cons]
    refine Keeps.trans ?_ (Keeps.launch y z site cells r rest _ (i + 1))
    unfold startNext startBase
    refine Keeps.emitted ?_ _ _
    refine Keeps.counted ?_ (Nat.le_refl _)
    refine Keeps.of (fun r t => ?_) rfl rfl (Nat.le_refl _) fun t ht => ?_
    · exact root_bind t _ _ _
    · rcases List.mem_append.mp ht with old | new
      · exact .inl old
      · rw [List.mem_singleton.mp new]
        exact .inr rfl

theorem Keeps.inOrder (z : StrandId) (site : Nat) :
    ∀ (entries : List (P × List (String × Held))) (m : Machine P) (i : Nat),
      Keeps o m (inOrderMembers m z site i entries).1
  | [], m, _ => .refl m
  | (entry, args) :: rest, m, i => by
    rw [inOrderMembers_cons]
    refine Keeps.trans ?_ (Keeps.inOrder z site rest _ (i + 1))
    unfold inOrderNext
    refine Keeps.counted ?_ (Nat.le_refl _)
    exact Keeps.of (fun r t => root_bind t _ _ _) rfl rfl (Nat.le_refl _) fun _ h => .inl h

/-- The stepping strand's new record, whose owed steps are fair. -/
theorem Keeps.queued {st : Strand P} (fair : Fair o m st.pending) : Keeps o m (m.setStrand st) := by
  refine ⟨⟨fun _ _ h => h, Nat.le_refl _, fun t ht => ?_⟩, fun _ _ => rfl, rfl, fun h => h⟩
  obtain ⟨z, hz, eq⟩ := List.mem_map.mp ht
  split at eq
  · subst eq
    exact .inr ⟨fair.other, fair.close⟩
  · subst eq
    exact .inl ⟨z, hz, rfl, rfl⟩

theorem fair_admitted {st : Strand P} (quiet : NoLifeOwed st.pending) (adm : ReleasesAdmitted st) :
    Fair o m st.pending :=
  ⟨fun p w mem target => target.other (a := { kind := .consume, place := p }) (adm p w mem).2 (by simp) rfl rfl,
    fun x d mem => absurd mem (quiet x (some d))⟩

/-! ## A creation -/

/-- The machine a creation writes the new object's handle in. -/
def added (m : Machine P) (id : ObjId) (k : ObjKind) (w : Owned → List ObjId) (v : Owned) : Machine P :=
  { m with store := m.store.setRoot (k.root id) (some (.owned v)),
           objects := m.objects ++ [(id, { kind := k, handles := 1 })],
           walks := m.walks ++ [(id, w)] }

section
variable {id : ObjId} {k : ObjKind} {w : Owned → List ObjId} {v : Owned} {p : Place}

theorem create_after (ok : Kernel.create m y hs id k w v p = .ok n) : Keeps o (added m id k w v) n := by
  have write : lifecycleWrite ((added m id k w v).emit y
      [.create id, .access { kind := .write, place := ⟨k.root id, []⟩ }]) y hs p (.owned (.handle id)) = .ok n := ok
  exact (Keeps.emit _ _ _).trans (.write write)

theorem added_old {x : ObjId} {ob : Obj} (h : m.obj? x = some ob) : (added m id k w v).obj? x = some ob := by
  unfold Machine.obj? at h ⊢
  obtain ⟨e, found, eq⟩ := Option.map_eq_some_iff.mp h
  show ((m.objects ++ [(id, _)]).find? _).map _ = _
  rw [FrameStep.find?_append_some found]
  exact congrArg some eq

theorem added_kinds {x : ObjId} {q : ObjKind} (h : KindIs m x q) : KindIs (added m id k w v) x q := by
  obtain ⟨ob, look, e⟩ := h
  exact ⟨ob, added_old look, e⟩

theorem added_none {x : ObjId} (ne : x ≠ id) (h : m.obj? x = none) : (added m id k w v).obj? x = none := by
  unfold Machine.obj? at h ⊢
  have found := Option.map_eq_none_iff.mp h
  show ((m.objects ++ [(id, _)]).find? _).map _ = _
  rw [FrameStep.find?_append_none found]
  simp [Ne.symm ne]

theorem added_self (h : m.obj? id = none) : KindIs (added m id k w v) id k := by
  unfold Machine.obj? at h
  have found := Option.map_eq_none_iff.mp h
  refine ⟨{ kind := k, handles := 1 }, ?_, rfl⟩
  show ((m.objects ++ [(id, _)]).find? _).map _ = _
  rw [FrameStep.find?_append_none found]
  simp

theorem added_walk (h : m.walk? id = none) : (added m id k w v).walk? id = some w := by
  unfold Machine.walk? at h
  have found := Option.map_eq_none_iff.mp h
  show ((m.walks ++ [(id, _)]).find? _).map _ = _
  rw [FrameStep.find?_append_none found]
  simp

theorem added_walk_other {x : ObjId} (ne : x ≠ id) : (added m id k w v).walk? x = m.walk? x := by
  unfold Machine.walk?
  show ((m.walks ++ [(id, _)]).find? _).map _ = _
  cases found : m.walks.find? (·.1 == x) with
  | some e => rw [FrameStep.find?_append_some found]
  | none =>
    rw [FrameStep.find?_append_none found]
    simp [Ne.symm ne]

theorem Keeps.create (ne : o ≠ id) (ok : Kernel.create m y hs id k w v p = .ok n) : Keeps o m n := by
  refine Keeps.trans ⟨⟨fun _ _ h => added_kinds h, Nat.le_refl _, fun t h => .inl ⟨t, h, rfl, rfl⟩⟩,
    fun r target => ?_, added_walk_other ne, added_none ne⟩ (create_after ok)
  exact Store.root?_setRoot_other _ _ fun eq => ne (target.identity eq)

end

/-! ## The operations a step composes -/

/-- From `a` to `m`, where `a` is the machine a step's row leaves: the roots
and the walk of an object `a` records are the same, and `o` is new only by a
creation `Made` allows, which gave its kind, its walk and the value of its
root. -/
structure Follow (Made : ObjKind → (Owned → List ObjId) → Owned → Prop) (o : ObjId)
    (a m : Machine P) : Prop where
  low : m.obj? o ≠ none → o.2 < (m.counts o.1).creations
  bare : m.obj? o = none → m.walk? o = none
  base : Base o a m
  old : a.obj? o ≠ none → (∀ r, Target o r → m.store.root? r = a.store.root? r) ∧ m.walk? o = a.walk? o
  new : a.obj? o = none →
    (m.obj? o = none ∧ ∀ r, Target o r → m.store.root? r = a.store.root? r) ∨
      ∃ k w v, Made k w v ∧ KindIs m o k ∧ m.walk? o = some w ∧
        (k ≠ .shared → m.store.root? (k.root o) = some (.owned v)) ∧
        ∀ r, Target o r → r ≠ k.root o → m.store.root? r = a.store.root? r

theorem Follow.refl (low : a.obj? o ≠ none → o.2 < (a.counts o.1).creations)
    (bare : a.obj? o = none → a.walk? o = none) : Follow Made o a a :=
  ⟨low, bare, (Keeps.refl a).toBase, fun _ => ⟨fun _ _ => rfl, rfl⟩, fun h => .inl ⟨h, fun _ _ => rfl⟩⟩

theorem Follow.keep (h : Follow Made o a m) (g : Keeps o m n) : Follow Made o a n := by
  refine ⟨fun here => ?_, fun gone => ?_, h.base.trans g.toBase, fun old => ?_, fun fresh => ?_⟩
  · exact Nat.lt_of_lt_of_le (h.low fun e => here (g.absent e)) g.count
  · rw [g.walk]
    refine h.bare ?_
    cases look : m.obj? o with
    | none => rfl
    | some ob =>
      obtain ⟨b, hb, _⟩ := g.kinds o _ ⟨ob, look, rfl⟩
      rw [gone] at hb
      cases hb
  · obtain ⟨roots, walk⟩ := h.old old
    exact ⟨fun r t => (g.root r t).trans (roots r t), g.walk.trans walk⟩
  · rcases h.new fresh with ⟨gone, roots⟩ | ⟨k, w, v, made, kind, walk, root, others⟩
    · exact .inl ⟨g.absent gone, fun r t => (g.root r t).trans (roots r t)⟩
    · exact .inr ⟨k, w, v, made, g.kinds _ _ kind, g.walk.trans walk,
        fun ne => (g.root _ (target_root ne)).trans (root ne),
        fun r t ne => (g.root r t).trans (others r t ne)⟩

theorem Follow.create (h : Follow Made o a m) {z : StrandId} {k : ObjKind} {w : Owned → List ObjId}
    {v : Owned} {p : Place} (ok : Kernel.create m y hs (z, (m.counts z).creations) k w v p = .ok n)
    (made : Made k w v) :
    Follow Made o a (n.setCounts z { m.counts z with creations := (m.counts z).creations + 1 }) := by
  have upper : Keeps o n (n.setCounts z { m.counts z with creations := (m.counts z).creations + 1 }) := by
    refine .counts ?_
    rw [StepWalk.create_counts ok]
    exact Nat.le_succ _
  by_cases eq : o = (z, (m.counts z).creations)
  · subst eq
    have gone : m.obj? (z, (m.counts z).creations) = none := by
      cases look : m.obj? (z, (m.counts z).creations) with
      | none => rfl
      | some ob => exact absurd (h.low (by rw [look]; simp)) (Nat.lt_irrefl _)
    have start : a.obj? (z, (m.counts z).creations) = none := by
      cases look : a.obj? (z, (m.counts z).creations) with
      | none => rfl
      | some ob =>
        obtain ⟨b, hb, _⟩ := h.base.kinds _ _ ⟨ob, look, rfl⟩
        rw [gone] at hb
        cases hb
    have roots : ∀ r, Target (z, (m.counts z).creations) r → m.store.root? r = a.store.root? r := by
      rcases h.new start with ⟨_, roots⟩ | ⟨_, _, _, _, ⟨b, hb, _⟩, _⟩
      · exact roots
      · rw [gone] at hb
        cases hb
    have keep := (create_after (o := (z, (m.counts z).creations)) ok).trans upper
    have kind := keep.kinds _ _ (added_self (k := k) (w := w) (v := v) gone)
    refine ⟨fun _ => ?_, fun none_ => ?_, h.base.trans ⟨fun x q hx => keep.kinds x q (added_kinds hx), ?_, keep.queue⟩,
      fun old => absurd start old, fun _ => .inr ⟨k, w, v, made, kind, ?_, fun ne => ?_, fun r t ne => ?_⟩⟩
    · show (m.counts z).creations < _
      rw [StepWalk.counts_setCounts]
      exact Nat.lt_succ_self _
    · obtain ⟨b, hb, _⟩ := kind
      rw [none_] at hb
      cases hb
    · show (m.counts z).creations ≤ _
      rw [StepWalk.counts_setCounts]
      exact Nat.le_succ _
    · exact keep.walk.trans (added_walk (h.bare gone))
    · exact (keep.root _ (target_root ne)).trans (Store.root?_setRoot_self _ _ _)
    · exact ((keep.root r t).trans (Store.root?_setRoot_other _ _ ne)).trans (roots r t)
  · exact h.keep ((Keeps.create eq ok).trans upper)

/-- `Follow` is closed under every operation a step composes besides a row and
a step owed. -/
theorem walk [Code C P] (c : C) (env : Env) (s : StrandId)
    (made : ∀ f k w v dest next, FromRow c f (.create k w v dest next) → Made k w v) :
    ControlWalk c env s (Follow (P := P) Made o) where
  set := fun h _ _ quiet _ adm _ _ _ => h.keep (.queued (fair_admitted quiet adm))
  emit := fun h _ _ => h.keep (.emit _ _ _)
  ended := fun h => h.keep (.of (fun _ _ => rfl) rfl rfl (Nat.le_refl _) fun _ g => .inl g)
  drop := fun h _ _ => h.keep (.of (fun _ t => ObjectPlaces.dropRoot (.inl t) _ _) rfl rfl (Nat.le_refl _)
    fun _ g => .inl g)
  write := fun h ok _ => h.keep (.write ok)
  counts := fun h _ _ _ le => h.keep (.counts le)
  call := by
    intro a m y z args h _ _
    refine h.keep (Keeps.counted (Keeps.emitted (Keeps.store fun r t => root_bind t _ _ _) _ _) ?_)
    rw [StepWalk.counts_emit]
    exact Nat.le_refl _
  start := by
    intro a m y z entry args dest walk h _ _ _
    refine h.keep ?_
    refine Keeps.emitted ?_ _ _
    refine Keeps.counted ?_ (Nat.le_refl _)
    refine Keeps.of (fun r t => ?_) rfl rfl (Nat.le_refl _) fun t ht => ?_
    · exact root_bind t _ _ _
    · rcases List.mem_append.mp ht with old | new
      · exact .inl old
      · rw [List.mem_singleton.mp new]
        exact .inr rfl
  launch := fun h _ _ => h.keep (.launch _ _ _ _ _ _ _ _)
  inOrder := fun h _ _ => h.keep (.inOrder _ _ _ _ _)
  create := by
    rintro a m n y hs z k w v p h _ ok ⟨_, f, _, dest, next, _, _, row⟩ _ _
    exact h.create ok (made f k w v dest next row)
  share := fun h ok _ _ => h.keep (.share ok)
  close := fun h ok _ _ owed _ _ _ _ _ _ _ =>
    h.keep ((Keeps.close ok).1.trans (.queued (by rw [owed]; exact (Keeps.close ok).2)))
  begin := fun h ok _ => h.keep (.begin ok)
  complete := fun h ok _ _ owed _ _ _ _ _ =>
    h.keep ((Keeps.complete ok).1.trans (.queued (by rw [owed]; exact (Keeps.complete ok).2)))
  reduce := fun h ok _ => h.keep (.reduce ok)
  results := fun h ok _ => h.keep (.results ok)
  commit := fun h => h.keep (.of (fun _ _ => rfl) rfl rfl (Nat.le_refl _) fun _ g => .inl g)
  note := fun h => h.keep (.of (fun _ _ => rfl) rfl rfl (Nat.le_refl _) fun _ g => .inl g)

/-- Code with the same row at every point: a control walked over it is that
row's. -/
structure OneRow (P : Type) where
  point : P
  row : Row P

instance : Code (OneRow P) P where
  entry c := c.point
  rowAt c _ _ := c.row

/-- What control `ctl` of a row does after the row has left `a`. An object it
creates has the kind, walk and value `ctl` names. -/
theorem control {env : Env} {f : Frame P} {callers : List (Frame P)} {x st : Strand P} {s : StrandId}
    {ctl : Control P} {accs : List Access} {eff es : List Effect} (h : Follow (Made) o a a)
    (made : ∀ k w v dest next, ctl = .create k w v dest next → Made k w v)
    (look : a.strand? s = some x) (frames : x.frames = f :: callers) (owed : x.pending = [])
    (mode : x.mode = .run) (live : x.completed = false) (eq : st = { x with steps := x.steps + 1 })
    (ok : applyControl env a st f callers ctl accs eff = .next n es) : Follow Made o a n := by
  subst eq
  let c : OneRow P := ⟨f.point, .finish ctl⟩
  refine (walk (o := o) c env s ?_).controls h look frames ok (show x.id = s from StepWalk.found_id look) owed rfl ?_ rfl mode rfl
    ?_ live rfl rfl (fun _ => rfl) owed mode rfl
  · intro f k w v dest next row
    exact made k w v dest next (row (fun q => ctl = q) (.finish _ rfl))
  · simp only [Machine.originOf, look, Strand.origin, frames]
  · intro Q fin
    cases fin
    assumption

/-- The step of a strand that owes nothing and runs no row creates nothing. -/
theorem idle [Code C P] {c : C} {env : Env} {x : Strand P} {s : StrandId} {es : List Effect}
    (h : Follow (fun _ _ _ => False) o a a) (look : a.strand? s = some x) (owed : x.pending = [])
    (mode : x.mode ≠ .run) (raw : stepStrand c env a s = .next n es) :
    Follow (fun _ _ _ => False) o a n := by
  let c' : OneRow P := ⟨Code.entry c, .outside ""⟩
  have same : stepStrand c' env a s = .next n es := by
    obtain ⟨live, ⟨x', look', active⟩, room⟩ := stepStrand_next_shape raw
    cases look.symm.trans look'
    rw [← raw]
    simp only [stepStrand, live, look, active, room, owed, Bool.false_eq_true, ↓reduceIte]
    cases kind : x.mode with
    | run => exact absurd kind mode
    | joining | host | atomic => rfl
  refine (walk (o := o) c' env s ?_).modes h look owed mode same
  intro f k w v dest next row
  exact row (fun _ => False) (.outside _)

end RootChanges
end Kernel
