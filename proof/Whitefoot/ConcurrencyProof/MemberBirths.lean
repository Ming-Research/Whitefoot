module

public import Whitefoot.ConcurrencyLemmas
public import Whitefoot.ConcurrencyProof.FrameStep
public import Whitefoot.Reachability

/-! # The birth of a taken member

An origin reserves the next number for each context or member it starts,
including a member executed in order, so the next number is no strand's
yet (`ReachableWellFormed`). Only a taken site adds both a member key and
a strand. The walk over every kind of step (`StepWalk`) carries the old
keys up to retirement, and the freshness and initial record of each new taken member, to
the committed successor, where its solo comparison starts with no step
taken. The host's steps add no key, and the step at a taken launch adds
only taken keys.
-/

@[expose] public section


namespace Kernel
namespace Birth

variable {C P : Type} {a m n u : Machine P} {s o y : StrandId} {x : Strand P}

def ids (m : Machine P) := m.strands.map (·.id)
def starts (m : Machine P) (o : StrandId) := (m.counts o).started

/-- What an operation that adds no strand or member key and advances no
count of starts keeps. -/
def index (m : Machine P) := (m.strands, m.members, starts m)

def Bounded (m : Machine P) : Prop :=
  ∀ y ∈ ids m, y = [] ∨ ∃ o i, y = o ++ [i] ∧ i < starts m o

private theorem absent (h : y ∉ ids m) : m.strand? y = none := by
  apply List.find?_eq_none.mpr
  intro st hs
  have ne : st.id ≠ y := fun e => h (List.mem_map.mpr ⟨st, hs, e⟩)
  simp [ne]

private theorem fresh (h : Bounded m) (o : StrandId) : o ++ [starts m o] ∉ ids m := by
  intro mem
  rcases h _ mem with e | ⟨b, i, e, lt⟩
  · simp at e
  have rev := congrArg List.reverse e
  rw [List.reverse_append, List.reverse_append] at rev
  change starts m o :: o.reverse = i :: b.reverse at rev
  have rev := List.cons.inj rev
  have eq : o = b := by simpa using congrArg List.reverse rev.2
  subst b
  exact (Nat.ne_of_lt lt) rev.1.symm

private theorem present (hs : a.strand? s = some x) : s ∈ ids a :=
  List.mem_map.mpr ⟨x, List.mem_of_find?_eq_some hs, StepWalk.found_id hs⟩

private theorem lookup_append {extra : List (Strand P)} (found : m.strand? y = some x)
    (e : n.strands = m.strands ++ extra) : n.strand? y = some x := by
  unfold Machine.strand? at found ⊢
  simp [e, List.find?_append, found]

def Initial (m : Machine P) (y : StrandId) : Prop :=
  ∃ st, m.strand? y = some st ∧ st.id = y ∧ st.completed = false ∧
    st.pending = [] ∧ st.mode = .run ∧ st.member = true ∧ st.resultTo = none ∧ st.holding = [] ∧ st.windows = [] ∧
    ∃ g : Frame P, st.frames = [g] ∧ g.origin = y ∧ g.act.1 = y

/-- From the machine `a` a step starts at to a machine `m` the step has
built so far: the identities and keys of `a` stay, and each new taken key
names a strand that is not at `a` and has its initial record in `m`. -/
structure Kept (a m : Machine P) : Prop where
  bound : Bounded m
  grow : ∀ y ∈ ids a, y ∈ ids m
  old : ∀ p ∈ a.members, p ∈ m.members
  added : ∀ y k, (y, k) ∈ m.members → (y, k) ∉ a.members → k.taken = true →
    y ∉ ids a ∧ Initial m y

theorem Kept.refl (h : Bounded m) : Kept m m :=
  ⟨h, fun _ hy => hy, fun _ hp => hp, fun _ _ hp hn => (hn hp).elim⟩

theorem Kept.same (h : Kept a m) (e : index n = index m) : Kept a n := by
  simp only [index, Prod.mk.injEq] at e
  obtain ⟨strands, members, counts⟩ := e
  have eids : ids n = ids m := by simp only [ids, strands]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Bounded
    rw [eids, counts]
    exact h.bound
  · intro y hy
    rw [eids]
    exact h.grow y hy
  · intro p hp
    rw [members]
    exact h.old p hp
  · intro y k mem new tk
    rw [members] at mem
    obtain ⟨miss, st, found, rest⟩ := h.added y k mem new tk
    refine ⟨miss, st, ?_, rest⟩
    unfold Machine.strand? at found ⊢
    rw [strands]
    exact found

private theorem index_emit (m : Machine P) (s : StrandId) (ks : List EvKind) :
    index (m.emit s ks) = index m := by
  unfold Machine.emit
  split <;> rfl

private theorem origins_emit (m : Machine P) (s : StrandId) (ks : List EvKind) :
    (m.emit s ks).origins = m.origins := by
  unfold Machine.emit
  split <;> rfl

private theorem members_emit (m : Machine P) (s : StrandId) (ks : List EvKind) :
    (m.emit s ks).members = m.members := by
  unfold Machine.emit
  split <;> rfl

theorem Kept.emit (h : Kept a m) (s : StrandId) (ks : List EvKind) :
    Kept a (m.emit s ks) :=
  h.same (index_emit m s ks)

theorem Kept.store (h : Kept a m) (t : Store) : Kept a { m with store := t } :=
  h.same rfl

private theorem ids_set (m : Machine P) (st : Strand P) : ids (m.setStrand st) = ids m := by
  simp only [ids, Machine.setStrand, List.map_map]
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_apply]
  split
  · exact (beq_iff_eq.mp (by assumption : (x.id == st.id) = true)).symm
  · rfl

private theorem set_other (m : Machine P) (st : Strand P) (ne : y ≠ st.id) :
    (m.setStrand st).strand? y = m.strand? y := by
  simp only [Machine.strand?, Machine.setStrand]
  induction m.strands with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.find?, ih]
    by_cases e : x.id = st.id
    · have diff : (st.id == y) = false := by simp [Ne.symm ne]
      simp [e, diff]
    · simp [e]

/-- The record of a strand that was at `a` replaced. -/
theorem Kept.set (h : Kept a m) {st : Strand P} (present : st.id ∈ ids a) :
    Kept a (m.setStrand st) := by
  refine ⟨?_, ?_, h.old, ?_⟩
  · unfold Bounded
    rw [ids_set]
    exact h.bound
  · intro y hy
    rw [ids_set]
    exact h.grow y hy
  · intro y k mem new tk
    obtain ⟨miss, st', found, rest⟩ := h.added y k mem new tk
    exact ⟨miss, st', (set_other _ _ (fun eq => miss (by rw [eq]; exact present))).trans found, rest⟩

private theorem starts_set (m : Machine P) (o : StrandId) (c : Counts) (b : StrandId) :
    starts (m.setCounts o c) b = if o = b then c.started else starts m b := by
  by_cases e : o = b
  · subst b
    simp [starts, Machine.setCounts, Machine.counts]
  have skip : ∀ l : List (StrandId × Counts),
      (l.filter (·.1 != o)).find? (·.1 == b) = l.find? (·.1 == b) := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      by_cases eq : x.1 = o
      · have diff : (o == b) = false := by simp [e]
        simp [eq, diff, List.find?, ih]
      · simp [eq, List.find?, ih]
  simp [starts, Machine.setCounts, Machine.counts, e, skip]

/-- New counts of an origin that start no fewer strands. -/
theorem Kept.counts (h : Kept a m) (o : StrandId) (k : Counts)
    (le : (m.counts o).started ≤ k.started) : Kept a (m.setCounts o k) := by
  refine ⟨?_, h.grow, h.old, h.added⟩
  intro y hy
  rcases h.bound y hy with root | ⟨b, i, eq, lt⟩
  · exact .inl root
  refine .inr ⟨b, i, eq, ?_⟩
  rw [starts_set]
  split
  · rename_i same
    subst same
    exact Nat.lt_of_lt_of_le lt le
  · exact lt

/-- Advancing an origin also reserves room for a strand with its old number.
In-order execution advances the counter without adding that strand. -/
private theorem reserve (h : Bounded m) (o : StrandId)
    (number : starts n = starts m)
    (added : ∀ y ∈ ids n, y ∈ ids m ∨ y = o ++ [starts m o]) :
    Bounded (n.setCounts o { m.counts o with started := starts m o + 1 }) := by
  intro y mem
  rcases added y mem with prev | rfl
  · rcases h y prev with root | ⟨b, i, eq, lt⟩
    · exact .inl root
    refine .inr ⟨b, i, eq, ?_⟩
    rw [starts_set, number]
    split
    · subst b
      exact Nat.lt_succ_of_lt lt
    · exact lt
  · exact .inr ⟨o, _, rfl, by rw [starts_set, ite_eq_left rfl]; exact Nat.lt_succ_self _⟩

/-! ## Starts and members -/

/-- A started context: a new strand at the origin's next number. -/
theorem Kept.child (h : Kept a m) (o : StrandId) (t : Strand P) (store : Store)
    (id : t.id = o ++ [(m.counts o).started]) :
    Kept a (({ m with store, strands := m.strands ++ [t] } : Machine P).setCounts o
      { m.counts o with started := (m.counts o).started + 1 }) := by
  refine ⟨reserve h.bound o (by rfl) (by
      intro y mem
      simp only [ids, List.map_append, List.map_cons, List.map_nil, List.mem_append,
        List.mem_singleton, id] at mem
      exact mem), ?_, h.old, ?_⟩
  · intro y hy
    show y ∈ (m.strands ++ [t]).map (·.id)
    rw [List.map_append]
    exact List.mem_append_left _ (h.grow y hy)
  · intro y k mem new tk
    obtain ⟨miss, st, found, rest⟩ := h.added y k mem new tk
    exact ⟨miss, st, lookup_append (extra := [t]) found rfl, rest⟩

/-- A member of a taken site: a new strand at the origin's next number, in
its initial record, and its key. -/
theorem Kept.member (h : Kept a m) (o : StrandId) (t : Strand P) (key : MemberKey)
    (store : Store) (id : t.id = o ++ [(m.counts o).started])
    (running : t.completed = false ∧ t.pending = [] ∧ t.mode = .run ∧
      t.member = true ∧ t.resultTo = none ∧ t.holding = [] ∧ t.windows = [] ∧
      ∃ g : Frame P, t.frames = [g] ∧ g.origin = t.id ∧ g.act.1 = t.id) :
    Kept a (({ m with store, strands := m.strands ++ [t],
                      members := m.members ++ [(t.id, key)] } : Machine P).setCounts o
      { m.counts o with started := (m.counts o).started + 1 }) := by
  have miss : t.id ∉ ids m := by rw [id]; exact fresh h.bound o
  have lookup : (m.strands ++ [t]).find? (·.id == t.id) = some t := by
    have gone := absent miss
    unfold Machine.strand? at gone
    simp [List.find?_append, gone]
  refine ⟨reserve h.bound o (by rfl) (by
      intro y mem
      simp only [ids, List.map_append, List.map_cons, List.map_nil, List.mem_append,
        List.mem_singleton, id] at mem
      exact mem), ?_, ?_, ?_⟩
  · intro y hy
    show y ∈ (m.strands ++ [t]).map (·.id)
    rw [List.map_append]
    exact List.mem_append_left _ (h.grow y hy)
  · intro p hp
    show p ∈ m.members ++ [(t.id, key)]
    exact List.mem_append_left _ (h.old p hp)
  · intro y k mem new tk
    rcases List.mem_append.mp mem with prev | last
    · obtain ⟨missA, st, found, rest⟩ := h.added y k prev new tk
      exact ⟨missA, st, lookup_append (extra := [t]) found rfl, rest⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp last)
      exact ⟨fun hy => miss (h.grow _ hy), t, lookup, rfl, running⟩

theorem Kept.taken (h : Kept a m) (s o : StrandId) (site : Nat) (cells : List Cell)
    (r : StrandReach) (i : Nat) (entry : P) (args : List (String × Held)) :
    Kept a (startNext m s o site cells r i entry args) := by
  apply Kept.emit
  refine h.member o _ _ _ ?_ ?_
  · rfl
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, _, rfl, rfl, rfl⟩

theorem Kept.ordered (h : Kept a m) (o : StrandId) (site i : Nat)
    (args : List (String × Held)) : Kept a (inOrderNext m o site i args) := by
  refine ⟨reserve h.bound o (by rfl) (by intro y hy; exact .inl hy), h.grow, ?_, ?_⟩
  · intro p hp
    show p ∈ m.members ++ _
    exact List.mem_append_left _ (h.old p hp)
  · intro y k mem new tk
    rcases List.mem_append.mp mem with prev | last
    · exact h.added y k prev new tk
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp last)
      simp at tk

theorem Kept.launch (s o : StrandId) (site : Nat) (cells : List Cell) (r : StrandReach) :
    ∀ (entries : List (P × List (String × Held))) (m : Machine P) (i : Nat),
      Kept a m → Kept a (startMembers m s o site cells r i entries).1
  | [], _, _, h => h
  | (entry, args) :: rest, m, i, h => by
    rw [startMembers_cons]
    exact Kept.launch s o site cells r rest _ (i + 1) (h.taken s o site cells r i entry args)

theorem Kept.inOrder (o : StrandId) (site : Nat) :
    ∀ (entries : List (P × List (String × Held))) (m : Machine P) (i : Nat),
      Kept a m → Kept a (inOrderMembers m o site i entries).1
  | [], _, _, h => h
  | (entry, args) :: rest, m, i, h => by
    rw [inOrderMembers_cons]
    exact Kept.inOrder o site rest _ (i + 1) (h.ordered o site i args)

/-! ## Operations that keep the index -/

section
variable {held : List ObjId} {p d : Place} {v : Held} {obj : ObjId} {r : Option Place}
  {pend : List Pending} {os : List ObjId} {walk : Owned → List ObjId}

private theorem claims (accs : List Access) (m : Machine P) :
    index (m.noteClaims accs) = index m ∧ (m.noteClaims accs).origins = m.origins := by
  induction accs generalizing m with
  | nil => exact ⟨rfl, rfl⟩
  | cons a as ih =>
    unfold Machine.noteClaims at ih ⊢
    rw [List.foldl_cons, (ih _).1, (ih _).2]
    split <;> (try split) <;> exact ⟨rfl, rfl⟩

private theorem write_index (e : lifecycleWrite m s held d v = .ok n) : index n = index m := by
  simp only [lifecycleWrite] at e
  split at e <;> cases e
  exact index_emit _ _ _

private theorem pairs_index {ps : List (Place × Held)} (e : writePairs m s held ps = .ok n) :
    index n = index m := by
  induction ps generalizing m with
  | nil =>
    rw [writePairs] at e
    cases e
    rfl
  | cons pair ps ih =>
    obtain ⟨q, w⟩ := pair
    rw [writePairs] at e
    split at e
    · rename_i b hw
      exact (ih e).trans (write_index hw)
    · cases e

private theorem produce_index {call : Nat} {ws : List (Place × Held)}
    (e : produce m s held call v ws = .ok n) : index n = index m := by
  unfold produce at e
  generalize hpairs : writePairs _ _ _ _ = result at e
  cases result with
  | error => contradiction
  | ok b =>
    change (Except.ok (b.markHost m.trace.size) : Except String (Machine P)) = .ok n at e
    cases e
    exact (pairs_index hpairs).trans (index_emit _ _ _)

private theorem create_index {kind : ObjKind} {val : Owned}
    (e : create m s held obj kind walk val d = .ok n) : index n = index m := by
  unfold create at e
  rw [write_index e, index_emit]
  rfl

private theorem share_index (e : share m s held obj d = .ok n) : index n = index m := by
  simp only [share] at e
  repeat' split at e
  all_goals first | (cases e; done) | (rw [write_index e, index_emit]; rfl)

private theorem end_index (e : endHandle m s obj r = .ok (n, pend)) : index n = index m := by
  simp only [endHandle] at e
  repeat' split at e
  all_goals cases e
  all_goals exact index_emit _ _ _

private theorem ends_index (e : endHandles m s os = .ok (n, pend)) : index n = index m := by
  induction os generalizing m n pend with
  | nil => cases e; rfl
  | cons o os ih =>
    cases h : endHandle m s o none with
    | error => simp [endHandles, h] at e
    | ok a =>
      obtain ⟨u, ps⟩ := a
      cases g : endHandles u s os with
      | error => simp [endHandles, h, g] at e
      | ok b =>
        obtain ⟨w, qs⟩ := b
        simp only [endHandles, h, g, Except.ok.injEq, Prod.mk.injEq] at e
        rw [← e.1, ih g, end_index h]

private theorem complete_index (e : completeStatement m s os = .ok (n, pend)) :
    index n = index m := by
  induction os generalizing m n pend with
  | nil => cases e; rfl
  | cons o os ih =>
    cases h : endHandle (m.emit s [.atomicEnd o]) s o none with
    | error => simp [completeStatement, h] at e
    | ok a =>
      obtain ⟨u, ps⟩ := a
      cases g : completeStatement u s os with
      | error => simp [completeStatement, h, g] at e
      | ok b =>
        obtain ⟨w, qs⟩ := b
        simp only [completeStatement, h, g, Except.ok.injEq, Prod.mk.injEq] at e
        rw [← e.1, ih g, end_index h, index_emit]

private theorem release_index (e : release walk m s p = .ok (n, pend)) : index n = index m := by
  simp only [release] at e
  repeat' split at e
  all_goals first
    | (cases e; done)
    | (cases e; exact index_emit _ _ _)
    | (rw [ends_index e]; simp only [index_emit]; rfl)

private theorem life_index (e : endOfLife m s obj r = .ok (n, pend)) : index n = index m := by
  simp only [endOfLife] at e
  repeat' split at e
  all_goals cases e
  all_goals
    simp only [index_emit]
    first | rfl | exact index_emit _ _ _

private theorem close_index (e : close m s held p d = .ok (n, pend)) : index n = index m := by
  simp only [close] at e
  split at e <;> first | (cases e; done) | (rw [end_index e, index_emit]; rfl)

private theorem begin_index (e : beginStatement m s obj = .ok n) : index n = index m := by
  simp only [beginStatement] at e
  repeat' split at e
  all_goals cases e
  exact index_emit _ _ _

end

section
variable {reach : StrandReach} {acts : List ActId} {i : Nat}

private theorem reduce_index {cell : CellPart}
    (e : reduceCell m s reach acts cell = .ok n) : index n = index m := by
  simp only [reduceCell] at e
  repeat' split at e
  all_goals first
    | (cases e; done)
    | (cases e; exact index_emit _ _ _)
    | (rw [write_index e, index_emit])

private theorem reductions_index {cells : List Cell}
    (e : reduceCells m s reach acts i cells = .ok n) : index n = index m :=
  reduceCells_keeps (R := fun n => index n = index m) e (fun _ _ => index_emit _ _ _)
    (fun _ _ _ _ g first => (reduce_index first).trans g)

private theorem results_index {children : List StrandId}
    (e : joinResults m s reach children = .ok n) : index n = index m := by
  induction children generalizing m with
  | nil => cases e; rfl
  | cons child children ih =>
    simp only [joinResults] at e
    repeat' split at e
    all_goals first
      | (cases e; done)
      | exact ih e
      | exact (ih e).trans (write_index (by assumption))

end

/-- A step the strand owes keeps the index, and then replaces the strand's
record. -/
theorem Kept.pending (h : Kept a m) {st : Strand P} {p : Pending} {es : List Effect}
    (present : st.id ∈ ids a) (ok : pendingStep m st p = .next n es) : Kept a n := by
  cases p with
  | release q w =>
    simp only [pendingStep] at ok
    split at ok
    · cases ok
      exact (h.same (release_index (by assumption))).set (by exact present)
    · cases ok
  | endOfLife q r =>
    simp only [pendingStep] at ok
    split at ok
    · cases ok
      exact (h.same (life_index (by assumption))).set (by exact present)
    · cases ok
  | drop act =>
    simp only [pendingStep] at ok
    split at ok
    · cases ok
    · cases ok
      exact ((h.emit st.id (activationEnd m act)).same (by rfl)).set (by exact present)

/-! ## A step of any source -/

variable [Code C P] {c : C} {env : Env}

/-- Only the members in the successor need a strand there. A retry
filters keys and strands by the same origin predicate. -/
structure Finished (a m : Machine P) : Prop where
  grow : ∀ y k, (y, k) ∈ m.members → y ∈ ids a → y ∈ ids m
  added : ∀ y k, (y, k) ∈ m.members → (y, k) ∉ a.members → k.taken = true →
    y ∉ ids a ∧ Initial m y

theorem Kept.finish (h : Kept a m) : Finished a m :=
  ⟨fun y _ _ => h.grow y, h.added⟩

theorem Kept.retry (h : Kept a m) (g : GuardAttempt P) (t : Strand P)
    (here : t.id ∈ ids a) : Finished a ((g.retire m).setStrand t) := by
  have retained : ∀ y k, (y, k) ∈ ((g.retire m).setStrand t).members →
      (y, k) ∈ m.members ∧ g.child y = false := by
    intro y k mem
    change (y, k) ∈ m.members.filter (fun e => !g.child e.1) at mem
    simpa using mem
  constructor
  · intro y k mem old
    rw [ids_set]
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp (h.grow y old)
    have outside := (retained _ _ mem).2
    exact List.mem_map.mpr ⟨z, List.mem_filter.mpr ⟨hz, by simp [outside]⟩, rfl⟩
  · intro y k mem new taken
    obtain ⟨prev, outside⟩ := retained _ _ mem
    obtain ⟨miss, z, get, rest⟩ := h.added y k prev new taken
    refine ⟨miss, z, ?_, rest⟩
    rw [set_other _ _ (fun eq => miss (by rw [eq]; exact here)), StepWalk.strand_retire, outside]
    exact get

theorem Kept.guard (h : Kept a m) {st : Strand P} {g : GuardAttempt P}
    {order : List StrandId} {eff es : List Effect} (here : st.id ∈ ids a)
    (ok : finishGuard order eff m st g = .next n es) : Finished a n := by
  unfold finishGuard at ok
  split at ok
  · cases ok
  · rename_i answer reads evaluated
    have cut := (h.store (m.store.setRoot g.result none)).emit st.id (g.resultEvents reads)
    simp only [settleGuard] at ok
    split at ok
    · cases ok
      apply Kept.finish
      apply (cut.emit st.id (g.header.effects g.target)).set
      exact here
    · split at ok
      · cases ok
        apply cut.retry g
        exact here
      · cases ok

private theorem walk (c : C) (env : Env) (s : StrandId) : StepWalk c env s (Kept (P := P)) Finished where
  pending := fun h hs ok hid _ _ _ _ _ => (h.pending (by rw [hid]; exact present hs) ok).finish
  row := fun h _ _ => h.same (by rw [(claims _ _).1, index_emit] <;> rfl)
  set := fun h hs hid _ _ _ _ _ _ => (h.set (by rw [hid]; exact present hs)).finish
  emit := fun h _ _ => h.emit _ _
  ended := fun h => h.same (by rfl)
  drop := fun h _ _ => h.same (by rfl)
  write := fun h ok _ => h.same (write_index ok)
  counts := fun h _ _ same _ => h.counts _ _ (Nat.le_of_eq same.symm)
  call := fun h _ _ => ((h.store _).emit _ _).counts _ _
    (by rw [StepWalk.counts_emit]; exact Nat.le_refl _)
  start := fun h _ _ _ => (h.child _ _ _ (by rfl)).emit _ _
  launch := fun h _ _ => Kept.launch _ _ _ _ _ _ _ _ h
  inOrder := fun h _ _ => Kept.inOrder _ _ _ _ _ h
  create := fun h _ ok _ _ _ => (h.same (create_index ok)).counts _ _
    (by rw [StepWalk.create_counts ok]; exact Nat.le_refl _)
  share := fun h ok _ _ => h.same (share_index ok)
  close := fun h ok hs hid _ _ _ _ _ _ _ _ => ((h.same (close_index ok)).set (by rw [hid]; exact present hs)).finish
  begin := fun h ok _ => h.same (begin_index ok)
  complete := fun h ok hs hid _ _ _ _ _ _ =>
    ((h.same (complete_index ok)).set (by rw [hid]; exact present hs)).finish
  reduce := fun h ok _ => h.same (reductions_index ok)
  results := fun h ok _ => h.same (results_index ok)
  guardReturn := fun h hs hid _ _ _ _ _ _ _ _ _ _ _ ok =>
    h.guard (by rw [hid]; exact present hs) ok
  commit := fun h => ⟨h.grow, h.added⟩
  finish := fun h => h.finish
  note := fun h => h.same (by rfl)

/-- `Kept` is closed under what the host's steps compose. -/
private theorem hostWalk (s : StrandId) : HostWalk s (Kept (P := P)) where
  mark := fun h => h.same (by rfl)
  produced := fun _ h hs _ _ =>
    h.set (by exact List.mem_map.mpr ⟨_, List.mem_of_find?_eq_some hs, rfl⟩)
  hostEnded := fun h => h.same (by rfl)

private theorem source {src : StepSource} (h : Bounded m) (ok : stepAt c env m src = some n) :
    Finished m n :=
  StepWalk.source (walk c env src.concerns) (hostWalk src.concerns) (Kept.refl h) ok

/-- The host's production adds no key. -/
theorem host_members {t : StrandId} (ok : stepAt c env m (.host t) = some n) :
    n.members = m.members := by
  simp only [stepAt] at ok
  split at ok
  · unfold produceStep at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    dsimp only at ok
    split at ok <;> try contradiction
    rename_i b made
    cases ok
    exact congrArg (fun i => i.2.1) (produce_index made)
  · cases ok

/-- The host's termination adds no key. -/
theorem terminate_members (ok : stepAt c env m .terminate = some n) :
    n.members = m.members := by
  simp only [stepAt] at ok
  split at ok
  · unfold terminateStep at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    cases ok
    rfl
  · cases ok

/-! ## The step at a taken launch -/

private theorem row_origins (m : Machine P) (t : Store) (y : StrandId) (ks : List EvKind)
    (accs : List Access) :
    ((({ m with store := t } : Machine P).emit y ks).noteClaims accs).origins = m.origins :=
  ((claims accs _).2).trans (origins_emit _ _ _)

private theorem row_counts (m : Machine P) (t : Store) (y : StrandId) (ks : List EvKind)
    (accs : List Access) (o : StrandId) :
    ((({ m with store := t } : Machine P).emit y ks).noteClaims accs).counts o = m.counts o := by
  unfold Machine.counts
  rw [row_origins]

private theorem row_members (m : Machine P) (t : Store) (y : StrandId) (ks : List EvKind)
    (accs : List Access) :
    ((({ m with store := t } : Machine P).emit y ks).noteClaims accs).members = m.members := by
  have e := ((claims accs ((({ m with store := t } : Machine P).emit y ks))).1).trans
    (index_emit _ y ks)
  exact congrArg (fun i => i.2.1) e

/-- A row step carries out the row's control on a machine with the same
counts and keys. -/
private theorem rowStep_shape {t : Strand P} {f : Frame P} {fs : List (Frame P)} {store : Store}
    {evs : List RowEvent} {ctl : Control P} {w : Machine P} {eff : List Effect}
    (ok : rowStep c env m t = .next w eff) (hf : t.frames = f :: fs)
    (hr : execRow t.reach (Code.rowAt c f.point f.act) m.store [] = .ok store evs ctl) :
    ∃ (v : Machine P) (accs : List Access) (eff' : List Effect),
      (∀ o, v.counts o = m.counts o) ∧ v.members = m.members ∧
        applyControl env v (windowStrand t fs ctl (windowBoundary c m.store store t f fs ctl))
          f fs ctl accs eff' = .next w eff := by
  simp only [rowStep, hf, hr] at ok
  refine ⟨_, _, _, ?_, ?_, ok⟩
  · exact row_counts m store t.id _ _
  · exact row_members m store t.id _ _

private theorem startNext_members (u : Machine P) (s o : StrandId) (site : Nat)
    (cells : List Cell) (r : StrandReach) (i : Nat) (entry : P) (args : List (String × Held)) :
    (startNext u s o site cells r i entry args).members =
      u.members ++ [(o ++ [(u.counts o).started], { origin := o, site, index := i, taken := true })] :=
  members_emit _ _ _

/-- Every key a taken site adds is taken. -/
private theorem startTaken (s o : StrandId) (site : Nat) (cells : List Cell) (r : StrandReach) :
    ∀ (entries : List (P × List (String × Held))) (u : Machine P) (i : Nat),
      ∀ p ∈ (startMembers u s o site cells r i entries).1.members,
        p ∈ u.members ∨ p.2.taken = true
  | [], _, _ => fun _ hp => .inl hp
  | (entry, args) :: rest, u, i => by
    intro p hp
    rw [startMembers_cons] at hp
    rcases startTaken s o site cells r rest _ (i + 1) p hp with prev | tk
    · rw [startNext_members] at prev
      rcases List.mem_append.mp prev with old | last
      · exact .inl old
      · rw [List.mem_singleton.mp last]
        exact .inr rfl
    · exact .inr tk

private theorem startTaken' {v : Machine P} {s o : StrandId} {site i : Nat} {cells : List Cell}
    {r : StrandReach} {entries : List (P × List (String × Held))} {ids : List StrandId}
    (hb : startMembers u s o site cells r i entries = (v, ids)) {p : StrandId × MemberKey}
    (hp : p ∈ v.members) : p ∈ u.members ∨ p.2.taken = true := by
  apply startTaken s o site cells r entries u i p
  rw [hb]
  exact hp

/-- The step at a taken launch adds only taken keys. -/
private theorem launchTaken {b : MemberSite P} (occ : b.Occurs c env u) {y : StrandId}
    {k : MemberKey} (mem : (y, k) ∈ b.start.members) (new : (y, k) ∉ b.before.members) :
    k.taken = true := by
  obtain ⟨_, lookup, run, pend, ⟨fs, frames⟩, ⟨evs, row⟩, choice, launch, _⟩ := occ
  obtain ⟨w, eff, raw⟩ := stepBy_next launch
  have start : b.start = commit w eff := by
    simp only [stepBy, raw] at launch
    split at launch
    · exact (Option.some.inj launch).symm
    · cases launch
  obtain ⟨live, ⟨x, found, active⟩, room⟩ := stepStrand_next_shape raw
  rw [lookup] at found
  cases found
  simp only [stepStrand, live, lookup, active, room, Bool.false_eq_true, ↓reduceIte] at raw
  simp only [pend, run] at raw
  obtain ⟨v, _, _, counts, members, control⟩ := rowStep_shape raw frames row
  have chosen : env.overlap b.frame.origin (v.counts b.frame.origin).sites = true := by
    rw [counts]
    exact choice
  simp only [applyControl, chosen, ite_true] at control
  generalize hb : startMembers _ _ _ _ _ _ _ _ = batch at control
  obtain ⟨z, ids⟩ := batch
  -- Replacing the starter's record keeps the keys `startMembers` built.
  have hw : z.members = w.members := by
    have e := congrArg Machine.members (StrandStep.next.inj control).1
    exact e
  have here : (y, k) ∈ z.members := by
    rw [hw]
    rw [start] at mem
    exact mem
  rcases startTaken' hb here with old | tk
  · have prior : (y, k) ∈ v.members := old
    rw [members] at prior
    exact absurd prior new
  · exact tk

end Birth

open Birth in
/-- A new taken key starts an incomplete member at the actual committed
successor. The isolated execution has taken zero steps there. -/
theorem memberBirths : MemberBirths := by
  intro C P Q inst c env J V den T m next src facts _ _ _ e
  have bound : Bounded m := by
    intro y hy
    obtain ⟨st, mem, rfl⟩ := List.mem_map.mp hy
    exact (reachableWellFormed C P c env m facts.reached).2.2.2.1 st mem
  have result := source bound e
  refine ⟨frameRecords _ _ c env m next src facts.reached e, ?_, ?_⟩
  · intro y k mem new taken
    obtain ⟨miss, st, lookup, id, running, pending, mode, member, dest, _⟩ :=
      result.added y k mem new taken
    cases src with
    | strand s =>
      refine ⟨absent miss, st, running, ?_⟩
      refine ⟨⟨m, s, facts.reached, e, .refl _, new, mem, taken⟩,
        .refl _, lookup, id, fun _ _ => rfl, mem, st, lookup, ?_, ?_⟩
      · simp [MemberControl, pending, mode, member, dest]
      · exact fun _ _ _ => ⟨rfl, fun _ _ => rfl⟩
    | host t => exact (new (by rw [← host_members e]; exact mem)).elim
    | terminate => exact (new (by rw [← terminate_members e]; exact mem)).elim
  · intro b occurs before after y k mem new
    rw [← after] at mem
    rw [← before] at new
    exact launchTaken occurs mem new

open Birth in
/-- A taken member that a step of a reachable machine adds owes no step at
the machine the step reaches. -/
theorem Birth.bornIdle {C P : Type} [Code C P] {c : C} {env : Env} {m next : Machine P}
    {src : StepSource} (reached : Reaches c env (Machine.start c) m)
    (e : stepAt c env m src = some next) {y : StrandId} {k : MemberKey}
    (mem : (y, k) ∈ next.members) (new : (y, k) ∉ m.members) (taken : k.taken = true) :
    ∃ st : Strand P, next.strand? y = some st ∧ st.pending = [] := by
  have bound : Bounded m := by
    intro w hw
    obtain ⟨st, inside, rfl⟩ := List.mem_map.mp hw
    exact (reachableWellFormed C P c env m reached).2.2.2.1 st inside
  obtain ⟨_, st, lookup, _, _, pending, _⟩ := (source bound e).added y k mem new taken
  exact ⟨st, lookup, pending⟩

open Birth in
/-- A taken member that a step of a reachable machine adds has no pending
window changes of its own, even when the starter does. -/
theorem Birth.bornWindows {C P : Type} [Code C P] {c : C} {env : Env} {m next : Machine P}
    {src : StepSource} (reached : Reaches c env (Machine.start c) m)
    (e : stepAt c env m src = some next) {y : StrandId} {k : MemberKey}
    (mem : (y, k) ∈ next.members) (new : (y, k) ∉ m.members) (taken : k.taken = true) :
    ∃ st : Strand P, next.strand? y = some st ∧ st.mode = .run ∧ st.member = true ∧ st.windows = [] := by
  have bound : Bounded m := by
    intro w hw
    obtain ⟨st, inside, rfl⟩ := List.mem_map.mp hw
    exact (reachableWellFormed C P c env m reached).2.2.2.1 st inside
  obtain ⟨_, st, lookup, _, _, _, mode, member, _, _, windows, _⟩ := (source bound e).added y k mem new taken
  exact ⟨st, lookup, mode, member, windows⟩

open Birth in
/-- A taken member that a step of a reachable machine adds begins unfinished,
running, owing no step and holding no object: an atomic statement of its own
has not begun. -/
theorem Birth.bornFree {C P : Type} [Code C P] {c : C} {env : Env} {m next : Machine P}
    {src : StepSource} (reached : Reaches c env (Machine.start c) m)
    (e : stepAt c env m src = some next) {y : StrandId} {k : MemberKey}
    (mem : (y, k) ∈ next.members) (new : (y, k) ∉ m.members) (taken : k.taken = true) :
    ∃ st : Strand P, next.strand? y = some st ∧ st.completed = false ∧ st.pending = [] ∧
      st.mode = .run ∧ st.holding = [] := by
  have bound : Bounded m := by
    intro w hw
    obtain ⟨st, inside, rfl⟩ := List.mem_map.mp hw
    exact (reachableWellFormed C P c env m reached).2.2.2.1 st inside
  obtain ⟨_, st, lookup, _, running, pending, mode, _, _, holding, _⟩ :=
    (source bound e).added y k mem new taken
  exact ⟨st, lookup, running, pending, mode, holding⟩

open Birth in
/-- Each taken member of a machine the execution reaches names a strand. -/
theorem Birth.listed {C P : Type} [Code C P] {c : C} {env : Env} {m : Machine P}
    (reached : Reaches c env (Machine.start c) m) :
    ∀ y k, (y, k) ∈ m.members → k.taken = true → ∃ st, m.strand? y = some st := by
  refine reaches_invariant
    (fun x => ∀ y k, (y, k) ∈ x.members → k.taken = true → ∃ st, x.strand? y = some st) ?_ ?_ reached
  · intro y k mem
    simp [Machine.start, Machine.startAt] at mem
  · intro a b src before ih step y k mem taken
    have bound : Bounded a := by
      intro w hw
      obtain ⟨st, inside, rfl⟩ := List.mem_map.mp hw
      exact (reachableWellFormed C P c env a before).2.2.2.1 st inside
    have result := source bound step
    by_cases old : (y, k) ∈ a.members
    · obtain ⟨st, look⟩ := ih y k old taken
      have here := result.grow y k mem (present look)
      cases found : b.strand? y with
      | some x => exact ⟨x, rfl⟩
      | none =>
        obtain ⟨x, inside, id⟩ := List.mem_map.mp here
        exact (List.find?_eq_none.mp found x inside (beq_iff_eq.mpr id)).elim
    · obtain ⟨_, st, look, _⟩ := result.added y k mem old taken
      exact ⟨st, look⟩

/-- A taken member that a step of a reachable machine adds begins in one
frame, the first activation of its own origin, owing no step. -/
theorem Birth.bornFrame {C P : Type} [Code C P] {c : C} {env : Env} {m next : Machine P}
    {src : StepSource} (reached : Reaches c env (Machine.start c) m)
    (e : stepAt c env m src = some next) {y : StrandId} {k : MemberKey}
    (mem : (y, k) ∈ next.members) (new : (y, k) ∉ m.members) (taken : k.taken = true) :
    ∃ st : Strand P, next.strand? y = some st ∧ st.member = true ∧ st.pending = [] ∧
      ∃ g, st.frames = [g] ∧ g.origin = y ∧ g.act.1 = y := by
  have bound : Bounded m := by
    intro w hw
    obtain ⟨st, inside, rfl⟩ := List.mem_map.mp hw
    exact (reachableWellFormed C P c env m reached).2.2.2.1 st inside
  obtain ⟨_, st, lookup, _, _, pending, _, member, _, _, _, frame⟩ :=
    (source bound e).added y k mem new taken
  exact ⟨st, lookup, member, pending, frame⟩

open Birth in
/-- The record installed at the current launch, even when the id was reused. -/
theorem Birth.bornInitial {C P : Type} [Code C P] {c : C} {env : Env} {m next : Machine P}
    {src : StepSource} (reached : Reaches c env (Machine.start c) m)
    (e : stepAt c env m src = some next) {y : StrandId} {k : MemberKey}
    (mem : (y, k) ∈ next.members) (new : (y, k) ∉ m.members) (taken : k.taken = true) :
    Initial next y := by
  have bound : Bounded m := by
    intro w hw
    obtain ⟨st, inside, rfl⟩ := List.mem_map.mp hw
    exact (reachableWellFormed C P c env m reached).2.2.2.1 st inside
  exact ((source bound e).added y k mem new taken).2

open Birth in
/-- A taken member that a step of a reachable machine adds had no strand
before it. -/
theorem Birth.bornAbsent {C P : Type} [Code C P] {c : C} {env : Env} {m next : Machine P}
    {src : StepSource} (reached : Reaches c env (Machine.start c) m)
    (e : stepAt c env m src = some next) {y : StrandId} {k : MemberKey}
    (mem : (y, k) ∈ next.members) (new : (y, k) ∉ m.members) (taken : k.taken = true) :
    m.strand? y = none := by
  have bound : Bounded m := by
    intro w hw
    obtain ⟨st, inside, rfl⟩ := List.mem_map.mp hw
    exact (reachableWellFormed C P c env m reached).2.2.2.1 st inside
  exact absent ((source bound e).added y k mem new taken).1

end Kernel
