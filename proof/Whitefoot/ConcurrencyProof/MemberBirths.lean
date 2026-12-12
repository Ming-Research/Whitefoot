import Whitefoot.ConcurrencyLemmas

/-! # The birth of a taken member

An origin reserves the next number for each context or member it starts,
including a member executed in order. Only a taken site adds both a
member key and a strand. Its initial solo comparison is at the committed
successor, after all the children have been installed.
-/

namespace Kernel
namespace Birth

variable {C P : Type} {m n u : Machine P} {s o y : StrandId} {take : Bool}

private def ids (m : Machine P) := m.strands.map (·.id)
private def starts (m : Machine P) (o : StrandId) := (m.counts o).started

/-- The data needed across steps that do not allocate a strand or a member. -/
private def index (m : Machine P) := (ids m, m.members, starts m)

private def Bounded (m : Machine P) : Prop :=
  ∀ y ∈ ids m, y = [] ∨ ∃ o i, y = o ++ [i] ∧ i < starts m o

private theorem Bounded.of_index (h : Bounded m) (e : index n = index m) : Bounded n := by
  simp only [index, Prod.mk.injEq] at e
  unfold Bounded
  rw [e.1, e.2.2]
  exact h

private theorem absent (h : y ∉ ids m) : m.strand? y = none := by
  apply List.find?_eq_none.mpr
  intro st hs
  have ne : st.id ≠ y := fun e => h (List.mem_map.mpr ⟨st, hs, e⟩)
  simp [ne]

private theorem fresh (h : Bounded m) (o : StrandId) : o ++ [starts m o] ∉ ids m := by
  intro mem
  rcases h _ mem with e | ⟨a, i, e, lt⟩
  · simp at e
  have rev := congrArg List.reverse e
  rw [List.reverse_append, List.reverse_append] at rev
  change starts m o :: o.reverse = i :: a.reverse at rev
  have rev := List.cons.inj rev
  have eq : o = a := by simpa using congrArg List.reverse rev.2
  subst a
  exact (Nat.ne_of_lt lt) rev.1.symm

private def Initial (m : Machine P) (y : StrandId) : Prop :=
  ∃ st, m.strand? y = some st ∧ st.id = y ∧ st.completed = false ∧
    st.pending = [] ∧ st.mode = .run ∧ st.member = true ∧ st.resultTo = none

/-- The choice belongs to the site before its counter is advanced. -/
private structure Change (m n : Machine P) (take : Bool) : Prop where
  bound : Bounded n
  old : ∀ p ∈ m.members, p ∈ n.members
  added : ∀ y k, (y, k) ∈ n.members → (y, k) ∉ m.members →
    k.taken = take ∧ (k.taken = true → y ∉ ids m ∧ Initial n y)

private theorem unchanged (h : Bounded m) (e : index n = index m) : Change m n take := by
  have members : n.members = m.members := congrArg (·.2.1) e
  exact ⟨h.of_index e, fun _ hp => members.symm ▸ hp,
    fun _ _ hp hn => False.elim (hn (members ▸ hp))⟩

private theorem Change.before (h : Change n u take) (e : index n = index m) :
    Change m u take := by
  simp only [index, Prod.mk.injEq] at e
  refine ⟨h.bound, ?_, ?_⟩
  · rw [← e.2.1]
    exact h.old
  · rw [← e.2.1, ← e.1]
    exact h.added

private theorem Change.after (h : Change m n take) (hn : Bounded u)
    (members : u.members = n.members)
    (keep : ∀ y, y ∉ ids m → u.strand? y = n.strand? y) : Change m u take := by
  refine ⟨hn, ?_, ?_⟩
  · rw [members]
    exact h.old
  intro y k mem new
  obtain ⟨choice, born⟩ := h.added y k (members ▸ mem) new
  refine ⟨choice, fun t => ?_⟩
  obtain ⟨freshId, st, lookup, rest⟩ := born t
  exact ⟨freshId, st, (keep y freshId).trans lookup, rest⟩

private theorem index_emit (m : Machine P) (s : StrandId) (ks : List EvKind) :
    index (m.emit s ks) = index m := by
  unfold Machine.emit
  split <;> rfl

private theorem claims (accs : List Access) (m : Machine P) :
    index (m.noteClaims accs) = index m ∧ (m.noteClaims accs).origins = m.origins := by
  induction accs generalizing m with
  | nil => exact ⟨rfl, rfl⟩
  | cons a as ih =>
    unfold Machine.noteClaims at ih ⊢
    rw [List.foldl_cons, (ih _).1, (ih _).2]
    split <;> (try split) <;> exact ⟨rfl, rfl⟩

private theorem index_set (m : Machine P) (st : Strand P) :
    index (m.setStrand st) = index m := by
  have eq : ids (m.setStrand st) = ids m := by
    simp only [ids, Machine.setStrand, List.map_map]
    apply List.map_congr_left
    intro x _
    simp only [Function.comp_apply]
    split
    · exact (beq_iff_eq.mp (by assumption : (x.id == st.id) = true)).symm
    · rfl
  unfold index
  rw [eq]
  rfl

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

private theorem Change.setStarter (h : Change m n take) {st : Strand P}
    (present : st.id ∈ ids m) : Change m (n.setStrand st) take := by
  apply h.after (h.bound.of_index (index_set _ _)) rfl
  intro y missing
  exact set_other _ _ (fun eq => missing (eq.symm ▸ present))

private theorem starts_set (m : Machine P) (o : StrandId) (c : Counts) (a : StrandId) :
    starts (m.setCounts o c) a = if o = a then c.started else starts m a := by
  by_cases e : o = a
  · subst a
    simp [starts, Machine.setCounts, Machine.counts]
  have skip : ∀ l : List (StrandId × Counts),
      (l.filter (·.1 != o)).find? (·.1 == a) = l.find? (·.1 == a) := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      by_cases eq : x.1 = o
      · have diff : (o == a) = false := by simp [e]
        simp [eq, diff, List.find?, ih]
      · simp [eq, List.find?, ih]
  simp [starts, Machine.setCounts, Machine.counts, e, skip]

private theorem index_counts (eq : index n = index m) (o : StrandId) (c : Counts)
    (same : c.started = starts m o) : index (n.setCounts o c) = index m := by
  have counts : starts (n.setCounts o c) = starts m := by
    have prev : starts n = starts m := congrArg (·.2.2) eq
    funext a
    rw [starts_set, prev, same]
    split
    · subst a; rfl
    · rfl
  simp only [index, Prod.mk.injEq] at eq ⊢
  exact ⟨eq.1, eq.2.1, counts⟩

/-- Advancing an origin also reserves room for a strand with its old number.
In-order execution advances the counter without adding that strand. -/
private theorem reserve (h : Bounded m) (o : StrandId)
    (number : starts n = starts m)
    (added : ∀ y ∈ ids n, y ∈ ids m ∨ y = o ++ [starts m o]) :
    Bounded (n.setCounts o { m.counts o with started := starts m o + 1 }) := by
  intro y mem
  rcases added y mem with prev | rfl
  · rcases h y prev with root | ⟨a, i, eq, lt⟩
    · exact .inl root
    refine .inr ⟨a, i, eq, ?_⟩
    rw [starts_set, number]
    split
    · subst a
      exact Nat.lt_succ_of_lt lt
    · exact lt
  · exact .inr ⟨o, _, rfl, by rw [starts_set, ite_eq_left rfl]; exact Nat.lt_succ_self _⟩

/-- A partial batch keeps all previous lookups, including earlier children. -/
private structure Batch (m n : Machine P) (take : Bool) : Prop where
  change : Change m n take
  suffix : ∃ extra, n.strands = m.strands ++ extra

private theorem emptyBatch (h : Bounded m) : Batch m m take :=
  ⟨unchanged h rfl, [], (List.append_nil _).symm⟩

private theorem Batch.trans (a : Batch m n take) (b : Batch n u take) : Batch m u take := by
  obtain ⟨xs, ex⟩ := a.suffix
  obtain ⟨ys, ey⟩ := b.suffix
  refine ⟨⟨b.change.bound, fun p hp => b.change.old p (a.change.old p hp), ?_⟩,
    xs ++ ys, by rw [ey, ex, List.append_assoc]⟩
  intro y k mem new
  by_cases mid : (y, k) ∈ n.members
  · obtain ⟨choice, born⟩ := a.change.added y k mid new
    refine ⟨choice, fun t => ?_⟩
    obtain ⟨miss, st, lookup, rest⟩ := born t
    refine ⟨miss, st, ?_, rest⟩
    unfold Machine.strand? at lookup ⊢
    simp [ey, List.find?_append, lookup]
  · obtain ⟨choice, born⟩ := b.change.added y k mem mid
    refine ⟨choice, fun t => ?_⟩
    obtain ⟨miss, init⟩ := born t
    refine ⟨fun hy => miss ?_, init⟩
    simp only [ids, ex, List.map_append, List.mem_append]
    exact .inl hy

private theorem Batch.chain (a : Batch m n take) (b : Bounded n → Batch n u take) :
    Batch m u take := a.trans (b a.change.bound)

private theorem oneTaken (h : Bounded m) (o : StrandId) (st : Strand P) (k : MemberKey)
    (store : Store) (s : StrandId) (events : List EvKind)
    (id : st.id = o ++ [starts m o]) (tag : k.taken = true)
    (running : st.completed = false ∧ st.pending = [] ∧ st.mode = .run ∧
      st.member = true ∧ st.resultTo = none) :
    Batch m ((({ m with
      store, strands := m.strands ++ [st], members := m.members ++ [(st.id, k)] } :
        Machine P).setCounts o { m.counts o with started := starts m o + 1 }).emit s events) true := by
  let n := { m with store, strands := m.strands ++ [st], members := m.members ++ [(st.id, k)] }
  have bound := reserve (n := n) h o rfl (by
    intro y mem
    simp only [n, ids, List.map_append, List.map_cons, List.map_nil, List.mem_append,
      List.mem_singleton, id] at mem
    exact mem)
  have miss : st.id ∉ ids m := by rw [id]; exact fresh h o
  have lookup : (m.strands ++ [st]).find? (·.id == st.id) = some st := by
    have none := absent miss
    unfold Machine.strand? at none
    simp [List.find?_append, none]
  unfold Machine.emit
  split <;> refine ⟨⟨bound, fun _ hp => List.mem_append_left _ hp, ?_⟩, [st], rfl⟩
  all_goals
    intro y key mem new
    have eq := (List.mem_append.mp mem).resolve_left new
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp eq)
    exact ⟨tag, fun _ => ⟨miss, st, lookup, rfl, running⟩⟩

private theorem takenBatch (h : Bounded m) (s o : StrandId) (site : Nat) (cells : List Cell)
    (r : StrandReach) (k : Nat) (entries : List (P × List (String × Held))) :
    Batch m (startMembers m s o site cells r k entries).1 true := by
  induction entries generalizing m k with
  | nil => exact emptyBatch h
  | cons a rest ih =>
    obtain ⟨entry, args⟩ := a
    simp only [startMembers]
    refine Batch.chain ?_ (fun hn => ih (k := k + 1) hn)
    refine oneTaken h o _ _ _ _ _ ?_ ?_ ?_
    · rfl
    · rfl
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem oneOrdered (h : Bounded m) (o : StrandId) (k : MemberKey)
    (store : Store) (tag : k.taken = false) :
    Batch m (({ m with store, members := m.members ++ [(o ++ [starts m o], k)] } :
      Machine P).setCounts o { m.counts o with started := starts m o + 1 }) false := by
  refine ⟨⟨reserve h o rfl (fun _ hp => .inl hp), fun _ hp => List.mem_append_left _ hp,
    ?_⟩, [], (List.append_nil _).symm⟩
  intro y key mem new
  have eq := (List.mem_append.mp mem).resolve_left new
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp eq)
  exact ⟨tag, fun t => by simp [tag] at t⟩

private theorem orderedBatch (h : Bounded m) (o : StrandId) (site k : Nat)
    (entries : List (P × List (String × Held))) :
    Batch m (inOrderMembers m o site k entries).1 false := by
  induction entries generalizing m k with
  | nil => exact emptyBatch h
  | cons a rest ih =>
    obtain ⟨entry, args⟩ := a
    simp only [inOrderMembers]
    refine Batch.chain ?_ (fun hn => ih (k := k + 1) hn)
    exact oneOrdered h o _ _ rfl

/-! ## Steps that preserve the index -/

section
variable {held : List ObjId} {p d : Place} {v : Held} {obj : ObjId} {r : Option Place}
  {pend : List Pending} {os : List ObjId} {walk : Owned → List ObjId}

private theorem write_index (e : lifecycleWrite m s held d v = .ok n) : index n = index m := by
  simp only [lifecycleWrite] at e
  split at e <;> cases e
  exact index_emit _ _ _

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
variable {st : Strand P} {reach : StrandReach} {acts : List ActId} {i : Nat}
  {eff : List Effect}

private theorem reduce_index {cell : Cell}
    (e : reduceCell m s reach acts i cell = .ok n) : index n = index m := by
  simp only [reduceCell] at e
  repeat' split at e
  all_goals first
    | (cases e; done)
    | (cases e; exact index_emit _ _ _)
    | (rw [write_index e, index_emit])

private theorem reductions_index {cells : List Cell}
    (e : reduceCells m s reach acts i cells = .ok n) : index n = index m := by
  induction cells generalizing m i with
  | nil => cases e; rfl
  | cons cell cells ih =>
    simp only [reduceCells] at e
    split at e
    · exact (ih e).trans (reduce_index (by assumption))
    · cases e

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

private theorem pending_index {p : Pending} (e : pendingStep m st p = .next n eff) :
    index n = index m := by
  cases p <;> simp only [pendingStep] at e <;> split at e <;> cases e
  · rw [index_set]
    exact release_index (by assumption)
  · rw [index_set]
    exact life_index (by assumption)

private theorem atomic_index {obj : ObjId} {a : Atomic} {seen : List (Held × Nat)} {point : P}
    (e : atomicStep m st obj a seen point = .next n eff) : index n = index m := by
  simp only [atomicStep] at e
  repeat' split at e
  all_goals cases e
  all_goals simp only [index_set, index_emit]

end


/-! ## From allocation to a committed step -/

private theorem Change.emit (h : Change m n take) (s : StrandId) (events : List EvKind) :
    Change m (n.emit s events) take := by
  unfold Machine.emit
  split
  · exact h.after h.bound rfl (fun _ _ => rfl)
  · exact h

section
variable {env : Env} {st : Strand P} {f : Frame P} {fs : List (Frame P)}
  {accs : List Access} {eff out : List Effect}

private theorem overlap (h : Bounded m) (present : st.id ∈ ids m)
    {entries : List (P × List (String × Held))} {cells : List Cell} {point : P}
    (e : applyControl env m st f fs (.overlap entries cells point) accs eff = .next n out) :
    Change m n (env.overlap f.origin (m.counts f.origin).sites) := by
  let o := f.origin
  let site := (m.counts o).sites
  let base := m.setCounts o { m.counts o with sites := site + 1 }
  have pre : index base = index m := index_counts rfl _ _ rfl
  have bound := h.of_index pre
  cases choice : env.overlap f.origin (m.counts f.origin).sites with
  | true =>
    have group := takenBatch bound st.id o site cells st.reach 0 entries
    generalize he : startMembers base st.id o site cells st.reach 0 entries = answer at group
    obtain ⟨u, children⟩ := answer
    dsimp [base, site, o] at he
    simp only [applyControl, choice, ite_true, he] at e
    cases e
    exact (group.change.before pre).setStarter present
  | false =>
    have group := orderedBatch bound o site 0 entries
    generalize he : inOrderMembers base o site 0 entries = answer at group
    obtain ⟨u, frames⟩ := answer
    dsimp [base, site, o] at he
    simp only [applyControl, choice, Bool.false_eq_true, ite_false, he] at e
    cases e
    exact ((group.change.before pre).emit _ _).setStarter present

private theorem start (h : Bounded m) (present : st.id ∈ ids m)
    {entry point : P} {args : List (String × Held)} {dest : Option Place}
    (e : applyControl env m st f fs (.start entry args dest point) accs eff = .next n out) :
    Change m n take := by
  simp only [applyControl] at e
  cases e
  refine Change.setStarter (Change.emit ?_ _ _) present
  refine ⟨reserve h f.origin rfl ?_, fun _ hp => hp, fun _ _ hp new => (new hp).elim⟩
  intro y mem
  simp only [ids, List.map_append, List.map_cons, List.map_nil, List.mem_append,
    List.mem_singleton] at mem
  exact mem

private theorem ret_index {result : Option Owned}
    (e : applyControl env m st f fs (.ret result) accs eff = .next n out) :
    index n = index m := by
  cases fs <;> simp only [applyControl] at e
  all_goals repeat' split at e
  all_goals cases e
  all_goals first | exact index_emit _ _ _ | rw [index_set]
  all_goals try rw [write_index (by assumption)]
  all_goals exact index_emit m st.id (activationEnd m.store f.act)

private theorem control (h : Bounded m) (present : st.id ∈ ids m) {ctl : Control P}
    (e : applyControl env m st f fs ctl accs eff = .next n out) :
    Change m n (env.overlap f.origin (m.counts f.origin).sites) := by
  cases ctl
  case overlap => exact overlap h present e
  case start => exact start h present e
  case ret => exact unchanged h (ret_index e)
  case endExecution =>
    simp only [applyControl] at e
    cases e
    exact unchanged h (index_emit _ _ _)
  all_goals
    apply unchanged h
    simp only [applyControl] at e
  case call =>
    cases e
    rw [index_set]
    exact index_counts (index_emit _ _ _) _ _ rfl
  case create =>
    split at e <;> cases e
    rw [index_set]
    exact index_counts (create_index (by assumption)) _ _ rfl
  case share =>
    split at e <;> cases e
    rw [index_set]
    exact share_index (by assumption)
  case close =>
    split at e <;> cases e
    rw [index_set]
    exact close_index (by assumption)
  case atomicBegin =>
    repeat' split at e
    all_goals cases e
    rw [index_set]
    exact begin_index (by assumption)
  case atomicEnd =>
    split at e <;> cases e
    rw [index_set]
    exact complete_index (by assumption)
  case host =>
    split at e <;> cases e
    rw [index_set]
    exact index_counts (index_emit _ _ _) _ _ rfl
  case hostNow =>
    split at e <;> cases e
    rw [index_set]
    exact index_counts ((write_index (by assumption)).trans (index_emit _ _ _)) _ _ rfl
  case input =>
    split at e <;> cases e
    rw [index_set]
    exact index_counts (write_index (by assumption)) _ _ rfl
  all_goals
    repeat' split at e
    all_goals cases e
    all_goals simp only [index_set, index_emit]

variable [Code C P] {c : C}

private theorem row (h : Bounded m) (present : st.id ∈ ids m)
    (e : rowStep c env m st = .next n out) :
    Change m n (env.overlap st.origin (m.counts st.origin).sites) := by
  simp only [rowStep] at e
  split at e
  · cases e
  next frame callers frames =>
    split at e
    · cases e
    next store evs ctl _ =>
      let before := (({ m with store } : Machine P).emit st.id
        (evs.map RowEvent.toEvKind)).noteClaims (RowEvent.accesses evs)
      have eq : index before = index m := by
        unfold before
        rw [(claims _ _).1, index_emit]
        rfl
      have fields : before.origins = m.origins := by
        unfold before
        rw [(claims _ _).2]
        unfold Machine.emit
        split <;> rfl
      have prev : ids before = ids m := congrArg Prod.fst eq
      have result := (control (h.of_index eq) (st := st) (prev.symm ▸ present) e).before eq
      have sites : before.counts frame.origin = m.counts frame.origin := by
        unfold Machine.counts
        rw [fields]
      simp only [Strand.origin, frames]
      rw [← sites]
      exact result

private theorem raw (h : Bounded m) (e : stepStrand c env m s = .next n out) :
    Change m n (env.overlap (m.originOf s) (m.counts (m.originOf s)).sites) := by
  simp only [stepStrand] at e
  split at e
  · cases e
  split at e
  · cases e
  next st lookup =>
    have present : st.id ∈ ids m := List.mem_map.mpr ⟨st, List.mem_of_find?_eq_some lookup, rfl⟩
    simp only [Machine.originOf, lookup]
    split at e
    · cases e
    split at e
    · cases e
    split at e
    · exact unchanged h (pending_index e)
    split at e
    · exact row (st := { st with steps := st.steps + 1 }) h present e
    · split at e
      · cases e
      split at e
      next mid reduce =>
        split at e
        next final join =>
          cases e
          apply unchanged h
          rw [index_set]
          exact (index_emit _ _ _).trans ((results_index join).trans
            ((reductions_index reduce).trans (index_emit _ _ _)))
        · cases e
      · cases e
    · split at e
      · cases e
        apply unchanged h
        rw [index_set]
        exact (write_index (by assumption)).trans (index_emit _ _ _)
      · cases e
    · exact unchanged h (atomic_index e)

private theorem step (h : Bounded m) (e : stepBy c env m s = some n) :
    Change m n (env.overlap (m.originOf s) (m.counts (m.originOf s)).sites) := by
  unfold stepBy at e
  split at e
  next before eff eq =>
    split at e
    · cases e
      have result := raw h eq
      exact result.after result.bound rfl (fun _ _ => rfl)
    · cases e
  · cases e

private theorem reached (h : Reaches c env m n) (start : Bounded m) : Bounded n := by
  induction h with
  | refl => exact start
  | step _ _ _ _ e _ ih => exact ih (step start e).bound

private theorem atStart (c : C) : Bounded (Machine.start c : Machine P) := by
  intro y hy
  exact .inl (by simpa [ids, Machine.start] using hy)

end

end Birth

open Birth in
/-- A new taken key starts an incomplete member at the actual committed
successor. The isolated execution has taken zero steps there. -/
theorem memberBirths : MemberBirths := by
  intro C P Q inst c env J V den T m next s facts _ _ _ e
  have bound := reached facts.reached (atStart c)
  have result := step bound e
  refine ⟨result.old, ?_, ?_⟩
  · intro y k mem new taken
    obtain ⟨miss, st, lookup, id, running, pending, mode, member, dest⟩ :=
      (result.added y k mem new).2 taken
    refine ⟨absent miss, st, running, ?_⟩
    refine ⟨⟨m, s, facts.reached, e, .refl _, new, mem, taken⟩,
      .refl _, lookup, id, fun _ _ => rfl, st, lookup, ?_, ?_⟩
    · simp [MemberControl, pending, mode, member, dest]
    · exact fun _ _ _ => ⟨rfl, fun _ _ => rfl⟩
  · intro b occurs before after y k mem new
    obtain ⟨_, lookup, _, _, ⟨fs, frames⟩, _, choice, launch, _⟩ := occurs
    rw [before] at lookup choice launch
    rw [after] at launch
    have tag := ((step bound launch).added y k mem new).1
    simpa only [Machine.originOf, lookup, Strand.origin, frames, choice] using tag

end Kernel
