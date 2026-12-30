import Whitefoot.OwnProofs.Anchors
import Whitefoot.OwnProofs.ReachRoots
import Whitefoot.OwnProofs.RowInput
import Whitefoot.OwnProofs.Store
import Whitefoot.OwnProofs.Joins
import Whitefoot.OwnProofs.Consequences

/-!
# Part L4, block D, part 2 (#1010): a row's events keep the frame invariant

`execRow_induction` follows the actual execution. For each valid output
holder, `rowSelected_at_finish` needs the selection at a prefix only when
the remaining records do not bind that holder. This starts preservation at
the last binding, or on entry when there is no binding. The other clauses
of the invariant, the shape of what a holder selects among them
(`RowHeldFit`), are needed only at the finish.
-/

namespace Kernel

section
variable {Ty : Type} [DecidableEq Ty] {c : Ctx Ty} {val : Valuation} {entry : Store}
  {act : ActId} {before later : Nat → Option Store} {xs ys : List Access}
  {ss ts : List (SAccess Ty)} {stop : Option Store}

/-- A cut depends only on the previous results and the current address. -/
theorem crossingAt_of_prefix {n : Nat} {now : Option Store}
    (prior : ss.take n = ts.take n) (next : ss[n]? = ts[n]?)
    (same : ∀ i, i < n → foundAt before xs i = foundAt later ys i)
    (h : crossingAt c val entry later act ys ts n now = true) :
    crossingAt c val entry before act xs ss n now = true := by
  have eq : (fun i => if i < n then foundAt before xs i else none) =
      (fun i => if i < n then foundAt later ys i else none) := by
    funext i
    split
    · exact same i ‹_›
    · rfl
  unfold crossingAt
  rw [prior, next, eq]
  exact h

/-- Restrict completed checks to the successful accesses of a shorter row.
The shorter row need not have an access after its cut. -/
theorem completedCrossings_prefix (size : xs.length ≤ ys.length)
    (static : ∀ n, n < xs.length → ss.take n = ts.take n ∧ ss[n]? = ts[n]?)
    (made : ∀ n, n < xs.length → xs[n]? = ys[n]?)
    (stores : ∀ n, n < xs.length → before n = later n)
    (h : completedCrossings c val entry later act ys ts stop = true) :
    completedCrossings c val entry before act xs ss none = true := by
  have results : ∀ i, i < xs.length → foundAt before xs i = foundAt later ys i := by
    intro i lt
    unfold foundAt
    rw [made i lt, stores i lt]
  refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_, rfl⟩
  intro n mem
  have lt := List.mem_range.mp mem
  obtain ⟨prior, next⟩ := static n lt
  have checks := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).1 n
    (List.mem_range.mpr (Nat.lt_of_lt_of_le lt size))
  obtain ⟨useNow, result⟩ := Bool.and_eq_true_iff.mp checks
  refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
  · rw [stores n lt]
    exact crossingAt_of_prefix prior next (fun i hi => results i (Nat.lt_trans hi lt)) useNow
  · rw [next, results n lt]
    exact result

/-- At a next attempt on a successful run the actual store is the store
before that access. The attempt uses none of its result. -/
theorem completedCrossings_attempt {a : Access} {s : Store}
    (here : before xs.length = some s)
    (h : completedCrossings c val entry before act (xs ++ a :: ys) ss none = true) :
    completedCrossings c val entry before act xs ss (some s) = true := by
  have made : ∀ i, i < xs.length → xs[i]? = (xs ++ a :: ys)[i]? :=
    fun _ lt => (List.getElem?_append_left lt).symm
  have prefixChecks := completedCrossings_prefix (ss := ss) (by simp) (fun _ _ => ⟨rfl, rfl⟩)
    made (fun _ _ => rfl) h
  have step := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).1 xs.length (by simp)
  have useNow := (Bool.and_eq_true_iff.mp step).1
  rw [here] at useNow
  refine Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp prefixChecks).1, ?_⟩
  refine crossingAt_of_prefix rfl rfl ?_ useNow
  intro i lt
  unfold foundAt
  rw [made i lt]

end

variable {kw : ReadWidths}

/-- The bindings an event writes a reference to: the reference variables it
binds and an atomic statement's bindings, each of which its begin binds to
its object's state [SHARE-2]. -/
def refWrites {Ty : Type} (e : Ev Ty) : List String :=
  e.boundRefs ++ e.begun

section
variable {P : Type}

/-- Induction along a successful execution. The step gets both the path to
the instruction and the execution from its continuation to the given result.
A claim that leaves the store unchanged still advances the records. -/
theorem execRow_induction (r : StrandReach) (start : Row P) (initial final : Store)
    (events : List RowEvent) (ctl : Control P) (ok : execRow r start initial [] = .ok final events ctl)
    (Q : Store → List RowEvent → Prop) (entry : Q initial [])
    (step : ∀ {row s acc a added next t},
      RowPrefix r start initial row s acc → RowAdvance r row s a added next t →
      execRow r next t (acc ++ added) = .ok final events ctl → Q s acc → Q t (acc ++ added)) :
    Q final events := by
  suffices walk : ∀ (row : Row P) (s : Store) (acc : List RowEvent),
      RowPrefix r start initial row s acc → execRow r row s acc = .ok final events ctl →
      Q s acc → Q final events from walk start initial [] .entry ok entry
  intro row
  induction row with
  | read p k ih =>
    intro s acc path run q
    simp only [execRow] at run
    split at run
    · rename_i v hd hg
      have move : RowAdvance r (.read p k) s _ _ (k v) s := .read rfl hd hg
      exact ih v _ _ (.step path move) run (step path move run q)
    · cases run
  | consume p k mark ih =>
    intro s acc path run q
    simp only [execRow] at run
    split at run
    · rename_i v t hd hg hp
      have move : RowAdvance r (.consume p k mark) s _ _ (k v) t := .consume rfl hd hg hp
      exact ih v _ _ (.step path move) run (step path move run q)
    · cases run
  | write p v next ih =>
    intro s acc path run q
    simp only [execRow] at run
    split at run
    · rename_i t hd hp
      have move : RowAdvance r (.write p v next) s _ _ next t := .write rfl hd hp
      exact ih _ _ (.step path move) run (step path move run q)
    · cases run
  | claim p u k ih =>
    intro s acc path run q
    simp only [execRow] at run
    split at run
    · rename_i old hd hg
      split at run
      · rename_i hu
        have move : RowAdvance r (.claim p u k) s _ _ (k old) s :=
          .claim rfl hd hg hu rfl
        exact ih old _ _ (.step path move) run (step path move run q)
      · rename_i v hu
        split at run
        · rename_i t hp
          have move : RowAdvance r (.claim p u k) s _ _ (k old) t :=
            .claim rfl hd hg hu hp
          exact ih old _ _ (.step path move) run (step path move run q)
        · cases run
    · cases run
  | outside why =>
    intro s acc _ run
    simp [execRow] at run
  | finish c =>
    intro s acc _ run q
    simp only [execRow, RowResult.ok.injEq] at run
    rw [← run.1, ← run.2.1]
    exact q

/-- No row changes a frozen value. -/
theorem execRow_frozen {r : StrandReach} {start : Row P} {initial final : Store} {events : List RowEvent}
    {ctl : Control P} (ok : execRow r start initial [] = .ok final events ctl) :
    final.frozenRoots = initial.frozenRoots :=
  execRow_induction r start initial final events ctl ok (fun s _ => s.frozenRoots = initial.frozenRoots) rfl
    fun _ move _ same => (RowEdit.advance_frozen move).trans same

/-- Cutting a row replaces its continuation with a finish. That execution
cannot edit frozen storage, even if the original continuation gets stuck. -/
theorem rowStoreBefore_frozen {C : Type} [Code C P] {c : C} {m : Machine P} {st : Strand P}
    {f : Frame P} {n : Nat} {u : Store} (cut : rowStoreBefore c m st f n = some u) :
    u.frozenRoots = m.store.frozenRoots := by
  unfold rowStoreBefore at cut
  split at cut
  · cases cut
    rfl
  dsimp only at cut
  split at cut
  · rename_i ok
    cases cut
    exact execRow_frozen ok
  · cases cut

/-- Transfer a property of object identities and content types from row
entry to every type found at a cut. The only additional entry sources are
the states of typed shared handles. Nested handles are read at entry too. -/
theorem PrefixHandleOrigins.transfer {C Ty : Type} [Code C P] [DecidableEq Ty]
    {R : Realized C P Ty} {m : Machine P} (origins : PrefixHandleOrigins R m)
    {s : StrandId} {st : Strand P} {f : Frame P} (run : RunningFrame R.code R.env m s st f)
    {n : Nat} {u : Store} (cut : rowStoreBefore R.code m st f n = some u)
    (A : ObjId → Ty → Prop)
    (entry : ∀ p o t, RowEdit.handleHead R.tc m.store (stackRootTy R.prog R.nodeOf st.frames m.store) p = some (o, t) → A o t)
    (opened : ∀ i a, (i, ObjKind.shared, a) ∈ storedHandles R.tc (stackRootTy R.prog R.nodeOf st.frames m.store) m.store →
      ∀ (q : Place) (o : ObjId) (t : Ty), q.root = .state i →
        RowEdit.handleHead R.tc m.store (fun r => if r = .state i then some a else none) q = some (o, t) → A o t)
    (nested : ∀ x t, A x t → ∀ v, m.store.root? (.frozen x) = some (.owned v) →
      ∀ l y e w, v.at? l = some (.handle y) → typeAtPath R.tc t v l = some e →
        R.tc.frozenType e = some w → A y w)
    {hs : List Place} {o : ObjId} {t : Ty}
    (found : RowEdit.reachTy R.tc u (stackRootTy R.prog R.nodeOf st.frames u) hs (.frozen o) = some t) : A o t := by
  refine RowEdit.reachTy_induction A ?_ ?_ found
  · intro q _ x a w get addr ty
    have head : RowEdit.handleHead R.tc u (stackRootTy R.prog R.nodeOf st.frames u) q = some (x, w) := by
      simp [RowEdit.handleHead, get, addr, ty]
    rcases origins s st f run n u cut q x w head with ⟨p, h⟩ | ⟨i, b, root, _, _, named, h⟩
    · exact entry p x w h
    · exact opened i b named q x w root h
  · intro x a prior v root
    rw [RowEdit.frozen_root (rowStoreBefore_frozen cut)] at root
    exact nested x a prior v root

/-- A binding adds a trace record without consuming a static access. -/
theorem RowAdvance.one_access {r : StrandReach} {row next : Row P} {s t : Store}
    {a : Access} {added : List RowEvent} (h : RowAdvance r row s a added next t) :
    RowEvent.accesses added = [a] := by
  cases h with
  | write =>
    unfold RowEvent.ofWrite
    split <;> rfl
  | _ => rfl

theorem RowEvent.accesses_append (xs ys : List RowEvent) :
    RowEvent.accesses (xs ++ ys) = RowEvent.accesses xs ++ RowEvent.accesses ys := by
  simp [RowEvent.accesses]

/-- Every access a row makes other than a read is admitted under the write
holdings of its reach. -/
theorem row_admitted {r : StrandReach} {row : Row P} {initial final : Store} {evs : List RowEvent}
    {ctl : Control P} (ok : execRow r row initial [] = .ok final evs ctl) :
    ∀ a ∈ RowEvent.accesses evs, a.kind ≠ .read → a.admitted r.writeHolding = true := by
  refine execRow_induction r row initial final evs ctl ok
    (fun _ acc => ∀ a ∈ RowEvent.accesses acc, a.kind ≠ .read → a.admitted r.writeHolding = true)
    ?_ ?_
  · intro a ha
    simp [RowEvent.accesses] at ha
  · intro row' s acc a added next t _ adv _ q0
    intro a' ha' hk
    rw [RowEvent.accesses_append, adv.one_access] at ha'
    rcases List.mem_append.mp ha' with h | h
    · exact q0 a' h hk
    · have e : a' = a := List.mem_singleton.mp h
      rw [e] at hk ⊢
      cases adv with
      | read ha _ _ => exact absurd (by rw [ha]) hk
      | consume ha hd _ _ =>
        unfold Access.defined at hd
        simp only [Bool.and_eq_true] at hd
        exact hd.2
      | write ha hd _ =>
        unfold Access.defined at hd
        simp only [Bool.and_eq_true] at hd
        exact hd.2
      | claim ha hd _ _ _ =>
        unfold Access.defined at hd
        simp only [Bool.and_eq_true] at hd
        exact hd.2

/-- One instruction either leaves the store alone or puts one value or hole. -/
theorem RowAdvance.storeEffect {r : StrandReach} {row next : Row P} {s t : Store}
    {a : Access} {added : List RowEvent} (h : RowAdvance r row s a added next t) :
    (t = s ∧ (a.kind = .write → ∃ v, s.get? a.place = some v)) ∨
    ∃ v, s.put a.place v = some t ∧ a.kind ≠ .read ∧ (v = none → a.kind = .consume) := by
  cases h with
  | read ha _ _ => exact .inl ⟨rfl, by simp [ha]⟩
  | consume ha _ _ hp => exact .inr ⟨none, hp, by simp [ha], by simp [ha]⟩
  | write ha _ hp => exact .inr ⟨_, hp, by simp [ha], by simp⟩
  | claim ha _ hg _ hp =>
    split at hp
    · exact .inl ⟨(Option.some.inj hp).symm, fun _ => ⟨_, hg⟩⟩
    · exact .inr ⟨_, hp, by simp [ha], by simp⟩

/-- An instruction's records begin with its access; a binding's record
follows it. -/
theorem RowAdvance.starts {r : StrandReach} {row next : Row P} {s t : Store}
    {a : Access} {added : List RowEvent} (h : RowAdvance r row s a added next t) :
    ∃ v rest, added = .access a v :: rest := by
  cases h with
  | read => exact ⟨none, [], rfl⟩
  | consume => exact ⟨_, [], rfl⟩
  | write =>
    unfold RowEvent.ofWrite
    split
    · exact ⟨none, _, rfl⟩
    · exact ⟨none, [], rfl⟩
  | claim => exact ⟨_, [], rfl⟩

/-- Truncating one instruction later executes precisely the same instruction,
including the claim that records an access without changing the store. -/
theorem RowAdvance.beforeAccess {r : StrandReach} {row next : Row P} {s t : Store}
    {a : Access} {added : List RowEvent} (point : P) (n : Nat) (acc : List RowEvent)
    (h : RowAdvance r row s a added next t) :
    execRow r (Row.beforeAccess point (n + 1) row) s acc =
      execRow r (Row.beforeAccess point n next) t (acc ++ added) := by
  cases h with
  | read ha hd hg => subst a; simp only [Row.beforeAccess, execRow, hd, hg]
  | consume ha hd hg hp => subst a; simp only [Row.beforeAccess, execRow, hd, hg, hp]
  | write ha hd hp => subst a; simp only [Row.beforeAccess, execRow, hd, hp]
  | claim ha hd hg hu hp =>
    subst a
    rw [Row.beforeAccess, execRow]
    simp only [hd, hg, hu]
    split at hp
    · cases hp; rfl
    · dsimp only at hp ⊢
      rw [hp]

private theorem prefix_records (xs ys : List RowEvent) :
    RowEvent.accesses (xs ++ ys) = RowEvent.accesses xs ++ RowEvent.accesses ys := by
  simp only [RowEvent.accesses, List.filterMap_append]

/-- The row cut before the access after a prefix's runs to where the prefix
ends, from the start of the row. -/
theorem RowPrefix.beforeAccess {r : StrandReach} {start row : Row P} {initial s : Store}
    {acc : List RowEvent} (point : P) (h : RowPrefix r start initial row s acc) (n : Nat) :
    execRow r (Row.beforeAccess point ((RowEvent.accesses acc).length + n) start) initial [] =
      execRow r (Row.beforeAccess point n row) s acc := by
  induction h generalizing n with
  | entry => simp [RowEvent.accesses]
  | step pre step ih =>
    simp only [prefix_records, step.one_access, List.length_append, List.length_singleton,
      Nat.add_assoc, Nat.add_comm 1 n]
    rw [ih, step.beforeAccess point n _]

end

section
variable {P : Type}

/-- The store before the access a row's prefix ends at is the one the prefix
leaves (`Row.storeBefore`). -/
theorem RowPrefix.storeBefore {r : StrandReach} {point : P} {start row : Row P} {entry s : Store}
    {acc : List RowEvent} (h : RowPrefix r start entry row s acc) :
    start.storeBefore r point entry (RowEvent.accesses acc).length = some s := by
  have e := h.beforeAccess point 0
  rw [Nat.add_zero] at e
  have e0 : execRow r (Row.beforeAccess point 0 row) s acc = .ok s acc (.goto point) := by
    simp only [Row.beforeAccess, execRow]
  rw [e0] at e
  unfold Row.storeBefore
  by_cases hz : (RowEvent.accesses acc).length = 0
  · rw [ite_eq_left (by simp [hz])]
    rw [hz] at e
    simp only [Row.beforeAccess, execRow, RowResult.ok.injEq] at e
    rw [e.1]
  · rw [ite_eq_right (by simp [hz])]
    simp only [e]

end

/-! ## From a machine prefix to a static event -/

section
variable {Ty : Type}

/-- A row's access and the static access at its index match. -/
theorem accessesMatch_at {tc : TypeCells Ty} {val : Valuation} {entry : Store} {act : ActId}
    {dest : List Place} (pre : List Access) (a : Access) (post : List Access) :
    ∀ (before : Nat → Option Store) (ss : List (SAccess Ty)),
      accessesMatch tc val entry before act dest (pre ++ a :: post) ss = true →
      ∃ sa, ss[pre.length]? = some sa ∧
        (before pre.length).any (fun now => accessMatches tc val entry now act dest a sa) = true := by
  induction pre with
  | nil =>
    intro before ss h
    cases ss with
    | nil => simp [accessesMatch] at h
    | cons sa ss =>
      simp only [List.nil_append, accessesMatch, Bool.and_eq_true] at h
      exact ⟨sa, rfl, h.1⟩
  | cons b pre ih =>
    intro before ss h
    cases ss with
    | nil => simp [accessesMatch] at h
    | cons sb ss =>
      simp only [List.cons_append, accessesMatch, Bool.and_eq_true] at h
      obtain ⟨sa, hi, hm⟩ := ih (fun n => before (n + 1)) ss h.2
      exact ⟨sa, by simpa only [List.length_cons, List.getElem?_cons_succ] using hi, hm⟩

/-- The access a step makes after the records `acc ++ pre` is at the written
place of the static access at its index (`accessHeld`), in the store before
it, given the walk of the held accesses from the records `acc` on. -/
theorem accessesHeld_at [DecidableEq Ty] {rt : Store → Root → Option Ty} {c : Ctx Ty} {val : Valuation} {entry : Store}
    {before : Nat → Option Store} {act : ActId}
    {a : Access} {v : Option Held} {post : List RowEvent} {sa : SAccess Ty} (pre : List RowEvent) :
    ∀ (acc : List RowEvent) (ss : List (SAccess Ty)),
      accessesHeldFrom c val entry before rt act acc (pre ++ .access a v :: post) ss = true →
      ss[(RowEvent.accesses pre).length]? = some sa →
      (before (RowEvent.accesses (acc ++ pre)).length).any
        (fun now => accessHeld c val entry now (rt now) act (acc ++ pre) a sa) = true := by
  induction pre with
  | nil =>
    intro acc ss h hi
    cases ss with
    | nil => simp at hi
    | cons s ss =>
      have hs : s = sa := by simpa [RowEvent.accesses] using hi
      subst hs
      simp only [List.nil_append, accessesHeldFrom, Bool.and_eq_true] at h
      simpa only [List.append_nil] using h.1
  | cons e pre ih =>
    intro acc ss h hi
    cases e with
    | refBind r ts base =>
      simp only [List.cons_append, accessesHeldFrom] at h
      have hk := ih (acc ++ [.refBind r ts base]) ss h (by simpa [RowEvent.accesses] using hi)
      simpa only [List.append_assoc, List.singleton_append] using hk
    | access b w =>
      cases ss with
      | nil => simp at hi
      | cons s ss =>
        simp only [List.cons_append, accessesHeldFrom, Bool.and_eq_true] at h
        have hk := ih (acc ++ [.access b w]) ss h.2 (by simpa [RowEvent.accesses] using hi)
        simpa only [List.append_assoc, List.singleton_append] using hk

/-- Locate an access inside the current event or give its index in the
remaining events, including the case of an event with no accesses. -/
private theorem in_event_or_rest {α : Type} (xs ys : List α) (i : Nat) (x : α)
    (h : (xs ++ ys)[i]? = some x) :
    (∃ left right, xs = left ++ x :: right ∧ i = left.length) ∨
    (∃ j, ys[j]? = some x ∧ i = xs.length + j) := by
  induction xs generalizing i with
  | nil => exact .inr ⟨i, h, by simp⟩
  | cons a xs ih =>
    cases i with
    | zero =>
      simp only [List.cons_append, List.getElem?_cons_zero, Option.some.injEq] at h
      exact .inl ⟨[], xs, by simp [h], rfl⟩
    | succ i =>
      simp only [List.cons_append, List.getElem?_cons_succ] at h
      rcases ih i h with ⟨l, r, he, hi⟩ | ⟨j, hj, hi⟩
      · exact .inl ⟨a :: l, r, by simp [he], by simp [hi]⟩
      · exact .inr ⟨j, hj, by simp only [List.length_cons]; omega⟩

private theorem event_at [DecidableEq Ty] (c : Ctx Ty) (es : List (Ev Ty)) (k : Nat) (st : AState Ty)
    (i : Nat) (sa : SAccess Ty) (h : (nodeAccessesFrom kw c k st es)[i]? = some sa) :
    ∃ (pre : List (Ev Ty)) (e : Ev Ty) (post : List (Ev Ty)) (left right : List (SAccess Ty)),
      es = pre ++ e :: post ∧
      evAccesses kw c (pre.foldl (fun s ev => (evStep c s ev).1) st) (k + pre.length) e = left ++ sa :: right ∧
      i = (nodeAccessesFrom kw c k st pre).length + left.length := by
  induction es generalizing k st i with
  | nil => simp [nodeAccessesFrom] at h
  | cons e es ih =>
    rw [nodeAccessesFrom] at h
    rcases in_event_or_rest _ _ _ _ h with ⟨l, r, he, hi⟩ | ⟨j, hj, hi⟩
    · exact ⟨[], e, es, l, r, rfl, he, by simpa [nodeAccessesFrom] using hi⟩
    · obtain ⟨pre, ev, post, l, r, hes, hev, hn⟩ := ih (k + 1) (evStep c st e).1 j hj
      refine ⟨e :: pre, ev, post, l, r, by simp [hes], ?_, ?_⟩
      · simp only [List.foldl_cons, List.length_cons]
        rw [show k + (pre.length + 1) = k + 1 + pre.length by omega]
        exact hev
      · simp only [nodeAccessesFrom, List.length_append]
        omega

end

/-! ## Exempting more paths

A fit with some paths exempt holds with any more paths exempt: what one list
exempts, a part, a slot or a window offset, the larger list exempts too. With
no exemptions on the premise side this exempts the pending destination on
entry. -/

section
variable {Ty : Type} {tc : TypeCells Ty}

theorem mem_pathsUnder {ps : List Path} {i : Nat} {y : Path} : y ∈ pathsUnder ps i ↔ i :: y ∈ ps := by
  unfold pathsUnder
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨p, hp, h⟩
    cases p with
    | nil => simp at h
    | cons j rest =>
      by_cases hj : j = i
      · subst hj
        simp only [beq_self_eq_true, ite_true, Option.some.injEq] at h
        subst h
        exact hp
      · simp [hj] at h
  · intro h
    exact ⟨i :: y, h, by simp⟩

theorem sub_pathsUnder {ps ps' : List Path} (h : ∀ y ∈ ps, y ∈ ps') (i : Nat) :
    ∀ y ∈ pathsUnder ps i, y ∈ pathsUnder ps' i :=
  fun _ hy => mem_pathsUnder.mpr (h _ (mem_pathsUnder.mp hy))

theorem sub_contains {ps ps' : List Path} (h : ∀ y ∈ ps, y ∈ ps') (hc : ps.contains [] = true) :
    ps'.contains [] = true :=
  List.contains_iff_mem.mpr (h _ (List.contains_iff_mem.mp hc))

theorem fits_of_contains {n : Nat} {t : Ty} {v : Owned} {ps : List Path} (h : ps.contains [] = true) :
    fitsF tc (n + 1) t v ps = true := by
  simp only [fitsF, h, ↓reduceIte]

/-- Parts fit part by part: what one test asks of each part the other gives. -/
theorem parts_point {F G : Ty → Owned → List Path → Bool} {ps ps' : List Path} :
    ∀ (k : Nat) (fs : List Ty) (parts : Parts),
    (∀ i ft, fs[i]? = some ft → parts.get? i = some none →
      (pathsUnder ps (k + i)).contains [] = true → (pathsUnder ps' (k + i)).contains [] = true) →
    (∀ i ft w, fs[i]? = some ft → parts.get? i = some (some w) →
      ((pathsUnder ps (k + i)).contains [] || F ft w (pathsUnder ps (k + i))) = true →
      ((pathsUnder ps' (k + i)).contains [] || G ft w (pathsUnder ps' (k + i))) = true) →
    partsFitF F ps k fs parts = true → partsFitF G ps' k fs parts = true
  | _, [], .nil, _, _, _ => rfl
  | _, [], .full _ _, _, _, h => by simp [partsFitF] at h
  | _, [], .vacant _, _, _, h => by simp [partsFitF] at h
  | _, _ :: _, .nil, _, _, h => by simp [partsFitF] at h
  | k, t :: ts, .full w rest, vac, ful, h => by
    simp only [partsFitF, Bool.and_eq_true] at h ⊢
    refine ⟨by simpa using ful 0 t w rfl rfl (by simpa using h.1), ?_⟩
    refine parts_point (k + 1) ts rest (fun i ft hi hv => ?_) (fun i ft w' hi hw => ?_) h.2
    · have := vac (i + 1) ft (by simpa using hi) (by simpa [Parts.get?] using hv)
      rwa [show k + (i + 1) = k + 1 + i by omega] at this
    · have := ful (i + 1) ft w' (by simpa using hi) (by simpa [Parts.get?] using hw)
      rwa [show k + (i + 1) = k + 1 + i by omega] at this
  | k, t :: ts, .vacant rest, vac, ful, h => by
    simp only [partsFitF, Bool.and_eq_true] at h ⊢
    refine ⟨by simpa using vac 0 t rfl rfl (by simpa using h.1), ?_⟩
    refine parts_point (k + 1) ts rest (fun i ft hi hv => ?_) (fun i ft w' hi hw => ?_) h.2
    · have := vac (i + 1) ft (by simpa using hi) (by simpa [Parts.get?] using hv)
      rwa [show k + (i + 1) = k + 1 + i by omega] at this
    · have := ful (i + 1) ft w' (by simpa using hi) (by simpa [Parts.get?] using hw)
      rwa [show k + (i + 1) = k + 1 + i by omega] at this

/-- Slots fit slot by slot. -/
theorem slots_point {F G : Owned → List Path → Bool} {ps ps' : List Path} :
    ∀ (k : Nat) (parts : Parts),
    (∀ i w, parts.get? i = some (some w) →
      ((pathsUnder ps (k + i)).contains [] || F w (pathsUnder ps (k + i))) = true →
      ((pathsUnder ps' (k + i)).contains [] || G w (pathsUnder ps' (k + i))) = true) →
    slotsFitF F ps k parts = true → slotsFitF G ps' k parts = true
  | _, .nil, _, _ => rfl
  | k, .vacant rest, ful, h => by
    simp only [slotsFitF] at h ⊢
    refine slots_point (k + 1) rest (fun i w hw => ?_) h
    have := ful (i + 1) w (by simpa [Parts.get?] using hw)
    rwa [show k + (i + 1) = k + 1 + i by omega] at this
  | k, .full w rest, ful, h => by
    simp only [slotsFitF, Bool.and_eq_true] at h ⊢
    refine ⟨by simpa using ful 0 w rfl (by simpa using h.1), ?_⟩
    refine slots_point (k + 1) rest (fun i w' hw => ?_) h.2
    have := ful (i + 1) w' (by simpa [Parts.get?] using hw)
    rwa [show k + (i + 1) = k + 1 + i by omega] at this

/-- The shape of a storage whose window test passes. -/
theorem window_form {t : Ty} {v : Owned} {f : Nat → Bool} (h : windowShapedExcept tc t v f = true) :
    ∃ hp tag b1 s1 len b2 s2 cap b3 s3 head sh st xs rest,
      v = .agg hp tag (.full (.int b1 s1 len) (.full (.int b2 s2 cap) (.full (.int b3 s3 head)
        (.full (.agg sh st xs) rest)))) := by
  unfold windowShapedExcept at h
  split at h
  · first
    | exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
    | (rename_i heq; exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, heq⟩)
  · contradiction

/-- The window test of a storage value, unfolded. -/
theorem window_iff {t : Ty} {hp tag b1 s1 len b2 s2 cap b3 s3 head sh st} {xs rest : Parts}
    {f : Nat → Bool} :
    windowShapedExcept tc t (.agg hp tag (.full (.int b1 s1 len) (.full (.int b2 s2 cap)
      (.full (.int b3 s3 head) (.full (.agg sh st xs) rest))))) f = true ↔
    (xs.length = cap.toNat ∧ filledEnd tc t len.toNat cap.toNat ≤ cap.toNat ∧
      afterSlots tc t len cap rest = true) ∧
    ∀ j, j < cap.toNat → (f j ||
      match xs.get? j with
      | some (some _) =>
        ((offsets 0 (filledEnd tc t len.toNat cap.toNat)).map
          ((tc.subscript t).slot head.toNat cap.toNat)).contains j
      | some none =>
        !((offsets 0 (filledEnd tc t len.toNat cap.toNat)).map
          ((tc.subscript t).slot head.toNat cap.toNat)).contains j
      | none => false) = true := by
  unfold windowShapedExcept
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, and_assoc]
  exact Iff.rfl

theorem window_mono {t : Ty} {v : Owned} {f f' : Nat → Bool} (hf : ∀ j, f j = true → f' j = true)
    (h : windowShapedExcept tc t v f = true) : windowShapedExcept tc t v f' = true := by
  obtain ⟨hp, tag, b1, s1, len, b2, s2, cap, b3, s3, head, sh, st, xs, rest, rfl⟩ := window_form h
  rw [window_iff] at h ⊢
  refine ⟨h.1, fun j hj => ?_⟩
  have hj' := h.2 j hj
  simp only [Bool.or_eq_true] at hj' ⊢
  rcases hj' with e | m
  · exact .inl (hf j e)
  · exact .inr m

/-- A map's entries fit cell by cell. -/
theorem sparse_mono {fit : Owned → List Path → Bool} {ps ps' : List Path}
    (mono : ∀ v qs qs', (∀ y ∈ qs, y ∈ qs') → fit v qs = true → fit v qs' = true)
    (hps : ∀ y ∈ ps, y ∈ ps') : ∀ (s : Sparse) (start : Nat),
    Sparse.fits fit ps s start = true → Sparse.fits fit ps' s start = true
  | .nil _, _, h => h
  | .cell k parts tail, start, h => by
    simp only [Sparse.fits, Bool.and_eq_true] at h ⊢
    refine ⟨?_, sparse_mono mono hps tail (start + k + 1) h.2⟩
    have here := h.1
    simp only [Bool.or_eq_true] at here ⊢
    rcases here with hc | hf
    · exact .inl (sub_contains (sub_pathsUnder hps _) hc)
    · right
      cases parts with
      | nil => cases hf
      | full _ _ | vacant _ => exact mono _ _ _ (sub_pathsUnder hps _) hf

/-- A fit holds with more paths exempt. -/
theorem fitsF_mono : ∀ (n : Nat) (t : Ty) (v : Owned) (ps ps' : List Path),
    (∀ y ∈ ps, y ∈ ps') → fitsF tc n t v ps = true → fitsF tc n t v ps' = true
  | 0, _, _, _, _, _, h => by simp [fitsF] at h
  | n + 1, t, v, ps, ps', hps, h => by
    by_cases e' : ps'.contains [] = true
    · exact fits_of_contains e'
    have e : ps.contains [] = false := by
      cases hc : ps.contains [] with
      | false => rfl
      | true => exact absurd (sub_contains hps hc) e'
    have e'' : ps'.contains [] = false := Bool.eq_false_iff.mpr e'
    simp only [fitsF, e, e'', Bool.false_eq_true, ↓reduceIte] at h ⊢
    have mono : ∀ (t : Ty) (w : Owned) (qs qs' : List Path), (∀ y ∈ qs, y ∈ qs') →
        fitsF tc n t w qs = true → fitsF tc n t w qs' = true :=
      fun t w qs qs' hq f => fitsF_mono n t w qs qs' hq f
    cases v with
    | int _ _ _ => exact h
    | float _ _ => exact h
    | unit => exact h
    | handle _ => exact h
    | keyed _ => exact h
    | agg heap tag parts =>
      simp only [Bool.and_eq_true] at h ⊢
      refine ⟨h.1, ?_⟩
      have body := h.2
      have pm : ∀ (fs : List Ty), partsFitF (fitsF tc n) ps 0 fs parts = true →
          partsFitF (fitsF tc n) ps' 0 fs parts = true := fun fs hf =>
        parts_point 0 fs parts
          (fun i _ _ _ hc => sub_contains (sub_pathsUnder hps _) hc)
          (fun i ft w _ _ hc => by
            simp only [Bool.or_eq_true] at hc ⊢
            rcases hc with hc | hc
            · exact .inl (sub_contains (sub_pathsUnder hps _) hc)
            · exact .inr (mono _ _ _ _ (sub_pathsUnder hps _) hc)) hf
      cases he : tc.elem t with
      | none =>
        cases hv : tc.variants t with
        | nil =>
          simp only [he, hv] at body ⊢
          split at body
          · rename_i isSet
            rw [ite_eq_left isSet]
            exact body
          · rename_i notSet
            rw [ite_eq_right notSet]
            exact pm _ body
        | cons f fs =>
          cases hh : (f :: fs)[tag]? with
          | none => simp [he, hv, hh] at body
          | some ts =>
            simp only [he, hv, hh, Bool.and_eq_true] at body ⊢
            exact ⟨body.1, pm _ body.2⟩
      | some e =>
        have sl := sub_pathsUnder hps Layout.slots
        cases hk : tc.keyed t with
        | true =>
          simp only [he, hk, ↓reduceIte] at body ⊢
          split at body <;> try contradiction
          have hb := Bool.and_eq_true_iff.mp body
          exact Bool.and_eq_true_iff.mpr ⟨hb.1, sparse_mono (mono e) sl _ 0 hb.2⟩
        | false =>
          simp only [he, hk, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at body ⊢
          refine ⟨window_mono (fun j hj => sub_contains (sub_pathsUnder sl j) hj) body.1, ?_, body.2.2⟩
          have slots := body.2.1
          split at slots
          · exact slots_point 0 _ (fun i w _ hc => by
              simp only [Bool.or_eq_true] at hc ⊢
              rcases hc with hc | hc
              · exact .inl (sub_contains (sub_pathsUnder sl _) hc)
              · exact .inr (mono _ _ _ _ (sub_pathsUnder sl _) hc)) slots
          · contradiction

theorem exempt_sub {L L' : List Place} (h : ∀ d ∈ L, d ∈ L') (x : Place) :
    ∀ y ∈ exemptUnder x L, y ∈ exemptUnder x L' := by
  intro y hy
  unfold exemptUnder at hy ⊢
  obtain ⟨l, hl, hf⟩ := List.mem_filterMap.mp hy
  exact List.mem_filterMap.mpr ⟨l, h l hl, hf⟩

theorem holdsFit_of_exempt {s : Store} {t : Ty} {q : Place} {L : List Place}
    (h : (exemptUnder q L).contains [] = true) : holdsFitExcept tc s t q L = true := by
  simp only [holdsFitExcept, h, Bool.true_or]

theorem holdsFit_get {s : Store} {t : Ty} {q : Place} {L : List Place}
    (h : holdsFitExcept tc s t q L = true) (no : (exemptUnder q L).contains [] = false) :
    ∃ v, s.get? q = some (.owned v) ∧ fitsF tc (v.size + 1) t v (exemptUnder q L) = true := by
  unfold holdsFitExcept at h
  simp only [no, Bool.false_or] at h
  split at h
  · rename_i v hv
    exact ⟨v, hv, h⟩
  · contradiction

/-- Whether a place's value fits reads the store only at the place. -/
theorem holdsFitExcept_same {u s : Store} {t : Ty} {q : Place} {holes : List Place}
    (same : u.get? q = s.get? q) : holdsFitExcept tc u t q holes = holdsFitExcept tc s t q holes := by
  unfold holdsFitExcept
  rw [same]

/-- Whether a selection fits reads the store only at the places it selects. -/
theorem selFitsExcept_same {u s : Store} {t : Ty} {holes : List Place} {sel : Sel}
    (same : ∀ q ∈ sel.places, u.get? q = s.get? q) :
    selFitsExcept tc u holes t (some sel) = selFitsExcept tc s holes t (some sel) := by
  cases sel with
  | one q =>
    simp only [selFitsExcept]
    exact holdsFitExcept_same (same q (by simp [Sel.places]))
  | elems b es =>
    simp only [selFitsExcept]
    cases hr : tc.rangeElem? t with
    | none => rfl
    | some e =>
      have each : ∀ q ∈ es, holdsFitExcept tc u e q holes = holdsFitExcept tc s e q holes :=
        fun q hq => holdsFitExcept_same (same q hq)
      rw [Bool.eq_iff_iff]
      simp only [List.all_eq_true]
      exact ⟨fun h q hq => by rw [← each q hq]; exact h q hq,
        fun h q hq => by rw [each q hq]; exact h q hq⟩

/-- The fit of what a binding holds reads only the values at the places it
selects and at the key sets and handles it depends on, and the frozen values
stored handles name. -/
theorem heldFits_same {u s : Store} {holes : List Place} {b : Body Ty} {x : String} {held : Held}
    (same : ∀ sel, held.sel? = some sel → ∀ q ∈ sel.places, u.get? q = s.get? q)
    (sameKeys : ∀ q ∈ held.selectors, u.get? q = s.get? q) (kept : HandlesKept s u) :
    heldFits tc u holes b x held = heldFits tc s holes b x held := by
  have fit : ∀ t, selFitsExcept tc u holes t held.sel? = selFitsExcept tc s holes t held.sel? := by
    intro t
    cases hs : held.sel? with
    | none => rfl
    | some sel => exact selFitsExcept_same (same sel hs)
  unfold heldFits
  cases hd : b.decl? x with
  | none => rfl
  | some p =>
    rcases p with ⟨t, m⟩
    cases m
    · rfl
    · show (selFitsExcept tc u holes t held.sel? && selectorRootsLive u held) =
        (selFitsExcept tc s holes t held.sel? && selectorRootsLive s held)
      rw [fit t, Anchors.live_same sameKeys kept]

/-- `heldFits_same` at a captured selection. -/
theorem heldFits_capture_same {u s : Store} {holes : List Place} {b : Body Ty} {x : String} {sel : Sel}
    {ks : List Place} (same : ∀ q ∈ sel.places, u.get? q = s.get? q)
    (sameKeys : ∀ q ∈ ks, u.get? q = s.get? q) (kept : HandlesKept s u) :
    heldFits tc u holes b x (sel.capture ks) = heldFits tc s holes b x (sel.capture ks) := by
  have hs : (sel.capture ks).sel? = some sel := by cases sel <;> rfl
  have hk : (sel.capture ks).selectors = ks := by cases sel <;> rfl
  refine heldFits_same (fun other h => ?_) (by rw [hk]; exact sameKeys) kept
  obtain rfl := Option.some.inj (hs.symm.trans h)
  exact same

/-- A held place's fit holds with more holes. -/
theorem holdsFit_mono {s : Store} {t : Ty} {q : Place} {L L' : List Place} (hL : ∀ d ∈ L, d ∈ L')
    (h : holdsFitExcept tc s t q L = true) : holdsFitExcept tc s t q L' = true := by
  cases hc : (exemptUnder q L').contains [] with
  | true => exact holdsFit_of_exempt hc
  | false =>
    have no : (exemptUnder q L).contains [] = false := by
      cases h' : (exemptUnder q L).contains [] with
      | false => rfl
      | true => rw [sub_contains (exempt_sub hL q) h'] at hc; contradiction
    obtain ⟨v, hg, hf⟩ := holdsFit_get h no
    unfold holdsFitExcept
    simp only [hg, fitsTyExcept, hc, Bool.false_or]
    exact fitsF_mono _ t v _ _ (exempt_sub hL q) hf

end

section
variable {Ty : Type}

/-- A fully fitting value also fits when some of its parts are exempt. -/
theorem fitsF_with_holes (tc : TypeCells Ty) (n : Nat) :
    ∀ t v ps, fitsF tc n t v [] = true → fitsF tc n t v ps = true :=
  fun t v ps => fitsF_mono (tc := tc) n t v [] ps (by simp)

private theorem holdsFitExcept_with_holes (tc : TypeCells Ty) (s : Store) (t : Ty)
    (q : Place) (holes : List Place) (h : holdsFitExcept tc s t q [] = true) :
    holdsFitExcept tc s t q holes = true :=
  holdsFit_mono (by simp) h

end

/-- A fit with no holes suffices for the same reference or range when
the pending destination is exempt. -/
theorem heldFitsWithHoles : HeldFitsWithHoles := by
  intro Ty _ tc s holes b x v
  unfold heldFits
  cases hd : b.decl? x with
  | none => simp
  | some decl =>
    obtain ⟨t, mode⟩ := decl
    cases mode with
    | own => simp
    | ref =>
      simp only [Bool.and_eq_true]
      rintro ⟨fits, live⟩
      refine ⟨?_, live⟩
      revert fits
      cases v with
      | owned _ => simp [Held.sel?, selFitsExcept]
      | ref q => exact holdsFitExcept_with_holes tc s t q holes
      | range base es =>
        cases he : tc.rangeElem? t with
        | none => simp [Held.sel?, selFitsExcept, he]
        | some e =>
          simp only [Held.sel?, selFitsExcept, he, List.all_eq_true]
          intro fit q hq
          exact holdsFitExcept_with_holes tc s e q holes (fit q hq)

/-! ## The static fold -/

section
variable {Ty : Type} [DecidableEq Ty]

/-- Split the static accesses at the state and ordinal reached by the
capture fold, starting at any event and any initial access count. -/
theorem captureFold_positions (c : Ctx Ty) (val : Valuation) (act : ActId)
    (before : Nat → Option Store) (s : CaptureState Ty) (pre : List (Ev Ty)) :
    let a := pre.foldl (captureEvent c val act before) s
    a.index = s.index + pre.length ∧
    a.accesses = s.accesses + (nodeAccessesFrom (keyWidths val) c s.index s.input pre).length ∧
    a.input = pre.foldl (fun st e => (evStep c st e).1) s.input ∧
    ∀ tail, nodeAccessesFrom (keyWidths val) c s.index s.input (pre ++ tail) =
      nodeAccessesFrom (keyWidths val) c s.index s.input pre ++ nodeAccessesFrom (keyWidths val) c a.index a.input tail := by
  induction pre generalizing s with
  | nil => simp [nodeAccessesFrom]
  | cons e pre ih =>
    obtain ⟨hi, hn, hs, ha⟩ := ih (captureEvent c val act before s e)
    simp only [List.foldl_cons, List.length_cons, List.cons_append, nodeAccessesFrom,
      List.length_append]
    refine ⟨hi.trans ?_, hn.trans ?_, hs, ?_⟩
    · change s.index + 1 + pre.length = s.index + (pre.length + 1)
      omega
    · exact Nat.add_assoc _ _ _
    · intro tail
      rw [List.append_assoc]
      exact congrArg (fun xs => evAccesses (keyWidths val) c s.input s.index e ++ xs) (ha tail)

end

theorem accessesMatch_length {Ty : Type} {tc : TypeCells Ty} {val : Valuation}
    {entry : Store} {before : Nat → Option Store} {act : ActId} {dest : List Place}
    {xs : List Access} {ys : List (SAccess Ty)}
    (h : accessesMatch tc val entry before act dest xs ys = true) : xs.length = ys.length := by
  induction xs generalizing before ys with
  | nil => cases ys <;> simp [accessesMatch] at h ⊢
  | cons x xs ih =>
    cases ys with
    | nil => cases h
    | cons y ys =>
      exact congrArg Nat.succ (ih (Bool.and_eq_true_iff.mp h).2)

/-! ## A node's first events -/

section
variable {Ty : Type} [DecidableEq Ty]

private theorem releases_prefix (c : Ctx Ty) (tail : List (Ev Ty)) : ∀ evs : List (Ev Ty),
    releasesBeforeReuse c (evs ++ tail) = true → releasesBeforeReuse c evs = true
  | [], _ => rfl
  | e :: es, h => by
    rw [List.cons_append, releasesBeforeReuse, Bool.and_eq_true] at h
    rw [releasesBeforeReuse, Bool.and_eq_true]
    refine ⟨List.all_eq_true.mpr fun l hl => ?_, releases_prefix c tail es h.2⟩
    have fine := List.all_eq_true.mp h.1 l hl
    split at fine
    · rename_i p
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at fine ⊢
      refine fine.imp id fun clear => ?_
      cases root : ownRoot c p with
      | none => rfl
      | some x =>
        rw [root, Option.any_some] at clear
        rw [Option.any_some]
        unfold writesBinding at clear ⊢
        rw [← List.cons_append, List.any_append, Bool.or_eq_false_iff] at clear
        exact clear.1
    · rfl

private theorem temporaries_prefix (c : Ctx Ty) (tail : List (Ev Ty)) : ∀ (evs : List (Ev Ty)) (st : AState Ty),
    temporariesTyped c st (evs ++ tail) = true → temporariesTyped c st evs = true
  | [], _, _ => rfl
  | e :: es, st, h => by
    rw [List.cons_append, temporariesTyped, Bool.and_eq_true] at h
    rw [temporariesTyped, Bool.and_eq_true]
    exact ⟨h.1, temporaries_prefix c tail es _ h.2⟩

omit [DecidableEq Ty] in
private theorem tail_prefix (tail evs : List (Ev Ty)) (h : tailCallEnds (evs ++ tail) = true) :
    tailCallEnds evs = true := by
  unfold tailCallEnds at h ⊢
  cases found : evs.findIdx? Ev.isTailCall with
  | none => rfl
  | some i =>
    have whole : (evs ++ tail).findIdx? Ev.isTailCall = some i := by
      simp [List.findIdx?_append, found]
    rw [whole] at h
    simp only [List.drop_append, List.all_append, Bool.and_eq_true] at h
    exact h.1

/-- The first events of a formed node are formed as a node of their own. -/
theorem nodeFormed_prefix {c : Ctx Ty} {st : AState Ty} {evs whole : List (Ev Ty)} (within : evs <+: whole)
    (formed : nodeFormed c st whole = true) : nodeFormed c st evs = true := by
  obtain ⟨tail, rfl⟩ := within
  by_cases empty : tail = []
  · subst empty
    simpa only [List.append_nil] using formed
  simp only [nodeFormed, Bool.and_eq_true] at formed ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨inner, _⟩, ends⟩, releases⟩, temps⟩, projections⟩, operands⟩, values⟩, alone⟩, referents⟩, live⟩ :=
    formed
  have goes : ∀ e ∈ evs, e.endsStep = false := by
    intro e he
    have h := List.all_eq_true.mp inner e (by
      rw [List.dropLast_append_of_ne_nil empty]
      exact List.mem_append_left _ he)
    simpa using h
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, tail_prefix tail evs ends⟩, releases_prefix c tail evs releases⟩,
    temporaries_prefix c tail evs st temps⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, live⟩
  · exact List.all_eq_true.mpr fun e he => by simp [goes e (List.dropLast_subset _ he)]
  · cases last : evs.getLast? with
    | none => rfl
    | some e =>
      have no := goes e (Ev.mem_of_getLast? last)
      cases e <;> simp_all [Ev.endsStep]
  · exact List.all_eq_true.mpr fun e he => List.all_eq_true.mp projections e (List.mem_append_left _ he)
  · exact List.all_eq_true.mpr fun e he => List.all_eq_true.mp operands e (List.mem_append_left _ he)
  · exact List.all_eq_true.mpr fun e he => List.all_eq_true.mp values e (List.mem_append_left _ he)
  · rcases Bool.or_eq_true_iff.mp alone with none | one
    · rw [List.any_append] at none
      simp only [Bool.not_or, Bool.and_eq_true] at none
      rw [none.1, Bool.true_or]
    · have length : evs.length + tail.length = 1 := by simpa using one
      have pos := List.length_pos_iff.mpr empty
      obtain rfl : evs = [] := List.length_eq_zero_iff.mp (by omega)
      rfl
  · exact List.all_eq_true.mpr fun e he => List.all_eq_true.mp referents e (List.mem_append_left _ he)

end

section
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- The analysis's state at the row's end is what the events made leave of the
state on entry. -/
theorem RowRun.output_after (d : RowRun C P Ty) :
    d.output = d.node.evs.foldl (fun s e => (evStep d.context s e).1) d.input :=
  d.leaves

/-- An event the row made is one of its program's node. -/
theorem RowRun.mem_whole (d : RowRun C P Ty) {e : Ev Ty} (h : e ∈ d.node.evs) : e ∈ d.whole.evs :=
  d.within.subset h

theorem RowRun.split_whole (d : RowRun C P Ty) {pre post : List (Ev Ty)} {e : Ev Ty}
    (h : d.node.evs = pre ++ e :: post) : ∃ rest, d.whole.evs = pre ++ e :: rest := by
  obtain ⟨tail, eq⟩ := d.within
  exact ⟨post ++ tail, by rw [← eq, h, List.append_assoc, List.cons_append]⟩

/-- `split_whole`, with the events after `e` it found. -/
theorem RowRun.whole_split (d : RowRun C P Ty) {pre post : List (Ev Ty)} {e : Ev Ty}
    (h : d.node.evs = pre ++ e :: post) : d.whole.evs = pre ++ e :: (d.split_whole h).choose :=
  (d.split_whole h).choose_spec

theorem RowRun.nodeAtRow (d : RowRun C P Ty) :
    nodeAt? d.R.tc d.R.prog d.R.pr d.fn d.j = some (d.context, d.input, d.whole) := by
  simp [nodeAt?, d.body, Realized.ins_of_stateAt d.body d.state, d.atWhole, RowRun.context, ctxAt]

theorem RowRun.binding_formed (d : RowRun C P Ty) :
    nodeFormed d.context d.input d.node.evs = true :=
  nodeFormed_prefix d.within (nodeFormed_of_programFormed d.reached.1.2.1 d.nodeAtRow)

/-! ## A completed row -/

/-- The row that made a statement's begin is a completed one. -/
@[reducible] def RowRun.asWhole (d : RowRun C P Ty) (begins : d.node.beginsAtomic = true) : RowWhole C P Ty :=
  ⟨d, (d.begun begins).1, (d.begun begins).2⟩

theorem RowWhole.atNode (d : RowWhole C P Ty) : d.b.nodes[d.j]? = some d.node :=
  d.full ▸ d.atWhole

theorem RowWhole.nodeAtNode (d : RowWhole C P Ty) :
    nodeAt? d.R.tc d.R.prog d.R.pr d.fn d.j = some (d.context, d.input, d.node) := by
  rw [d.nodeAtRow, d.full]

theorem RowWhole.snapshot_eq (d : RowWhole C P Ty) : d.snapshot = rowStoreBefore d.R.code d.m d.st d.f := by
  unfold RowRun.snapshot
  rw [d.starts]
  rfl

/-- The step the row of the frame's point makes. -/
theorem RowWhole.ran (d : RowWhole C P Ty) : d.R.result d.m d.st d.f = .ok d.store d.events d.ctl := by
  have ok := d.result
  rw [d.starts] at ok
  exact ok

/-- Realization for the successful execution recorded by this row. -/
theorem RowWhole.stepRealized (d : RowWhole C P Ty) :
    stepRealizes d.R.tc (d.R.val d.m d.f) d.R.prog d.R.nodeOf d.R.pr d.fn d.j d.m.store d.f.act
      d.snapshot d.st.frames (.ok d.store d.events d.ctl) = true := by
  obtain ⟨fn, j, point, real⟩ := realizes_at d.reached.1 d.running
  rw [d.point] at point
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point)
  have ok := d.ran
  unfold Realized.result at ok
  rw [ok] at real
  rw [d.snapshot_eq]
  exact real

/-- Where the frames of the strand may name state, at a machine whose facts
are known (`MachineFacts.outsideState`). The state-source check uses the input
and output stores of the same row. -/
theorem RowWhole.outside_of (d : RowWhole C P Ty) (reach : d.R.outsideState d.m) :
    atomicSources d.context d.m.store d.store d.f.act d.input d.node
      (callersOutsideState (nodeAt? d.R.tc d.R.prog d.R.pr) d.R.nodeOf (d.st.frames.drop 1) d.m.store) = true ∧
    atomicSelectors d.context d.m.store d.f.act d.input d.node = true := by
  have ok := d.ran
  unfold Realized.result at ok
  have h := reach _ _ _ _ _ d.running d.point
  rw [d.nodeAtNode, ok] at h
  simpa only [rowOutsideState, Bool.and_eq_true] using h

theorem RowWhole.outside_state (d : RowWhole C P Ty) (reach : d.R.Reached d.m) :
    atomicSources d.context d.m.store d.store d.f.act d.input d.node
      (callersOutsideState (nodeAt? d.R.tc d.R.prog d.R.pr) d.R.nodeOf (d.st.frames.drop 1) d.m.store) = true ∧
    atomicSelectors d.context d.m.store d.f.act d.input d.node = true :=
  d.outside_of reach.known.outsideState

/-- The state the frame's statement has open after the row, at a machine whose
facts are known (`ContentsFit.openFit`). -/
theorem RowWhole.open_state (d : RowWhole C P Ty) (reach : d.R.Reached d.m) :
    openStateFit d.context d.m.store d.store d.f.act d.node d.ctl = true := by
  have ok := d.ran
  unfold Realized.result at ok
  have h := reach.known.contents.openFit _ _ _ _ _ d.running d.point
  rw [d.nodeAtNode, ok] at h
  simpa only [rowStateFit] using h

/-- The action and result checks with the context and input of this row. -/
theorem RowWhole.stepChecks (d : RowWhole C P Ty) :
    stepActs d.context d.fn d.R.prog d.R.nodeOf d.st.frames (d.R.val d.m d.f) d.m.store d.f.act d.snapshot
      d.input d.node d.store d.events d.ctl = true ∧
    stepLeaves d.context d.R.prog (d.R.val d.m d.f) d.m.store d.f.act d.snapshot
      d.input d.node d.store d.events d.ctl = true := by
  obtain ⟨c, st, node, atNode, acts, leaves⟩ := stepRealizes_ok d.stepRealized
  rw [d.nodeAtNode] at atNode
  simp only [Option.some.injEq, Prod.mk.injEq] at atNode
  obtain ⟨rfl, rfl, rfl⟩ := atNode
  exact ⟨acts, leaves⟩

/-- The analysis's state after the row's node. -/
theorem RowWhole.out (d : RowWhole C P Ty) : d.R.outAt d.fn d.j = some d.output := by
  obtain ⟨_, pass⟩ := Joins.final_pass d.reached.1.1 d.reached.1.2.1 d.body
  have hj := (List.getElem?_eq_some_iff.mp d.atNode).1
  have eqi := Option.some.inj (Option.some.inj
    ((pass.atNode hj).before.symm.trans (Realized.ins_of_stateAt d.body d.state)))
  have left := SeqRun.outAt_of (R := d.R) d.body (pass.atNode hj).after
  rw [left, d.output_after]
  simp only [Joins.output, eqi, d.atNode, Option.getD_some]
  exact congrArg some (Joins.passEvents_fst _ _ _)

/-- A row whose activation was passed a place in a state, a range's base or a
key set included, begins no statement. -/
theorem RowInput.no_begin_of_state (d : RowInput C P Ty) {x : String} {t : Ty} {v : Held} {q : Place} {o : ObjId}
    (param : (x, t, .ref) ∈ d.b.params) (saved : d.m.store.root? (.binding d.f.act (entryName x)) = some v)
    (mem : (q ∈ v.targets.getD [] ∨ v.basePlace = some q) ∨ q ∈ v.selectors) (root : q.root = .state o) :
    d.node.beginsAtomic = false := by
  cases begins : d.node.beginsAtomic with
  | false => rfl
  | true =>
    obtain ⟨targets, sources⟩ := (d.toRowRun.asWhole begins).outside_of d.outside
    rcases mem with target | key
    · exact begins.symm.trans (atomicSources_noBegin targets param saved target root)
    · simp only [atomicSelectors, Bool.and_eq_true] at sources
      have ok := List.all_eq_true.mp sources.2 _ param
      rw [saved] at ok
      have each := List.all_eq_true.mp (show v.selectors.all _ = true from ok) q key
      simp only [root, Bool.and_eq_true, Bool.not_eq_true'] at each
      exact begins.symm.trans each.1

/-- A state a reference parameter was passed is one no statement binding of
the activation names, and the row begins no statement. -/
theorem RowInput.entry_state (d : RowInput C P Ty) {q : Place} {o : ObjId}
    (mem : q ∈ rowHoles d.m.store d.b d.f.act []) (root : q.root = .state o) :
    d.b.stateApart d.f.act d.m.store o = true ∧ d.node.beginsAtomic = false := by
  simp only [rowHoles, List.nil_append, List.mem_flatMap] at mem
  obtain ⟨⟨x, t, mode⟩, param, target⟩ := mem
  change q ∈ (if mode == .ref && d.b.inRow x then
    heldTargets d.m.store (.binding d.f.act (entryName x)) else []) at target
  split at target
  · rename_i reached
    obtain rfl : mode = .ref := beq_iff_eq.mp (Bool.and_eq_true_iff.mp reached).1
    cases saved : d.m.store.root? (.binding d.f.act (entryName x)) with
    | none => simp [heldTargets, saved] at target
    | some v =>
      have atTarget : q ∈ v.targets.getD [] := by simpa [heldTargets, saved] using target
      exact ⟨d.apart x t .ref v q o param saved (.inl ⟨rfl, .inl atTarget⟩) root,
        d.no_begin_of_state param saved (.inl (.inl atTarget)) root⟩
  · simp at target

/-! ## The completed row of a step -/

section
variable (s : StepRow C P Ty)

private theorem StepRow.nodeAtRow :
    nodeAt? s.R.tc s.R.prog s.R.pr s.fn s.j = some (ctxAt s.R.tc (s.R.pr s.fn) s.b s.j, s.input, s.node) := by
  simp [nodeAt?, s.body, Realized.ins_of_stateAt s.body s.state, s.atNode, ctxAt]

private theorem StepRow.realized :
    stepRealizes s.R.tc (s.R.val s.m s.f) s.R.prog s.R.nodeOf s.R.pr s.fn s.j s.m.store s.f.act
      (rowStoreBefore s.R.code s.m s.st s.f) s.st.frames (.ok s.store s.events s.ctl) = true := by
  obtain ⟨fn, j, point, real⟩ := realizes_at s.reached.1 s.running
  rw [s.point] at point
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point)
  have ok := s.result
  unfold Realized.result at ok
  rw [ok] at real
  exact real

private theorem StepRow.checks :
    stepActs (ctxAt s.R.tc (s.R.pr s.fn) s.b s.j) s.fn s.R.prog s.R.nodeOf s.st.frames (s.R.val s.m s.f) s.m.store
      s.f.act (rowStoreBefore s.R.code s.m s.st s.f) s.input s.node s.store s.events s.ctl = true ∧
    stepLeaves (ctxAt s.R.tc (s.R.pr s.fn) s.b s.j) s.R.prog (s.R.val s.m s.f) s.m.store s.f.act
      (rowStoreBefore s.R.code s.m s.st s.f) s.input s.node s.store s.events s.ctl = true := by
  obtain ⟨c, st, node, atNode, acts, leaves⟩ := stepRealizes_ok s.realized
  rw [s.nodeAtRow] at atNode
  simp only [Option.some.injEq, Prod.mk.injEq] at atNode
  obtain ⟨rfl, rfl, rfl⟩ := atNode
  exact ⟨acts, leaves⟩

/-- The analysis's state after the row's node is what the node's events
leave of the state on entry to it. -/
private theorem StepRow.output_after :
    s.output = s.node.evs.foldl (fun a e => (evStep (ctxAt s.R.tc (s.R.pr s.fn) s.b s.j) a e).1) s.input := by
  obtain ⟨_, pass⟩ := Joins.final_pass s.reached.1.1 s.reached.1.2.1 s.body
  have hj := (List.getElem?_eq_some_iff.mp s.atNode).1
  have eqi := Option.some.inj (Option.some.inj
    ((pass.atNode hj).before.symm.trans (Realized.ins_of_stateAt s.body s.state)))
  have eqo := Option.some.inj (s.out.symm.trans (SeqRun.outAt_of (R := s.R) s.body (pass.atNode hj).after))
  have eq : s.output = (passEvents (ctxAt s.R.tc (s.R.pr s.fn) s.b s.j) s.input s.node.evs).1 := by
    simpa only [Joins.output, eqi, s.atNode, Option.getD_some] using eqo
  exact eq.trans (Joins.passEvents_fst _ _ _)

private theorem StepRow.compared :
    rowCompared (ctxAt s.R.tc (s.R.pr s.fn) s.b s.j) s.R.prog s.R.nodeOf s.st.frames (s.R.val s.m s.f) s.m.store
      s.f.act (rowStoreBefore s.R.code s.m s.st s.f) s.input s.node.evs s.events s.ctl = true := by
  have acts := s.checks.1
  simp only [stepActs, Bool.and_eq_true] at acts
  simp only [rowCompared, Bool.and_eq_true]
  exact ⟨⟨⟨acts.1.1.2, acts.1.2⟩, stepRealizes_sources s.realized s.nodeAtRow⟩,
    (stepLeaves_parts s.checks.2).writesMatchSources⟩

private theorem StepRow.records :
    atomicBindingRecorded s.f.act s.node.evs s.store s.events = true ∧
    matchRefRecords s.R.tc (s.R.val s.m s.f) s.m.store s.f.act
      (atomicBindMatches s.f.act s.node.evs)
      (nodeCaptures (ctxAt s.R.tc (s.R.pr s.fn) s.b s.j) (s.R.val s.m s.f) s.f.act
        (rowStoreBefore s.R.code s.m s.st s.f) s.input s.node.evs) s.events = true := by
  have h := (stepLeaves_parts s.checks.2).refBindsMatch
  simp only [refBindsMatch, Bool.and_eq_true] at h
  exact ⟨h.1.1.1, h.2⟩

private theorem StepRow.claims (a : Access) (value : Option Held) (mem : RowEvent.access a value ∈ s.events)
    (claim : a.claim = true) : (value.bind Held.targets).isNone = true := by
  have acts := s.checks.1
  simp only [stepActs, Bool.and_eq_true] at acts
  have all := List.all_eq_true.mp acts.1.1.1 _ mem
  simp only [claim, Bool.not_true, Bool.false_or, Bool.and_eq_true] at all
  exact all.1

/-- A step's row is a whole one: the accesses it made are all its node's. -/
@[reducible] def StepRow.whole : RowWhole C P Ty where
  R := s.R
  m := s.m
  strand := s.strand
  st := s.st
  f := s.f
  fn := s.fn
  j := s.j
  b := s.b
  whole := s.node
  node := s.node
  input := s.input
  output := s.output
  start := Code.rowAt s.R.code s.f.point s.f.act
  store := s.store
  events := s.events
  ctl := s.ctl
  runs := s.runs
  running := s.running
  point := s.point
  body := s.body
  atWhole := s.atNode
  within := List.prefix_refl _
  state := s.state
  leaves := s.output_after
  result := s.result
  compared := s.compared
  records := s.records
  claims := s.claims
  begun := fun _ => ⟨rfl, rfl⟩
  full := rfl
  starts := rfl

end

/-- No statement binding of a step's activation names a state one of its
parameters was passed (`MachineFacts.outsideState`). -/
theorem StepRow.apart_of (s : StepRow C P Ty) (outside : s.R.outsideState s.m) (x : String) (t : Ty) (mode : BindMode) (v : Held)
    (q : Place) (o : ObjId) (param : (x, t, mode) ∈ s.b.params)
    (saved : s.m.store.root? (.binding s.f.act (entryName x)) = some v)
    (mem : (mode = .ref ∧ (q ∈ v.targets.getD [] ∨ v.basePlace = some q)) ∨ q ∈ v.selectors) (root : q.root = .state o) :
    s.b.stateApart s.f.act s.m.store o = true := by
  have facts := s.whole.outside_of outside
  rcases mem with ⟨rfl, target⟩ | key
  · exact (atomicSources_entry facts.1 param saved target root).1
  · have sources := facts.2
    simp only [atomicSelectors, Bool.and_eq_true] at sources
    have ok := List.all_eq_true.mp sources.2 _ param
    rw [saved] at ok
    have each := List.all_eq_true.mp (show v.selectors.all _ = true from ok) q key
    simp only [root, Bool.and_eq_true] at each
    exact each.2

/-- `StepRow.whole` with the facts of the machines passed and the frame's
agreement and sharing. -/
@[reducible] def StepRowContext.done (s : StepRowContext C P Ty) : RowDone C P Ty where
  toRowContext := {
    toRowRun := s.toStepRow.whole.toRowRun, reached := s.reached, apart := s.toStepRow.apart_of s.reached.known.outsideState, agrees := s.agrees,
    shared := s.shared, history := s.history
    contents := fun path => s.reached.known.frozen.2 _ _ _ s.running _ _ path.storeBefore }
  full := rfl
  starts := rfl

theorem RowRun.capturePositions (d : RowRun C P Ty) (pre : List (Ev Ty)) :
    let a := d.captures pre
    a.index = pre.length ∧ a.accesses = (nodeAccesses d.widths d.context d.input pre).length ∧
    a.input = pre.foldl (fun st e => (evStep d.context st e).1) d.input ∧
    ∀ tail, nodeAccesses d.widths d.context d.input (pre ++ tail) =
      nodeAccesses d.widths d.context d.input pre ++ nodeAccessesFrom d.widths d.context a.index a.input tail := by
  simpa only [Nat.zero_add, RowRun.captures, capturesThrough, nodeAccesses] using
    captureFold_positions d.context (d.R.val d.m d.f) d.f.act d.snapshot ⟨d.input, 0, 0, []⟩ pre

/-- The accesses of the events made are the first of the program's node. -/
theorem RowRun.accesses_within (d : RowRun C P Ty) :
    nodeAccesses d.widths d.context d.input d.node.evs <+: nodeAccesses d.widths d.context d.input d.whole.evs := by
  obtain ⟨tail, eq⟩ := d.within
  rw [← eq, (d.capturePositions d.node.evs).2.2.2 tail]
  exact List.prefix_append _ _

theorem RowRun.access_count (d : RowRun C P Ty) :
    (RowEvent.accesses d.events).length = (nodeAccesses d.widths d.context d.input d.node.evs).length := by
  have checked := d.compared
  simp only [rowCompared, Bool.and_eq_true] at checked
  exact accessesMatch_length checked.1.1.2

/-- What an access records is among the row's records. -/
theorem RowAccess.made {d : RowRun C P Ty} (x : RowAccess d) {ev : RowEvent} (mem : ev ∈ x.added) :
    ev ∈ d.events := by
  obtain ⟨tail, eq⟩ := own_execRow_extends _ _ _ _ _ _ _ x.rest
  rw [eq]
  exact List.mem_append_left _ (List.mem_append_right _ mem)

/-- The end of the row is the boundary after the node's last event. -/
theorem RowRun.finalBoundary (d : RowRun C P Ty) :
    d.boundary d.node.evs d.store d.events := by
  refine ⟨List.prefix_refl _, d.access_count, ?_⟩
  refine execRow_induction d.st.reach d.start d.m.store
    d.store d.events d.ctl d.result
    (fun u prior => ∃ row,
      RowPrefix d.st.reach d.start d.m.store row u prior ∧
        execRow d.st.reach row u prior = .ok d.store d.events d.ctl)
    ⟨_, .entry, d.result⟩ ?_
  intro row u prior a added next t path move rest _
  exact ⟨next, .step path move, rest⟩

theorem RowInput.finalBoundary (d : RowInput C P Ty) : d.boundary d.node.evs d.store d.events :=
  d.toRowRun.finalBoundary

theorem RowContext.finalBoundary (d : RowContext C P Ty) :
    d.boundary d.node.evs d.store d.events :=
  d.toRowRun.finalBoundary

/-- The static access at this point is determined by the row's complete
realization and the number of preceding accesses. -/
theorem RowAccess.matched {d : RowRun C P Ty} (x : RowAccess d) : x.Matched := by
  have checked := d.compared
  simp only [rowCompared, Bool.and_eq_true] at checked
  have hm := checked.1.1.2
  have hheld := checked.1.1.1
  unfold accessesHeld at hheld
  obtain ⟨tail, he⟩ := own_execRow_extends _ _ _ _ _ _ _ x.rest
  have hacc : RowEvent.accesses d.events =
      RowEvent.accesses x.prior ++ x.access :: RowEvent.accesses tail := by
    rw [he]
    have one := x.advance.one_access
    unfold RowEvent.accesses at one ⊢
    rw [List.filterMap_append, List.filterMap_append, one, List.append_assoc]
    rfl
  obtain ⟨v, rest, hadd⟩ := x.advance.starts
  have hrecs : d.events = x.prior ++ .access x.access v :: (rest ++ tail) := by
    rw [he, hadd]
    simp only [List.append_assoc, List.cons_append]
  rw [hacc] at hm
  obtain ⟨sa, hi, hs⟩ := accessesMatch_at _ _ _ _ _ hm
  rw [hrecs] at hheld
  have hh := accessesHeld_at x.prior [] _ (Bool.and_eq_true_iff.mp hheld).1 hi
  rw [List.nil_append] at hh
  have hb := x.path.storeBefore (point := d.f.point)
  rw [hb, Option.any_some] at hs hh
  obtain ⟨pre, e, post, l, r, hevs, hev, hn⟩ :=
    event_at (ctxAt d.R.tc (d.R.pr d.fn) d.b d.j) d.node.evs 0 d.input _ sa hi
  rw [Nat.zero_add] at hev
  exact ⟨pre, e, post, l, sa, r, hevs, hev, hn, hs, hh⟩

/-! ## The last binding and the accesses after it -/

/-- No binding in the row. Read the actual selection from the entry
agreement and target sharing, with the same valuation and stack root
types. Sharing chooses the qualified location. Agreement supplies
existence, validity, the typed position and the shape with no hole, and of a
reference into a frozen value these alone. -/
theorem selected_on_entry (d : RowInput C P Ty) (h : Holder Ty)
    (hin : h ∈ d.input.holders) (hv : h.invalid = none) :
    (∃ w, RowSelected d.toRowRun h d.m.store [] w ∧
      heldFits d.R.tc d.m.store [] d.b h.name w.held = true) ∨
      ∃ held, RowFrozen d.toRowRun h d.m.store [] held ∧
        heldFits d.R.tc d.m.store [] d.b h.name held = true := by
  obtain ⟨v, ts, root, targets, _, existsAt, valid, fit⟩ := holder_of_frameAgrees d.agrees hin hv
  obtain ⟨G, shared⟩ := d.shares
  have hit := List.all_eq_true.mp shared h hin
  simp only [hv, Option.isSome_none, Bool.false_or, root, targets, Bool.or_eq_true, Bool.and_eq_true,
    List.any_eq_true] at hit
  have empty : (d.m.afterRow d.strand d.m.store []).trace = d.m.trace := by
    cases hr : d.m.record <;>
      simp [Machine.afterRow, Machine.emit, Machine.noteClaims, RowEvent.accesses, hr]
  have typed : holderTyped d.R.tc d.m.store (d.R.rootTy d.st.frames d.m.store) d.b d.f.act h = true := by
    have agree := d.agrees
    unfold frameAgrees refsTyped at agree
    simp only [Bool.and_eq_true, List.all_eq_true] at agree
    obtain ⟨⟨_, ⟨_, _, holders⟩, _⟩, _⟩ := agree
    have t := holders h hin
    simp only [hv, Option.isSome_none, Bool.false_or] at t
    exact t
  rcases hit with ⟨inside, ref⟩ | ⟨qualified, loc, mem, ⟨selected, known⟩, _⟩
  · exact .inr ⟨v, ⟨root, inside, ref, by rw [targets]; exact existsAt, by rw [empty]; exact valid, typed,
      heldFitsWithHoles Ty _ _ _ _ _ _ fit⟩, fit⟩
  refine .inl ⟨⟨v, ts, loc⟩, RowSelected.intro root targets mem selected existsAt ?_ typed
    (fun _ => heldFitsWithHoles Ty _ _ _ _ _ _ fit) qualified known, fit⟩
  rw [empty]
  exact valid

/-- The induction hypothesis is needed only if the suffix does not bind
this root. A new binding supplies all the witnesses together. Every later
access keeps those same witnesses by parts 5 and 6. A reference into a frozen
value is kept the same way, and its location is read once, at the end. -/
theorem rowSelected_at_finish (entry : RowEntryHolder) (bound : RowLastBinding)
    (sound : RowInvalidationSound) (keysApart : RowSelectorsApart) (kept : RowSelectionKept)
    (frozenKept : RowFrozenKept) (located : RowFrozenLocated) (d : RowDone C P Ty)
    (h : Holder Ty) (hm : h ∈ d.output.holders) (hv : h.invalid = none) :
    ∃ w, RowHolds d.toRowRun h d.store d.events w := by
  let root := Root.binding d.f.act h.name
  let Q := fun (s : Store) (es : List RowEvent) =>
    ∀ tail, d.events = es ++ tail → ¬ BindsRoot root tail →
      (∃ w, RowSelected d.toRowRun h s es w) ∨ ∃ held, RowFrozen d.toRowRun h s es held
  have finished : Q d.store d.events := by
    refine execRow_induction d.st.reach d.start d.m.store
      d.store d.events d.ctl d.result Q ?_ ?_
    · intro tail he noBind
      have noneHere : ¬ BindsRoot root d.events := by rw [he, List.nil_append]; exact noBind
      exact (selected_on_entry d.toRowContext.toInput h (entry C P Ty d h hm hv noneHere) hv).imp
        (fun ⟨w, selected, _⟩ => ⟨w, selected⟩) fun ⟨held, frozen, _⟩ => ⟨held, frozen⟩
    · intro row s acc a added next t pre move run ih tail he noLater
      let x : RowAccess d.toRowRun := ⟨row, s, acc, a, added, next, t, pre, move, run⟩
      have survives : x.SurvivesTo h := by
        refine ⟨d.node.evs, d.store, d.events, d.finalBoundary, ?_, hv, tail, he, noLater⟩
        rw [(d.toRowRun.capturePositions d.node.evs).2.2.1, ← d.output_after]
        exact hm
      have matched := x.matched
      by_cases binds : BindsRoot root added
      · exact bound C P Ty d x h matched survives binds
      · have noBind : ¬ BindsRoot root (added ++ tail) := by
          rintro ⟨ts, base, mem⟩
          rcases List.mem_append.mp mem with here | later
          · exact binds ⟨ts, base, here⟩
          · exact noLater ⟨ts, base, later⟩
        rcases ih (added ++ tail) (he.trans (List.append_assoc _ _ _)) noBind with ⟨w, hw⟩ | ⟨held, frozen⟩
        · have safe := (sound C P Ty d x h w matched survives binds hw).keeps
            (keysApart C P Ty d x h w.held matched survives binds hw.root)
          exact .inl ⟨w, kept C P Ty d x h w matched survives binds hw safe⟩
        · exact .inr ⟨held, frozenKept C P Ty d x h held matched survives binds frozen
            (keysApart C P Ty d x h held matched survives binds frozen.root)⟩
  rcases finished [] (List.append_nil _).symm (by simp [BindsRoot]) with ⟨w, hw⟩ | ⟨held, frozen⟩
  · exact ⟨w, hw.holds⟩
  have member : h ∈ (d.captures d.node.evs).input.holders := by
    rw [(d.toRowRun.capturePositions d.node.evs).2.2.1, ← d.output_after]
    exact hm
  obtain ⟨l, mem, selects⟩ :=
    located C P Ty d _ _ _ d.finalBoundary h member hv held frozen.root frozen.inside frozen.ref
  exact ⟨_, RowHolds.of_frozen frozen mem selects⟩

end

/-- The complete row conclusion, from the twelve statements of block D
it takes, some of them still to prove. In particular, no invariant of all reached machines
is assumed: the running frame's map of its target identities is a
hypothesis of the statement, as are both invariants at the machines before
the row, and `SeqRun.StepFrom` supplies them. The typed
position of each valid holder at the row's end is `RowHolds`'s, and the
shape of what it selects `RowHeldFit`'s. -/
theorem rowEventsAgree_of_obligations (live : RowLiveFit) (entries : RowEntryTargetsFit)
    (owners : RowOwnersLive) (apart : RowEntriesApart)
    (typed : RowEntriesTyped) (wellFormed : RowHeldWellFormed)
    (entry : RowEntryHolder) (bound : RowLastBinding)
    (sound : RowInvalidationSound) (keysApart : RowSelectorsApart) (kept : RowSelectionKept)
    (frozenKept : RowFrozenKept) (located : RowFrozenLocated) (heldFit : RowHeldFit) :
    RowEventsAgreeShared := by
  intro C P Ty _ _ R m s st f fn j b node a o store evs ctl
    hr hrun hp hb hn ha ho hag hsh hist hok
  let given : StepRowContext C P Ty :=
    ⟨⟨R, m, s, st, f, fn, j, b, node, a, o, store, evs, ctl, hr.bare, hrun, hp, hb, hn, ha, ho, hok⟩, hr,
      hag, hsh, hist⟩
  let d : RowDone C P Ty := given.done
  have fit : fitsIn R.tc store b f.act ctl.pendingDest o = true := by
    simp only [fitsIn, Bool.and_eq_true]
    exact ⟨live C P Ty d, entries C P Ty d⟩
  have selected := rowSelected_at_finish entry bound sound keysApart kept frozenKept located d
  unfold frameAgrees refsTyped
  simp only [Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨⟨fit, owners C P Ty d⟩, ⟨apart C P Ty d, typed C P Ty d, ?_⟩,
    wellFormed C P Ty d⟩, ?_⟩
  · intro h hm
    cases hv : h.invalid with
    | some _ => rfl
    | none =>
      obtain ⟨_, hw⟩ := selected h hm hv
      exact hw.typed
  · intro h hm
    cases hv : h.invalid with
    | some _ => rfl
    | none =>
      obtain ⟨w, hw⟩ := selected h hm hv
      have hf := heldFit C P Ty d h w hm hv hw fit
      have root : store.root? (.binding f.act h.name) = some w.held := hw.root
      simp only [Option.isSome_none, Bool.false_or, root, hw.places, Bool.and_eq_true]
      exact ⟨⟨⟨List.any_eq_true.mpr ⟨w.loc, hw.member, hw.selection⟩, hw.existsAt⟩,
        hw.valid⟩, hf⟩

end Kernel
