import Whitefoot.OwnProofs.Interface
import Whitefoot.OwnProofs.Store
import Whitefoot.OwnProofs.Joins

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

variable {kw : KeyWidths}

/-- The bindings an event writes a reference to: the reference variables it
binds and an atomic statement's binding, which its begin binds to the
object's state [SHARE-2]. -/
def refWrites {Ty : Type} (e : Ev Ty) : List String :=
  e.boundRefs ++
    match e with
    | .atomicBegin x _ _ => [x]
    | _ => []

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

/-- The row cut before the access after a prefix's runs to where the prefix
ends, from the start of the row. -/
theorem RowPrefix.beforeAccess {r : StrandReach} {start row : Row P} {initial s : Store}
    {acc : List RowEvent} (point : P) (h : RowPrefix r start initial row s acc) (n : Nat) :
    execRow r (Row.beforeAccess point ((RowEvent.accesses acc).length + n) start) initial [] =
      execRow r (Row.beforeAccess point n row) s acc := by
  induction h generalizing n with
  | entry => simp [RowEvent.accesses]
  | step pre step ih =>
    simp only [RowEvent.accesses_append, step.one_access, List.length_append, List.length_singleton,
      Nat.add_assoc, Nat.add_comm 1 n]
    rw [ih, step.beforeAccess point n _]

end

section
variable {C P : Type} [Code C P]

/-- The store before the access a row's prefix ends at is the one the prefix
leaves (`rowStoreBefore`). -/
theorem RowPrefix.storeBefore {code : C} {m : Machine P} {st : Strand P} {f : Frame P}
    {row : Row P} {s : Store} {acc : List RowEvent}
    (h : RowPrefix st.reach (Code.rowAt code f.point f.act) m.store row s acc) :
    rowStoreBefore code m st f (RowEvent.accesses acc).length = some s := by
  have e := h.beforeAccess f.point 0
  rw [Nat.add_zero] at e
  have e0 : execRow st.reach (Row.beforeAccess f.point 0 row) s acc = .ok s acc (.goto f.point) := by
    simp only [Row.beforeAccess, execRow]
  rw [e0] at e
  unfold rowStoreBefore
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

/-- The event an access of a node belongs to, and its place among the event's
accesses. -/
theorem nodeAccesses_at [DecidableEq Ty] (c : Ctx Ty) (es : List (Ev Ty)) (k : Nat) (st : AState Ty)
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
  | .nil, _, _ => rfl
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
          refine ⟨window_mono (fun j hj => sub_contains (sub_pathsUnder sl j) hj) body.1, ?_⟩
          have slots := body.2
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

/-- Whether a held selection's key roots are live reads the store only at
those keys. -/
theorem selectorRootsLive_same {u s : Store} {held : Held}
    (same : ∀ q ∈ held.selectors, u.get? q = s.get? q) :
    selectorRootsLive u held = selectorRootsLive s held := by
  unfold selectorRootsLive
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true]
  exact ⟨fun h q hq => by rw [← same q hq]; exact h q hq,
    fun h q hq => by rw [same q hq]; exact h q hq⟩

/-- The fit of what a binding holds reads only the values at the places it
selects and at the key sets it depends on. -/
theorem heldFits_same {u s : Store} {holes : List Place} {b : Body Ty} {x : String} {held : Held}
    (same : ∀ sel, held.sel? = some sel → ∀ q ∈ sel.places, u.get? q = s.get? q)
    (sameKeys : ∀ q ∈ held.selectors, u.get? q = s.get? q) :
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
      rw [fit t, selectorRootsLive_same sameKeys]

/-- `heldFits_same` at a captured selection. -/
theorem heldFits_capture_same {u s : Store} {holes : List Place} {b : Body Ty} {x : String} {sel : Sel}
    {ks : List Place} (same : ∀ q ∈ sel.places, u.get? q = s.get? q)
    (sameKeys : ∀ q ∈ ks, u.get? q = s.get? q) :
    heldFits tc u holes b x (sel.capture ks) = heldFits tc s holes b x (sel.capture ks) := by
  have hs : (sel.capture ks).sel? = some sel := by cases sel <;> rfl
  have hk : (sel.capture ks).selectors = ks := by cases sel <;> rfl
  refine heldFits_same (fun other h => ?_) (by rw [hk]; exact sameKeys)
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

section
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- Every record of the row belongs to one of its accesses. -/
theorem RowRun.record_access (d : RowRun C P Ty) {ev : RowEvent} (mem : ev ∈ d.events) :
    ∃ y : RowAccess d, ev ∈ y.added := by
  refine execRow_induction d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store
    d.store d.events d.ctl d.result
    (fun _ es => ∀ ev ∈ es, ∃ y : RowAccess d, ev ∈ y.added) (by simp) ?_ ev mem
  intro row s prior a added next t path step rest ih ev hm
  rcases List.mem_append.mp hm with old | here
  · exact ih ev old
  · exact ⟨⟨row, s, prior, a, added, next, t, path, step, rest⟩, here⟩

/-- The node of a run is the one `nodeAt?` gives. -/
theorem RowRun.nodeAtRow (d : RowRun C P Ty) :
    nodeAt? d.R.tc d.R.prog d.R.pr d.fn d.j = some (d.context, d.input, d.node) := by
  simp [nodeAt?, d.body, Realized.ins_of_stateAt d.body d.state, d.atNode, RowRun.context, ctxAt]

/-- Realization for the successful execution recorded by this row. -/
theorem RowRun.stepRealized (d : RowRun C P Ty) :
    stepRealizes d.R.tc (d.R.val d.m d.f) d.R.prog d.R.nodeOf d.R.pr d.fn d.j d.m.store d.f.act
      d.snapshot d.st.frames (.ok d.store d.events d.ctl) = true := by
  obtain ⟨fn, j, point, real⟩ := realizes_at d.reached.1 d.running
  rw [d.point] at point
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point)
  have ok := d.result
  unfold Realized.result at ok
  rw [ok] at real
  exact real

/-- The state-source check uses the input and output stores of the same row. -/
theorem RowRun.atomic_sources (d : RowRun C P Ty) :
    atomicSources d.context d.m.store d.store d.f.act d.input d.node
      (callersOutsideState (nodeAt? d.R.tc d.R.prog d.R.pr) d.R.nodeOf (d.st.frames.drop 1) d.m.store) = true :=
  stepRealizes_atomicSources d.stepRealized d.nodeAtRow

/-- The holes used for projection are selected by reached parameters.
At a state target this gives both endpoint lookups and rules out a
write through a statement of the running frame. -/
theorem RowRun.entry_state (d : RowRun C P Ty) {q : Place} {o : ObjId}
    (mem : q ∈ rowHoles d.m.store d.b d.f.act []) (root : q.root = .state o) :
    (d.b.stateApart d.f.act d.m.store o = true ∧ d.b.stateApart d.f.act d.store o = true) ∧
    d.node.beginsAtomic = false ∧
    ∀ sa ∈ nodeAccesses d.widths d.context d.input d.node.evs, ∀ l ∈ sa.locs, ∀ x, l.root ≠ .state x := by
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
      exact ⟨atomicSources_entry d.atomic_sources param saved (.inl atTarget) root,
        atomicSources_noLocalState d.atomic_sources param saved (.inl atTarget) root⟩
  · simp at target

/-- The action and result checks with the context and input of this row. -/
theorem RowRun.stepChecks (d : RowRun C P Ty) :
    stepActs d.context d.fn d.R.prog d.R.nodeOf d.st.frames (d.R.val d.m d.f) d.m.store d.f.act d.snapshot
      d.input d.node d.store d.events d.ctl = true ∧
    stepLeaves d.context d.R.prog (d.R.val d.m d.f) d.m.store d.f.act d.snapshot
      d.input d.node d.store d.events d.ctl = true := by
  obtain ⟨c, st, node, atNode, acts, leaves⟩ := stepRealizes_ok d.stepRealized
  rw [d.nodeAtRow] at atNode
  simp only [Option.some.injEq, Prod.mk.injEq] at atNode
  obtain ⟨rfl, rfl, rfl⟩ := atNode
  exact ⟨acts, leaves⟩

theorem RowRun.capturePositions (d : RowRun C P Ty) (pre : List (Ev Ty)) :
    let a := d.captures pre
    a.index = pre.length ∧ a.accesses = (nodeAccesses d.widths d.context d.input pre).length ∧
    a.input = pre.foldl (fun st e => (evStep d.context st e).1) d.input ∧
    ∀ tail, nodeAccesses d.widths d.context d.input (pre ++ tail) =
      nodeAccesses d.widths d.context d.input pre ++ nodeAccessesFrom d.widths d.context a.index a.input tail := by
  simpa only [Nat.zero_add, RowRun.captures, capturesThrough, nodeAccesses] using
    captureFold_positions d.context (d.R.val d.m d.f) d.f.act d.snapshot ⟨d.input, 0, 0, []⟩ pre

theorem RowRun.access_count (d : RowRun C P Ty) :
    (RowEvent.accesses d.events).length = (nodeAccesses d.widths d.context d.input d.node.evs).length := by
  have acts := d.stepChecks.1
  simp only [stepActs, Bool.and_eq_true] at acts
  exact accessesMatch_length acts.1.2

/-- The analysis's state after the row's node is what the node's events
leave of the state on entry to it. -/
theorem RowRun.output_after (d : RowRun C P Ty) :
    d.output = d.node.evs.foldl (fun s e => (evStep d.context s e).1) d.input := by
  obtain ⟨_, pass⟩ := Joins.final_pass d.reached.1.1 d.reached.1.2.1 d.body
  have hj := (List.getElem?_eq_some_iff.mp d.atNode).1
  have eqi := Option.some.inj (Option.some.inj
    ((pass.atNode hj).before.symm.trans (Realized.ins_of_stateAt d.body d.state)))
  have eqo := Option.some.inj (d.out.symm.trans (Realized.outAt_of (R := d.R) d.body (pass.atNode hj).after))
  have eq : d.output = (passEvents (ctxAt d.R.tc (d.R.pr d.fn) d.b d.j) d.input d.node.evs).1 := by
    simpa only [Joins.output, eqi, d.atNode, Option.getD_some] using eqo
  exact eq.trans (Joins.passEvents_fst _ _ _)

theorem RowContext.output_after (d : RowContext C P Ty) :
    d.output = d.node.evs.foldl (fun s e => (evStep d.context s e).1) d.input :=
  d.toRowRun.output_after

/-- The end of the row is the boundary after the node's last event. -/
theorem RowRun.finalBoundary (d : RowRun C P Ty) :
    d.boundary d.node.evs d.store d.events := by
  refine ⟨List.prefix_refl _, d.access_count, ?_⟩
  refine execRow_induction d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store
    d.store d.events d.ctl d.result
    (fun u prior => ∃ row,
      RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row u prior ∧
        execRow d.st.reach row u prior = .ok d.store d.events d.ctl)
    ⟨_, .entry, d.result⟩ ?_
  intro row u prior a added next t path move rest _
  exact ⟨next, .step path move, rest⟩

theorem RowContext.finalBoundary (d : RowContext C P Ty) :
    d.boundary d.node.evs d.store d.events :=
  d.toRowRun.finalBoundary

/-- The static access at this point is determined by the row's complete
realization and the number of preceding accesses. -/
theorem RowAccess.matched {d : RowRun C P Ty} (x : RowAccess d) : x.Matched := by
  have acts := d.stepChecks.1
  unfold RowRun.snapshot RowRun.context stepActs at acts
  simp only [Bool.and_eq_true] at acts
  have hm := acts.1.2
  have hheld := acts.1.1.2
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
  have hh := accessesHeld_at x.prior [] _ hheld hi
  rw [List.nil_append] at hh
  have hb := x.path.storeBefore
  rw [hb, Option.any_some] at hs hh
  obtain ⟨pre, e, post, l, r, hevs, hev, hn⟩ :=
    nodeAccesses_at (ctxAt d.R.tc (d.R.pr d.fn) d.b d.j) d.node.evs 0 d.input _ sa hi
  rw [Nat.zero_add] at hev
  exact ⟨pre, e, post, l, sa, r, hevs, hev, hn, hs, hh⟩

/-! ## The last binding and the accesses after it -/

/-- No binding in the row. Read the actual selection from the entry
agreement and target sharing, with the same valuation and stack root
types. Sharing chooses the qualified location. Agreement supplies
existence, validity, the typed position and the shape with no hole. -/
theorem selected_on_entry (d : RowContext C P Ty) (h : Holder Ty)
    (hin : h ∈ d.input.holders) (hv : h.invalid = none) :
    ∃ w, RowSelected d.toRowRun h d.m.store [] w ∧
      heldFits d.R.tc d.m.store [] d.b h.name w.held = true := by
  obtain ⟨v, ts, root, targets, _, existsAt, valid, fit⟩ := holder_of_frameAgrees d.agrees hin hv
  obtain ⟨G, shared⟩ := d.shares
  have hit := List.all_eq_true.mp shared h hin
  simp only [hv, Option.isSome_none, Bool.false_or, root, targets, Bool.and_eq_true, List.any_eq_true] at hit
  obtain ⟨qualified, loc, mem, ⟨selected, known⟩, _⟩ := hit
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
  refine ⟨⟨v, ts, loc⟩, RowSelected.intro root targets mem selected existsAt ?_ typed
    (fun _ => heldFitsWithHoles Ty _ _ _ _ _ _ fit) qualified known, fit⟩
  rw [empty]
  exact valid

/-- The induction hypothesis is needed only if the suffix does not bind
this root. A new binding supplies all the witnesses together. Every later
access keeps those same witnesses by parts 5 and 6. -/
theorem rowSelected_at_finish (entry : RowEntryHolder) (bound : RowLastBinding)
    (sound : RowInvalidationSound) (keysApart : RowSelectorsApart) (kept : RowSelectionKept)
    (d : RowContext C P Ty)
    (h : Holder Ty) (hm : h ∈ d.output.holders) (hv : h.invalid = none) :
    ∃ w, RowSelected d.toRowRun h d.store d.events w := by
  let root := Root.binding d.f.act h.name
  let Q := fun (s : Store) (es : List RowEvent) =>
    ∀ tail, d.events = es ++ tail → ¬ BindsRoot root tail → ∃ w, RowSelected d.toRowRun h s es w
  have finished : Q d.store d.events := by
    refine execRow_induction d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store
      d.store d.events d.ctl d.result Q ?_ ?_
    · intro tail he noBind
      have noneHere : ¬ BindsRoot root d.events := by rw [he, List.nil_append]; exact noBind
      obtain ⟨w, selected, _⟩ := selected_on_entry d h (entry C P Ty d h hm hv noneHere) hv
      exact ⟨w, selected⟩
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
        obtain ⟨w, hw⟩ := ih (added ++ tail) (he.trans (List.append_assoc _ _ _)) noBind
        have safe := (sound C P Ty d x h w matched survives binds hw).keeps
          (keysApart C P Ty d x h w matched survives binds hw)
        exact ⟨w, kept C P Ty d x h w matched survives binds hw safe⟩
  exact finished [] (List.append_nil _).symm (by simp [BindsRoot])

end

/-- The complete row conclusion, from the thirteen statements of block D
it takes, some of them still to prove. In particular, no invariant of all reached machines
is assumed: the running frame's map of its target identities is a
hypothesis of the statement, as are both invariants at the machines before
the row, and `Realized.StepFrom` supplies them. The typed
position of each valid holder at the row's end is `RowSelected`'s, and the
shape of what it selects `RowHeldFit`'s. -/
theorem rowEventsAgree_of_obligations (live : RowLiveFit) (entries : RowEntryTargetsFit)
    (temps : RowTemporariesFit) (owners : RowOwnersLive) (apart : RowEntriesApart)
    (typed : RowEntriesTyped) (wellFormed : RowHeldWellFormed)
    (entry : RowEntryHolder) (bound : RowLastBinding)
    (sound : RowInvalidationSound) (keysApart : RowSelectorsApart) (kept : RowSelectionKept)
    (heldFit : RowHeldFit) :
    RowEventsAgreeShared := by
  intro C P Ty _ _ R m s st f fn j b node a o store evs ctl
    hr hrun hp hb hn ht ha ho hag hsh hist hok
  let d : RowContext C P Ty :=
    ⟨⟨R, m, s, st, f, fn, j, b, node, a, o, store, evs, ctl, hr, hrun, hp, hb, hn, ht, ha, ho, hok⟩, hag,
      hsh, hist⟩
  have fit : fitsIn R.tc store b f.act ctl.pendingDest o = true := by
    simp only [fitsIn, Bool.and_eq_true]
    exact ⟨⟨live C P Ty d, entries C P Ty d⟩, temps C P Ty d⟩
  have selected := rowSelected_at_finish entry bound sound keysApart kept d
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
