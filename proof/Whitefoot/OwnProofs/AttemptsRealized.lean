module

public import Whitefoot.Attempts
public import Whitefoot.StateProof.Basics
public import Whitefoot.CarriedProofs
public import Whitefoot.OwnProofs.RowBegins
public import Whitefoot.OwnProofs.RowWrites
public import Whitefoot.OwnProofs.RowCreate
public import Whitefoot.OwnProofs.RowNext
public import Whitefoot.OwnProofs.RowPrefixBindings
public import Whitefoot.OwnProofs.RowPrefixReferences
public import Whitefoot.OwnProofs.RowOperands

/-!
# A completed row attempts its node's accesses (part L4)

`RowsAttemptTheirNode` compares each access a row attempts with its node,
and `RealizesProgram` what a completed row did. For a row that completes and
claims nothing but cells' words the second gives the first
(`attempts_of_realized`), at every access and at the row's end, a transfer's
node included. So the premise adds to `RealizesProgram` only what it says of
the rows that are stuck, and that a claim is of a cell's word.

`Written.leaves` accepts any value where an event writes a reference, and
other checks judge the reference. That such a write stores one is read back
from them (`reference_stored`): a binding the node forms has its record at its
own access (`RowRun.source_records`), and an atomic statement's binding the
record of its row's only write.
-/

@[expose] public section


namespace Kernel
namespace AttemptsRealized

/-! ## Along the execution -/

section
variable {P : Type} {r : StrandReach} {start : Row P} {initial final : Store} {events : List RowEvent}
  {ctl : Control P}

/-- A check that holds at each point of a completed execution holds at each
point the row reaches. -/
theorem attemptsAll_of_ok {check : Row P → Store → List RowEvent → Bool}
    (ok : execRow r start initial [] = .ok final events ctl)
    (here : ∀ row s acc, RowPrefix r start initial row s acc → execRow r row s acc = .ok final events ctl →
      check row s acc = true) :
    start.attemptsAll r check initial [] = true := by
  suffices walk : ∀ (row : Row P) (s : Store) (acc : List RowEvent), RowPrefix r start initial row s acc →
      execRow r row s acc = .ok final events ctl → row.attemptsAll r check s acc = true from
    walk start initial [] .entry ok
  intro row
  induction row with
  | read p k ih =>
    intro s acc path run
    have h := here _ _ _ path run
    simp only [execRow] at run
    split at run
    · rename_i v hd hg
      have move : RowAdvance r (.read p k) s _ _ (k v) s := .read rfl hd hg
      simp only [Row.attemptsAll, h, hd, hg, Bool.true_and]
      exact ih v _ _ (.step path move) run
    · cases run
  | consume p k mark ih =>
    intro s acc path run
    have h := here _ _ _ path run
    simp only [execRow] at run
    split at run
    · rename_i v t hd hg hp
      have move : RowAdvance r (.consume p k mark) s _ _ (k v) t := .consume rfl hd hg hp
      simp only [Row.attemptsAll, h, hd, hg, hp, Bool.true_and]
      exact ih v _ _ (.step path move) run
    · cases run
  | write p v next ih =>
    intro s acc path run
    have h := here _ _ _ path run
    simp only [execRow] at run
    split at run
    · rename_i t hd hp
      have move : RowAdvance r (.write p v next) s _ _ next t := .write rfl hd hp
      simp only [Row.attemptsAll, h, hd, hp, Bool.true_and]
      exact ih _ _ (.step path move) run
    · cases run
  | claim p u k ih =>
    intro s acc path run
    have h := here _ _ _ path run
    simp only [execRow] at run
    split at run
    · rename_i old hd hg
      split at run
      · rename_i hu
        have move : RowAdvance r (.claim p u k) s _ _ (k old) s := .claim rfl hd hg hu rfl
        simp only [Row.attemptsAll, h, hd, hg, hu, Bool.true_and]
        exact ih old _ _ (.step path move) run
      · rename_i v hu
        split at run
        · rename_i t hp
          have move : RowAdvance r (.claim p u k) s _ _ (k old) t := .claim rfl hd hg hu hp
          simp only [Row.attemptsAll, h, hd, hg, hu, hp, Bool.true_and]
          exact ih old _ _ (.step path move) run
        · cases run
    · cases run
  | outside why =>
    intro s acc _ run
    simp [execRow] at run
  | finish c =>
    intro s acc path run
    simp only [Row.attemptsAll]
    exact here _ _ _ path run

/-- An access a completed execution attempts is the one it makes, and leaves
at its place the value it writes. -/
theorem attempt_made {row : Row P} {s : Store} {acc : List RowEvent} {a : Access} {value : Option Held}
    (run : execRow r row s acc = .ok final events ctl) (h : row.attempt r = .access a value) :
    ∃ added next t, RowAdvance r row s a added next t ∧ execRow r next t (acc ++ added) = .ok final events ctl ∧
      ∀ w, value = some w →
        a.kind = .write ∧ t.get? a.place = some w ∧ added = RowEvent.ofWrite a a.place w := by
  cases row with
  | read p k =>
    simp only [Row.attempt, Attempt.access.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [execRow] at run
    split at run
    · rename_i v hd hg
      exact ⟨_, _, _, .read rfl hd hg, run, fun _ e => by cases e⟩
    · cases run
  | consume p k mark =>
    simp only [Row.attempt, Attempt.access.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [execRow] at run
    split at run
    · rename_i v t hd hg hp
      exact ⟨_, _, _, .consume rfl hd hg hp, run, fun _ e => by cases e⟩
    · cases run
  | write p v next =>
    simp only [Row.attempt, Attempt.access.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [execRow] at run
    split at run
    · rename_i t hd hp
      refine ⟨_, _, _, .write rfl hd hp, run, fun w e => ?_⟩
      cases e
      exact ⟨rfl, StateProof.get?_put_self hp, rfl⟩
    · cases run
  | claim p u k =>
    simp only [Row.attempt, Attempt.access.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [execRow] at run
    split at run
    · rename_i old hd hg
      split at run
      · rename_i hu
        exact ⟨_, _, _, .claim rfl hd hg hu rfl, run, fun _ e => by cases e⟩
      · rename_i v hu
        split at run
        · rename_i t hp
          exact ⟨_, _, _, .claim rfl hd hg hu hp, run, fun _ e => by cases e⟩
        · cases run
    · cases run
  | outside why => simp [Row.attempt] at h
  | finish c => simp [Row.attempt] at h

end

section
variable {P : Type} {r : StrandReach}

/-- What a claim made did [SHARE-3]: its word holds what `Row.claimed` says,
which the claim wrote or found there. -/
theorem claim_made {row next : Row P} {s t : Store} {a : Access} {added : List RowEvent}
    (move : RowAdvance r row s a added next t) (claim : a.claim = true) :
    ∃ v x, row.claimed r s = some v ∧ t.get? a.place = some v ∧ (t = s ∨ s.put a.place (some v) = some t) ∧
      added = [.access a x] ∧ (x = none ∨ x = some v) := by
  cases move with
  | read ha => rw [ha] at claim; cases claim
  | consume ha => rw [ha] at claim; cases claim
  | write ha => rw [ha] at claim; cases claim
  | @claim p u k _ _ old value _ ha hd hg hu hp =>
    subst ha
    have hg : s.get? (p.redirectBy r.redirect) = some old := hg
    cases value with
    | none =>
      obtain rfl := Option.some.inj hp
      exact ⟨old, none, by simp [Row.claimed, hg, hu], hg, .inl rfl, rfl, .inl rfl⟩
    | some v =>
      exact ⟨v, some v, by simp [Row.claimed, hg, hu], StateProof.get?_put_self hp, .inr hp, rfl, .inr rfl⟩

/-- Only a claim has a claimed value. -/
theorem claimed_claim {row : Row P} {s : Store} {a : Access} {value : Option Held} {v : Held}
    (starts : row.attempt r = .access a value) (claimed : row.claimed r s = some v) : a.claim = true := by
  cases row <;> simp only [Row.claimed, reduceCtorEq] at claimed
  simp only [Row.attempt, Attempt.access.injEq] at starts
  rw [← starts.1]

end

/-! ## The records and sources so far -/

section
variable {Ty : Type}

theorem recordsFollow_of {tc : TypeCells Ty} {val : Valuation} {st : Store} {act : ActId}
    {transfer : Root → List Place → RefSupport → Bool} (ys : List RowEvent) :
    ∀ (xs : List RowEvent) (bs : List (RefCapture Ty)),
      matchRefRecords tc val st act transfer bs (xs ++ ys) = true → recordsFollow tc val st act bs xs = true
  | [], _, _ => by simp only [recordsFollow]
  | .access _ _ :: xs, bs, h => by
    simp only [List.cons_append, matchRefRecords] at h
    simp only [recordsFollow]
    exact recordsFollow_of ys xs bs h
  | .refBind _ _ _ :: xs, [], h => by
    simp only [List.cons_append, matchRefRecords, Bool.and_eq_true] at h
    simp only [recordsFollow]
    exact recordsFollow_of ys xs [] h.2
  | .refBind r ts base :: xs, b :: bs, h => by
    simp only [List.cons_append, matchRefRecords] at h
    simp only [recordsFollow]
    cases eq : (r == Root.binding act b.name) with
    | true =>
      simp only [eq, ↓reduceIte, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, recordsFollow_of ys xs bs h.2⟩
    | false =>
      simp only [eq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h ⊢
      exact recordsFollow_of ys xs (b :: bs) h.2

variable [DecidableEq Ty]

theorem rowSourcesTo_of {c : Ctx Ty} {prog : OwnProgram Ty} {val : Valuation} {entry : Store}
    {rt : Store → Root → Option Ty} {act : ActId} {before : Nat → Option Store} (n : Nat) :
    ∀ (es : List (Ev Ty)) (s : CaptureState Ty),
      rowSources c prog val entry rt act before s es = true →
        rowSourcesTo c prog val entry rt act before n s es = true
  | [], _, _ => by simp only [rowSourcesTo]
  | e :: es, s, h => by
    simp only [rowSources, Bool.and_eq_true] at h
    simp only [rowSourcesTo]
    split
    · rfl
    · simp only [h.1, Bool.true_and]
      exact rowSourcesTo_of n es _ h.2

end

/-! ## What a write leaves is read before it

`evWrites` reads what earlier accesses found. Each entry reads accesses
before its own, so the entry of an attempted write is the same whether the
accesses given are those made so far or all of the completed row's. -/

section
variable {Ty : Type} {kw : ReadWidths} {c : Ctx Ty} {st : AState Ty} {before : Nat → Option Store} {part rest : List Access}

theorem found_prefix {i : Nat} (h : i < part.length) :
    foundAt before (part ++ rest) i = foundAt before part i := by
  simp only [foundAt, List.getElem?_append_left h]

theorem leaf_prefix (l : Leaf Ty) (n : Nat) (h : n + (leafAccesses kw c st l).length ≤ part.length) :
    leafValue kw c st before (part ++ rest) n l = leafValue kw c st before part n l := by
  cases l with
  | lit v => rfl
  | use p m =>
    have pos := leaf_pos kw c st p m
    simp only [leafValue]
    rw [found_prefix (by omega)]

theorem leaves_prefix : ∀ (ls : List (Leaf Ty)) (n : Nat),
    n + (ls.flatMap (leafAccesses kw c st)).length ≤ part.length →
      leafValues kw c st before (part ++ rest) n ls = leafValues kw c st before part n ls
  | [], _, _ => rfl
  | l :: ls, n, h => by
    rw [List.flatMap_cons, List.length_append] at h
    simp only [leafValues]
    rw [leaf_prefix l n (by omega), leaves_prefix ls _ (by omega)]

/-- The accesses that take an argument. -/
def argAccesses (kw : ReadWidths) (c : Ctx Ty) (st : AState Ty) : Arg Ty → List (SAccess Ty)
  | .own l => leafAccesses kw c st l
  | .ref p => resolveAccesses kw c st p

theorem args_flat (c : Ctx Ty) (st : AState Ty) (as : List (Arg Ty)) :
    (as.flatMap fun
      | Arg.own l => leafAccesses kw c st l
      | Arg.ref p => resolveAccesses kw c st p) = as.flatMap (argAccesses kw c st) := by
  congr 1

open RowOwners (NoWrites)

/-- A write comes after the accesses that do not write. -/
theorem after_quiet {pre post : List (SAccess Ty)} {m : Nat} {sa : SAccess Ty} (quiet : NoWrites pre)
    (hi : (pre ++ post)[m]? = some sa) (hk : sa.kind = .write) : pre.length ≤ m := by
  rcases Nat.lt_or_ge m pre.length with lt | ge
  · rw [List.getElem?_append_left lt] at hi
    exact absurd hk (quiet sa (List.mem_of_getElem? hi))
  · exact ge

theorem quiet_append {xs ys : List (SAccess Ty)} (hx : NoWrites xs) (hy : NoWrites ys) : NoWrites (xs ++ ys) := by
  intro x hm
  rcases List.mem_append.mp hm with h | h
  · exact hx x h
  · exact hy x h

variable [DecidableEq Ty]

/-- Every event reads what it writes before its first write. -/
theorem evWrites_prefix {k n m : Nat} {e : Ev Ty} {sa : SAccess Ty}
    (hi : (evAccesses kw c st k e)[m]? = some sa) (hk : sa.kind = .write) (len : n + m ≤ part.length) :
    evWrites kw c st before (part ++ rest) k n e = evWrites kw c st before part k n e := by
  have leaf := RowOwners.noWrites_leaf (kw := kw) c st
  have resolve := RowOwners.noWrites_resolve (kw := kw) c
  cases e with
  | init x s =>
    have b := after_quiet (RowWrites.noWrites_leaves c st s.leaves) hi hk
    simp only [evWrites]
    rw [leaves_prefix s.leaves n (by omega)]
  | assign p s =>
    simp only [evAccesses] at hi
    simp only [evWrites, evAccesses]
    cases hj : targetJudgment c (useLeaves c st s.leaves).1 p with
    | displaces =>
      simp only [hj] at hi ⊢
      have b := after_quiet
        (pre := s.leaves.flatMap (leafAccesses kw c st) ++ resolveAccesses kw c (useLeaves c st s.leaves).1 p ++
          [⟨.read, Kernel.resolve (useLeaves c st s.leaves).1 p, false, some p, none⟩])
        (post := [⟨.write, [bindingLoc (tempName "old" k)], false, none, none⟩,
          ⟨.write, Kernel.resolve (useLeaves c st s.leaves).1 p, false, some p, none⟩])
        (quiet_append (quiet_append (RowWrites.noWrites_leaves c st s.leaves) (resolve _ p))
          (by intro x hx; rw [List.mem_singleton.mp hx]; intro h; cases h))
        (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hi) hk
      simp only [List.length_append, List.length_cons, List.length_nil] at b ⊢
      rw [leaves_prefix s.leaves n (by omega), found_prefix]
      omega
    | _ =>
      simp only [hj, List.append_nil] at hi ⊢
      have b := after_quiet (pre := s.leaves.flatMap (leafAccesses kw c st) ++
          resolveAccesses kw c (useLeaves c st s.leaves).1 p)
        (quiet_append (RowWrites.noWrites_leaves c st s.leaves) (resolve _ p)) hi hk
      simp only [List.length_append] at b
      rw [leaves_prefix s.leaves n (by omega)]
  | swap p q =>
    have b := after_quiet
      (pre := resolveAccesses kw c st p ++ resolveAccesses kw c st q ++
        [⟨.read, Kernel.resolve st p, false, some p, none⟩, ⟨.read, Kernel.resolve st q, false, some q, none⟩])
      (post := [⟨.write, Kernel.resolve st p, false, some p, none⟩, ⟨.write, Kernel.resolve st q, false, some q, none⟩])
      (quiet_append (quiet_append (resolve _ p) (resolve _ q))
        (by
          intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> (intro h; cases h)))
      (by simpa only [evAccesses, List.append_assoc, List.cons_append, List.nil_append] using hi) hk
    simp only [List.length_append, List.length_cons, List.length_nil] at b
    simp only [evWrites, evAccesses, List.length_append, List.length_cons, List.length_nil]
    rw [found_prefix, found_prefix] <;> omega
  | pop base x =>
    have b := after_quiet
      (pre := resolveAccesses kw c st base ++
        [wordRead (Kernel.resolve st base) base Layout.len, wordRead (Kernel.resolve st base) base Layout.head,
          wordRead (Kernel.resolve st base) base Layout.cap,
          ⟨.consume, (match c.body.placeTy c.tc base with
            | some t => (Kernel.resolve st base).map (·.extend [.part t .last])
            | none => []), false, (c.body.placeTy c.tc base).map fun t => base.extend [.part t .last], none⟩])
      (post := [⟨.write, (Kernel.resolve st base).map (·.extend [.measure Layout.len]), false,
          some (base.extend [.measure Layout.len]), none⟩, ⟨.write, [bindingLoc x], false, none, none⟩])
      (quiet_append (resolve _ base) (by
        intro y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl <;> simp [wordRead]))
      (by
        simp only [evAccesses] at hi
        rw [List.append_assoc]
        exact hi) hk
    simp only [List.length_append, List.length_cons, List.length_nil] at b
    simp only [evWrites, evAccesses, List.length_append, List.length_cons, List.length_nil]
    rw [found_prefix, found_prefix] <;> omega
  | select l v bs cov =>
    simp only [evAccesses, List.append_assoc] at hi
    have b := after_quiet (leaf l) hi hk
    simp only [evWrites]
    rw [leaf_prefix l n (by omega)]
  | destructure l bs cov =>
    simp only [evAccesses, List.append_assoc] at hi
    have b := after_quiet (leaf l) hi hk
    simp only [evWrites]
    rw [leaf_prefix l n (by omega)]
  | _ => rfl

/-- The selections a completed row's values are compared with hold their
variants at each point before. -/
theorem variantsHeldTo_of {P : Type} {ctl : Control P} : ∀ (es : List (Ev Ty)) (k n : Nat) (st : AState Ty),
    writesMatchSourcesFrom kw c before (part ++ rest) ctl k n st es = true →
      variantsHeldTo kw c before part k n st es = true
  | [], _, _, _, _ => rfl
  | e :: es, k, n, st, h => by
    simp only [writesMatchSourcesFrom, Bool.and_eq_true] at h
    obtain ⟨⟨⟨_, held⟩, _⟩, later⟩ := h
    simp only [variantsHeldTo, Bool.and_eq_true]
    refine ⟨?_, variantsHeldTo_of es _ _ _ later⟩
    cases e with
    | select l v bs cov =>
      by_cases lt : part.length < n + (leafAccesses kw c st l).length
      · simp only [lt, decide_true, Bool.true_or]
      · simp only [variantHeld] at held ⊢
        rw [leaf_prefix l n (by omega)] at held
        rw [held, Bool.or_true]
    | _ => rfl

/-- The entry of an event's write, read over the accesses before it. -/
theorem entry_prefix {k n m : Nat} {e : Ev Ty} {sa : SAccess Ty}
    (hi : (evAccesses kw c st k e)[m]? = some sa) (hk : sa.kind = .write) (len : n + m ≤ part.length) :
    writeEntryAt m (evAccesses kw c st k e) (evWrites kw c st before (part ++ rest) k n e) =
      writeEntryAt m (evAccesses kw c st k e) (evWrites kw c st before part k n e) := by
  rw [evWrites_prefix hi hk len]

/-! ## The entry of a write that was made -/

omit [DecidableEq Ty] in
theorem held_entry {tc : TypeCells Ty} {accs : List Access} {sa : SAccess Ty} :
    ∀ (sas : List (SAccess Ty)) (n m : Nat) (ws : List (Written Ty)),
      writesHeld tc before accs n sas ws = true → sas[m]? = some sa → sa.kind = .write →
        ∃ w, writeEntryAt m sas ws = some w ∧ w.leaves tc (leftAt before accs (n + m)) = true
  | [], _, _, _, _, hi, _ => by simp at hi
  | x :: xs, n, 0, ws, h, hi, hk => by
    have eq : x = sa := by simpa using hi
    rw [← eq] at hk
    have kw : (x.kind == .write) = true := by rw [hk]; rfl
    rw [RowWrites.held_cons, kw] at h
    cases ws with
    | nil => simp at h
    | cons w ws =>
      simp only [↓reduceIte, Bool.and_eq_true] at h
      exact ⟨w, by simp [writeEntryAt, kw], h.1⟩
  | x :: xs, n, m + 1, ws, h, hi, hk => by
    have hi' : xs[m]? = some sa := by simpa using hi
    rw [RowWrites.held_cons] at h
    rw [show n + (m + 1) = n + 1 + m by omega]
    cases kw : (x.kind == .write) with
    | true =>
      rw [kw] at h
      cases ws with
      | nil => simp at h
      | cons w ws =>
        simp only [↓reduceIte, Bool.and_eq_true] at h
        obtain ⟨w', at_, left⟩ := held_entry xs (n + 1) m ws h.2 hi' hk
        exact ⟨w', by simpa [writeEntryAt, kw] using at_, left⟩
    | false =>
      rw [kw] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨w', at_, left⟩ := held_entry xs (n + 1) m ws h hi' hk
      exact ⟨w', by simpa [writeEntryAt, kw] using at_, left⟩

/-- What the node gives a write that was made, read over the accesses before
it, is what the write left. -/
theorem node_entry {P : Type} {ctl : Control P} {sa : SAccess Ty} (hk : sa.kind = .write) :
    ∀ (es : List (Ev Ty)) (k n m : Nat) (st : AState Ty),
      writesMatchSourcesFrom kw c before (part ++ rest) ctl k n st es = true →
      (nodeAccessesFrom kw c k st es)[m]? = some sa → part.length = n + m →
        ∃ w, nodeWriteAt kw c before part k n st es m = some w ∧
          w.leaves c.tc (leftAt before (part ++ rest) (n + m)) = true
  | [], _, _, _, _, _, hi, _ => by simp [nodeAccessesFrom] at hi
  | e :: es, k, n, m, st, h, hi, len => by
    obtain ⟨_, writes, more⟩ := RowWrites.matches_cons h
    rw [nodeAccessesFrom] at hi
    simp only [nodeWriteAt]
    by_cases lt : m < (evAccesses kw c st k e).length
    · rw [List.getElem?_append_left lt] at hi
      obtain ⟨w, at_, left⟩ := held_entry _ n m _ writes hi hk
      rw [entry_prefix hi hk (by omega)] at at_
      exact ⟨w, by rw [ite_eq_left lt]; exact at_, left⟩
    · have ge := Nat.le_of_not_lt lt
      rw [List.getElem?_append_right ge] at hi
      obtain ⟨w, at_, left⟩ := node_entry hk es (k + 1) (n + (evAccesses kw c st k e).length)
        (m - (evAccesses kw c st k e).length) (evStep c st e).1 more hi (by omega)
      rw [show n + (evAccesses kw c st k e).length + (m - (evAccesses kw c st k e).length) = n + m by omega] at left
      exact ⟨w, by rw [ite_eq_right lt]; exact at_, left⟩

end

/-! ## A write of a reference stores one -/

section
variable {P : Type} {r : StrandReach} {start : Row P} {initial final : Store} {events : List RowEvent}
  {ctl : Control P}

/-- A write that records a reference stored one. -/
theorem recorded {a : Access} {p : Place} {v : Held} {q : Root} {ts : List Place} {base : RefSupport}
    (h : RowEvent.refBind q ts base ∈ RowEvent.ofWrite a p v) : v.targets.isSome = true := by
  unfold RowEvent.ofWrite at h
  split at h
  · rename_i places _ eq
    rw [eq]
    rfl
  · simp at h

theorem count_step {row next : Row P} {s t : Store} {a : Access} {added : List RowEvent} (acc : List RowEvent)
    (move : RowAdvance r row s a added next t) :
    (RowEvent.accesses (acc ++ added)).length = (RowEvent.accesses acc).length + 1 := by
  have one := move.one_access
  unfold RowEvent.accesses at one ⊢
  rw [List.filterMap_append, one, List.length_append, List.length_singleton]

end

section
variable {Ty : Type}

/-- A made access and the static access at its index match. -/
theorem placed_at {tc : TypeCells Ty} {val : Valuation} {entry : Store} {act : ActId} {dests : List Place}
    {u : Access} : ∀ (as : List Access) (i : Nat) (before : Nat → Option Store) (sas : List (SAccess Ty)),
      accessesMatch tc val entry before act dests as sas = true → as[i]? = some u →
        ∃ sa now, sas[i]? = some sa ∧ accessMatches tc val entry now act dests u sa = true
  | [], _, _, _, _, h => by simp at h
  | _ :: _, _, _, [], h, _ => by simp [accessesMatch] at h
  | a :: as, 0, _, sa :: sas, h, hi => by
    simp only [accessesMatch, Bool.and_eq_true] at h
    obtain ⟨now, _, fits⟩ := any_witness h.1
    have eq : a = u := by simpa using hi
    exact ⟨sa, now, rfl, eq ▸ fits⟩
  | a :: as, i + 1, before, sa :: sas, h, hi => by
    simp only [accessesMatch, Bool.and_eq_true] at h
    obtain ⟨sb, now, at_, fits⟩ := placed_at as i _ sas h.2 (by simpa using hi)
    exact ⟨sb, now, by simpa using at_, fits⟩

/-- An access at a binding's location is of that whole binding. -/
theorem binding_place {tc : TypeCells Ty} {val : Valuation} {entry now : Store} {act : ActId} {dests : List Place}
    {u : Access} {sa : SAccess Ty} {y : String} (locs : sa.locs = [bindingLoc y])
    (h : accessMatches tc val entry now act dests u sa = true) : u.place = Place.binding act y := by
  have found := matched_storage h (matched_plain h (by rw [locs]; simp))
  simp only [locs, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true] at found
  exact RowOperands.bindingLoc_place found.1

/-- A write's entry comes after the accesses that do not write. -/
theorem entry_after {w : Written Ty} {rest : List (SAccess Ty)} :
    ∀ (lead : List (SAccess Ty)) (i : Nat) (ws : List (Written Ty)), RowOwners.NoWrites lead →
      writeEntryAt i (lead ++ rest) ws = some w → lead.length ≤ i
  | [], _, _, _, _ => Nat.zero_le _
  | x :: _, 0, _, quiet, h => by
    have no : (x.kind == .write) = false := beq_eq_false_iff_ne.mpr (quiet x List.mem_cons_self)
    simp [writeEntryAt, no] at h
  | x :: xs, i + 1, ws, quiet, h => by
    simp only [List.cons_append, writeEntryAt] at h
    have := entry_after xs i _ (fun y hy => quiet y (List.mem_cons_of_mem _ hy)) h
    exact Nat.succ_le_succ this

/-- An entry is one of the event's. -/
theorem entry_mem {w : Written Ty} : ∀ (sas : List (SAccess Ty)) (i : Nat) (ws : List (Written Ty)),
    writeEntryAt i sas ws = some w → w ∈ ws
  | [], _, _, h => by simp [writeEntryAt] at h
  | sa :: _, 0, ws, h => by
    simp only [writeEntryAt] at h
    split at h
    · exact List.mem_of_mem_head? h
    · cases h
  | sa :: sas, i + 1, ws, h => by
    simp only [writeEntryAt] at h
    have mem := entry_mem sas i _ h
    split at mem
    · exact List.mem_of_mem_tail mem
    · exact mem

/-- Among accesses that all write, the entries go in step with them. -/
theorem entry_writes {w : Written Ty} : ∀ (sas : List (SAccess Ty)) (i : Nat) (ws : List (Written Ty)),
    (∀ sa ∈ sas, sa.kind = .write) → writeEntryAt i sas ws = some w → ws[i]? = some w
  | [], _, _, _, h => by simp [writeEntryAt] at h
  | sa :: _, 0, ws, all, h => by
    have yes : (sa.kind == .write) = true := by rw [all sa List.mem_cons_self]; rfl
    simp only [writeEntryAt, yes, ↓reduceIte] at h
    rw [← List.head?_eq_getElem?]
    exact h
  | sa :: sas, i + 1, ws, all, h => by
    have yes : (sa.kind == .write) = true := by rw [all sa List.mem_cons_self]; rfl
    simp only [writeEntryAt, yes, ↓reduceIte] at h
    have := entry_writes sas i ws.tail (fun x hx => all x (List.mem_cons_of_mem _ hx)) h
    rwa [List.getElem?_tail] at this

theorem entry_index {w : Written Ty} {rest : List (SAccess Ty)} (all : ∀ sa ∈ rest, sa.kind = .write) {i : Nat} :
    ∀ (lead : List (SAccess Ty)) (ws : List (Written Ty)), RowOwners.NoWrites lead →
      writeEntryAt (lead.length + i) (lead ++ rest) ws = some w → ws[i]? = some w
  | [], ws, _, h => entry_writes rest i ws all (by simpa using h)
  | x :: xs, ws, quiet, h => by
    have no : (x.kind == .write) = false := beq_eq_false_iff_ne.mpr (quiet x List.mem_cons_self)
    rw [List.length_cons, show xs.length + 1 + i = xs.length + i + 1 by omega, List.cons_append] at h
    simp only [writeEntryAt, no, Bool.false_eq_true, ↓reduceIte] at h
    exact entry_index all xs ws (fun y hy => quiet y (List.mem_cons_of_mem _ hy)) h

variable [DecidableEq Ty] {kw : ReadWidths} {c : Ctx Ty} {before : Nat → Option Store} {accs : List Access}

/-- The event a node's entry is of, and where. -/
theorem write_event {w : Written Ty} : ∀ (es : List (Ev Ty)) (k n m : Nat) (st : AState Ty),
    nodeWriteAt kw c before accs k n st es m = some w →
      ∃ pre e post i, es = pre ++ e :: post ∧ m = (nodeAccessesFrom kw c k st pre).length + i ∧
        i < (evAccesses kw c (pre.foldl (fun s e => (evStep c s e).1) st) (k + pre.length) e).length ∧
        writeEntryAt i (evAccesses kw c (pre.foldl (fun s e => (evStep c s e).1) st) (k + pre.length) e)
          (evWrites kw c (pre.foldl (fun s e => (evStep c s e).1) st) before accs (k + pre.length)
            (n + (nodeAccessesFrom kw c k st pre).length) e) = some w
  | [], _, _, _, _, h => by simp [nodeWriteAt] at h
  | e :: es, k, n, m, st, h => by
    simp only [nodeWriteAt] at h
    split at h
    · rename_i lt
      exact ⟨[], e, es, m, rfl, by simp [nodeAccessesFrom], lt, h⟩
    · rename_i ge
      obtain ⟨pre, e', post, i, rfl, index, lt, entry⟩ := write_event es _ _ _ _ h
      have eq : k + (e :: pre).length = k + 1 + pre.length := by rw [List.length_cons]; omega
      have count : (nodeAccessesFrom kw c k st (e :: pre)).length =
          (evAccesses kw c st k e).length + (nodeAccessesFrom kw c (k + 1) (evStep c st e).1 pre).length := by
        rw [nodeAccessesFrom, List.length_append]
      refine ⟨e :: pre, e', post, i, rfl, by omega, ?_, ?_⟩
      · rw [eq]
        exact lt
      · rw [eq, count, ← Nat.add_assoc]
        exact entry

/-- What an access of a cell's word leaves is the word, with a value of the
type the handle's kind gives [SHARE-3]. -/
theorem word_entry {evs : List (Ev Ty)} {k n i : Nat} {st : AState Ty} {sa : SAccess Ty} {w : Written Ty}
    (at_ : (nodeAccessesFrom kw c k st evs)[i]? = some sa) (word : sa.isWord = true)
    (entry : nodeWriteAt kw c before accs k n st evs i = some w) : ∃ t, w = .word t := by
  obtain ⟨pre, e, post, l, rfl, rfl, lt, here⟩ := write_event evs k n i st entry
  have static : (evAccesses kw c (pre.foldl (fun s e => (evStep c s e).1) st) (k + pre.length) e)[l]? = some sa := by
    have shift : ∀ (xs : List (Ev Ty)) (k : Nat) (st : AState Ty),
        l < (evAccesses kw c (xs.foldl (fun s e => (evStep c s e).1) st) (k + xs.length) e).length →
        (nodeAccessesFrom kw c k st (xs ++ e :: post))[(nodeAccessesFrom kw c k st xs).length + l]? =
          (evAccesses kw c (xs.foldl (fun s e => (evStep c s e).1) st) (k + xs.length) e)[l]? := by
      intro xs
      induction xs with
      | nil =>
        intro k st lt
        simp only [List.nil_append, nodeAccessesFrom, List.length_nil, Nat.zero_add]
        exact List.getElem?_append_left lt
      | cons x xs ih =>
        intro k st lt
        have eq : k + (x :: xs).length = k + 1 + xs.length := by rw [List.length_cons]; omega
        rw [eq] at lt ⊢
        rw [List.cons_append, nodeAccessesFrom, nodeAccessesFrom, List.length_append, Nat.add_assoc,
          List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
        exact ih (k + 1) _ lt
    rw [← shift pre k st lt]
    exact at_
  obtain ⟨h, claim, rfl, _⟩ := word_event (List.mem_of_getElem? static) word
  have mem := entry_mem _ _ _ here
  cases claim with
  | false => simp [evWrites] at mem
  | true => exact ⟨_, by simpa [evWrites] using mem⟩

omit [DecidableEq Ty] in
/-- A value that a cell's word may hold is no reference. -/
theorem word_owned {tc : TypeCells Ty} {t : Option Ty} {v : Held} (stores : (Written.word t).stores tc v = true) :
    v.targets = none := by
  cases v with
  | owned => rfl
  | _ => simp [Written.stores, Written.leaves] at stores

/-- Which access of an event writes a reference: the one of a binder of a
formation or a selection, or an atomic statement's last. -/
theorem reference_event {st : AState Ty} {k n i : Nat} {e : Ev Ty}
    (h : writeEntryAt i (evAccesses kw c st k e) (evWrites kw c st before accs k n e) = some .reference)
    (lt : i < (evAccesses kw c st k e).length) :
    (∃ name j lead, e.boundRefs[j]? = some name ∧ (evAccesses kw c st k e).length = lead + e.boundRefs.length ∧
      i = lead + j) ∨
    (∃ x p g, e = .atomicBegin x p g ∧ ∃ j, j < e.begun.length ∧
      i + e.begun.length = (evAccesses kw c st k e).length + j) := by
  have batch : ∀ (lead : List (SAccess Ty)), RowOwners.NoWrites lead →
      evAccesses kw c st k e = lead ++ e.boundRefs.map (fun x => ⟨.write, [bindingLoc x], false, none, none⟩) →
      ∃ name j lead, e.boundRefs[j]? = some name ∧ (evAccesses kw c st k e).length = lead + e.boundRefs.length ∧
        i = lead + j := by
    intro lead quiet eq
    rw [eq] at h lt
    have low := entry_after lead i _ quiet h
    rw [List.length_append, List.length_map] at lt
    have inside : i - lead.length < e.boundRefs.length := by omega
    exact ⟨e.boundRefs[i - lead.length], i - lead.length, lead.length, List.getElem?_eq_getElem inside,
      by rw [eq, List.length_append, List.length_map], by omega⟩
  have resolve := RowOwners.noWrites_resolve (kw := kw) c
  have read : ∀ {locs : List (Loc Ty)} {p : Option (RPlace Ty)},
      RowOwners.NoWrites [(⟨.read, locs, false, p, none⟩ : SAccess Ty)] := by
    intro _ _ x hx
    rw [List.mem_singleton.mp hx]
    intro h
    cases h
  have mem := entry_mem _ _ _ h
  cases e with
  | formRef x p => exact .inl (batch _ (resolve st p) rfl)
  | formEntries x m keys s =>
    exact .inl (batch (resolveAccesses kw c st m ++ resolveAccesses kw c st keys ++
        [⟨.read, Kernel.resolve st keys, false, some keys, none⟩])
      (quiet_append (quiet_append (resolve st m) (resolve st keys)) read)
      (by simp [evAccesses, Ev.boundRefs]))
  | formRange x b lo hi =>
    cases ty : c.body.placeTy c.tc b with
    | none => simp [evWrites, ty] at mem
    | some t =>
      exact .inl (batch _ (resolve st (b.extend [.range t lo hi])) (by simp [evAccesses, ty, Ev.boundRefs]))
  | selectRef p v bs =>
    exact .inl (batch _ (resolve st p) (by simp [evAccesses, Ev.boundRefs, List.map_map, Function.comp_def]))
  | atomicBegin x p g =>
    refine .inr ⟨x, p, g, rfl, ?_⟩
    obtain ⟨lead, eq, reads⟩ := RowBegins.begin_shape (kw := kw) c st k x p g
    have quiet : RowOwners.NoWrites lead := fun z hz => by
      rw [reads z hz]
      exact fun h => nomatch h
    rw [eq] at h lt ⊢
    have low := entry_after _ i _ quiet h
    rw [List.length_append, List.length_map] at lt ⊢
    exact ⟨i - lead.length, by omega, by omega⟩
  | assign p s =>
    simp only [evWrites, List.mem_append, List.mem_singleton] at mem
    rcases mem with mem | mem
    · split at mem <;> simp at mem
    · cases mem
  | select l v bs cov =>
    simp only [evWrites, List.mem_append, List.mem_map] at mem
    rcases mem with ⟨⟨_, _⟩, _, eq⟩ | mem
    · cases eq
    · split at mem
      · obtain ⟨_, _, eq⟩ := List.mem_map.mp mem
        cases eq
      · cases mem
  | destructure l bs cov =>
    simp only [evWrites, List.mem_append, List.mem_map] at mem
    rcases mem with ⟨⟨_, _⟩, _, eq⟩ | mem
    · cases eq
    · split at mem
      · obtain ⟨_, _, eq⟩ := List.mem_map.mp mem
        cases eq
      · cases mem
  | _ => simp [evWrites] at mem

end

section
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- A record of a row is of one of its accesses. -/
theorem record_access (d : RowWhole C P Ty) {q : Root} {ts : List Place} {base : RefSupport}
    (mem : RowEvent.refBind q ts base ∈ d.events) :
    ∃ x : RowAccess d.toRowRun, RowEvent.refBind q ts base ∈ x.added := by
  refine execRow_induction d.st.reach d.start d.m.store d.store d.events d.ctl
    d.result
    (fun _ acc => RowEvent.refBind q ts base ∈ acc → ∃ x : RowAccess d.toRowRun, RowEvent.refBind q ts base ∈ x.added)
    (fun h => by cases h) ?_ mem
  intro row s acc a added next t path move rest ih mem
  rcases List.mem_append.mp mem with h | h
  · exact ih h
  · exact ⟨⟨row, s, acc, a, added, next, t, path, move, rest⟩, h⟩

/-- A completed row stores a reference wherever its node's event writes one. -/
theorem reference_stored (d : RowWhole C P Ty) (x : RowAccess d.toRowRun) {w : Held}
    (wrote : x.added = RowEvent.ofWrite x.access x.access.place w) {accs : List Access}
    (entry : nodeWriteAt d.widths d.context d.snapshot accs 0 0 d.input d.node.evs (RowEvent.accesses x.prior).length =
      some .reference) : w.targets.isSome = true := by
  obtain ⟨pre, e, post, i, split, index, lt, entry⟩ := write_event _ _ _ _ _ entry
  obtain ⟨hi, hn, hs, _⟩ := d.capturePositions pre
  obtain ⟨sources, _⟩ := d.source_records
  have place : 0 + pre.length = (d.captures pre).index := by rw [hi, Nat.zero_add]
  rw [place, ← hs] at lt entry
  change _ = (nodeAccesses d.widths d.context d.input pre).length + i at index
  rw [← hn] at index
  have stop : (d.captures (pre ++ [e])).accesses = (d.captures pre).accesses +
      (evAccesses d.widths d.context (d.captures pre).input (d.captures pre).index e).length := by
    simp [RowRun.captures, capturesThrough, List.foldl_append, captureEvent]
  have same : ∀ {y : RowAccess d.toRowRun} {q : Root} {ts : List Place} {base : RefSupport},
      (RowEvent.accesses x.prior).length = (RowEvent.accesses y.prior).length →
      RowEvent.refBind q ts base ∈ y.added → w.targets.isSome = true := by
    intro y q ts base ordinal mem
    rw [← (x.same_records y ordinal).2, wrote] at mem
    exact recorded mem
  have acts := d.stepChecks.1
  simp only [stepActs, Bool.and_eq_true] at acts
  have matched := acts.1.2
  rcases reference_event entry lt with ⟨name, j, lead, binder, size, at_⟩ | ⟨y, h, g, rfl, j, small, last⟩
  · obtain ⟨y, ts, support, _, count, mem, _⟩ := sources pre e post split j name binder
    exact same (by omega) mem
  · have form := d.binding_formed
    unfold nodeFormed at form
    simp only [Bool.and_eq_true] at form
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, alone⟩, _⟩, _⟩ := form
    have one : d.node.evs.length = 1 := by
      have any : d.node.evs.any Ev.standsAlone = true := by rw [split]; simp [Ev.standsAlone]
      simpa [any] using alone
    rw [split, List.length_append, List.length_cons] at one
    obtain rfl : pre = [] := List.length_eq_zero_iff.mp (by omega)
    obtain rfl : post = [] := List.length_eq_zero_iff.mp (by omega)
    have records := (stepLeaves_parts d.stepChecks.2).refBindsMatch
    simp only [refBindsMatch, Bool.and_eq_true] at records
    have made := records.1.1.1
    rw [split] at made
    simp only [List.nil_append, atomicBindingRecorded, Bool.and_eq_true] at made
    obtain ⟨lead, shape, _⟩ := RowBegins.begin_shape (kw := d.widths) d.context d.input 0 y h g
    have whole : nodeAccesses d.widths d.context d.input d.node.evs = lead ++
        (Ev.atomicBegin y h g).begun.map (fun y => ⟨.write, [bindingLoc y], false, none, none⟩) := by
      rw [split]
      simp only [List.nil_append, nodeAccesses, nodeAccessesFrom, List.append_nil]
      exact shape
    -- the access writes the binding at its offset, and that binding's record is of the same access
    change i + (Ev.atomicBegin y h g).begun.length =
      (evAccesses d.widths d.context d.input 0 (.atomicBegin y h g)).length + j at last
    rw [shape, List.length_append, List.length_map] at last
    have here : (d.captures ([] : List (Ev Ty))).accesses = 0 := rfl
    obtain ⟨sa, now, static, fits⟩ := placed_at _ _ _ _ matched x.access_get
    rw [whole, show (RowEvent.accesses x.prior).length = lead.length + j by omega,
      List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, List.getElem?_map] at static
    obtain ⟨w', hw, rfl⟩ := Option.map_eq_some_iff.mp static
    have place := binding_place rfl fits
    have write : x.access.kind = .write := by
      simp only [accessMatches, Bool.and_eq_true] at fits
      exact beq_iff_eq.mp fits.1.1.1
    obtain ⟨pair, named, name⟩ := List.mem_map.mp (List.mem_of_getElem? hw)
    obtain ⟨ev, mem, hit⟩ := List.any_eq_true.mp (List.all_eq_true.mp made.1 pair named)
    cases ev with
    | access => simp at hit
    | refBind q ts base =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hit
      obtain ⟨z, record⟩ := record_access d mem
      obtain ⟨kind, place', _⟩ := z.advance.binding_write record
      refine same (y := z) (RowBegins.begin_same (d := d.toRowRun) split (by rw [write]; exact fun h => nomatch h)
        (by rw [kind]; exact fun h => nomatch h) place ?_) record
      rw [place', hit.1, name]
      rfl

end

end AttemptsRealized

open AttemptsRealized

/-- A row that completes, claims nothing but cells' words and realizes its node attempts its
node's accesses at every point it reaches (`RowsAttemptTheirNode`), in an
execution whose derived facts and constants hold (`SeqRun.Reached`). -/
theorem attempts_of_realized {C P Ty : Type} [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty)
    {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P} {fn j : Nat} {c : Ctx Ty} {a : AState Ty}
    {node : Node Ty} {store : Store} {evs : List RowEvent} {ctl : Control P}
    (reached : R.Reached m)
    (run : R.Running m s st f) (point : R.nodeOf f.point = some (fn, j))
    (at_ : nodeAt? R.tc R.prog R.pr fn j = some (c, a, node))
    (ok : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] = .ok store evs ctl)
    (marked : ∀ (i : Nat) x sa, (RowEvent.accesses evs)[i]? = some x →
      (nodeAccesses (keyWidths (R.val m f)) c a node.evs)[i]? = some sa → x.claim = true → sa.isWord = true) :
    (Code.rowAt R.code f.point f.act).attemptsAll st.reach
      (attemptRealizes c R.prog R.nodeOf st.reach st.frames (R.val m f) m.store f.act
        (rowStoreBefore R.code m st f) a node) m.store [] = true := by
  have real := reached.1
  obtain ⟨fn', j', point', hz⟩ := realizes_at real run
  rw [point] at point'
  cases point'
  rw [ok] at hz
  have sources := stepRealizes_sources hz at_
  obtain ⟨c', a', node', at', acts, leaves⟩ := stepRealizes_ok hz
  rw [at_] at at'
  cases at'
  have facts := stepLeaves_parts leaves
  have atPlace := at_
  have records := facts.refBindsMatch
  simp only [refBindsMatch, Bool.and_eq_true] at records
  simp only [stepActs, Bool.and_eq_true] at acts
  obtain ⟨⟨⟨_, held⟩, matched⟩, _⟩ := acts
  refine attemptsAll_of_ok ok ?_
  intro row now acc path run'
  obtain ⟨more, split⟩ := own_execRow_extends _ _ _ _ _ _ _ run'
  have here : rowStoreBefore R.code m st f (RowEvent.accesses acc).length = some now := path.storeBefore
  have first : recordsFollow c.tc (R.val m f) m.store f.act
      (nodeCaptures c (R.val m f) f.act (rowStoreBefore R.code m st f) a node.evs) acc = true :=
    by
      have r := records.2
      rw [split] at r
      exact recordsFollow_of more acc _ r
  have second := rowSourcesTo_of (RowEvent.accesses acc).length node.evs ⟨a, 0, 0, []⟩ sources
  have third : variantsHeldTo (keyWidths (R.val m f)) c (rowStoreBefore R.code m st f) (RowEvent.accesses acc) 0 0 a node.evs = true := by
    have written := facts.writesMatchSources
    unfold writesMatchSources at written
    rw [split] at written
    simp only [RowEvent.accesses, List.filterMap_append] at written
    exact variantsHeldTo_of node.evs 0 0 a written
  simp only [attemptRealizes, first, second, third, Bool.true_and]
  have completed := (Bool.and_eq_true_iff.mp held).2
  cases next : row.attempt st.reach with
  | finish =>
    rw [split, RowEvent.accesses_append] at completed
    exact Bool.and_eq_true_iff.mpr ⟨completedCrossings_prefix (by simp) (fun _ _ => ⟨rfl, rfl⟩)
      (fun _ lt => (List.getElem?_append_left lt).symm) (fun _ _ => rfl) completed, rfl⟩
  | outside why =>
    cases row <;> simp [Row.attempt] at next
    simp [execRow] at run'
  | access x value =>
    obtain ⟨added, after, t, advance, later, wrote⟩ := attempt_made run' next
    obtain ⟨tail, split'⟩ := own_execRow_extends _ _ _ _ _ _ _ later
    obtain ⟨v, bound, begins⟩ := advance.starts
    have parts : evs = acc ++ .access x v :: (bound ++ tail) := by
      rw [split', begins]
      simp only [List.append_assoc, List.cons_append]
    have accesses : RowEvent.accesses evs =
        RowEvent.accesses acc ++ x :: RowEvent.accesses (bound ++ tail) := by
      rw [parts]
      simp only [RowEvent.accesses, List.filterMap_append, List.filterMap_cons]
    rw [accesses] at matched completed
    refine Bool.and_eq_true_iff.mpr ⟨completedCrossings_attempt here completed, ?_⟩
    obtain ⟨sa, index, same⟩ := accessesMatch_at _ _ _ _ _ matched
    have marked : x.claim = true → sa.isWord = true :=
      marked (RowEvent.accesses acc).length x sa
        (by rw [accesses, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl) index
    unfold accessesHeld at held
    rw [parts] at held
    have place := accessesHeld_at acc [] _ (Bool.and_eq_true_iff.mp held).1 index
    rw [List.nil_append] at place
    rw [here, Option.any_some] at same place
    have kind : x.kind = sa.kind := (matched_kind same).1
    have alone : accessMatches c.tc (R.val m f) m.store now f.act [x.place] x sa = true := by
      unfold accessMatches at same ⊢
      rw [Bool.and_eq_true, Bool.and_eq_true] at same ⊢
      exact ⟨⟨same.1.1, by simp⟩, same.2⟩
    have mark : (!x.claim || sa.isWord) = true := by
      cases claim : x.claim with
      | false => rfl
      | true => exact marked claim
    -- what a write left is what the node's entry says
    have left_ : ∀ w, x.kind = .write → t.get? x.place = some w → ∃ entry,
        nodeWriteAt (keyWidths (R.val m f)) c (rowStoreBefore R.code m st f) (RowEvent.accesses acc) 0 0 a node.evs
          (RowEvent.accesses acc).length = some entry ∧ entry.leaves c.tc (some w) = true := by
      intro w isWrite left
      have written := facts.writesMatchSources
      unfold writesMatchSources at written
      rw [accesses] at written
      have writes : sa.kind = .write := kind.symm.trans isWrite
      obtain ⟨entry, at_, leaves⟩ := node_entry (part := RowEvent.accesses acc)
        (rest := x :: RowEvent.accesses (bound ++ tail)) writes node.evs 0 0 (RowEvent.accesses acc).length a
        written index (by omega)
      have snapshot : rowStoreBefore R.code m st f (RowEvent.accesses (acc ++ added)).length = some _ :=
        (RowPrefix.step path advance).storeBefore
      have count : (RowEvent.accesses (acc ++ added)).length = (RowEvent.accesses acc).length + 1 := by
        have one := advance.one_access
        unfold RowEvent.accesses at one ⊢
        rw [List.filterMap_append, one, List.length_append, List.length_singleton]
      rw [count] at snapshot
      have result : leftAt (rowStoreBefore R.code m st f)
          (RowEvent.accesses acc ++ x :: RowEvent.accesses (bound ++ tail))
          (0 + (RowEvent.accesses acc).length) = some w := by
        rw [Nat.zero_add]
        simp only [leftAt, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
          snapshot, Option.bind_eq_bind, Option.bind_some, left]
      rw [result] at leaves
      exact ⟨entry, at_, leaves⟩
    have claims : (row.claimed st.reach now).all (fun v =>
        (nodeWriteAt (keyWidths (R.val m f)) c (rowStoreBefore R.code m st f) (RowEvent.accesses acc) 0 0 a node.evs
          (RowEvent.accesses acc).length).any (·.stores c.tc v)) = true := by
      cases claimed : row.claimed st.reach now with
      | none => rfl
      | some u =>
        have claim := claimed_claim next claimed
        obtain ⟨u', _, claimed', left, _⟩ := claim_made advance claim
        rw [claimed] at claimed'
        cases claimed'
        have word := matched_word same (marked claim)
        obtain ⟨entry, at_, leaves⟩ := left_ u (by rw [word.2.2, claim]; rfl) left
        obtain ⟨ty, rfl⟩ := word_entry index (marked claim) at_
        rw [Option.all_some, at_, Option.any_some]
        exact leaves
    simp only [mark, Bool.true_and, index, Option.any_some, alone, place, claims, Bool.and_true]
    cases value with
    | none => rfl
    | some w =>
      obtain ⟨isWrite, left, record⟩ := wrote w rfl
      obtain ⟨entry, at_, leaves⟩ := left_ w isWrite left
      simp only [Option.all_some, at_, Option.any_some]
      cases entry with
      | source src vs => exact leaves
      | value v => exact leaves
      | word t => exact leaves
      | reference =>
        change w.targets.isSome = true
        obtain ⟨b, body, input, atNode, context⟩ := nodeAt?_some atPlace
        subst context
        obtain ⟨_, pass⟩ := Joins.final_pass real.1 real.2.1 body
        obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp atNode
        let d : RowWhole C P Ty := StepRow.whole
          { R, m, strand := s, st, f, fn, j, b, node, input := a, output := _, store, events := evs, ctl
            runs := reached.bare, running := run, point, body, atNode
            state := Realized.stateAt_of body input
            out := SeqRun.outAt_of (R := R) body (pass.atNode lt).after
            result := ok }
        exact reference_stored d ⟨row, now, acc, x, added, after, t, path, advance, later⟩ record at_

end Kernel
