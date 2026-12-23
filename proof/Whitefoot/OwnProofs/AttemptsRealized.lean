import Whitefoot.Attempts
import Whitefoot.StateProof.Basics
import Whitefoot.OwnProofs.RowWrites

/-!
# A completed row attempts its node's accesses (part L4)

`RowsAttemptTheirNode` compares each access a row attempts with its node,
and `RealizesProgram` what a completed row did. For a row that completes and
makes no claim the second gives the first (`attempts_of_realized`), at every
access and at the row's end, a transfer's node included. So the premise adds
to `RealizesProgram` only what it says of the rows that are stuck, and of
claims, which no event of a node makes.
-/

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
      ∀ w, value = some w → a.kind = .write ∧ t.get? a.place = some w := by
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
      exact ⟨rfl, StateProof.get?_put_self hp⟩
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
variable {Ty : Type} {c : Ctx Ty} {st : AState Ty} {before : Nat → Option Store} {part rest : List Access}

theorem found_prefix {i : Nat} (h : i < part.length) :
    foundAt before (part ++ rest) i = foundAt before part i := by
  simp only [foundAt, List.getElem?_append_left h]

theorem leaf_prefix (l : Leaf Ty) (n : Nat) (h : n + (leafAccesses c st l).length ≤ part.length) :
    leafValue c st before (part ++ rest) n l = leafValue c st before part n l := by
  cases l with
  | lit v => rfl
  | use p m =>
    have pos : 0 < (leafAccesses c st (.use p m)).length := by cases m <;> simp [leafAccesses]
    simp only [leafValue]
    exact found_prefix (by omega)

theorem leaves_prefix : ∀ (ls : List (Leaf Ty)) (n : Nat),
    n + (ls.flatMap (leafAccesses c st)).length ≤ part.length →
      leafValues c st before (part ++ rest) n ls = leafValues c st before part n ls
  | [], _, _ => rfl
  | l :: ls, n, h => by
    rw [List.flatMap_cons, List.length_append] at h
    simp only [leafValues]
    rw [leaf_prefix l n (by omega), leaves_prefix ls _ (by omega)]

/-- The accesses that take an argument. -/
def argAccesses (c : Ctx Ty) (st : AState Ty) : Arg Ty → List (SAccess Ty)
  | .own l => leafAccesses c st l
  | .ref p => resolveAccesses c st p

theorem args_prefix : ∀ (as : List (Arg Ty)) (n : Nat),
    n + (as.flatMap (argAccesses c st)).length ≤ part.length →
      argWrites c st before (part ++ rest) n as = argWrites c st before part n as
  | [], _, _ => rfl
  | .own l :: as, n, h => by
    rw [List.flatMap_cons, List.length_append] at h
    simp only [argAccesses] at h
    simp only [argWrites]
    rw [leaf_prefix l n (by omega), args_prefix as _ (by omega)]
  | .ref p :: as, n, h => by
    rw [List.flatMap_cons, List.length_append] at h
    simp only [argAccesses] at h
    simp only [argWrites]
    rw [args_prefix as _ (by omega)]

theorem args_flat (c : Ctx Ty) (st : AState Ty) (as : List (Arg Ty)) :
    (as.flatMap fun
      | Arg.own l => leafAccesses c st l
      | Arg.ref p => resolveAccesses c st p) = as.flatMap (argAccesses c st) := by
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

omit [DecidableEq Ty] in
theorem quiet_args (as : List (Arg Ty)) : NoWrites (as.flatMap (argAccesses c st)) := by
  rw [← args_flat]
  exact RowOwners.noWrites_args c st as

/-- Every event but a transfer reads what it writes before its first write. -/
theorem evWrites_prefix {k n m : Nat} {e : Ev Ty} {sa : SAccess Ty} (plain : e.isTransfer = false)
    (hi : (evAccesses c st k e)[m]? = some sa) (hk : sa.kind = .write) (len : n + m ≤ part.length) :
    evWrites c st before (part ++ rest) k n e = evWrites c st before part k n e := by
  have leaf := RowOwners.noWrites_leaf c st
  have resolve := RowOwners.noWrites_resolve c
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
        (pre := s.leaves.flatMap (leafAccesses c st) ++ resolveAccesses c (useLeaves c st s.leaves).1 p ++
          [⟨.read, Kernel.resolve (useLeaves c st s.leaves).1 p, false, some p⟩])
        (post := [⟨.write, [bindingLoc (tempName "old" k)], false, none⟩,
          ⟨.write, Kernel.resolve (useLeaves c st s.leaves).1 p, false, some p⟩])
        (quiet_append (quiet_append (RowWrites.noWrites_leaves c st s.leaves) (resolve _ p))
          (by intro x hx; rw [List.mem_singleton.mp hx]; intro h; cases h))
        (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hi) hk
      simp only [List.length_append, List.length_cons, List.length_nil] at b ⊢
      rw [leaves_prefix s.leaves n (by omega), found_prefix]
      omega
    | _ =>
      simp only [hj, List.append_nil] at hi ⊢
      have b := after_quiet (pre := s.leaves.flatMap (leafAccesses c st) ++
          resolveAccesses c (useLeaves c st s.leaves).1 p)
        (quiet_append (RowWrites.noWrites_leaves c st s.leaves) (resolve _ p)) hi hk
      simp only [List.length_append] at b
      rw [leaves_prefix s.leaves n (by omega)]
  | swap p q =>
    have b := after_quiet
      (pre := resolveAccesses c st p ++ resolveAccesses c st q ++
        [⟨.read, Kernel.resolve st p, false, some p⟩, ⟨.read, Kernel.resolve st q, false, some q⟩])
      (post := [⟨.write, Kernel.resolve st p, false, some p⟩, ⟨.write, Kernel.resolve st q, false, some q⟩])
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
      (pre := resolveAccesses c st base ++
        [wordRead (Kernel.resolve st base) base Layout.len, wordRead (Kernel.resolve st base) base Layout.head,
          wordRead (Kernel.resolve st base) base Layout.cap,
          ⟨.consume, (match c.body.placeTy c.tc base with
            | some t => (Kernel.resolve st base).map (·.extend [.part t .last])
            | none => []), false, (c.body.placeTy c.tc base).map fun t => base.extend [.part t .last]⟩])
      (post := [⟨.write, (Kernel.resolve st base).map (·.extend [.measure Layout.len]), false,
          some (base.extend [.measure Layout.len])⟩, ⟨.write, [bindingLoc x], false, none⟩])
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
  | call f as ws d tail =>
    cases tail with
    | false => rfl
    | true =>
      simp only [evAccesses] at hi
      have b := after_quiet (quiet_args as) hi hk
      simp only [evWrites, ↓reduceIte]
      exact args_prefix as n (by omega)
  | transfer f n => simp [Ev.isTransfer] at plain
  | _ => rfl

/-- The accesses that pass one parameter in a transfer. -/
def passAccesses (c : Ctx Ty) (i : Nat) : List (SAccess Ty) :=
  ⟨.consume, [bindingLoc (tempName "arg" i)], false, none⟩ ::
    match c.body.params[i]? with
    | some (x, _, .ref) =>
      [⟨.write, [bindingLoc x], false, none⟩, ⟨.write, [bindingLoc (entryName x)], false, none⟩]
    | some (x, _, _) => [⟨.write, [bindingLoc x], false, none⟩]
    | none => [⟨.write, [], false, none⟩]

omit [DecidableEq Ty] in
/-- A transfer's entries, each read just before its write. -/
theorem transfer_prefix : ∀ (is : List Nat) (n m : Nat) (sa : SAccess Ty),
    (is.flatMap (passAccesses c))[m]? = some sa → n + m ≤ part.length →
      writeEntryAt m (is.flatMap (passAccesses c)) (transferWrites c before (part ++ rest) n is) =
        writeEntryAt m (is.flatMap (passAccesses c)) (transferWrites c before part n is)
  | [], _, _, _, _, _ => rfl
  | i :: is, n, m, sa, hi, len => by
    have ih := fun n' m' => transfer_prefix is n' m' sa
    simp only [List.flatMap_cons, passAccesses] at hi ⊢
    simp only [transferWrites]
    rcases hp : c.body.params[i]? with _ | ⟨x, t, mode⟩
    · simp only [hp, List.cons_append, List.nil_append] at hi ⊢
      match m, hi, len with
      | 0, _, _ => rfl
      | 1, _, len => exact congrArg (fun h => some (Written.value h)) (found_prefix (by omega))
      | m + 2, hi, len => exact ih (n + 2) m (by simpa only [List.getElem?_cons_succ] using hi) (by omega)
    · cases mode with
      | own =>
        simp only [hp, List.cons_append, List.nil_append] at hi ⊢
        match m, hi, len with
        | 0, _, _ => rfl
        | 1, _, len => exact congrArg (fun h => some (Written.value h)) (found_prefix (by omega))
        | m + 2, hi, len => exact ih (n + 2) m (by simpa only [List.getElem?_cons_succ] using hi) (by omega)
      | ref =>
        simp only [hp, List.cons_append, List.nil_append] at hi ⊢
        match m, hi, len with
        | 0, _, _ => rfl
        | 1, _, _ => rfl
        | 2, _, _ => rfl
        | m + 3, hi, len => exact ih (n + 3) m (by simpa only [List.getElem?_cons_succ] using hi) (by omega)

/-- The entry of an event's write, read over the accesses before it. -/
theorem entry_prefix {k n m : Nat} {e : Ev Ty} {sa : SAccess Ty}
    (hi : (evAccesses c st k e)[m]? = some sa) (hk : sa.kind = .write) (len : n + m ≤ part.length) :
    writeEntryAt m (evAccesses c st k e) (evWrites c st before (part ++ rest) k n e) =
      writeEntryAt m (evAccesses c st k e) (evWrites c st before part k n e) := by
  cases plain : e.isTransfer with
  | false => rw [evWrites_prefix plain hi hk len]
  | true =>
    cases e with
    | transfer f j => exact transfer_prefix (List.range j) n m sa hi len
    | _ => simp [Ev.isTransfer] at plain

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
      writesMatchSourcesFrom c before (part ++ rest) ctl k n st es = true →
      (nodeAccessesFrom c k st es)[m]? = some sa → part.length = n + m →
        ∃ w, nodeWriteAt c before part k n st es m = some w ∧
          w.leaves c.tc (leftAt before (part ++ rest) (n + m)) = true
  | [], _, _, _, _, _, hi, _ => by simp [nodeAccessesFrom] at hi
  | e :: es, k, n, m, st, h, hi, len => by
    obtain ⟨_, writes, more⟩ := RowWrites.matches_cons h
    rw [nodeAccessesFrom] at hi
    simp only [nodeWriteAt]
    by_cases lt : m < (evAccesses c st k e).length
    · rw [List.getElem?_append_left lt] at hi
      obtain ⟨w, at_, left⟩ := held_entry _ n m _ writes hi hk
      rw [entry_prefix hi hk (by omega)] at at_
      exact ⟨w, by rw [ite_eq_left lt]; exact at_, left⟩
    · have ge := Nat.le_of_not_lt lt
      rw [List.getElem?_append_right ge] at hi
      obtain ⟨w, at_, left⟩ := node_entry hk es (k + 1) (n + (evAccesses c st k e).length)
        (m - (evAccesses c st k e).length) (evStep c st e).1 more hi (by omega)
      rw [show n + (evAccesses c st k e).length + (m - (evAccesses c st k e).length) = n + m by omega] at left
      exact ⟨w, by rw [ite_eq_right lt]; exact at_, left⟩

end

end AttemptsRealized

open AttemptsRealized

/-- A row that completes, makes no claim and realizes its node attempts its
node's accesses at every point it reaches (`RowsAttemptTheirNode`). -/
theorem attempts_of_realized {C P Ty : Type} [Code C P] [DecidableEq Ty] (R : Realized C P Ty)
    {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P} {fn j : Nat} {c : Ctx Ty} {a : AState Ty}
    {node : Node Ty} {store : Store} {evs : List RowEvent} {ctl : Control P}
    (real : RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val)
    (run : RunningFrame R.code R.env m s st f) (point : R.nodeOf f.point = some (fn, j))
    (at_ : nodeAt? R.tc R.prog R.pr fn j = some (c, a, node))
    (ok : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] = .ok store evs ctl)
    (claimless : ∀ x v, RowEvent.access x v ∈ evs → x.claim = false) :
    (Code.rowAt R.code f.point f.act).attemptsAll st.reach
      (attemptRealizes c R.prog R.nodeOf st.reach st.frames (R.val m f) m.store f.act
        (rowStoreBefore R.code m st f) a node) m.store [] = true := by
  obtain ⟨fn', j', point', hz⟩ := realizes_at real run
  rw [point] at point'
  cases point'
  rw [ok] at hz
  have sources := stepRealizes_sources hz at_
  obtain ⟨c', a', node', at', acts, leaves⟩ := stepRealizes_ok hz
  rw [at_] at at'
  cases at'
  have facts := stepLeaves_parts leaves
  have records := facts.refBindsMatch
  simp only [refBindsMatch, Bool.and_eq_true] at records
  simp only [stepActs, Bool.and_eq_true] at acts
  obtain ⟨⟨⟨_, held⟩, matched⟩, _⟩ := acts
  refine attemptsAll_of_ok ok ?_
  intro row now acc path run'
  obtain ⟨more, split⟩ := own_execRow_extends _ _ _ _ _ _ _ run'
  have here := path.storeBefore
  have first : recordsFollow c.tc (R.val m f) m.store f.act
      (nodeCaptures c (R.val m f) f.act (rowStoreBefore R.code m st f) a node.evs) acc = true :=
    by
      have r := records.2
      rw [split] at r
      exact recordsFollow_of more acc _ r
  have second := rowSourcesTo_of (RowEvent.accesses acc).length node.evs ⟨a, 0, 0, []⟩ sources
  simp only [attemptRealizes, first, second, Bool.true_and]
  cases next : row.attempt st.reach with
  | finish => rfl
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
    have quiet : x.claim = false := claimless x v (by rw [parts]; simp)
    rw [accesses] at matched
    obtain ⟨sa, index, same⟩ := accessesMatch_at _ _ _ _ _ matched
    unfold accessesHeld at held
    rw [parts] at held
    have place := accessesHeld_at acc [] _ held index
    rw [List.nil_append] at place
    rw [here, Option.any_some] at same place
    have kind : (x.kind == sa.kind) = true := by
      simp only [accessMatches, Bool.and_eq_true] at same
      exact same.1.1.1
    have alone : accessMatches c.tc (R.val m f) m.store now f.act [x.place] x sa = true := by
      simp only [accessMatches, Bool.and_eq_true] at same ⊢
      exact ⟨⟨same.1.1, by simp⟩, same.2⟩
    simp only [quiet, Bool.not_false, Bool.true_and, index, Option.any_some, alone, place]
    cases value with
    | none => rfl
    | some w =>
      obtain ⟨isWrite, left⟩ := wrote w rfl
      have written := facts.writesMatchSources
      unfold writesMatchSources at written
      rw [accesses] at written
      have writes : sa.kind = .write := by
        rw [← isWrite]
        exact (beq_iff_eq.mp kind).symm
      obtain ⟨entry, at_, leaves⟩ := node_entry (part := RowEvent.accesses acc)
        (rest := x :: RowEvent.accesses (bound ++ tail)) writes node.evs 0 0 (RowEvent.accesses acc).length a
        written index (by omega)
      have snapshot := (RowPrefix.step path advance).storeBefore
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
      simp only [Option.all_some, at_, Option.any_some, leaves]

end Kernel
