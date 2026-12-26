import Whitefoot.Attempts
import Whitefoot.StateProof.Basics
import Whitefoot.CarriedProofs
import Whitefoot.OwnProofs.RowWrites
import Whitefoot.OwnProofs.RowCreate
import Whitefoot.OwnProofs.RowNext
import Whitefoot.OwnProofs.RowPrefixBindings
import Whitefoot.OwnProofs.RowPrefixReferences
import Whitefoot.OwnProofs.RowTailSelections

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
from them (`reference_stored`, `transfer_stored`): a binding the node forms
has its record at its own access (`RowRun.source_records`), an atomic
statement's binding the record of its row's only write, an argument temporary
what `preparedRefsMatch` finds once the call's temporaries are written, and a
transfer's binding what `transferLeaves` and `entryHeld` find in the final
store, no later access of the row being of the same binding.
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

theorem args_prefix : ∀ (as : List (Arg Ty)) (n : Nat),
    n + (as.flatMap (argAccesses kw c st)).length ≤ part.length →
      argWrites kw c st before (part ++ rest) n as = argWrites kw c st before part n as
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

omit [DecidableEq Ty] in
theorem quiet_args (as : List (Arg Ty)) : NoWrites (as.flatMap (argAccesses kw c st)) := by
  rw [← args_flat]
  exact RowOwners.noWrites_args c st as

/-- Every event but a transfer reads what it writes before its first write. -/
theorem evWrites_prefix {k n m : Nat} {e : Ev Ty} {sa : SAccess Ty} (plain : e.isTransfer = false)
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

/-- The accesses that pass one parameter in a transfer. -/
def passAccesses (c : Ctx Ty) (i : Nat) : List (SAccess Ty) :=
  ⟨.consume, [bindingLoc (tempName "arg" i)], false, none, none⟩ ::
    match c.body.params[i]? with
    | some (x, _, .ref) =>
      [⟨.write, [bindingLoc x], false, none, none⟩, ⟨.write, [bindingLoc (entryName x)], false, none, none⟩]
    | some (x, _, _) => [⟨.write, [bindingLoc x], false, none, none⟩]
    | none => [⟨.write, [], false, none, none⟩]

omit [DecidableEq Ty] in
/-- A transfer accesses no cell's word. -/
theorem pass_plain {i : Nat} {sa : SAccess Ty} (h : sa ∈ passAccesses c i) : sa.isWord = false := by
  unfold passAccesses at h
  rcases List.mem_cons.mp h with rfl | h
  · rfl
  · split at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h <;>
      first | (subst h; rfl) | (rcases h with rfl | rfl <;> rfl)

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
    (hi : (evAccesses kw c st k e)[m]? = some sa) (hk : sa.kind = .write) (len : n + m ≤ part.length) :
    writeEntryAt m (evAccesses kw c st k e) (evWrites kw c st before (part ++ rest) k n e) =
      writeEntryAt m (evAccesses kw c st k e) (evWrites kw c st before part k n e) := by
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

theorem access_here {row next : Row P} {s t : Store} {a : Access} {added tail : List RowEvent}
    (acc : List RowEvent) (move : RowAdvance r row s a added next t) (split : events = (acc ++ added) ++ tail) :
    (RowEvent.accesses events)[(RowEvent.accesses acc).length]? = some a := by
  have one := move.one_access
  rw [split]
  unfold RowEvent.accesses at one ⊢
  rw [List.filterMap_append, List.filterMap_append, one, List.append_assoc,
    List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

/-- A completed execution has a cut at its end. -/
theorem finishes (ok : execRow r start initial [] = .ok final events ctl) :
    ∃ row, RowPrefix r start initial row final events :=
  execRow_induction r start initial final events ctl ok
    (fun s acc => ∃ row, RowPrefix r start initial row s acc) ⟨_, .entry⟩
    (fun path move _ _ => ⟨_, .step path move⟩)

/-- What a root holds at one cut it holds at a later one, where no access
between them is of a place under it. -/
theorem kept (point : P) {q : Root} {row : Row P} {s : Store} {acc : List RowEvent}
    (path : RowPrefix r start initial row s acc) {row' : Row P} {s' : Store} {acc' : List RowEvent}
    (path' : RowPrefix r start initial row' s' acc') :
    ∀ tail, events = acc' ++ tail → (RowEvent.accesses acc).length ≤ (RowEvent.accesses acc').length →
      (∀ i u, (RowEvent.accesses acc).length ≤ i → i < (RowEvent.accesses acc').length →
        (RowEvent.accesses events)[i]? = some u → u.place.root ≠ q) →
      s'.root? q = s.root? q := by
  induction path' with
  | entry =>
    intro _ _ le _
    have none_ : (RowEvent.accesses ([] : List RowEvent)).length = 0 := rfl
    have same := path.same_cut point RowPrefix.entry (Nat.le_antisymm le (by rw [none_]; exact Nat.zero_le _))
    rw [same.1]
  | @step row₀ s₀ acc₀ a added next t earlier move ih =>
    intro tail split le apart
    have one := count_step acc₀ move
    rcases Nat.lt_or_ge (RowEvent.accesses acc₀).length (RowEvent.accesses acc).length with lt | ge
    · have same := path.same_cut point (.step earlier move) (by omega)
      rw [same.1]
    · have prior := ih (added ++ tail) (by rw [split, List.append_assoc]) ge
        (fun i u low high => apart i u low (by omega))
      have ne := apart _ a ge (by omega) (access_here acc₀ move split)
      rw [← prior]
      rcases move.storeEffect with ⟨same, _⟩ | ⟨v, put, _⟩
      · rw [same]
      · obtain ⟨h, eq, _⟩ := FrameStep.put_root put
        rw [eq]
        exact Store.root?_setRoot_other _ _ (Ne.symm ne)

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
  exact RowTail.bindingLoc_place found.1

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

omit [DecidableEq Ty] in
/-- A reference among a self-tail call's entries is its argument's. -/
theorem arg_reference {st : AState Ty} {chk : RefCheck} : ∀ (as : List (Arg Ty)) (n j : Nat),
    (argWrites kw c st before accs n as)[j]? = some (.reference chk) → ∃ p, as[j]? = some (.ref p)
  | [], _, _, h => by simp [argWrites] at h
  | .own _ :: _, _, 0, h => by simp [argWrites] at h
  | .ref p :: _, _, 0, _ => ⟨p, rfl⟩
  | .own _ :: as, _, j + 1, h => by
    simp only [argWrites, List.getElem?_cons_succ] at h ⊢
    exact arg_reference as _ j h
  | .ref _ :: as, _, j + 1, h => by
    simp only [argWrites, List.getElem?_cons_succ] at h ⊢
    exact arg_reference as _ j h

/-- Which access of an event writes a reference: the one of a binder of a
formation or a selection, an atomic statement's last, a self-tail call's of a
reference argument, or a transfer's. -/
theorem reference_event {st : AState Ty} {k n i : Nat} {e : Ev Ty} {chk : RefCheck}
    (h : writeEntryAt i (evAccesses kw c st k e) (evWrites kw c st before accs k n e) = some (.reference chk))
    (lt : i < (evAccesses kw c st k e).length) :
    (∃ name j lead, e.boundRefs[j]? = some name ∧ (evAccesses kw c st k e).length = lead + e.boundRefs.length ∧
      i = lead + j) ∨
    (∃ x p g, e = .atomicBegin x p g ∧ i + 1 = (evAccesses kw c st k e).length) ∨
    (∃ f args ws dest j p, e = .call f args ws dest true ∧ args[j]? = some (.ref p) ∧
      i + args.length = (evAccesses kw c st k e).length + j) ∨ e.isTransfer = true := by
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
    refine .inr (.inl ⟨x, p, g, rfl, ?_⟩)
    have eq : evAccesses kw c st k (.atomicBegin x p g) =
        (resolveAccesses kw c st p ++ [⟨.read, Kernel.resolve st p, false, some p, none⟩]) ++
          [⟨.write, [bindingLoc x], false, none, none⟩] := by simp [evAccesses]
    rw [eq] at h lt ⊢
    have low := entry_after _ i _ (quiet_append (resolve st p) read) h
    rw [List.length_append, List.length_singleton] at lt ⊢
    omega
  | call f args ws dest tail =>
    cases tail with
    | false => simp [evWrites] at mem
    | true =>
      refine .inr (.inr (.inl ?_))
      have eq : evAccesses kw c st k (.call f args ws dest true) =
          (args.flatMap (argAccesses kw c st)) ++ (List.range args.length).map
            fun i => ⟨.write, [bindingLoc (tempName "arg" i)], false, none, none⟩ := by
        rw [← args_flat]
        rfl
      have writes : evWrites kw c st before accs k n (.call f args ws dest true) = argWrites kw c st before accs n args :=
        rfl
      rw [writes, eq] at h
      rw [eq] at lt ⊢
      have low := entry_after _ i _ (quiet_args args) h
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le low
      have at_ := entry_index (by
        intro sa hs
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hs
        rfl) _ _ (quiet_args args) h
      obtain ⟨p, arg⟩ := arg_reference args n j at_
      refine ⟨f, args, ws, dest, j, p, rfl, arg, ?_⟩
      rw [List.length_append, List.length_map, List.length_range]
      omega
  | transfer f m => exact .inr (.inr (.inr rfl))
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

/-- A completed row of an ordinary node stores a reference wherever its
node's event writes one. -/
theorem reference_stored (d : RowWhole C P Ty) (x : RowAccess d.toRowRun) {w : Held}
    (wrote : x.added = RowEvent.ofWrite x.access x.access.place w) (left : x.after.get? x.access.place = some w)
    {accs : List Access} {chk : RefCheck}
    (entry : nodeWriteAt d.widths d.context d.snapshot accs 0 0 d.input d.node.evs (RowEvent.accesses x.prior).length =
      some (.reference chk)) : w.targets.isSome = true := by
  obtain ⟨pre, e, post, i, split, index, lt, entry⟩ := write_event _ _ _ _ _ entry
  obtain ⟨hi, hn, hs, parts⟩ := d.capturePositions pre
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
  rcases reference_event entry lt with ⟨name, j, lead, binder, size, at_⟩ | ⟨y, h, g, rfl, last⟩ |
    ⟨f, args, ws, dest, j, p, rfl, arg, at_⟩ | moves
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
    simp only [List.nil_append, atomicBindingRecorded] at made
    obtain ⟨ev, mem, hit⟩ := List.any_eq_true.mp made
    cases ev with
    | access => simp at hit
    | refBind q ts base =>
      obtain ⟨z, record⟩ := record_access d mem
      obtain ⟨kind, _, _⟩ := z.advance.binding_write record
      obtain ⟨sa, now, static, fits⟩ := placed_at _ _ _ _ matched z.access_get
      have write : sa.kind = .write := by
        simp only [accessMatches, Bool.and_eq_true] at fits
        exact (beq_iff_eq.mp fits.1.1.1).symm.trans kind
      have eq : evAccesses d.widths d.context d.input 0 (.atomicBegin y h g) =
          (resolveAccesses d.widths d.context d.input h ++ [⟨.read, resolve d.input h, false, some h, none⟩]) ++
            [⟨.write, [bindingLoc y], false, none, none⟩] := by simp [evAccesses]
      have whole : nodeAccesses d.widths d.context d.input ([] ++ [Ev.atomicBegin y h g]) =
          (resolveAccesses d.widths d.context d.input h ++ [⟨.read, resolve d.input h, false, some h, none⟩]) ++
            [⟨.write, [bindingLoc y], false, none, none⟩] := by
        rw [← eq]
        simp [nodeAccesses, nodeAccessesFrom]
      rw [split, whole] at static
      have low := after_quiet (quiet_append (RowOwners.noWrites_resolve d.context d.input h) (by
        intro x hx
        rw [List.mem_singleton.mp hx]
        intro h
        cases h)) static write
      have high := (List.getElem?_eq_some_iff.mp static).1
      have here : (d.captures ([] : List (Ev Ty))).accesses = 0 := rfl
      change i + 1 = (evAccesses d.widths d.context d.input 0 (.atomicBegin y h g)).length at last
      rw [eq] at last
      rw [List.length_append, List.length_singleton] at high last
      exact same (y := z) (by omega) record
  · obtain ⟨finish, source, prepared, _, snap, holds⟩ :=
      d.preparation_positions d.savedSelections pre f args ws dest post split
    have refs := List.all_eq_true.mp holds j (List.mem_range.mpr (List.getElem?_eq_some_iff.mp arg).1)
    simp only [arg] at refs
    have small := (List.getElem?_eq_some_iff.mp arg).1
    let ops := args.flatMap fun
      | .own l => leafAccesses d.widths d.context (d.captures pre).input l
      | .ref p => resolveAccesses d.widths d.context (d.captures pre).input p
    have static : ∀ j' < args.length,
        (nodeAccesses d.widths d.context d.input d.node.evs)[(d.captures pre).accesses + ops.length + j']? =
          some ⟨.write, [bindingLoc (tempName "arg" j')], false, none, none⟩ := by
      intro j' small'
      have list : nodeAccesses d.widths d.context d.input d.node.evs = nodeAccesses d.widths d.context d.input pre ++
          ((ops ++ (List.range args.length).map fun i => ⟨.write, [bindingLoc (tempName "arg" i)], false, none, none⟩) ++
            nodeAccessesFrom d.widths d.context ((d.captures pre).index + 1)
              (evStep d.context (d.captures pre).input (.call f args ws dest true)).1 post) := by
        rw [split, parts, nodeAccessesFrom] <;> rfl
      have size : j' < ((List.range args.length).map fun i =>
          (⟨.write, [bindingLoc (tempName "arg" i)], false, none, none⟩ : SAccess Ty)).length := by simpa using small'
      rw [list, hn, Nat.add_assoc, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
        List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
        List.getElem?_append_left size, List.getElem?_map, List.getElem?_range small'] <;> rfl
    change (d.captures (pre ++ [.call f args ws dest true])).accesses =
      (d.captures pre).accesses + ops.length + args.length at finish
    have here : (RowEvent.accesses x.prior).length = (d.captures pre).accesses + ops.length + j := by omega
    have dest_ : x.access.place = Place.binding d.f.act (tempName "arg" j) := by
      obtain ⟨sa, now, at', fits⟩ := placed_at _ _ _ _ matched x.access_get
      rw [here, static j small] at at'
      cases at'
      exact binding_place rfl fits
    have within : (d.captures (pre ++ [.call f args ws dest true])).accesses ≤
        (RowEvent.accesses d.events).length := by
      rw [d.access_count]
      obtain ⟨_, count, _, more⟩ := d.capturePositions (pre ++ [.call f args ws dest true])
      have full : d.node.evs = (pre ++ [.call f args ws dest true]) ++ post := by rw [split]; simp
      rw [count, full, more, List.length_append]
      exact Nat.le_add_right _ _
    obtain ⟨s, prior, row, count, path, rest⟩ := d.cut _ within
    obtain ⟨tail, events⟩ := own_execRow_extends _ _ _ _ _ _ _ rest
    have now : d.snapshot (RowEvent.accesses prior).length = some s := path.storeBefore
    rw [count, snap] at now
    have cut : s = prepared := (Option.some.inj now).symm
    have after := count_step x.prior x.advance
    have keeps := kept (q := .binding d.f.act (tempName "arg" j)) d.f.point (.step x.path x.advance) path tail events
      (by omega) (by
        intro n u low high made root
        obtain ⟨sa, now, at', fits⟩ := placed_at _ _ _ _ matched made
        obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le (show (d.captures pre).accesses + ops.length ≤ n by omega)
        rw [static j' (by omega)] at at'
        cases at'
        rw [binding_place rfl fits] at root
        have eq := ReleaseOwners.arg_inj (Root.binding.inj root).2
        omega)
    rw [dest_] at left
    have now : prepared.root? (.binding d.f.act (tempName "arg" j)) = some w := by
      rw [← cut]
      exact keeps.trans left
    simp only [now, Bool.and_eq_true] at refs
    obtain ⟨sel, _, selects⟩ := any_witness refs.1
    cases w <;> cases sel <;> simp [Held.selects, Held.targets] at selects ⊢
  · have mem : e ∈ d.node.evs := by simp [split]
    exact absurd moves (List.any_eq_false.mp d.ordinary e mem)

end

/-! ### A transfer's row -/

section
variable {Ty : Type} {c : Ctx Ty}

/-- Where a transfer writes a reference: a reference parameter, or the binding
of its entry target. -/
theorem transfer_reference {before : Nat → Option Store} {accs : List Access} {chk : RefCheck} :
    ∀ (is : List Nat) (n m : Nat),
      writeEntryAt m (is.flatMap (passAccesses c)) (transferWrites c before accs n is) = some (.reference chk) →
      ∃ (i : Nat) (x : String) (t : Ty) (y : String),
        c.body.params[i]? = some (x, t, BindMode.ref) ∧ (y = x ∨ y = entryName x) ∧
        (is.flatMap (passAccesses c))[m]? = some ⟨.write, [bindingLoc y], false, none, none⟩
  | [], _, _, h => by simp [writeEntryAt] at h
  | i :: is, n, m, h => by
    have ih := fun n' m' => transfer_reference (before := before) (accs := accs) (chk := chk) is n' m'
    simp only [List.flatMap_cons, passAccesses] at h ⊢
    simp only [transferWrites] at h
    rcases hp : c.body.params[i]? with _ | ⟨x, t, mode⟩
    · simp only [hp, List.cons_append, List.nil_append] at h ⊢
      match m, h with
      | 0, h => simp [writeEntryAt] at h
      | 1, h => simp [writeEntryAt] at h
      | m + 2, h =>
        obtain ⟨i', x, t, y, param, name, at_⟩ := ih (n + 2) m h
        exact ⟨i', x, t, y, param, name, by simpa only [List.getElem?_cons_succ] using at_⟩
    · cases mode with
      | own =>
        simp only [hp, List.cons_append, List.nil_append] at h ⊢
        match m, h with
        | 0, h => simp [writeEntryAt] at h
        | 1, h => simp [writeEntryAt] at h
        | m + 2, h =>
          obtain ⟨i', x, t, y, param, name, at_⟩ := ih (n + 2) m h
          exact ⟨i', x, t, y, param, name, by simpa only [List.getElem?_cons_succ] using at_⟩
      | ref =>
        simp only [hp, List.cons_append, List.nil_append] at h ⊢
        match m, h with
        | 0, h => simp [writeEntryAt] at h
        | 1, _ => exact ⟨i, x, t, x, hp, .inl rfl, rfl⟩
        | 2, _ => exact ⟨i, x, t, entryName x, hp, .inr rfl, rfl⟩
        | m + 3, h =>
          obtain ⟨i', x, t, y, param, name, at_⟩ := ih (n + 3) m h
          exact ⟨i', x, t, y, param, name, by simpa only [List.getElem?_cons_succ] using at_⟩

/-- An access that is of another binding than the one an earlier access writes. -/
def Apart (a b : SAccess Ty) : Prop := ∀ y, a.kind = .write → a.locs = [bindingLoc y] → b.locs ≠ [bindingLoc y]

theorem loc_inj {x y : String} (h : [bindingLoc (Ty := Ty) x] = [bindingLoc y]) : x = y := by
  simpa [bindingLoc, Loc.path.injEq, RPlace.mk.injEq] using h

theorem entry_inj {x y : String} (h : entryName x = entryName y) : x = y :=
  (String.append_right_inj "$in").mp h

/-- What the accesses that pass one parameter name. -/
theorem pass_names {i : Nat} {sa : SAccess Ty} (h : sa ∈ passAccesses c i) :
    (sa.kind = .consume ∧ sa.locs = [bindingLoc (tempName "arg" i)]) ∨ sa.locs = [] ∨
      ∃ x t mode, c.body.params[i]? = some (x, t, mode) ∧
        ∃ y, (y = x ∨ y = entryName x) ∧ sa.locs = [bindingLoc y] := by
  unfold passAccesses at h
  rcases List.mem_cons.mp h with rfl | h
  · exact .inl ⟨rfl, rfl⟩
  rcases hp : c.body.params[i]? with _ | ⟨x, t, mode⟩
  · simp only [hp, List.mem_singleton] at h
    subst h
    exact .inr (.inl rfl)
  · cases mode with
    | own =>
      simp only [hp, List.mem_singleton] at h
      subst h
      exact .inr (.inr ⟨x, t, _, rfl, x, .inl rfl, rfl⟩)
    | ref =>
      simp only [hp, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact .inr (.inr ⟨x, t, _, rfl, x, .inl rfl, rfl⟩)
      · exact .inr (.inr ⟨x, t, _, rfl, entryName x, .inr rfl, rfl⟩)

/-- None of them is of a cell's word. -/
theorem pass_plain {i : Nat} : OffWord (passAccesses c i) := by
  unfold passAccesses
  refine .cons rfl ?_
  split
  · exact .cons rfl (.cons rfl .nil)
  · exact .cons rfl .nil
  · exact .cons rfl .nil

/-- A transfer writes each binding once and consumes no binding it wrote. -/
theorem passes_apart (names : ∀ p ∈ c.body.params, machineName p.1 = false) (distinct : c.body.boundNames.Nodup)
    (n : Nat) : ((List.range n).flatMap (passAccesses c)).Pairwise Apart := by
  have named : ∀ {i : Nat} {x : String} {t : Ty} {mode : BindMode}, c.body.params[i]? = some (x, t, mode) →
      machineName x = false :=
    fun h => names _ (List.mem_of_getElem? h)
  have clash : ∀ {x z : String}, machineName x = false → x ≠ entryName z := by
    intro x z plain eq
    rw [eq, Creation.entry_machine] at plain
    cases plain
  have once : ∀ {i j : Nat} {x : String} {t t' : Ty} {mode mode' : BindMode}, i < j →
      c.body.params[i]? = some (x, t, mode) → c.body.params[j]? = some (x, t', mode') → False := by
    intro i j x t t' mode mode' lt hi hj
    unfold Body.boundNames at distinct
    have apart := List.pairwise_iff_getElem.mp (List.nodup_append.mp distinct).1
    obtain ⟨li, ei⟩ := List.getElem?_eq_some_iff.mp hi
    obtain ⟨lj, ej⟩ := List.getElem?_eq_some_iff.mp hj
    exact apart i j (by simpa using li) (by simpa using lj) lt (by simp [ei, ej])
  refine Carry.pairwise_flatMap_of (R := (· < ·)) ?_ ?_ List.pairwise_lt_range
  · intro i _
    unfold passAccesses
    rcases hp : c.body.params[i]? with _ | ⟨x, t, mode⟩ <;> try simp only
    · refine .cons (fun _ _ _ kind _ => by simp at kind) (.cons (fun _ h => by cases h) .nil)
    · cases mode with
      | own => refine .cons (fun _ _ _ kind _ => by simp at kind) (.cons (fun _ h => by cases h) .nil)
      | ref =>
        refine .cons (fun _ _ _ kind _ => by simp at kind) (.cons ?_ (.cons (fun _ h => by cases h) .nil))
        intro b hb y _ here there
        rw [List.mem_singleton.mp hb] at there
        exact clash (named hp) ((loc_inj here).trans (loc_inj there).symm)
  · intro i _ j _ lt a ha b hb y kind here there
    rcases pass_names ha with ⟨no, _⟩ | none_ | ⟨x, t, mode, hi, u, hu, eq⟩
    · rw [no] at kind
      cases kind
    · rw [none_] at here
      cases here
    rw [eq] at here
    obtain rfl := loc_inj here
    rcases pass_names hb with ⟨_, eq'⟩ | none_ | ⟨x', t', mode', hj, u', hu', eq'⟩
    · rw [eq'] at there
      have name := loc_inj there
      rcases hu with rfl | rfl
      · have plain := named hi
        rw [← name, Creation.argument_machine] at plain
        cases plain
      · exact entry_ne_argument x j name.symm
    · rw [none_] at there
      cases there
    · rw [eq'] at there
      obtain rfl := loc_inj there
      rcases hu with rfl | rfl <;> rcases hu' with same | same
      · subst same
        exact once lt hi hj
      · exact clash (named hi) same
      · exact clash (named hj) same.symm
      · obtain rfl := entry_inj same
        exact once lt hi hj

variable [DecidableEq Ty]

/-- A completed transfer stores a reference wherever its event writes one. -/
theorem transfer_stored {P : Type} {r : StrandReach} {start : Row P} {initial final : Store}
    {events : List RowEvent} {ctl : Control P} (point : P) {val : Valuation} {act : ActId} {dests : List Place}
    {before now : Nat → Option Store} {a : AState Ty} {fn : Nat}
    (names : ∀ p ∈ c.body.params, machineName p.1 = false) (distinct : c.body.boundNames.Nodup)
    (ok : execRow r start initial [] = .ok final events ctl)
    (matched : accessesMatch c.tc val initial now act dests (RowEvent.accesses events)
      (nodeAccesses (keyWidths val) c a [.transfer fn c.body.params.length]) = true)
    (passed : transferLeaves c initial final act [.transfer fn c.body.params.length] = true)
    (entered : entryHeld c final act [.transfer fn c.body.params.length] = true)
    {row next : Row P} {s t : Store} {acc added : List RowEvent} {x : Access}
    (path : RowPrefix r start initial row s acc) (move : RowAdvance r row s x added next t)
    (rest : execRow r next t (acc ++ added) = .ok final events ctl) {w : Held} (left : t.get? x.place = some w)
    {accs : List Access} {chk : RefCheck}
    (entry : nodeWriteAt (keyWidths val) c before accs 0 0 a [.transfer fn c.body.params.length] (RowEvent.accesses acc).length =
      some (.reference chk)) : w.targets.isSome = true := by
  simp only [nodeWriteAt] at entry
  split at entry <;> try contradiction
  obtain ⟨i, x₀, ty, y, param, name, static⟩ := transfer_reference (List.range c.body.params.length) 0 _ entry
  have list : nodeAccesses (keyWidths val) c a [.transfer fn c.body.params.length] =
      (List.range c.body.params.length).flatMap (passAccesses c) := by
    simp only [nodeAccesses, nodeAccessesFrom, List.append_nil]
    rfl
  rw [list] at matched
  obtain ⟨tail, split⟩ := own_execRow_extends _ _ _ _ _ _ _ rest
  have place : x.place = Place.binding act y := by
    obtain ⟨sa, _, at_, fits⟩ := placed_at _ _ _ _ matched (access_here acc move split)
    rw [static] at at_
    cases at_
    exact binding_place rfl fits
  have ends : ∃ h, final.root? (.binding act y) = some h ∧ h.targets.isSome = true := by
    simp only [transferLeaves, List.getLast?_singleton] at passed
    simp only [entryHeld, List.getLast?_singleton] at entered
    have pass := List.all_eq_true.mp passed i (List.mem_range.mpr (List.getElem?_eq_some_iff.mp param).1)
    have held := List.all_eq_true.mp entered (x₀, ty, .ref) (List.mem_of_getElem? param)
    simp only [param] at pass
    cases one : final.root? (.binding act x₀) with
    | none => simp [one] at pass
    | some h =>
      cases two : initial.root? (.binding act (tempName "arg" i)) with
      | none => simp [one, two] at pass
      | some g =>
        simp only [one, two, Held.sameRef, Bool.and_eq_true] at pass
        cases three : final.root? (.binding act (entryName x₀)) with
        | none => simp [one, three] at held
        | some k =>
          simp only [one, three, bne_self_eq_false, Bool.false_or, Held.sameRef, Bool.and_eq_true] at held
          rcases name with rfl | rfl
          · exact ⟨h, one, pass.1.1.2⟩
          · exact ⟨k, three, (beq_iff_eq.mp held.1.2) ▸ held.1.1.2⟩
  obtain ⟨last, whole⟩ := finishes ok
  have same := kept (events := events) (q := .binding act y) point (.step path move) whole []
    (List.append_nil events).symm
    (by
      rw [split]
      simp only [RowEvent.accesses, List.filterMap_append, List.length_append]
      omega)
    (by
      intro n u low _ made root
      obtain ⟨sb, _, at_, fits⟩ := placed_at _ _ _ _ matched made
      have count := count_step acc move
      have apart := List.pairwise_iff_getElem.mp (passes_apart names distinct c.body.params.length)
      obtain ⟨li, ei⟩ := List.getElem?_eq_some_iff.mp static
      obtain ⟨lj, ej⟩ := List.getElem?_eq_some_iff.mp at_
      have other := apart _ _ li lj (by omega) y (by rw [ei]) (by rw [ei])
      rw [ej] at other
      obtain ⟨j, _, mem⟩ := List.mem_flatMap.mp (List.mem_of_getElem? at_)
      have named : sb.locs = [] ∨ ∃ z, sb.locs = [bindingLoc z] := by
        rcases pass_names mem with ⟨_, eq⟩ | eq | ⟨_, _, _, _, z, _, eq⟩
        · exact .inr ⟨_, eq⟩
        · exact .inl eq
        · exact .inr ⟨z, eq⟩
      rcases named with eq | ⟨z, eq⟩
      · obtain ⟨j, _, mem⟩ := List.mem_flatMap.mp (List.mem_of_getElem? at_)
        have found := matched_storage fits (pass_plain sb mem)
        rw [eq] at found
        cases found
      · rw [binding_place eq fits] at root
        have same := (Root.binding.inj root).2
        exact other (same ▸ eq))
  obtain ⟨h, held, reference⟩ := ends
  rw [place] at left
  have eq : some h = some w := held.symm.trans (same.trans left)
  cases eq
  exact reference

end

end AttemptsRealized

open AttemptsRealized

/-- A row that completes, claims nothing but cells' words and realizes its node attempts its
node's accesses at every point it reaches (`RowsAttemptTheirNode`), in an
execution whose derived facts and constants hold (`Realized.Reached`). -/
theorem attempts_of_realized {C P Ty : Type} [Code C P] [DecidableEq Ty] (R : Realized C P Ty)
    {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P} {fn j : Nat} {c : Ctx Ty} {a : AState Ty}
    {node : Node Ty} {store : Store} {evs : List RowEvent} {ctl : Control P}
    (reached : R.Reached m)
    (run : RunningFrame R.code R.env m s st f) (point : R.nodeOf f.point = some (fn, j))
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
  have made := matched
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
    rw [accesses] at matched
    obtain ⟨sa, index, same⟩ := accessesMatch_at _ _ _ _ _ matched
    have marked : x.claim = true → sa.isWord = true :=
      marked (RowEvent.accesses acc).length x sa
        (by rw [accesses, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl) index
    unfold accessesHeld at held
    rw [parts] at held
    have place := accessesHeld_at acc [] _ held index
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
      | reference chk =>
        change w.targets.isSome = true
        obtain ⟨b, body, input, atNode, context⟩ := nodeAt?_some atPlace
        subst context
        cases moves : node.transfers with
        | false =>
          obtain ⟨_, pass⟩ := Joins.final_pass real.1 real.2.1 body
          obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp atNode
          let d : RowWhole C P Ty := StepRow.whole
            { R, m, strand := s, st, f, fn, j, b, node, input := a, output := _, store, events := evs, ctl
              runs := reached.bare, running := run, point, body, atNode, ordinary := moves
              state := Realized.stateAt_of body input
              out := Realized.outAt_of (R := R) body (pass.atNode lt).after
              result := ok }
          exact reference_stored d ⟨row, now, acc, x, added, after, t, path, advance, later⟩ record left at_
        | true =>
          have formed := nodeFormed_of_programFormed real.2.1 atPlace
          have single := SelfTransfer.singleton real.2.2.2.1 body atNode formed moves
          have names : namesFormed R.prog = true := real.2.2.2.2.2.2.2.2.1
          have named := List.all_eq_true.mp names b (List.mem_of_getElem? body)
          simp only [Bool.and_eq_true, decide_eq_true_eq] at named
          have passed := facts.transferLeaves
          have entered := facts.entryHeld
          rw [single] at made passed entered at_
          refine transfer_stored (c := ctxAt R.tc (R.pr fn) b j) f.point (fun p mem => ?_) named.1 ok made
            passed entered path advance later left at_
          have plain := List.all_eq_true.mp named.2 p.1
            (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr
              ⟨p, List.mem_append_left _ mem, rfl⟩)))
          simpa using plain

end Kernel
