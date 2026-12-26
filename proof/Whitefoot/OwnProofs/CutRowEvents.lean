import Whitefoot.OwnProofs.CutRowChecks

/-!
# What each write of an event that goes on leaves (part L4)

An event that does not end its step writes a value, or a reference into a
binding the node forms or into an argument temporary of a self-tail call.
Which of these an access is, is read off its index among the event's accesses
(`EventWrite`). A value is one its operands gave, so it is no reference where
the accesses that found those operands found none (`Found`). `nodeBinds` lists
for each access of a run of events the reference variable it binds, if any.
-/

namespace Kernel
namespace CutRow

open AttemptsRealized RowOwners

/-! ## Accesses without the update mark -/

section Marks
variable {Ty : Type} {kw : ReadWidths} {c : Ctx Ty}

/-- None of the accesses carries an update's mark [OP-12]. -/
def Unmarked (xs : List (SAccess Ty)) : Prop := ∀ x ∈ xs, x.updateTarget = false

private theorem unmarked_nil : Unmarked ([] : List (SAccess Ty)) := by simp [Unmarked]

private theorem unmarked_cons {x : SAccess Ty} {xs : List (SAccess Ty)} :
    Unmarked (x :: xs) ↔ x.updateTarget = false ∧ Unmarked xs := by simp [Unmarked]

private theorem unmarked_append {xs ys : List (SAccess Ty)} :
    Unmarked (xs ++ ys) ↔ Unmarked xs ∧ Unmarked ys := by simp [Unmarked, or_imp, forall_and]

private theorem unmarked_flatMap {α : Type} {ls : List α} {f : α → List (SAccess Ty)} :
    Unmarked (ls.flatMap f) ↔ ∀ i ∈ ls, Unmarked (f i) := by
  constructor
  · exact fun h i hi z hz => h z (List.mem_flatMap.mpr ⟨i, hi, hz⟩)
  · intro h z hz
    obtain ⟨i, hi, hmem⟩ := List.mem_flatMap.mp hz
    exact h i hi z hmem

private theorem unmarked_map {α : Type} {ls : List α} {f : α → SAccess Ty} (h : ∀ i, (f i).updateTarget = false) :
    Unmarked (ls.map f) := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
  exact h i

private theorem unmarked_sym (b : Body Ty) (i : Sym) : Unmarked (symRead b i) := by
  unfold symRead
  split <;> simp [Unmarked]

private theorem unmarked_key (b : Body Ty) (st : AState Ty) (i : Sym) : Unmarked (keyAccesses kw b st i) := by
  unfold keyAccesses
  split
  · exact unmarked_cons.mpr ⟨rfl, unmarked_map fun _ => rfl⟩
  · exact unmarked_nil

attribute [local simp] unmarked_nil unmarked_cons unmarked_append unmarked_flatMap unmarked_sym unmarked_key

variable [DecidableEq Ty]

omit [DecidableEq Ty] in
private theorem unmarked_resolve (c : Ctx Ty) (st : AState Ty) (p : RPlace Ty) :
    Unmarked (resolveAccesses kw c st p) := by
  obtain ⟨d, ss, he⟩ : ∃ d ss, writtenSteps c p = (d, ss) := ⟨(writtenSteps c p).1, (writtenSteps c p).2, rfl⟩
  simp only [resolveAccesses, he, unmarked_append, unmarked_flatMap]
  constructor
  · split <;> simp
  · intro n _
    split <;> simp [wordRead] <;> split <;> simp

omit [DecidableEq Ty] in
private theorem unmarked_valueRead (c : Ctx Ty) (st : AState Ty) (p : RPlace Ty) : Unmarked (valueRead kw c st p) :=
  fun _ h => by rw [valueRead_mem h]

attribute [local simp] unmarked_resolve unmarked_valueRead

omit [DecidableEq Ty] in
private theorem unmarked_leaf (c : Ctx Ty) (st : AState Ty) (l : Leaf Ty) : Unmarked (leafAccesses kw c st l) := by
  cases l with
  | lit => simp [leafAccesses]
  | use p mode => cases mode <;> simp [leafAccesses]

attribute [local simp] unmarked_leaf

/-- Only an update's access carries its mark. -/
theorem unmarked_event {st : AState Ty} {k : Nat} {e : Ev Ty} (goes : e.endsStep = false) :
    Unmarked (evAccesses kw c st k e) := by
  cases e with
  | call f args ws dest tail =>
    cases tail with
    | false => simp [Ev.endsStep] at goes
    | true =>
      rw [call_accesses, unmarked_append]
      refine ⟨unmarked_flatMap.mpr fun a _ => ?_, unmarked_map fun _ => rfl⟩
      cases a <;> simp [argAccesses]
  | select l v bs cov =>
    simp only [evAccesses, unmarked_append]
    refine ⟨⟨unmarked_leaf c st l, unmarked_map fun _ => rfl⟩, ?_⟩
    split
    · exact unmarked_map fun _ => rfl
    · exact unmarked_nil
  | destructure l bs cov =>
    simp only [evAccesses, unmarked_append]
    refine ⟨⟨unmarked_leaf c st l, unmarked_map fun _ => rfl⟩, ?_⟩
    split
    · exact unmarked_map fun _ => rfl
    · exact unmarked_nil
  | selectRef p v bs =>
    simp only [evAccesses, unmarked_append]
    exact ⟨unmarked_resolve c st p, unmarked_map fun _ => rfl⟩
  | assign p s =>
    simp only [evAccesses, unmarked_append]
    refine ⟨⟨⟨by simp, by simp⟩, ?_⟩, by simp⟩
    split <;> simp
  | formRange x b lo hi =>
    simp only [evAccesses]
    split <;> simp
  | transfer f m => simp [Ev.endsStep] at goes
  | update => simp [Ev.endsStep] at goes
  | _ => simp [evAccesses, wordRead]

end Marks

/-! ## Values that are no references -/

section Values
variable {Ty : Type} [DecidableEq Ty] {kw : ReadWidths} {c : Ctx Ty}
  {st : AState Ty} {before : Nat → Option Store} {accs : List Access}

/-- Each access among `sas`, the first at index `n`, that is of a written
place, or of none, found no reference. -/
def Found (before : Nat → Option Store) (accs : List Access) (n : Nat) (sas : List (SAccess Ty)) : Prop :=
  ∀ (j : Nat) (sa : SAccess Ty), sas[j]? = some sa → sa.place.isSome = true ∨ sa.locs = [] →
    ∀ v, foundAt before accs (n + j) = some v → v.targets = none

omit [DecidableEq Ty] in
theorem Found.left {n : Nat} {xs ys : List (SAccess Ty)} (h : Found before accs n (xs ++ ys)) :
    Found before accs n xs := fun j sa hj =>
  h j sa (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hj).1]; exact hj)

omit [DecidableEq Ty] in
theorem Found.right {n : Nat} {xs ys : List (SAccess Ty)} (h : Found before accs n (xs ++ ys)) :
    Found before accs (n + xs.length) ys := fun j sa hj ty v hv =>
  h (xs.length + j) sa (by rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; exact hj)
    ty v (by rw [← Nat.add_assoc]; exact hv)

omit [DecidableEq Ty] in
theorem leaf_owned {n : Nat} {l : Leaf Ty} (h : Found before accs n (leafAccesses kw c st l)) {v : Held}
    (hv : leafValue kw c st before accs n l = some v) : v.targets = none := by
  cases l with
  | lit x =>
    cases hv
    rfl
  | use p m =>
    rcases leaf_split kw c st p m with ⟨kind, _, eq, value⟩ | ⟨_, _, _, _, value⟩
    · rw [value] at hv
      rw [eq] at h
      exact h (resolveAccesses kw c st p).length ⟨kind, resolve st p, false, some p, none⟩ (by simp) (.inl rfl) v hv
    · rw [value] at hv
      obtain ⟨_, _, count⟩ := Option.bind_eq_some_iff.mp hv
      obtain ⟨_, rfl⟩ := capturedCount_some count
      rfl

omit [DecidableEq Ty] in
theorem leaves_owned : ∀ (ls : List (Leaf Ty)) (n : Nat), Found before accs n (ls.flatMap (leafAccesses kw c st)) →
    ∀ v, some v ∈ leafValues kw c st before accs n ls → v.targets = none
  | [], _, _, _, h => by simp [leafValues] at h
  | l :: ls, n, found, v, h => by
    rw [List.flatMap_cons] at found
    simp only [leafValues, List.mem_cons] at h
    rcases h with h | h
    · exact leaf_owned found.left h.symm
    · exact leaves_owned ls _ found.right v h

omit [DecidableEq Ty] in
/-- A source gives a reference only where an operand did. -/
theorem source_owned {s : Src Ty} {vs : List (Option Held)} {w : Held} (gives : srcGives c.tc s vs w = true)
    (owned : ∀ v, some v ∈ vs → v.targets = none) : w.targets = none := by
  cases s with
  | leaf l =>
    simp only [srcGives, beq_iff_eq] at gives
    exact owned w (by rw [gives]; exact List.mem_singleton_self _)
  | agg heap tag ls =>
    simp only [srcGives] at gives
    split at gives
    · rw [beq_iff_eq.mp gives]
      rfl
    · cases gives
  | op t ls =>
    cases w with
    | owned v => rfl
    | _ => simp [srcGives] at gives

omit [DecidableEq Ty] in
/-- What an entry that names a value leaves is that value. -/
theorem value_owned {x : Option Held} (owned : ∀ v, x = some v → v.targets = none) {v : Held}
    (left : (Written.value x : Written Ty).leaves c.tc (some v) = true) : v.targets = none := by
  simp only [Written.leaves, Bool.and_eq_true, beq_iff_eq] at left
  exact owned v left.2.symm

theorem part_owned {h : Option Held} {i : Nat} {v : Held} (eq : heldPart h i = some v) : v.targets = none := by
  unfold heldPart at eq
  split at eq
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp eq
    rfl
  · cases eq

theorem pred_owned {h : Option Held} {v : Held} (eq : heldPred h = some v) : v.targets = none := by
  unfold heldPred at eq
  split at eq
  · cases eq
    rfl
  · cases eq

omit [DecidableEq Ty] in
theorem args_owned {w : Written Ty} : ∀ (as : List (Arg Ty)) (n : Nat),
    Found before accs n (as.flatMap (argAccesses kw c st)) → w ∈ argWrites kw c st before accs n as →
      (∃ chk, w = .reference chk) ∨ ∀ v, w.leaves c.tc (some v) = true → v.targets = none
  | [], _, _, h => by simp [argWrites] at h
  | .own l :: as, n, found, h => by
    rw [List.flatMap_cons] at found
    simp only [argWrites, List.mem_cons] at h
    rcases h with rfl | h
    · exact .inr fun v => value_owned fun _ => leaf_owned found.left
    · exact args_owned as _ found.right h
  | .ref p :: as, n, found, h => by
    rw [List.flatMap_cons] at found
    simp only [argWrites, List.mem_cons] at h
    rcases h with rfl | h
    · exact .inl ⟨_, rfl⟩
    · exact args_owned as _ found.right h

/-- An event writes a reference where its entry says so, and otherwise no
reference, its accesses having found none. -/
theorem event_owned {k n : Nat} {e : Ev Ty} {w : Written Ty} (plain : e.isTransfer = false)
    (found : Found before accs n (evAccesses kw c st k e)) (mem : w ∈ evWrites kw c st before accs k n e) :
    (∃ chk, w = .reference chk) ∨ ∀ v, w.leaves c.tc (some v) = true → v.targets = none := by
  have parts : ∀ {l : Leaf Ty} {bs : List (String × Nat)} {cov : List Nat},
      w ∈ bs.map (fun (_, i) => Written.value (heldPart (leafValue kw c st before accs n l) i)) ++
        (if l.consumes then cov.map (fun i => Written.value (heldPart (leafValue kw c st before accs n l) i)) else []) →
      ∀ v, w.leaves c.tc (some v) = true → v.targets = none := by
    intro l bs cov mem v
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
      exact value_owned fun _ => part_owned
    · split at mem
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
        exact value_owned fun _ => part_owned
      · cases mem
  cases e with
  | init x s =>
    simp only [evWrites, List.mem_singleton] at mem
    subst mem
    exact .inr fun v left => source_owned left (leaves_owned s.leaves n (Found.left found))
  | assign p s =>
    simp only [evWrites, List.mem_append, List.mem_singleton] at mem
    have lead : ∃ rest, evAccesses kw c st k (.assign p s) = s.leaves.flatMap (leafAccesses kw c st) ++ rest :=
      by simp only [evAccesses, List.append_assoc]; exact ⟨_, rfl⟩
    rcases mem with mem | mem
    · cases judged : targetJudgment c (useLeaves c st s.leaves).1 p with
      | displaces =>
        rw [judged] at mem
        simp only [List.mem_singleton] at mem
        subst mem
        have eq : evAccesses kw c st k (.assign p s) =
            (s.leaves.flatMap (leafAccesses kw c st) ++ resolveAccesses kw c (useLeaves c st s.leaves).1 p) ++
              [⟨.read, resolve (useLeaves c st s.leaves).1 p, false, some p, none⟩,
               ⟨.write, [bindingLoc (tempName "old" k)], false, none, none⟩,
               ⟨.write, resolve (useLeaves c st s.leaves).1 p, false, some p, none⟩] := by
          simp [evAccesses, judged]
        rw [eq] at found ⊢
        refine .inr fun v => value_owned fun u hu => found.right 0 _ rfl (.inl rfl) u ?_
        rw [← hu]
        congr 1
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      | _ =>
        rw [judged] at mem
        cases mem
    · subst mem
      obtain ⟨rest, eq⟩ := lead
      rw [eq] at found
      exact .inr fun v left => source_owned left (leaves_owned s.leaves n found.left)
  | swap p q =>
    have eq : evAccesses kw c st k (.swap p q) = (resolveAccesses kw c st p ++ resolveAccesses kw c st q) ++
        [⟨.read, resolve st p, false, some p, none⟩, ⟨.read, resolve st q, false, some q, none⟩,
         ⟨.write, resolve st p, false, some p, none⟩, ⟨.write, resolve st q, false, some q, none⟩] := by
      simp [evAccesses]
    simp only [evWrites, List.mem_cons, List.not_mem_nil, or_false] at mem
    rw [eq] at found mem
    rcases mem with rfl | rfl
    · refine .inr fun v => value_owned fun u hu => found.right 1 _ rfl (.inl rfl) u ?_
      rw [← hu]
      congr 1
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · refine .inr fun v => value_owned fun u hu => found.right 0 _ rfl (.inl rfl) u ?_
      rw [← hu]
      congr 1
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
  | pop b x =>
    simp only [evWrites, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact .inr fun v => value_owned fun _ => pred_owned
    · have size : (evAccesses kw c st k (.pop b x)).length = (resolveAccesses kw c st b).length + 6 := by
        simp [evAccesses]
      rw [size]
      simp only [evAccesses] at found
      refine .inr fun v => value_owned fun u hu => found.right 3 _ rfl ?_ u ?_
      · cases c.body.placeTy c.tc b with
        | none => exact .inr rfl
        | some t => exact .inl rfl
      · rw [← hu]
        congr 1
  | select l v bs cov => exact .inr (parts mem)
  | destructure l bs cov => exact .inr (parts mem)
  | call f args ws dest tail =>
    cases tail with
    | false => simp [evWrites] at mem
    | true =>
      rw [call_accesses] at found
      exact args_owned args n found.left (by simpa [evWrites] using mem)
  | transfer => cases plain
  | formRef x p => exact .inl ⟨_, by simpa [evWrites] using mem⟩
  | formEntries x m keys i => exact .inl ⟨_, by simpa [evWrites] using mem⟩
  | formRange x b lo hi =>
    simp only [evWrites] at mem
    split at mem
    · exact .inl ⟨_, List.mem_singleton.mp mem⟩
    · cases mem
  | selectRef p v bs =>
    simp only [evWrites] at mem
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
    exact .inl ⟨_, rfl⟩
  | atomicBegin x p g => exact .inl ⟨_, by simpa [evWrites] using mem⟩
  | decide h claim =>
    cases claim with
    | false => simp [evWrites] at mem
    | true =>
      obtain rfl := List.mem_singleton.mp (show w ∈ [Written.word _] by simpa [evWrites] using mem)
      exact .inr fun v leaves => word_owned leaves
  | close x y =>
    obtain rfl := List.mem_singleton.mp mem
    exact .inr fun v => value_owned fun _ eq => by cases eq; rfl
  | _ => simp [evWrites] at mem

end Values

/-! ## The bindings an event forms, by its accesses -/

section Binds
variable {Ty : Type} [DecidableEq Ty] {kw : ReadWidths} {c : Ctx Ty}
  {st : AState Ty} {before : Nat → Option Store} {accs : List Access}

/-- An event forms ranges only of places that have a type. -/
def RangesTyped (c : Ctx Ty) (e : Ev Ty) : Prop :=
  ∀ base lo hi name, e = .formRange name base lo hi → (c.body.placeTy c.tc base).isSome = true

omit [DecidableEq Ty] in
theorem entries_written : ∀ (sas : List (SAccess Ty)) (i : Nat) (ws : List (Written Ty)),
    (∀ sa ∈ sas, sa.kind = .write) → i < sas.length → writeEntryAt i sas ws = ws[i]?
  | [], _, _, _, lt => by simp at lt
  | sa :: _, 0, ws, all, _ => by
    have yes : (sa.kind == .write) = true := by rw [all sa List.mem_cons_self]; rfl
    simp only [writeEntryAt, yes, ↓reduceIte]
    exact List.head?_eq_getElem?
  | sa :: sas, i + 1, ws, all, lt => by
    have yes : (sa.kind == .write) = true := by rw [all sa List.mem_cons_self]; rfl
    simp only [writeEntryAt, yes, ↓reduceIte]
    rw [entries_written sas i ws.tail (fun x hx => all x (List.mem_cons_of_mem _ hx)) (by simpa using lt),
      List.getElem?_tail]

omit [DecidableEq Ty] in
theorem entries_after {rest : List (SAccess Ty)} (all : ∀ sa ∈ rest, sa.kind = .write) {i : Nat}
    (lt : i < rest.length) : ∀ (lead : List (SAccess Ty)) (ws : List (Written Ty)), NoWrites lead →
      writeEntryAt (lead.length + i) (lead ++ rest) ws = ws[i]?
  | [], ws, _ => by
    simp only [List.length_nil, Nat.zero_add, List.nil_append]
    exact entries_written rest i ws all lt
  | x :: xs, ws, quiet => by
    have no : (x.kind == .write) = false := beq_eq_false_iff_ne.mpr (quiet x List.mem_cons_self)
    rw [List.length_cons, show xs.length + 1 + i = xs.length + i + 1 by omega, List.cons_append]
    simp only [writeEntryAt, no, Bool.false_eq_true, ↓reduceIte]
    exact entries_after all lt xs ws fun y hy => quiet y (List.mem_cons_of_mem _ hy)

/-- An event writes the references it binds with its last accesses, in order. -/
theorem event_binds {k n : Nat} {e : Ev Ty} (typed : RangesTyped c e) : ∃ lead : List (SAccess Ty),
    evAccesses kw c st k e = lead ++ e.boundRefs.map (fun x => ⟨.write, [bindingLoc x], false, none, none⟩) ∧
      (e.boundRefs ≠ [] → NoWrites lead ∧
        evWrites kw c st before accs k n e = e.boundRefs.map fun _ => .reference .bound) := by
  have resolve := noWrites_resolve (kw := kw) c
  cases e with
  | formRef x p => exact ⟨resolveAccesses kw c st p, rfl, fun _ => ⟨resolve st p, rfl⟩⟩
  | formEntries x m keys s =>
    refine ⟨resolveAccesses kw c st m ++ resolveAccesses kw c st keys ++ [⟨.read, Kernel.resolve st keys, false, some keys, none⟩],
      by simp [evAccesses, Ev.boundRefs], fun _ => ⟨?_, rfl⟩⟩
    refine quiet_append (quiet_append (resolve st m) (resolve st keys)) fun x hx => ?_
    rw [List.mem_singleton.mp hx]
    intro h
    cases h
  | formRange x b lo hi =>
    cases ty : c.body.placeTy c.tc b with
    | none =>
      have := typed b lo hi x rfl
      rw [ty] at this
      cases this
    | some t =>
      exact ⟨resolveAccesses kw c st (b.extend [.range t lo hi]), by simp [evAccesses, ty, Ev.boundRefs],
        fun _ => ⟨resolve st _, by simp [evWrites, ty, Ev.boundRefs]⟩⟩
  | selectRef p v bs =>
    exact ⟨resolveAccesses kw c st p, by simp [evAccesses, Ev.boundRefs, List.map_map, Function.comp_def],
      fun _ => ⟨resolve st p, by simp [evWrites, Ev.boundRefs, List.map_map, Function.comp_def]⟩⟩
  | _ => exact ⟨_, (List.append_nil _).symm, fun h => absurd rfl h⟩

/-- For each access of an event, the reference variable it binds. -/
def evBinds (kw : ReadWidths) (c : Ctx Ty) (st : AState Ty) (k : Nat) (e : Ev Ty) : List (Option String) :=
  List.replicate ((evAccesses kw c st k e).length - e.boundRefs.length) none ++ e.boundRefs.map some

/-- `evBinds` of each event of a run of them. -/
def nodeBinds (kw : ReadWidths) (c : Ctx Ty) : Nat → AState Ty → List (Ev Ty) → List (Option String)
  | _, _, [] => []
  | k, st, e :: es => evBinds kw c st k e ++ nodeBinds kw c (k + 1) (evStep c st e).1 es

theorem evBinds_length {k : Nat} {e : Ev Ty} (typed : RangesTyped c e) :
    (evBinds kw c st k e).length = (evAccesses kw c st k e).length := by
  obtain ⟨lead, eq, _⟩ := event_binds (kw := kw) (st := st) (before := fun _ => none) (accs := []) (k := k) (n := 0) typed
  simp only [evBinds, List.length_append, List.length_replicate, List.length_map, eq]
  omega

private theorem binds_names (n : Nat) (xs : List String) :
    (List.replicate n none ++ xs.map some).filterMap id = xs := by
  rw [List.filterMap_append, List.filterMap_eq_nil_iff.mpr fun x hx => by simp [List.eq_of_mem_replicate hx],
    List.nil_append]
  induction xs with
  | nil => rfl
  | cons x xs _ => simp

theorem nodeBinds_names : ∀ (es : List (Ev Ty)) (k : Nat) (st : AState Ty),
    (nodeBinds kw c k st es).filterMap id = es.flatMap Ev.boundRefs
  | [], _, _ => rfl
  | e :: es, k, st => by
    rw [nodeBinds, List.filterMap_append, nodeBinds_names es, evBinds, binds_names, List.flatMap_cons]

theorem nodeBinds_length : ∀ (es : List (Ev Ty)) (k : Nat) (st : AState Ty), (∀ e ∈ es, RangesTyped c e) →
    (nodeBinds kw c k st es).length = (nodeAccessesFrom kw c k st es).length
  | [], _, _, _ => rfl
  | e :: es, k, st, typed => by
    rw [nodeBinds, nodeAccessesFrom, List.length_append, List.length_append,
      evBinds_length (typed e List.mem_cons_self),
      nodeBinds_length es _ _ fun x hx => typed x (List.mem_cons_of_mem _ hx)]

/-- The binding at an access of the event after some others is the event's. -/
theorem nodeBinds_at {e : Ev Ty} {post : List (Ev Ty)} : ∀ (pre : List (Ev Ty)) (k : Nat) (st : AState Ty) (i : Nat),
    (∀ x ∈ pre, RangesTyped c x) → RangesTyped c e →
    i < (evAccesses kw c (pre.foldl (fun s x => (evStep c s x).1) st) (k + pre.length) e).length →
      (nodeBinds kw c k st (pre ++ e :: post))[(nodeAccessesFrom kw c k st pre).length + i]? =
        (evBinds kw c (pre.foldl (fun s x => (evStep c s x).1) st) (k + pre.length) e)[i]?
  | [], k, st, i, _, typed, lt => by
    rw [List.nil_append, nodeBinds, nodeAccessesFrom, List.length_nil, Nat.zero_add]
    exact List.getElem?_append_left (by rw [evBinds_length typed]; exact lt)
  | x :: pre, k, st, i, all, typed, lt => by
    have shift : k + (x :: pre).length = k + 1 + pre.length := by rw [List.length_cons]; omega
    rw [shift] at lt ⊢
    rw [List.cons_append, nodeBinds, nodeAccessesFrom, List.length_append, Nat.add_assoc,
      ← evBinds_length (st := st) (k := k) (all x List.mem_cons_self),
      List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    exact nodeBinds_at pre (k + 1) _ i (fun y hy => all y (List.mem_cons_of_mem _ hy)) typed lt

/-- What a write of the event after some others leaves is the event's entry. -/
theorem nodeWriteAt_at {e : Ev Ty} {post : List (Ev Ty)} :
    ∀ (pre : List (Ev Ty)) (k n : Nat) (st : AState Ty) (i : Nat),
    i < (evAccesses kw c (pre.foldl (fun s x => (evStep c s x).1) st) (k + pre.length) e).length →
      nodeWriteAt kw c before accs k n st (pre ++ e :: post) ((nodeAccessesFrom kw c k st pre).length + i) =
        writeEntryAt i (evAccesses kw c (pre.foldl (fun s x => (evStep c s x).1) st) (k + pre.length) e)
          (evWrites kw c (pre.foldl (fun s x => (evStep c s x).1) st) before accs (k + pre.length)
            (n + (nodeAccessesFrom kw c k st pre).length) e)
  | [], k, n, st, i, lt => by
    rw [List.nil_append, nodeAccessesFrom, List.length_nil, Nat.zero_add]
    simp only [nodeWriteAt]
    exact ite_eq_left lt
  | x :: pre, k, n, st, i, lt => by
    have shift : k + (x :: pre).length = k + 1 + pre.length := by rw [List.length_cons]; omega
    rw [shift] at lt ⊢
    rw [List.cons_append, nodeAccessesFrom, List.length_append, Nat.add_assoc, ← Nat.add_assoc n]
    simp only [nodeWriteAt]
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
    exact nodeWriteAt_at pre (k + 1) _ _ i lt

/-- What a write of an event that goes on is: of a value; of a reference to
a variable the event binds; or of a reference argument's temporary, past the
operands of a self-tail call. -/
inductive EventWrite (kw : ReadWidths) (c : Ctx Ty) (st : AState Ty) (e : Ev Ty) (i : Nat) (sa : SAccess Ty) (v : Held)
    (w : Written Ty) (bound : Option (Option String)) : Prop where
  | value (owned : v.targets = none) (none_ : bound = some none)
  | bind (y : String) (ts : List Place) (mem : y ∈ e.boundRefs) (locs : sa = ⟨.write, [bindingLoc y], false, none, none⟩)
      (targets : v.targets = some ts) (chk : RefCheck) (entry : w = .reference chk) (some_ : bound = some (some y))
  | argument (f : Nat) (args : List (Arg Ty)) (ws : List (RPlace Ty)) (dest : Option String) (j : Nat)
      (call : e = .call f args ws dest true) (locs : sa = ⟨.write, [bindingLoc (tempName "arg" j)], false, none, none⟩)
      (index : i = (args.flatMap (argAccesses kw c st)).length + j) (chk : RefCheck) (entry : w = .reference chk)
      (none_ : bound = some none)

/-- An access of an event binds a variable where the list says so, and there
its entry is a reference. -/
theorem binds_at {k n i : Nat} {e : Ev Ty} (typed : RangesTyped c e) (lt : i < (evAccesses kw c st k e).length) :
    (∃ y ∈ e.boundRefs, (evBinds kw c st k e)[i]? = some (some y) ∧
      (evAccesses kw c st k e)[i]? = some ⟨.write, [bindingLoc y], false, none, none⟩ ∧
      writeEntryAt i (evAccesses kw c st k e) (evWrites kw c st before accs k n e) = some (.reference .bound)) ∨
    ((evBinds kw c st k e)[i]? = some none ∧ i + e.boundRefs.length < (evAccesses kw c st k e).length) := by
  obtain ⟨lead, eq, more⟩ := event_binds (kw := kw) (st := st) (before := before) (accs := accs) (k := k) (n := n) typed
  have size : (evAccesses kw c st k e).length = lead.length + e.boundRefs.length := by
    rw [eq, List.length_append, List.length_map]
  have low : (evAccesses kw c st k e).length - e.boundRefs.length = lead.length := by omega
  rcases Nat.lt_or_ge i lead.length with before_ | after
  · refine .inr ⟨?_, by omega⟩
    rw [evBinds, low, List.getElem?_append_left (by rw [List.length_replicate]; exact before_),
      List.getElem?_replicate, ite_eq_left before_]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le after
    have inside : j < e.boundRefs.length := by omega
    have some_ : e.boundRefs ≠ [] := by
      intro none_
      rw [none_] at inside
      cases inside
    obtain ⟨quiet, writes⟩ := more some_
    refine .inl ⟨e.boundRefs[j], List.getElem_mem inside, ?_, ?_, ?_⟩
    · rw [evBinds, low, List.getElem?_append_right (by rw [List.length_replicate]; omega), List.length_replicate,
        Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_eq_getElem inside]
      rfl
    · rw [eq, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_map,
        List.getElem?_eq_getElem inside]
      rfl
    · rw [writes, eq, entries_after (fun sa hs => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hs
        rfl) (by rw [List.length_map]; exact inside) lead _ quiet, List.getElem?_map, List.getElem?_eq_getElem inside]
      rfl

/-- The kinds of `EventWrite` are all there are. -/
theorem event_write {k n i : Nat} {e : Ev Ty} {sa : SAccess Ty} {w : Written Ty} {v : Held}
    (goes : e.endsStep = false) (typed : RangesTyped c e) (found : Found before accs n (evAccesses kw c st k e))
    (at_ : (evAccesses kw c st k e)[i]? = some sa)
    (entry : writeEntryAt i (evAccesses kw c st k e) (evWrites kw c st before accs k n e) = some w)
    (stores : w.stores c.tc v = true) : EventWrite kw c st e i sa v w (evBinds kw c st k e)[i]? := by
  have lt := (List.getElem?_eq_some_iff.mp at_).1
  rcases binds_at (before := before) (accs := accs) (n := n) typed lt with
    ⟨y, mem, bound, static, reference⟩ | ⟨none_, past⟩
  · rw [static] at at_
    rw [reference] at entry
    cases at_
    cases entry
    obtain ⟨ts, targets⟩ := Option.isSome_iff_exists.mp stores
    exact .bind y ts mem rfl targets _ rfl bound
  · have plain : e.isTransfer = false := by cases e <;> first | rfl | simp [Ev.endsStep] at goes
    rcases event_owned plain found (entry_mem _ _ _ entry) with ⟨chk, rfl⟩ | owned
    · rcases reference_event entry lt with ⟨name, j, lead, binder, size, index⟩ | ⟨x, p, g, rfl, _⟩ |
        ⟨f, args, ws, dest, j, p, rfl, arg, index⟩ | moves
      · omega
      · simp [Ev.endsStep] at goes
      · have small := (List.getElem?_eq_some_iff.mp arg).1
        have size := congrArg List.length (call_accesses (kw := kw) (c := c) st k f args ws dest)
        rw [List.length_append, List.length_map, List.length_range] at size
        have here : i = (args.flatMap (argAccesses kw c st)).length + j := by omega
        refine .argument f args ws dest j rfl ?_ here _ rfl none_
        rw [call_accesses, here, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
          List.getElem?_map, List.getElem?_range small] at at_
        exact (Option.some.inj at_).symm
      · rw [plain] at moves
        cases moves
    · refine .value (owned v ?_) none_
      cases w with
      | reference chk =>
        have := owned (.ref ⟨.constant "", []⟩) rfl
        cases this
      | _ => exact stores

end Binds

end CutRow
end Kernel
