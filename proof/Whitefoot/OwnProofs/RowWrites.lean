import Whitefoot.OwnProofs.RowOwners
import Whitefoot.OwnProofs.RowPrefixPositions

/-!
# What each write of a row leaves (part L4, block D, part 4c)

`writesMatchSources` holds each access that writes to the entry `evWrites`
gives it. There is one entry for each such access (`evWrites_length`), and a
realized row meets the check of every event at the event's place in the row
(`RowRun.event_writes`).
-/

namespace Kernel
namespace RowWrites

open RowOwners (NoWrites noWrites_append noWrites_flatMap noWrites_resolve noWrites_leaf noWrites_args)

variable {Ty : Type}

theorem noWrites_leaves [DecidableEq Ty] (c : Ctx Ty) (st : AState Ty) (ls : List (Leaf Ty)) :
    NoWrites (ls.flatMap (leafAccesses c st)) :=
  noWrites_flatMap.mpr fun l _ => noWrites_leaf c st l

theorem filter_none {xs : List (SAccess Ty)} (h : NoWrites xs) :
    xs.filter (fun a => a.kind == .write) = [] := by
  rw [List.filter_eq_nil_iff]
  intro a ha
  simpa using h a ha

theorem held_cons {tc : TypeCells Ty} {before : Nat → Option Store} {accs : List Access} (n : Nat)
    (x : SAccess Ty) (xs : List (SAccess Ty)) (ws : List (Written Ty)) :
    writesHeld tc before accs n (x :: xs) ws =
      if x.kind == .write then
        match ws with
        | [] => false
        | w :: ws => w.leaves tc (leftAt before accs n) && writesHeld tc before accs (n + 1) xs ws
      else writesHeld tc before accs (n + 1) xs ws := rfl

/-- Accesses that do not write take no entry. -/
theorem held_skip {tc : TypeCells Ty} {before : Nat → Option Store} {accs : List Access} :
    ∀ {xs : List (SAccess Ty)}, NoWrites xs → ∀ (n : Nat) (ys : List (SAccess Ty)) (ws : List (Written Ty)),
      writesHeld tc before accs n (xs ++ ys) ws = writesHeld tc before accs (n + xs.length) ys ws
  | [], _, _, _, _ => rfl
  | x :: xs, h, n, ys, ws => by
    have hx : (x.kind == .write) = false := by simpa using h x List.mem_cons_self
    rw [List.cons_append, held_cons, hx]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [held_skip (fun a ha => h a (List.mem_cons_of_mem _ ha)) (n + 1) ys ws, List.length_cons]
    congr 1
    omega

/-- Two runs of accesses take the entries in turn. -/
theorem held_append {tc : TypeCells Ty} {before : Nat → Option Store} {accs : List Access} :
    ∀ (xs : List (SAccess Ty)) (n : Nat) (ys : List (SAccess Ty)) (vs ws : List (Written Ty)),
      vs.length = (xs.filter fun a => a.kind == .write).length →
      writesHeld tc before accs n (xs ++ ys) (vs ++ ws) =
        (writesHeld tc before accs n xs vs && writesHeld tc before accs (n + xs.length) ys ws)
  | [], n, ys, vs, ws, h => by
    obtain rfl := List.length_eq_zero_iff.mp h
    simp [writesHeld]
  | x :: xs, n, ys, vs, ws, h => by
    have e : n + (x :: xs).length = n + 1 + xs.length := by simp only [List.length_cons]; omega
    rw [List.cons_append, held_cons, held_cons, e]
    cases hx : x.kind == .write with
    | false =>
      simp only [List.filter_cons, hx, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact held_append xs (n + 1) ys vs ws h
    | true =>
      cases vs with
      | nil => simp [List.filter_cons, hx] at h
      | cons v vs =>
        simp only [List.filter_cons, hx, ↓reduceIte, List.length_cons, Nat.succ.injEq] at h
        simp only [↓reduceIte, List.cons_append]
        rw [held_append xs (n + 1) ys vs ws h, Bool.and_assoc]

variable [DecidableEq Ty]

omit [DecidableEq Ty] in
private theorem args_length (c : Ctx Ty) (st : AState Ty) (before : Nat → Option Store) (accs : List Access) :
    ∀ (args : List (Arg Ty)) (n : Nat), (argWrites c st before accs n args).length = args.length
  | [], _ => rfl
  | .own _ :: as, _ => congrArg Nat.succ (args_length c st before accs as _)
  | .ref _ :: as, _ => congrArg Nat.succ (args_length c st before accs as _)

private theorem transfer_length (c : Ctx Ty) (before : Nat → Option Store) (accs : List Access) :
    ∀ (is : List Nat) (n : Nat), (transferWrites c before accs n is).length =
      ((is.flatMap fun i =>
        (⟨.consume, [bindingLoc (tempName "arg" i)], false, none⟩ : SAccess Ty) ::
          match c.body.params[i]? with
          | some (x, _, .ref) =>
            [⟨.write, [bindingLoc x], false, none⟩, ⟨.write, [bindingLoc (entryName x)], false, none⟩]
          | some (x, _, _) => [⟨.write, [bindingLoc x], false, none⟩]
          | none => [⟨.write, [], false, none⟩]).filter fun a => a.kind == .write).length
  | [], _ => rfl
  | i :: is, n => by
    rw [List.flatMap_cons, List.filter_append, List.length_append, transferWrites]
    rcases hp : c.body.params[i]? with _ | ⟨x, t, m⟩
    · simp only [List.length_cons, transfer_length c before accs is]
      simp [List.filter_cons, Nat.add_comm]
    · cases m with
      | own =>
        simp only [List.length_cons, transfer_length c before accs is]
        simp [List.filter_cons, Nat.add_comm]
      | ref =>
        simp only [List.length_cons, transfer_length c before accs is]
        simp [List.filter_cons]
        omega

/-- `evWrites` has one entry for each access of the event that writes. -/
theorem evWrites_length (c : Ctx Ty) (st : AState Ty) (before : Nat → Option Store) (accs : List Access)
    (k n : Nat) (e : Ev Ty) :
    (evWrites c st before accs k n e).length =
      ((evAccesses c st k e).filter fun a => a.kind == .write).length := by
  have leaves : ∀ ls : List (Leaf Ty),
      (ls.flatMap (leafAccesses c st)).filter (fun a => a.kind == .write) = [] :=
    fun ls => filter_none (noWrites_leaves c st ls)
  have leaf : ∀ l : Leaf Ty, (leafAccesses c st l).filter (fun a => a.kind == .write) = [] :=
    fun l => filter_none (noWrites_leaf c st l)
  have resolve : ∀ (a : AState Ty) (p : RPlace Ty),
      (resolveAccesses c a p).filter (fun a => a.kind == .write) = [] :=
    fun a p => filter_none (noWrites_resolve c a p)
  have args : ∀ as : List (Arg Ty), (as.flatMap fun
      | Arg.own l => leafAccesses c st l
      | Arg.ref p => resolveAccesses c st p).filter (fun a : SAccess Ty => a.kind == .write) = [] :=
    fun as => filter_none (noWrites_args c st as)
  have binds : ∀ (α : Type) (f : α → String) (xs : List α),
      ((xs.map fun x => (⟨.write, [bindingLoc (f x)], false, none⟩ : SAccess Ty)).filter
        fun a => a.kind == .write).length = xs.length := by
    intro α f xs
    induction xs with
    | nil => rfl
    | cons x xs ih => simpa [List.filter_cons] using ih
  cases e with
  | init x s => simp [evWrites, evAccesses, leaves]
  | assign p s =>
    simp only [evWrites, evAccesses]
    cases targetJudgment c (useLeaves c st s.leaves).1 p <;>
      simp [leaves, resolve, List.filter_cons]
  | swap p q => simp [evWrites, evAccesses, resolve, List.filter_cons]
  | pop b x => simp [evWrites, evAccesses, resolve, wordRead, List.filter_cons]
  | select l v bs cov =>
    simp only [evWrites, evAccesses, List.filter_append, leaf, List.nil_append, List.length_append,
      List.length_map, binds _ Prod.fst bs]
    cases l.consumes
    · rfl
    · simp only [↓reduceIte, List.length_map, binds _ (coverName k) cov]
  | destructure l bs cov =>
    simp only [evWrites, evAccesses, List.filter_append, leaf, List.nil_append, List.length_append,
      List.length_map, binds _ Prod.fst bs]
    cases l.consumes
    · rfl
    · simp only [↓reduceIte, List.length_map, binds _ (coverName k) cov]
  | call f as ws d tail =>
    cases tail with
    | true =>
      show (argWrites c st before accs n as).length = (((as.flatMap fun
        | Arg.own l => leafAccesses c st l
        | Arg.ref p => resolveAccesses c st p) ++ (List.range as.length).map fun i =>
          (⟨.write, [bindingLoc (tempName "arg" i)], false, none⟩ : SAccess Ty)).filter
            fun a : SAccess Ty => a.kind == .write).length
      rw [List.filter_append, args, List.nil_append, args_length, binds _ (tempName "arg"), List.length_range]
    | false =>
      have none : ((as.flatMap fun
        | Arg.own l => leafAccesses c st l
        | Arg.ref p => resolveAccesses c st p) ++ ([] : List (SAccess Ty))).filter
          (fun a : SAccess Ty => a.kind == AccessKind.write) = [] := by
        rw [List.append_nil]
        exact args as
      exact (congrArg List.length none).symm
  | transfer f m => exact transfer_length c before accs (List.range m) n
  | formRef r p => simp [evWrites, evAccesses, resolve]
  | formRange r b lo hi =>
    simp only [evWrites, evAccesses]
    cases c.body.placeTy c.tc b <;> simp [resolve]
  | selectRef p v bs =>
    simp only [evWrites, evAccesses, List.filter_append, resolve, List.nil_append, List.length_map,
      binds _ Prod.fst bs]
  | atomicBegin x h g => simp [evWrites, evAccesses, resolve, List.filter_cons]
  | update p f as ws =>
    show 0 = ((resolveAccesses c st p ++
      [(⟨if targetConsumed c p then .consume else .read, Kernel.resolve st p, targetConsumed c p, some p⟩ :
        SAccess Ty)] ++ as.flatMap fun
          | Arg.own l => leafAccesses c st l
          | Arg.ref p => resolveAccesses c st p).filter fun a : SAccess Ty => a.kind == .write).length
    rw [List.filter_append, List.filter_append, resolve, args]
    cases targetConsumed c p <;> rfl
  | read p => simp [evWrites, evAccesses, resolve]
  | test p v => simp [evWrites, evAccesses, resolve]
  | branch p => simp [evWrites, evAccesses, resolve]
  | ret s r => simp [evWrites, evAccesses, leaves]
  | storeRef r p => rfl
  | share x s t => simp [evWrites, evAccesses, leaves]
  | scopeExit _ => rfl
  | start f as d => simp [evWrites, evAccesses, leaves]
  | join => rfl
  | joinOne x => rfl
  | handle x h => simp [evWrites, evAccesses, resolve]
  | atomicEnd x => rfl

/-- What the check says of a node's first event, and of the rest. -/
theorem matches_cons {P : Type} {c : Ctx Ty} {before : Nat → Option Store} {accs : List Access}
    {ctl : Control P} {k n : Nat} {st : AState Ty} {e : Ev Ty} {es : List (Ev Ty)}
    (h : writesMatchSourcesFrom c before accs ctl k n st (e :: es) = true) :
    variantHeld c st before accs n e = true ∧
      writesHeld c.tc before accs n (evAccesses c st k e) (evWrites c st before accs k n e) = true ∧
      writesMatchSourcesFrom c before accs ctl (k + 1) (n + (evAccesses c st k e).length) (evStep c st e).1 es =
        true := by
  rw [writesMatchSourcesFrom.eq_def] at h
  dsimp only at h
  obtain ⟨h1, rest⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h2, writes⟩ := Bool.and_eq_true_iff.mp h1
  exact ⟨(Bool.and_eq_true_iff.mp h2).2, writes, rest⟩

/-- The check of an event's writes, from that of the node's events. -/
theorem matches_at {P : Type} (c : Ctx Ty) (val : Valuation) (act : ActId) (before : Nat → Option Store)
    (accs : List Access) (ctl : Control P) (e : Ev Ty) (post : List (Ev Ty)) :
    ∀ (pre : List (Ev Ty)) (s : CaptureState Ty),
      writesMatchSourcesFrom c before accs ctl s.index s.accesses s.input (pre ++ e :: post) = true →
      let a := pre.foldl (captureEvent c val act before) s
      variantHeld c a.input before accs a.accesses e = true ∧
        writesHeld c.tc before accs a.accesses (evAccesses c a.input a.index e)
          (evWrites c a.input before accs a.index a.accesses e) = true
  | [], _, h => ⟨(matches_cons h).1, (matches_cons h).2.1⟩
  | f :: pre, s, h =>
    matches_at c val act before accs ctl e post pre (captureEvent c val act before s f) (matches_cons h).2.2

end RowWrites

section
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- What a realized row's event writes is what `evWrites` says of it, and an
owned selection's operand holds its variant. -/
theorem RowRun.event_writes (d : RowRun C P Ty) {pre : List (Ev Ty)} {e : Ev Ty} {post : List (Ev Ty)}
    (events : d.node.evs = pre ++ e :: post) :
    let a := d.captures pre
    let accs := RowEvent.accesses d.events
    variantHeld d.context a.input d.snapshot accs a.accesses e = true ∧
      writesHeld d.R.tc d.snapshot accs a.accesses (evAccesses d.context a.input a.index e)
        (evWrites d.context a.input d.snapshot accs a.index a.accesses e) = true := by
  have check := (stepLeaves_parts d.stepChecks.2).writesMatchSources
  unfold writesMatchSources at check
  rw [events] at check
  exact RowWrites.matches_at d.context (d.R.val d.m d.f) d.f.act d.snapshot (RowEvent.accesses d.events)
    d.ctl e post pre ⟨d.input, 0, 0, []⟩ check

/-- An access of a row is the one its count names. -/
theorem RowAccess.access_get {d : RowRun C P Ty} (x : RowAccess d) :
    (RowEvent.accesses d.events)[(RowEvent.accesses x.prior).length]? = some x.access := by
  obtain ⟨tail, he⟩ := own_execRow_extends _ _ _ _ _ _ _ x.rest
  have one := x.advance.one_access
  rw [he]
  unfold RowEvent.accesses at one ⊢
  rw [List.filterMap_append, List.filterMap_append, one, List.append_assoc,
    List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

/-- What an access found is the value at its place in the store before it. -/
theorem RowAccess.found {d : RowRun C P Ty} (x : RowAccess d) :
    foundAt d.snapshot (RowEvent.accesses d.events) (RowEvent.accesses x.prior).length =
      x.before.get? x.access.place := by
  have here : d.snapshot (RowEvent.accesses x.prior).length = some x.before := x.path.storeBefore
  simp only [foundAt, x.access_get, here, Option.bind_eq_bind, Option.bind_some]

/-- What an access left is the value at its place in the store after it. -/
theorem RowAccess.left {d : RowRun C P Ty} (x : RowAccess d) :
    leftAt d.snapshot (RowEvent.accesses d.events) (RowEvent.accesses x.prior).length =
      x.after.get? x.access.place := by
  simp only [leftAt, x.access_get, x.snapshot_after, Option.bind_eq_bind, Option.bind_some]

end
end Kernel
