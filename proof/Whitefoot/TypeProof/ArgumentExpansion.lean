module

public import Whitefoot.TypeProof.ArgumentChecks
public import Whitefoot.TypeProof.SelectedItems

/-! # Complete written argument lists

The binding induction follows the edges checked by FN-3. Within a
declaration, each prefix is read with its original suffix still present.
-/

@[expose] public section


namespace Kernel.L3.ArgumentExpansion

open Modules (DeclRef ModId Program Params Site TyW WTok)

section Paths

variable {α : Type} {step : α → α → Prop}

/-- Removing the current vertex from the remaining inventory is local
to this walk. Another child may visit the same binding again. -/
private theorem accessible [DecidableEq α]
    (acyclic : ∀ x y, step x y → Walk step y x → False)
    (remaining : List α) (x : α)
    (covers : ∀ z, Walk step x z → ∀ v, step z v → z ∈ remaining) :
    Acc (fun y x => step x y) x := by
  constructor
  intro y edge
  have mem := covers x (.refl x) y edge
  apply accessible acyclic (remaining.erase x) y
  intro z path v next
  have ne : z ≠ x := by
    rintro rfl
    exact acyclic _ _ edge path
  exact (List.mem_erase_of_ne ne).2 (covers z (.next _ _ _ edge path) v next)
termination_by remaining.length
decreasing_by
  rw [List.length_erase_of_mem mem]
  have := List.length_pos_of_mem mem
  omega

/-- A binding that can be entered is identified by its module and
name, including when several modules share one record. -/
theorem bindings {pr : Params} {l3 : L3Params} {p : Program}
    (cycles : BindingCycleChecks) (pass : ArgumentsPass pr l3 p) :
    WellFounded (fun y x => BindingStep pr l3 p x y) := by
  let refs : List DeclRef := p.unitModules.flatMap fun m =>
    (moduleDecls p m).map fun row => .decl m row.2.name
  constructor
  intro x
  refine accessible (step := BindingStep pr l3 p) ?_ refs x ?_
  · intro a b edge back
    obtain ⟨m, hm, f, d, hd, kind, eq, selected⟩ := edge
    subst a
    have report := (cycles pr l3 p m hm (pass m hm).1).1 f d hd kind b
      ⟨m, hm, f, d, hd, kind, rfl, selected⟩ back
    obtain ⟨_, bad⟩ := report
    rw [(pass m hm).2.1] at bad
    contradiction
  · intro z _ v edge
    obtain ⟨m, hm, f, d, hd, _, rfl, _⟩ := edge
    exact List.mem_flatMap.mpr ⟨m, hm, List.mem_map.mpr ⟨(f, d), hd, rfl⟩⟩

end Paths

namespace Prefix

open SourceRecord (arguments)

/-- The number of items a token takes after it, as `takeItems` reads it. -/
def children : WTok → Nat
  | .name _ k => k
  | .fnArg _ k a => a + k
  | .run => 1
  | _ => 0

private theorem take_cons (fuel n : Nat) (t : WTok) (ts : TyW) :
    takeItems (fuel + 1) (n + 1) (t :: ts) =
      match takeItems fuel (children t) ts with
      | none => none
      | some (xs, r) =>
        match takeItems fuel n r with
        | none => none
        | some (ys, tail) => some ((t :: xs.flatten) :: ys, tail) := by
  cases t <;> rfl

theorem head (t : WTok) (ts : TyW) (n : Nat) :
    arguments (n + 1) (t :: ts) =
      ((match t with
       | .prim kw => (primTy kw).isSome
       | .name q _ => SourceRecord.typePath q
       | .fnArg q _ a => SourceRecord.callablePath q a
       | .const c => SourceRecord.constArgument c
       | .run => false) && arguments (n + children t) ts) := by
  cases t <;> simp [arguments, children]

theorem append {n : Nat} {ts : TyW} (ok : arguments n ts = true) (m : Nat) (tail : TyW) :
    arguments (m + n) (ts ++ tail) = arguments m tail := by
  induction ts generalizing n with
  | nil =>
    cases n with
    | zero => rfl
    | succ => simp [arguments] at ok
  | cons t ts ih =>
    cases n with
    | zero => simp [arguments] at ok
    | succ n =>
      rw [head, Bool.and_eq_true] at ok
      change arguments (m + n + 1) ((t :: ts) ++ tail) = _
      rw [List.cons_append, head, ok.1, Bool.true_and, Nat.add_assoc]
      exact ih ok.2

/-- A list of complete items is complete as a stream of its length. -/
theorem complete {ws : List TyW} (each : ∀ v ∈ ws, arguments 1 v = true) :
    arguments ws.length ws.flatten = true := by
  induction ws with
  | nil => simp [arguments]
  | cons v vs ih =>
    obtain ⟨head, more⟩ := List.forall_mem_cons.mp each
    rw [List.flatten_cons, List.length_cons, append head]
    exact ih more

/-- The first n positions cannot consume any of the m later ones.
In particular every compact item obtained here has its own complete
prefix even when the surrounding list is flattened again. -/
theorem split {ts : TyW} {fuel n m : Nat}
    (ok : arguments (m + n) ts = true) (room : ts.length < fuel) :
    ∃ ws rest, takeItems fuel n ts = some (ws, rest) ∧ ws.length = n ∧
      arguments n ws.flatten = true ∧ arguments m rest = true ∧
      ∀ w ∈ ws, arguments 1 w = true := by
  induction fuel generalizing ts n m with
  | zero => omega
  | succ fuel ih =>
    cases n with
    | zero => exact ⟨[], ts, rfl, rfl, by simp [arguments], ok, by simp⟩
    | succ n =>
      change arguments (m + n + 1) ts = true at ok
      cases ts with
      | nil => simp [arguments] at ok
      | cons t ts =>
        rw [head, Bool.and_eq_true] at ok
        obtain ⟨sub, mid, first, _, subOk, midOk, _⟩ :=
          ih ok.2 (by simpa using room)
        have partition := Selection.partition_items first
        have shorter : mid.length < fuel := by
          rw [List.length_cons, ← partition, List.length_append] at room
          omega
        obtain ⟨ws, rest, later, size, wsOk, restOk, each⟩ := ih midOk shorter
        have one : arguments 1 (t :: sub.flatten) = true := by
          rw [head, ok.1, Bool.true_and, Nat.zero_add]
          exact subOk
        refine ⟨(t :: sub.flatten) :: ws, rest, ?_, by simp [size], ?_, restOk,
          List.forall_mem_cons.mpr ⟨one, each⟩⟩
        · simp only [take_cons, first, later]
        · rw [List.flatten_cons, append one]
          exact wsOk

/-- At a nested token the pending count includes the token's own items
and the siblings still outstanding in its enclosing prefixes. -/
theorem token_tail {t : WTok} {n : Nat} {pre rest : TyW}
    (ok : arguments n (pre ++ t :: rest) = true) :
    ∃ m, arguments (m + children t) rest = true := by
  induction pre generalizing n with
  | nil =>
    cases n with
    | zero => simp [arguments] at ok
    | succ m =>
      rw [List.nil_append, head, Bool.and_eq_true] at ok
      exact ⟨m, ok.2⟩
  | cons t pre ih =>
    cases n with
    | zero => simp [arguments] at ok
    | succ m =>
      rw [List.cons_append, head, Bool.and_eq_true] at ok
      exact ih ok.2

theorem name_tail {q : Modules.Path} {k n : Nat} {pre rest : TyW}
    (ok : arguments n (pre ++ WTok.name q k :: rest) = true) :
    ∃ m, arguments (m + k) rest = true := token_tail ok

/-- Completeness of each stored item recovers the original list, even
when another item follows the list in the same token stream. -/
theorem replay {ws : List TyW} {fuel : Nat} (each : ∀ w ∈ ws, arguments 1 w = true)
    (room : ws.flatten.length < fuel) (tail : TyW) :
    takeItems fuel ws.length (ws.flatten ++ tail) = some (ws, tail) := by
  induction fuel generalizing ws tail with
  | zero => omega
  | succ fuel ih =>
    cases ws with
    | nil => rfl
    | cons w ws =>
      obtain ⟨one, more⟩ := List.forall_mem_cons.mp each
      cases w with
      | nil => simp [arguments] at one
      | cons t ts =>
        simp only [List.flatten_cons, List.length_append, List.length_cons] at room
        rw [head t ts 0, Bool.and_eq_true] at one
        obtain ⟨sub, rest, read, size, _, done, subOk⟩ :=
          Prefix.split (m := 0) (n := children t) (fuel := fuel) one.2 (by omega)
        have part := Selection.partition_items read
        have empty : rest = [] := by simpa [arguments] using done
        rw [empty, List.append_nil] at part
        subst ts
        have first := ih subOk (by omega) (ws.flatten ++ tail)
        rw [size] at first
        have later := ih more (by omega) tail
        simp only [List.length_cons, List.flatten_cons, List.cons_append, List.append_assoc,
          take_cons, first, later]

/-- The two lists of a function token occupy disjoint complete
prefixes, including when another sibling follows the token. -/
theorem callable {qualifier items : List TyW}
    (each : ∀ w ∈ qualifier ++ items, arguments 1 w = true) (tail : TyW) :
    fnArgumentItems items.length qualifier.length ((qualifier ++ items).flatten ++ tail) =
      some (qualifier, items, tail) := by
  have read : takeItems (((qualifier ++ items).flatten ++ tail).length + 1)
      (qualifier.length + items.length) ((qualifier ++ items).flatten ++ tail) =
      some (qualifier ++ items, tail) := by
    simpa only [List.length_append] using
      replay (fuel := ((qualifier ++ items).flatten ++ tail).length + 1)
        each (by rw [List.length_append]; omega) tail
  unfold fnArgumentItems
  rw [read]
  change some ((qualifier ++ items).take qualifier.length,
    (qualifier ++ items).drop qualifier.length, tail) = _
  rw [List.take_left, List.drop_left]

/-- In a checked source record, an entry's qualifier and trailing list
survive the flattening in entryStream. This also covers entries reached
through a binding in another module, using the declaring record's shape. -/
theorem entry {d : Modules.DeclView} {e : Modules.BindEntry}
    (shape : SourceRecord.shape d = true) (mem : e ∈ d.entries) (tail : TyW) :
    fnArgumentItems e.targs.length e.qualifier.length ((entryStream e).tail ++ tail) =
      some (e.qualifier, e.targs, tail) := by
  simp only [SourceRecord.shape, Bool.and_eq_true, and_assoc] at shape
  obtain ⟨_, _, _, _, _, _, _, entries, _, _⟩ := shape
  have ok := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp entries e mem)).2
  have each : ∀ w ∈ e.qualifier ++ e.targs, arguments 1 w = true := List.all_eq_true.mp ok
  exact callable each tail

/-- Every entry of a checked source record passes the local boundary
check, so its expandable item is its raw stream. -/
theorem entry_intact {d : Modules.DeclView} {e : Modules.BindEntry}
    (shape : SourceRecord.shape d = true) (mem : e ∈ d.entries) : EntryIntact e := by
  have h := entry shape mem []
  rw [List.append_nil] at h
  exact h

theorem entry_item {d : Modules.DeclView} {e : Modules.BindEntry}
    (shape : SourceRecord.shape d = true) (mem : e ∈ d.entries) : entryItem e = entryStream e := by
  rw [entryItem, ite_eq_left (entry_intact shape mem)]

end Prefix

end Kernel.L3.ArgumentExpansion
