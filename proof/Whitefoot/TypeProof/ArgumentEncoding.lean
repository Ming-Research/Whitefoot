import Whitefoot.TypeProof.ArgumentColumns
import Whitefoot.TypeProof.ConstArgs

/-! # Reading the concrete instance key

Each function argument is a new instance. Once the kind order is
known, the type count determines the split of its token lists, and the
three columns determine the arguments retained by erasure.
-/

namespace Kernel.L3

open Modules (Inst TyRef)

variable {xs ys : List Argument} {inv : Inventory}

/-! ## Order inside nominal arguments -/

private theorem retained_kinds (xs : List Argument) :
    (eraseArgs true xs).map Argument.kind = (xs.map Argument.kind).filter (· != .fn) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases a <;> simp [eraseArgs, Argument.kind, Argument.erase, ih]

private theorem same_header {sc : NameScope} {d : DeclId}
    (x : fitsNominal sc d xs = true) (y : fitsNominal sc d ys = true)
    (len : (eraseArgs true xs).length = (eraseArgs true ys).length) :
    xs.map Argument.kind = ys.map Argument.kind := by
  have widths : ((xs.map Argument.kind).filter (· != .fn)).length =
      ((ys.map Argument.kind).filter (· != .fn)).length := by
    rw [← retained_kinds, ← retained_kinds, List.length_map, List.length_map, len]
  cases h : nominalHeader sc d with
  | none => simp [fitsNominal, h] at x
  | some ks =>
    simp only [fitsNominal, h, Option.any_some, Bool.or_eq_true, Bool.and_eq_true,
      beq_iff_eq] at x y
    rcases x with a | ⟨a, _⟩ <;> rcases y with b | ⟨b, _⟩
    · exact a.trans b.symm
    · rw [a.trans b.symm] at widths
      simp at widths
    · rw [b.trans a.symm] at widths
      simp at widths
    · exact List.append_cancel_right (a.trans b.symm)

mutual
/-- The extra order test imposes no restriction on two well-formed
applications of the same nominal, including different capacity forms.
A direct function argument of either nominal disappears before the test. -/
theorem nominal_order (sc : NameScope) (ks ls : List Kind) (d : DeclId)
    (xs ys : List Argument) (x : fullArgument sc ks (.nominal d xs) = true)
    (y : fullArgument sc ls (.nominal d ys) = true) :
    keptKind (.nominal d (eraseArgs true xs)) (.nominal d (eraseArgs true ys)) = true := by
  rw [keptKind]
  by_cases len : (eraseArgs true xs).length = (eraseArgs true ys).length
  · rw [fullArgument, Bool.and_eq_true] at x y
    have kinds := same_header x.1 y.1 len
    simp [order_list sc ks ls xs ys x.2 y.2 kinds]
  · simp [len]
termination_by sizeOf xs + 1

private theorem order_list (sc : NameScope) (ks ls : List Kind) (xs ys : List Argument)
    (x : fullList sc ks xs = true) (y : fullList sc ls ys = true)
    (kinds : xs.map Argument.kind = ys.map Argument.kind) :
    keptKinds (eraseArgs true xs) (eraseArgs true ys) = true := by
  cases xs with
  | nil => cases ys <;> first | rfl | contradiction
  | cons a xs =>
    cases ys with
    | nil => contradiction
    | cons b ys =>
      rw [fullList, Bool.and_eq_true] at x y
      obtain ⟨kind, rest⟩ := List.cons.inj kinds
      have tail := order_list sc ks ls xs ys x.2 y.2 rest
      rw [eraseArgs, eraseArgs, kind]
      split
      · exact tail
      · rename_i keep
        rw [keptKinds, Bool.and_eq_true]
        refine ⟨?_, tail⟩
        cases a <;> cases b <;> try exact beq_iff_eq.mpr kind
        all_goals try solve | simp [Argument.kind] at keep
        rename_i i as' j bs
        by_cases same : i = j
        · subst j
          exact nominal_order sc ks ls i as' bs x.1 y.1
        · simp [Argument.erase, keptKind, same]
termination_by sizeOf xs
decreasing_by all_goals decreasing_tactic
end

/-! ## Exact readback of whole token lists -/

private theorem read_types (decls : Declarations inv) (ts : List Ty)
    (applied : ∀ t ∈ ts, Applied inv t) (scope : ∀ t ∈ ts, Scoped 0 0 t) :
    ((ts.map (Ty.toTyRef 0)).mapM fun r => readWhole (Ty.ofTyRef inv 0 (r.length + 1) r)) =
      some ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have read := constReadback.2.1 inv 0 0 t [] 0 decls
      (applied _ List.mem_cons_self) (scope _ List.mem_cons_self)
    simp only [List.append_nil, Nat.add_zero] at read
    have tail := ih (fun x h => applied x (List.mem_cons_of_mem _ h))
      (fun x h => scope x (List.mem_cons_of_mem _ h))
    rw [List.map_cons, List.mapM_cons, read, tail]
    rfl

private theorem read_constants (cs : List CArg) :
    ((cs.map (CArg.toTyRef 0)).mapM fun r => readWhole (CArg.ofTyRef 0 (r.length + 1) r)) =
      some cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have read := constReadback.1 0 c [] 0
    simp only [List.append_nil, Nat.add_zero] at read
    rw [List.map_cons, List.mapM_cons, read, ih]
    rfl

theorem key_readback (decls : Declarations inv) (closed : closedArgs xs = true)
    (applied : ∀ t ∈ typeParts xs, Applied inv t) :
    instanceArgs inv (typeParts xs).length (keyTys xs) = some (typeParts xs, constants xs) := by
  unfold instanceArgs keyTys
  have split (ts : List Ty) (cs : List TyRef) :
      ((ts.map (Ty.toTyRef 0)) ++ cs).take ts.length = ts.map (Ty.toTyRef 0) ∧
      ((ts.map (Ty.toTyRef 0)) ++ cs).drop ts.length = cs := by
    generalize h : ts.map (Ty.toTyRef 0) = rs
    have len : ts.length = rs.length := by rw [← h, List.length_map]
    rw [len, List.take_left, List.drop_left]
    exact ⟨rfl, rfl⟩
  rw [(split _ _).1, (split _ _).2, read_types decls _ applied (types_scoped xs closed)]
  rw [read_constants]
  rfl

theorem encoded_functions (xs : List Argument) :
    encodeFns xs = (fnActualsOf xs).map encoding.pack := by
  induction xs with
  | nil => simp [encodeFns, fnActualsOf]
  | cons a xs ih =>
    unfold fnActualsOf at *
    cases a <;> simp [encodeFns, encoding, ih]

/-! ## Putting arguments in erased form -/

private theorem key_erase (xs : List Argument) : keyTys (eraseArgs false xs) = keyTys xs := by
  rw [keyTys, typesErase, constantsErase, keyTys]

private theorem functions_erase (xs : List Argument) :
    encodeFns (eraseArgs false xs) = encodeFns xs := by
  cases xs with
  | nil => rfl
  | cons a xs =>
    have tail := functions_erase xs
    cases a with
    | function f args =>
      simp [eraseArgs, Argument.erase, encodeFns, key_erase, functions_erase args, tail]
    | _ => simp [eraseArgs, Argument.erase, encodeFns, tail]

private theorem pack_erase (i : Instance) : encoding.pack i.erase = encoding.pack i := by
  simp only [encoding, Instance.erase, key_erase, functions_erase]

mutual
private theorem erase_twice (a : Argument) : a.erase.erase = a.erase := by
  cases a with
  | nominal d xs => simp only [Argument.erase, erase_list_twice true true xs]
  | function f xs => simp only [Argument.erase, erase_list_twice false false xs]
  | _ => rfl

private theorem erase_list_twice (outer inner : Bool) (xs : List Argument)
    (le : outer = true → inner = true := by simp) :
    eraseArgs outer (eraseArgs inner xs) = eraseArgs inner xs := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    have tail := erase_list_twice outer inner xs le
    have k : x.erase.kind = x.kind := by cases x <;> rfl
    rw [eraseArgs]
    split
    · exact tail
    · rename_i keep
      rw [eraseArgs, k]
      split
      · rename_i skip
        obtain ⟨yes, fn⟩ := Bool.and_eq_true_iff.mp skip
        exact (keep (Bool.and_eq_true_iff.mpr ⟨le yes, fn⟩)).elim
      · rw [erase_twice, tail]
end

mutual
private theorem erase_closed (a : Argument) (h : a.closed = true) : a.erase.closed = true := by
  cases a with
  | nominal d xs => exact erase_closed_list true xs h
  | function f xs => exact erase_closed_list false xs h
  | _ => exact h

private theorem erase_closed_list (inside : Bool) (xs : List Argument) (h : closedArgs xs = true) :
    closedArgs (eraseArgs inside xs) = true := by
  cases xs with
  | nil => rfl
  | cons a xs =>
    rw [closedArgs, Bool.and_eq_true] at h
    rw [eraseArgs]
    split
    · exact erase_closed_list inside xs h.2
    · rw [closedArgs, Bool.and_eq_true]
      exact ⟨erase_closed a h.1, erase_closed_list inside xs h.2⟩
end

private theorem kept_erase (xs : List Argument) :
    keptTypeParts (eraseArgs false xs) = keptTypeParts xs := by
  cases xs with
  | nil => rfl
  | cons a xs =>
    have head : keptTypePart a.erase = keptTypePart a := by
      have ht := typeErase a
      cases a with
      | function f args => exact kept_erase args
      | _ => exact congrArg Option.toList ht
    change keptTypeParts (a.erase :: eraseArgs false xs) = _
    rw [keptTypeParts, head, kept_erase xs, keptTypeParts]

private theorem nominal_columns (xs : List Argument) :
    (eraseArgs true xs).length = (typeParts xs).length + (constants xs).length ∧
    encodeFns (eraseArgs true xs) = [] ∧ keptTypeParts (eraseArgs true xs) = typeParts xs := by
  induction xs with
  | nil => exact ⟨rfl, by simp [eraseArgs, encodeFns], rfl⟩
  | cons a xs ih =>
    obtain ⟨len, fns, ts⟩ := ih
    unfold constants at len ⊢
    cases a <;> simp [eraseArgs, Argument.erase, Argument.kind, encodeFns, keptTypeParts,
      keptTypePart, typeParts, typePart, typesErase, constantsErase, len, fns, ts,
      Nat.succ_add, Nat.add_assoc]

private theorem kept_mem {t : Ty} (h : t ∈ typeParts xs) : t ∈ keptTypeParts xs := by
  induction xs with
  | nil => cases h
  | cons a xs ih =>
    rw [typeParts, List.mem_append] at h
    rw [keptTypeParts, List.mem_append]
    rcases h with ha | hx
    · left
      cases a <;> first | exact ha | cases ha
    · exact .inr (ih hx)

private structure Ready (inv : Inventory) (xs : List Argument) : Prop where
  closed : closedArgs xs = true
  applied : ∀ t ∈ keptTypeParts xs, Applied inv t
  fixed : eraseArgs false xs = xs

private theorem ready (closed : closedArgs xs = true)
    (applied : ∀ t ∈ keptTypeParts xs, Applied inv t) : Ready inv (eraseArgs false xs) :=
  ⟨erase_closed_list _ _ closed, by rw [kept_erase]; exact applied,
    erase_list_twice false false _⟩

private theorem decode_columns (decls : Declarations inv) (x : Ready inv xs) (y : Ready inv ys)
    (order : keptKinds xs ys = true) (same : keyTys xs = keyTys ys) :
    typeParts xs = typeParts ys ∧ constants xs = constants ys := by
  have n : (typeParts xs).length = (typeParts ys).length := by
    rw [(argument_counts xs).1, (argument_counts ys).1, keptKinds_map order]
  have left := key_readback decls x.closed (fun t h => x.applied t (kept_mem h))
  have right := key_readback decls y.closed (fun t h => y.applied t (kept_mem h))
  rw [n, same, right] at left
  exact Prod.mk.inj (Option.some.inj left.symm)

/-! ## Reconstruction from the three columns -/

private structure Head (inv : Inventory) (a : Argument) : Prop where
  closed : a.closed = true
  applied : ∀ t ∈ keptTypePart a, Applied inv t
  fixed : a.erase = a

private theorem uncons {a : Argument} (h : Ready inv (a :: xs)) :
    Head inv a ∧ Ready inv xs := by
  obtain ⟨closed, app, fixed⟩ := h
  rw [closedArgs, Bool.and_eq_true] at closed
  rw [keptTypeParts] at app
  change a.erase :: eraseArgs false xs = a :: xs at fixed
  obtain ⟨ha, hx⟩ := List.cons.inj fixed
  exact ⟨⟨closed.1, fun t ht => app t (List.mem_append_left _ ht), ha⟩,
    ⟨closed.2, fun t ht => app t (List.mem_append_right _ ht), hx⟩⟩

private theorem nominal_ready {d : DeclId} (h : Head inv (.nominal d xs)) :
    Ready inv xs ∧ xs.length = (typeParts xs).length + (constants xs).length ∧ encodeFns xs = [] := by
  have fixed : eraseArgs true xs = xs := (Argument.nominal.inj h.fixed).2
  have info := nominal_columns xs
  rw [fixed] at info
  have app := h.applied (.named d (typeParts xs) (constants xs)) List.mem_cons_self
  have idem := erase_list_twice false true xs
  rw [fixed] at idem
  exact ⟨⟨h.closed, by rw [info.2.2]; exact (applied_named.mp app).2, idem⟩, info.1, info.2.1⟩

private theorem function_ready {r : Modules.DeclRef} (h : Head inv (.function r xs)) :
    Ready inv xs :=
  ⟨h.closed, h.applied, (Argument.function.inj h.fixed).2⟩

private theorem one_function {a : Argument} (closed : a.closed = true) :
    (encodeFns [a]).length = if a.kind == .fn then 1 else 0 := by
  cases a <;> simp [encodeFns, Argument.kind] <;> cases closed

private theorem columns {a b : Argument} (ca : a.closed = true) (cb : b.closed = true)
    (kind : a.kind = b.kind)
    (types : typeParts (a :: xs) = typeParts (b :: ys))
    (consts : constants (a :: xs) = constants (b :: ys))
    (fns : encodeFns (a :: xs) = encodeFns (b :: ys)) :
    (typeParts [a] = typeParts [b] ∧ typeParts xs = typeParts ys) ∧
    (constants [a] = constants [b] ∧ constants xs = constants ys) ∧
    (encodeFns [a] = encodeFns [b] ∧ encodeFns xs = encodeFns ys) := by
  have kt : [a].map Argument.kind = [b].map Argument.kind := by simp [kind]
  have tc (x : Argument) (zs : List Argument) :
      typeParts (x :: zs) = typeParts [x] ++ typeParts zs := by simp [typeParts]
  have cc (x : Argument) (zs : List Argument) :
      constants (x :: zs) = constants [x] ++ constants zs := by cases x <;> rfl
  have fc (x : Argument) (zs : List Argument) :
      encodeFns (x :: zs) = encodeFns [x] ++ encodeFns zs := by cases x <;> simp [encodeFns]
  rw [tc, tc b] at types
  rw [cc, cc b] at consts
  rw [fc, fc b] at fns
  exact ⟨splitParts types (by rw [(argument_counts [a]).1, (argument_counts [b]).1, kt]),
    splitParts consts (by rw [(argument_counts [a]).2, (argument_counts [b]).2, kt]),
    splitParts fns (by rw [one_function ca, one_function cb, kind])⟩

mutual
private theorem recover_head (decls : Declarations inv) (a b : Argument)
    (x : Head inv a) (y : Head inv b) (order : keptKind a b = true)
    (types : typeParts [a] = typeParts [b]) (cs : constants [a] = constants [b])
    (fns : encodeFns [a] = encodeFns [b]) : a = b := by
  have kind := keptKind_kind order
  have ca := x.closed
  have cb := y.closed
  cases a <;> cases b <;>
    simp [Argument.kind, Argument.closed] at kind ca cb <;> try rfl
  all_goals simp [typeParts, typePart, constants] at types cs
  all_goals try solve | subst_vars; rfl | obtain ⟨rfl, rfl⟩ := types; rfl
  · rename_i d xs e ys
    obtain ⟨rfl, ts, ds⟩ := types
    change constants xs = constants ys at ds
    obtain ⟨rx, lenX, fx⟩ := nominal_ready x
    obtain ⟨ry, lenY, fy⟩ := nominal_ready y
    have len : xs.length = ys.length := by rw [lenX, lenY, ts, ds]
    have inside : keptKinds xs ys = true := by simpa [keptKind, len] using order
    rw [recover_list decls xs ys rx ry inside ts ds (fx.trans fy.symm)]
  · rename_i f xs g ys
    simp only [encodeFns, List.cons.injEq, Inst.mk.injEq, and_true] at fns
    obtain ⟨rfl, keys, more⟩ := fns
    have rx := function_ready x
    have ry := function_ready y
    have inside : keptKinds xs ys = true := order
    obtain ⟨ts, ds⟩ := decode_columns decls rx ry inside keys
    rw [recover_list decls xs ys rx ry inside ts ds more]

private theorem recover_list (decls : Declarations inv) (xs ys : List Argument)
    (x : Ready inv xs) (y : Ready inv ys) (order : keptKinds xs ys = true)
    (types : typeParts xs = typeParts ys) (cs : constants xs = constants ys)
    (fns : encodeFns xs = encodeFns ys) : xs = ys := by
  cases xs with
  | nil => cases ys <;> first | rfl | cases order
  | cons a xs =>
    cases ys with
    | nil => cases order
    | cons b ys =>
      rw [keptKinds, Bool.and_eq_true] at order
      obtain ⟨ha, hx⟩ := uncons x
      obtain ⟨hb, hy⟩ := uncons y
      obtain ⟨⟨ta, tx⟩, ⟨ca, cx⟩, ⟨fa, fx⟩⟩ :=
        columns ha.closed hb.closed (keptKind_kind order.1) types cs fns
      rw [recover_head decls a b ha hb order.1 ta ca fa,
        recover_list decls xs ys hx hy order.2 tx cx fx]
end

theorem encoding_identity (decls : Declarations inv) (i j : Instance)
    (order : sameKinds i.args j.args = true)
    (ci : closedArgs i.args = true) (cj : closedArgs j.args = true)
    (ai : ∀ t ∈ keptTypeParts i.args, Applied inv t)
    (aj : ∀ t ∈ keptTypeParts j.args, Applied inv t) :
    encoding.pack i = encoding.pack j ↔ i.erase = j.erase := by
  constructor
  · intro same
    rw [← pack_erase i, ← pack_erase j] at same
    have x := ready ci ai
    have y := ready cj aj
    simp only [encoding, Instance.erase, Inst.mk.injEq] at same
    obtain ⟨fn, keys, fns⟩ := same
    obtain ⟨ts, cs⟩ := decode_columns decls x y order keys
    unfold Instance.erase
    rw [fn, recover_list decls _ _ x y order ts cs fns]
  · intro same
    rw [← pack_erase i, ← pack_erase j, same]

end Kernel.L3
